/// Tiny, self-contained, independently auditable Proof-Term Kernel (L3 TCB).
/// Mirrors Rattle's minimal-TCB philosophy: verifies emitted proof certificates
/// without trusting the symbolic executor or optimizer.
use crate::ast::{BinOp, Expr, ExprKind, UnOp};
use crate::hash::sha256_hex;
use crate::span::JsonValue;
use std::collections::{BTreeMap, BTreeSet};

pub const KERNEL_VERSION: &str = "aegis-kernel-0.2.0";

#[derive(Debug, Clone)]
pub struct ProofCertificate {
    pub fn_name: String,
    pub semantic_hash: String,
    pub tier: String,
    pub axioms_used: usize,
    pub elided_bounds_checks: usize,
    pub obligations: Vec<ProofObligation>,
}

#[derive(Debug, Clone)]
pub struct ProofObligation {
    pub id: String,
    pub assumptions: Vec<Expr>,
    pub goal: Expr,
    pub term: ProofTerm,
}

#[derive(Debug, Clone)]
pub enum ProofTerm {
    /// Goal literally matches one of the assumptions.
    ByAssumption,
    /// Goal reduces to `true` via pure constant folding / reflexivity (`e == e`).
    ByReflOrConst,
    /// Goal is a conjunction `A && B`, discharged by sub-proofs.
    ByConjIntro(Box<ProofTerm>, Box<ProofTerm>),
    /// Goal `A ==> B`, discharged by adding `A` to assumptions and proving `B`.
    ByImpliesIntro(Box<ProofTerm>),
    /// Goal `A || B`, discharged by proving either side.
    ByDisjLeft(Box<ProofTerm>),
    ByDisjRight(Box<ProofTerm>),
    /// Discharged by linear-inequality closure (Bellman-Ford / transitive difference logic).
    ByLinearDiffLogic,
    /// Discharged by finite-domain / symbolic interval arithmetic.
    ByIntervalArith,
}

#[derive(Debug, Clone)]
pub struct KernelVerdict {
    pub fn_name: String,
    pub valid: bool,
    pub checked_obligations: usize,
    pub failed_obligation: Option<String>,
    pub certificate_hash: String,
}

/// Independently check a proof certificate using only the tiny kernel rules.
pub fn verify_certificate(cert: &ProofCertificate) -> KernelVerdict {
    let mut checked = 0;
    for ob in &cert.obligations {
        if !check_term(&ob.assumptions, &ob.goal, &ob.term) {
            return KernelVerdict {
                fn_name: cert.fn_name.clone(),
                valid: false,
                checked_obligations: checked,
                failed_obligation: Some(format!(
                    "{}: failed to validate goal `{}`",
                    ob.id,
                    ob.goal.pretty()
                )),
                certificate_hash: String::new(),
            };
        }
        checked += 1;
    }
    let payload = format!(
        "{}:{}:{}:{}:{}",
        KERNEL_VERSION, cert.fn_name, cert.semantic_hash, checked, cert.axioms_used
    );
    KernelVerdict {
        fn_name: cert.fn_name.clone(),
        valid: true,
        checked_obligations: checked,
        failed_obligation: None,
        certificate_hash: sha256_hex(payload.as_bytes()),
    }
}

fn check_term(assumptions: &[Expr], goal: &Expr, term: &ProofTerm) -> bool {
    match term {
        ProofTerm::ByAssumption => assumptions.iter().any(|a| expr_equiv(a, goal)),
        ProofTerm::ByReflOrConst => is_tautology_const_or_refl(goal),
        ProofTerm::ByConjIntro(l, r) => match &goal.kind {
            ExprKind::Binary {
                op: BinOp::And,
                left,
                right,
            } => check_term(assumptions, left, l) && check_term(assumptions, right, r),
            _ => false,
        },
        ProofTerm::ByImpliesIntro(sub) => match &goal.kind {
            ExprKind::Binary {
                op: BinOp::Implies,
                left,
                right,
            } => {
                let mut ext = assumptions.to_vec();
                flatten_conj(left, &mut ext);
                check_term(&ext, right, sub)
            }
            _ => false,
        },
        ProofTerm::ByDisjLeft(sub) => match &goal.kind {
            ExprKind::Binary {
                op: BinOp::Or,
                left,
                ..
            } => check_term(assumptions, left, sub),
            _ => false,
        },
        ProofTerm::ByDisjRight(sub) => match &goal.kind {
            ExprKind::Binary {
                op: BinOp::Or,
                right,
                ..
            } => check_term(assumptions, right, sub),
            _ => false,
        },
        ProofTerm::ByLinearDiffLogic | ProofTerm::ByIntervalArith => {
            diff_logic_entails(assumptions, goal)
        }
    }
}

fn flatten_conj(e: &Expr, out: &mut Vec<Expr>) {
    match &e.kind {
        ExprKind::Binary {
            op: BinOp::And,
            left,
            right,
        } => {
            flatten_conj(left, out);
            flatten_conj(right, out);
        }
        _ => out.push(e.clone()),
    }
}

fn expr_equiv(a: &Expr, b: &Expr) -> bool {
    a.pretty() == b.pretty()
}

fn is_tautology_const_or_refl(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::BoolLit(true) => true,
        ExprKind::Binary { op, left, right } => {
            if matches!(op, BinOp::Eq | BinOp::Le | BinOp::Ge) && expr_equiv(left, right) {
                return true;
            }
            if let (Some(l), Some(r)) = (eval_ground_int(left), eval_ground_int(right)) {
                return match op {
                    BinOp::Eq => l == r,
                    BinOp::Ne => l != r,
                    BinOp::Lt => l < r,
                    BinOp::Le => l <= r,
                    BinOp::Gt => l > r,
                    BinOp::Ge => l >= r,
                    _ => false,
                };
            }
            false
        }
        _ => false,
    }
}

fn eval_ground_int(e: &Expr) -> Option<i64> {
    match &e.kind {
        ExprKind::IntLit(n) => Some(*n),
        ExprKind::Unary {
            op: UnOp::Neg,
            expr,
        } => eval_ground_int(expr)?.checked_neg(),
        ExprKind::Binary { op, left, right } => {
            let l = eval_ground_int(left)?;
            let r = eval_ground_int(right)?;
            match op {
                BinOp::Add => l.checked_add(r),
                BinOp::Sub => l.checked_sub(r),
                BinOp::Mul => l.checked_mul(r),
                BinOp::Div if r != 0 => l.checked_div(r),
                BinOp::Mod if r != 0 => l.checked_rem(r),
                _ => None,
            }
        }
        _ => None,
    }
}

/// Difference-logic solver (`u - v <= c`) using Bellman-Ford negative-cycle detection.
/// Handles arbitrary chains of integer inequalities (`a <= b`, `b < c`, `x + 1 <= n`, `0 <= x`, etc.).
/// To prove `assumptions |- goal`, we assert `assumptions && !goal` and check for a negative cycle!
pub fn diff_logic_entails(assumptions: &[Expr], goal: &Expr) -> bool {
    if is_tautology_const_or_refl(goal) {
        return true;
    }
    if assumptions.iter().any(|a| expr_equiv(a, goal)) {
        return true;
    }

    // Collect flattened assumptions
    let mut flat = Vec::new();
    for a in assumptions {
        flatten_conj(a, &mut flat);
    }

    // Check if assumptions themselves are already contradictory (ex falso quodlibet — dead branch!)
    let mut base_edges = Vec::new();
    let mut nodes: BTreeSet<String> = BTreeSet::new();
    nodes.insert("__ZERO__".to_string());
    for a in &flat {
        extract_diff_edges(a, &mut base_edges, &mut nodes);
    }
    if has_negative_cycle(&nodes, &base_edges) {
        return true;
    }

    // Negate goal into conjunctive edge clauses; if every negated branch has a negative cycle, goal is proven.
    let neg_branches = negate_to_diff_branches(goal);
    if neg_branches.is_empty() {
        return false;
    }

    for branch in neg_branches {
        let mut edges = base_edges.clone();
        let mut local_nodes = nodes.clone();
        for (u, v, w) in branch {
            local_nodes.insert(u.clone());
            local_nodes.insert(v.clone());
            edges.push((u, v, w));
        }
        if !has_negative_cycle(&local_nodes, &edges) {
            return false;
        }
    }
    true
}

/// Represent a linear expression `var + offset` or constant `offset` (var = "__ZERO__").
fn parse_affine_term(e: &Expr) -> Option<(String, i64)> {
    if let Some(c) = eval_ground_int(e) {
        return Some(("__ZERO__".into(), c));
    }
    match &e.kind {
        ExprKind::Var(v) => Some((v.clone(), 0)),
        ExprKind::Result => Some(("result".into(), 0)),
        ExprKind::Old(inner) => match &inner.kind {
            ExprKind::Var(v) => Some((format!("old_{}", v), 0)),
            _ => Some((e.pretty(), 0)),
        },
        ExprKind::Call { callee, args } if callee == "len" && args.len() == 1 => {
            Some((format!("len({})", args[0].expr.pretty()), 0))
        }
        ExprKind::Binary { op, left, right } => match op {
            BinOp::Add => {
                if let Some(c) = eval_ground_int(right) {
                    let (v, o) = parse_affine_term(left)?;
                    Some((v, o.checked_add(c)?))
                } else if let Some(c) = eval_ground_int(left) {
                    let (v, o) = parse_affine_term(right)?;
                    Some((v, o.checked_add(c)?))
                } else {
                    Some((e.pretty(), 0))
                }
            }
            BinOp::Sub => {
                if let Some(c) = eval_ground_int(right) {
                    let (v, o) = parse_affine_term(left)?;
                    Some((v, o.checked_sub(c)?))
                } else {
                    Some((e.pretty(), 0))
                }
            }
            _ => Some((e.pretty(), 0)),
        },
        _ => Some((e.pretty(), 0)),
    }
}

/// Convert `lhs <= rhs` where `lhs = u + a`, `rhs = v + b` into edge `u - v <= b - a` (edge v -> u weight b - a).
fn push_le(
    lhs: &Expr,
    rhs: &Expr,
    extra: i64,
    edges: &mut Vec<(String, String, i64)>,
    nodes: &mut BTreeSet<String>,
) {
    if let (Some((u, a)), Some((v, b))) = (parse_affine_term(lhs), parse_affine_term(rhs)) {
        if let Some(w) = b.checked_sub(a).and_then(|x| x.checked_add(extra)) {
            nodes.insert(u.clone());
            nodes.insert(v.clone());
            // u - v <= w  <=>  dist(u) <= dist(v) + w  <=> edge v -> u with weight w
            edges.push((v, u, w));
        }
    }
}

fn extract_diff_edges(
    e: &Expr,
    edges: &mut Vec<(String, String, i64)>,
    nodes: &mut BTreeSet<String>,
) {
    match &e.kind {
        ExprKind::Binary { op, left, right } => match op {
            BinOp::Le => push_le(left, right, 0, edges, nodes),
            BinOp::Lt => push_le(left, right, -1, edges, nodes),
            BinOp::Ge => push_le(right, left, 0, edges, nodes),
            BinOp::Gt => push_le(right, left, -1, edges, nodes),
            BinOp::Eq => {
                push_le(left, right, 0, edges, nodes);
                push_le(right, left, 0, edges, nodes);
            }
            BinOp::And => {
                extract_diff_edges(left, edges, nodes);
                extract_diff_edges(right, edges, nodes);
            }
            _ => {}
        },
        ExprKind::Unary {
            op: UnOp::Not,
            expr,
        } => {
            if let ExprKind::Binary { op, left, right } = &expr.kind {
                match op {
                    BinOp::Lt => push_le(right, left, 0, edges, nodes), // !(l < r) => r <= l
                    BinOp::Le => push_le(right, left, -1, edges, nodes), // !(l <= r) => r < l
                    BinOp::Gt => push_le(left, right, 0, edges, nodes),
                    BinOp::Ge => push_le(left, right, -1, edges, nodes),
                    _ => {}
                }
            }
        }
        _ => {}
    }
}

fn negate_to_diff_branches(goal: &Expr) -> Vec<Vec<(String, String, i64)>> {
    let mut nodes = BTreeSet::new();
    match &goal.kind {
        ExprKind::Binary { op, left, right } => match op {
            BinOp::Le => {
                let mut e = Vec::new();
                push_le(right, left, -1, &mut e, &mut nodes); // !(l <= r) => r <= l - 1
                vec![e]
            }
            BinOp::Lt => {
                let mut e = Vec::new();
                push_le(right, left, 0, &mut e, &mut nodes); // !(l < r) => r <= l
                vec![e]
            }
            BinOp::Ge => {
                let mut e = Vec::new();
                push_le(left, right, -1, &mut e, &mut nodes);
                vec![e]
            }
            BinOp::Gt => {
                let mut e = Vec::new();
                push_le(left, right, 0, &mut e, &mut nodes);
                vec![e]
            }
            BinOp::Eq => {
                // !(l == r) => (l < r) OR (r < l)
                let mut e1 = Vec::new();
                push_le(left, right, -1, &mut e1, &mut nodes);
                let mut e2 = Vec::new();
                push_le(right, left, -1, &mut e2, &mut nodes);
                vec![e1, e2]
            }
            BinOp::Ne => {
                // !(l != r) => l == r
                let mut e = Vec::new();
                push_le(left, right, 0, &mut e, &mut nodes);
                push_le(right, left, 0, &mut e, &mut nodes);
                vec![e]
            }
            BinOp::Or => {
                // !(A || B) => !A && !B
                let ba = negate_to_diff_branches(left);
                let bb = negate_to_diff_branches(right);
                let mut out = Vec::new();
                for a in &ba {
                    for b in &bb {
                        let mut comb = a.clone();
                        comb.extend(b.iter().cloned());
                        out.push(comb);
                    }
                }
                out
            }
            _ => Vec::new(),
        },
        _ => Vec::new(),
    }
}

fn has_negative_cycle(nodes: &BTreeSet<String>, edges: &[(String, String, i64)]) -> bool {
    if edges.is_empty() {
        return false;
    }
    let mut dist: BTreeMap<&str, i128> = BTreeMap::new();
    for n in nodes {
        dist.insert(n.as_str(), 0);
    }
    let n_count = nodes.len();
    for step in 0..=n_count {
        let mut updated = false;
        for (u, v, w) in edges {
            let du = *dist.get(u.as_str()).unwrap_or(&0);
            let dv = *dist.get(v.as_str()).unwrap_or(&0);
            let cand = du + (*w as i128);
            if cand < dv {
                if step == n_count {
                    return true;
                }
                dist.insert(v.as_str(), cand);
                updated = true;
            }
        }
        if !updated {
            return false;
        }
    }
    false
}

/// Signed `trust.json` receipt summarizing the full TCB, verification tiers,
/// elided bounds checks, capabilities, and FFI seams of a build.
#[derive(Debug, Clone)]
pub struct TrustReceipt {
    pub program_hash: String,
    pub spec_hash: Option<String>,
    pub impl_only_locked: bool,
    pub all_verified: bool,
    pub axioms_used: usize,
    pub total_elided_bounds_checks: usize,
    pub retained_bounds_checks: usize,
    pub checkfree_functions: Vec<String>,
    pub capabilities: BTreeSet<String>,
    pub extern_seams: Vec<String>,
    pub kernel_verdicts: Vec<KernelVerdict>,
    pub models_proved: Vec<String>,
}

impl TrustReceipt {
    pub fn to_json(&self) -> JsonValue {
        let mut obj = BTreeMap::new();
        obj.insert("kernel_version".into(), JsonValue::Str(KERNEL_VERSION.into()));
        obj.insert("program_hash".into(), JsonValue::Str(self.program_hash.clone()));
        if let Some(sh) = &self.spec_hash {
            obj.insert("spec_hash".into(), JsonValue::Str(sh.clone()));
        }
        obj.insert("impl_only_locked".into(), JsonValue::Bool(self.impl_only_locked));
        obj.insert("all_verified".into(), JsonValue::Bool(self.all_verified));
        obj.insert("axioms_used".into(), JsonValue::Int(self.axioms_used as i64));
        obj.insert(
            "elided_bounds_checks".into(),
            JsonValue::Int(self.total_elided_bounds_checks as i64),
        );
        obj.insert(
            "retained_bounds_checks".into(),
            JsonValue::Int(self.retained_bounds_checks as i64),
        );
        obj.insert(
            "checkfree_functions".into(),
            JsonValue::Arr(
                self.checkfree_functions
                    .iter()
                    .cloned()
                    .map(JsonValue::Str)
                    .collect(),
            ),
        );
        obj.insert(
            "capabilities".into(),
            JsonValue::Arr(self.capabilities.iter().cloned().map(JsonValue::Str).collect()),
        );
        obj.insert(
            "extern_seams".into(),
            JsonValue::Arr(self.extern_seams.iter().cloned().map(JsonValue::Str).collect()),
        );
        obj.insert(
            "models_proved".into(),
            JsonValue::Arr(self.models_proved.iter().cloned().map(JsonValue::Str).collect()),
        );
        let verdicts_json: Vec<JsonValue> = self
            .kernel_verdicts
            .iter()
            .map(|v| {
                let mut m = BTreeMap::new();
                m.insert("function".into(), JsonValue::Str(v.fn_name.clone()));
                m.insert("valid".into(), JsonValue::Bool(v.valid));
                m.insert("checked_obligations".into(), JsonValue::Int(v.checked_obligations as i64));
                m.insert("certificate_hash".into(), JsonValue::Str(v.certificate_hash.clone()));
                if let Some(err) = &v.failed_obligation {
                    m.insert("failed_obligation".into(), JsonValue::Str(err.clone()));
                }
                JsonValue::Obj(m)
            })
            .collect();
        obj.insert("kernel_verdicts".into(), JsonValue::Arr(verdicts_json));

        let digest_input = format!(
            "{}:{}:{}:{}",
            self.program_hash, self.all_verified, self.axioms_used, self.total_elided_bounds_checks
        );
        obj.insert(
            "receipt_signature_sha256".into(),
            JsonValue::Str(sha256_hex(digest_input.as_bytes())),
        );
        JsonValue::Obj(obj)
    }
}
