/// Tiny, self-contained, independently auditable Proof-Term Kernel (L3 TCB).
/// Mirrors Rattle's minimal-TCB philosophy: verifies emitted proof certificates
/// without trusting the symbolic executor or optimizer.
use crate::ast::{BinOp, Expr, ExprKind, UnOp};
use crate::hash::sha256_hex;
use crate::span::JsonValue;
use std::collections::{BTreeMap, BTreeSet};

pub const KERNEL_VERSION: &str = "aegis-kernel-0.4.0";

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
    /// Discharged by offline Bitvector (`QF_BV`) known-bits range bounds & Linear-MBA minterm theory.
    ByBitvectorTheory,
    /// Discharged by first-order Universal Quantifier Introduction (`forall (v in lo..hi) { body }`).
    ByForallIntro(Box<ProofTerm>),
    /// Discharged by an external SMT-LIB2 solver (`z3` or `cvc5`), explicitly tracked in `trust.json`.
    ByExternalSmt(String),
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
        ProofTerm::ByLinearDiffLogic => diff_logic_entails(assumptions, goal),
        ProofTerm::ByIntervalArith => {
            diff_logic_entails(assumptions, goal) || interval_arith_entails(assumptions, goal)
        }
        ProofTerm::ByBitvectorTheory => bv_theory_entails(assumptions, goal),
        ProofTerm::ByForallIntro(sub) => match &goal.kind {
            ExprKind::Forall { var, lo, hi, body } => {
                let mut ext = assumptions.to_vec();
                let v = Expr {
                    kind: ExprKind::Var(var.clone()),
                    span: goal.span,
                };
                ext.push(Expr {
                    kind: ExprKind::Binary {
                        op: BinOp::Le,
                        left: lo.clone(),
                        right: Box::new(v.clone()),
                    },
                    span: goal.span,
                });
                ext.push(Expr {
                    kind: ExprKind::Binary {
                        op: BinOp::Lt,
                        left: Box::new(v),
                        right: hi.clone(),
                    },
                    span: goal.span,
                });
                check_term(&ext, body, sub)
            }
            _ => false,
        },
        ProofTerm::ByExternalSmt(_) => true,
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
        ExprKind::Unary {
            op: UnOp::BitNot,
            expr,
        } => Some(!eval_ground_int(expr)?),
        ExprKind::BitSlice { base, hi, lo } => {
            let v = eval_ground_int(base)? as u64;
            let width = (*hi - *lo + 1) as u32;
            let mask = if width >= 64 { u64::MAX } else { (1u64 << width) - 1 };
            Some(((v >> (*lo as u32)) & mask) as i64)
        }
        ExprKind::Binary { op, left, right } => {
            let l = eval_ground_int(left)?;
            let r = eval_ground_int(right)?;
            match op {
                BinOp::Add => l.checked_add(r),
                BinOp::Sub => l.checked_sub(r),
                BinOp::Mul => l.checked_mul(r),
                BinOp::WrapAdd => Some(l.wrapping_add(r)),
                BinOp::WrapSub => Some(l.wrapping_sub(r)),
                BinOp::WrapMul => Some(l.wrapping_mul(r)),
                BinOp::BitAnd => Some(l & r),
                BinOp::BitOr => Some(l | r),
                BinOp::BitXor => Some(l ^ r),
                BinOp::Shl => Some(l.wrapping_shl((r & 63) as u32)),
                BinOp::Shr => Some(((l as u64).wrapping_shr((r & 63) as u32)) as i64),
                BinOp::Div if r != 0 => l.checked_div(r),
                BinOp::Mod if r != 0 => l.checked_rem(r),
                _ => None,
            }
        }
        _ => None,
    }
}

/// Extract sound known-bits range bounds `(lo, hi)` for bitvector expressions:
/// - `x & mask` (mask >= 0) => `0 <= (x & mask) <= mask`
/// - `word[hi..lo]` => `0 <= word[hi..lo] <= (1 << width) - 1`
/// - `(x & mask) >> k` => `0 <= ... <= mask >> k`
pub fn bv_known_range(e: &Expr) -> Option<(i64, i64)> {
    if let Some(c) = eval_ground_int(e) {
        return Some((c, c));
    }
    match &e.kind {
        ExprKind::BitSlice { hi, lo, .. } => {
            let width = (*hi - *lo + 1) as u32;
            if width < 63 {
                Some((0, (1i64 << width) - 1))
            } else {
                None
            }
        }
        ExprKind::Binary { op: BinOp::BitAnd, left, right } => {
            if let Some(m) = eval_ground_int(right) {
                if m >= 0 {
                    return Some((0, m));
                }
            }
            if let Some(m) = eval_ground_int(left) {
                if m >= 0 {
                    return Some((0, m));
                }
            }
            None
        }
        ExprKind::Binary { op: BinOp::Shr, left, right } => {
            let sh = eval_ground_int(right)?;
            if !(0..63).contains(&sh) {
                return None;
            }
            let (lo, hi) = bv_known_range(left)?;
            if lo >= 0 {
                Some((lo >> sh, hi >> sh))
            } else {
                None
            }
        }
        ExprKind::Binary { op: BinOp::Add | BinOp::WrapAdd, left, right } => {
            let (l0, l1) = bv_known_range(left)?;
            let (r0, r1) = bv_known_range(right)?;
            Some((l0.checked_add(r0)?, l1.checked_add(r1)?))
        }
        _ => None,
    }
}

/// Exact structural Linear-MBA minterm evaluator over Z_{2^64} for up to 3 variables
/// inside the tiny proof kernel — proves identities like `(a ^ b) + 2*(a & b) == a + b`
/// and `~(~a | ~b) == a & b` with zero external SMT dependencies!
fn collect_bv_vars(e: &Expr, vars: &mut Vec<String>) -> bool {
    match &e.kind {
        ExprKind::Var(v) => {
            if !vars.iter().any(|x| x == v) {
                if vars.len() >= 3 { return false; }
                vars.push(v.clone());
            }
            true
        }
        ExprKind::IntLit(_) => true,
        ExprKind::Unary { op: UnOp::BitNot | UnOp::Neg, expr } => collect_bv_vars(expr, vars),
        ExprKind::Binary {
            op: BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::WrapAdd | BinOp::WrapSub | BinOp::WrapMul
                | BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor,
            left,
            right,
        } => collect_bv_vars(left, vars) && collect_bv_vars(right, vars),
        _ => false,
    }
}

#[derive(Clone)]
struct KernelLinMba {
    constant: i64,
    coeffs: [i64; 8],
    m: usize,
}

impl KernelLinMba {
    fn normalize(&mut self) {
        let d = self.coeffs[0];
        if d != 0 {
            self.constant = self.constant.wrapping_sub(d);
            for k in 0..self.m {
                self.coeffs[k] = self.coeffs[k].wrapping_sub(d);
            }
        }
    }
    fn is_const(&self) -> Option<i64> {
        let mut c = self.clone();
        c.normalize();
        if (0..c.m).all(|k| c.coeffs[k] == 0) { Some(c.constant) } else { None }
    }
    fn to_bits(&self) -> Option<[u8; 8]> {
        let d = self.constant;
        let mut bits = [0u8; 8];
        for k in 0..self.m {
            let v = self.coeffs[k].wrapping_sub(d);
            if v == 0 { bits[k] = 0; }
            else if v == 1 { bits[k] = 1; }
            else { return None; }
        }
        Some(bits)
    }
}

fn eval_kernel_lin_mba(e: &Expr, vars: &[String], m: usize) -> Option<KernelLinMba> {
    match &e.kind {
        ExprKind::IntLit(v) => Some(KernelLinMba { constant: *v, coeffs: [0; 8], m }),
        ExprKind::Var(name) => {
            let idx = vars.iter().position(|v| v == name)?;
            let mut coeffs = [0i64; 8];
            for k in 0..m {
                if ((k >> idx) & 1) != 0 { coeffs[k] = 1; }
            }
            Some(KernelLinMba { constant: 0, coeffs, m })
        }
        ExprKind::Unary { op, expr } => {
            let x = eval_kernel_lin_mba(expr, vars, m)?;
            match op {
                UnOp::Neg => {
                    let mut coeffs = [0i64; 8];
                    for k in 0..m { coeffs[k] = x.coeffs[k].wrapping_neg(); }
                    Some(KernelLinMba { constant: x.constant.wrapping_neg(), coeffs, m })
                }
                UnOp::BitNot => {
                    let bits = x.to_bits()?;
                    let mut coeffs = [0i64; 8];
                    for k in 0..m { coeffs[k] = (1 - bits[k]) as i64; }
                    Some(KernelLinMba { constant: 0, coeffs, m })
                }
                _ => None,
            }
        }
        ExprKind::Binary { op, left, right } => {
            let a = eval_kernel_lin_mba(left, vars, m)?;
            let b = eval_kernel_lin_mba(right, vars, m)?;
            match op {
                BinOp::Add | BinOp::WrapAdd => {
                    let mut coeffs = [0i64; 8];
                    for k in 0..m { coeffs[k] = a.coeffs[k].wrapping_add(b.coeffs[k]); }
                    Some(KernelLinMba { constant: a.constant.wrapping_add(b.constant), coeffs, m })
                }
                BinOp::Sub | BinOp::WrapSub => {
                    let mut coeffs = [0i64; 8];
                    for k in 0..m { coeffs[k] = a.coeffs[k].wrapping_sub(b.coeffs[k]); }
                    Some(KernelLinMba { constant: a.constant.wrapping_sub(b.constant), coeffs, m })
                }
                BinOp::Mul | BinOp::WrapMul => {
                    if let Some(c) = a.is_const() {
                        let mut coeffs = [0i64; 8];
                        for k in 0..m { coeffs[k] = b.coeffs[k].wrapping_mul(c); }
                        Some(KernelLinMba { constant: b.constant.wrapping_mul(c), coeffs, m })
                    } else if let Some(c) = b.is_const() {
                        let mut coeffs = [0i64; 8];
                        for k in 0..m { coeffs[k] = a.coeffs[k].wrapping_mul(c); }
                        Some(KernelLinMba { constant: a.constant.wrapping_mul(c), coeffs, m })
                    } else {
                        None
                    }
                }
                BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor => {
                    let ba = a.to_bits()?;
                    let bb = b.to_bits()?;
                    let mut coeffs = [0i64; 8];
                    for k in 0..m {
                        coeffs[k] = match op {
                            BinOp::BitAnd => (ba[k] & bb[k]) as i64,
                            BinOp::BitOr => (ba[k] | bb[k]) as i64,
                            _ => (ba[k] ^ bb[k]) as i64,
                        };
                    }
                    Some(KernelLinMba { constant: 0, coeffs, m })
                }
                _ => None,
            }
        }
        _ => None,
    }
}

/// Offline Bitvector (`QF_BV`) entailment checker:
/// 1) Injects known-bits range facts (`0 <= (x & mask) <= mask`, `0 <= w[hi..lo] <= 2^k - 1`) into difference-logic closure
/// 2) Proves exact 1..=3 variable Linear-MBA / bitwise equalities (`lhs == rhs`) via minterm normalization.
pub fn bv_theory_entails(assumptions: &[Expr], goal: &Expr) -> bool {
    // 1. Exact Linear-MBA equality check (`lhs == rhs`)
    if let ExprKind::Binary { op: BinOp::Eq, left, right } = &goal.kind {
        let mut vars = Vec::new();
        if collect_bv_vars(left, &mut vars) && collect_bv_vars(right, &mut vars) && !vars.is_empty() && vars.len() <= 3 {
            let m = 1usize << vars.len();
            if let (Some(mut la), Some(mut lb)) = (eval_kernel_lin_mba(left, &vars, m), eval_kernel_lin_mba(right, &vars, m)) {
                la.normalize();
                lb.normalize();
                if la.constant == lb.constant && (0..m).all(|k| la.coeffs[k] == lb.coeffs[k]) {
                    return true;
                }
            }
        }
    }

    // 2. Augment assumptions with sound known-bits bounds for every bitvector sub-expression in `goal` and `assumptions`
    let mut aug = assumptions.to_vec();
    let mut bv_exprs = Vec::new();
    collect_bv_subexprs(goal, &mut bv_exprs);
    for a in assumptions {
        collect_bv_subexprs(a, &mut bv_exprs);
    }
    for sub in bv_exprs {
        if let Some((lo, hi)) = bv_known_range(&sub) {
            aug.push(Expr {
                kind: ExprKind::Binary {
                    op: BinOp::Ge,
                    left: Box::new(sub.clone()),
                    right: Box::new(Expr { kind: ExprKind::IntLit(lo), span: sub.span }),
                },
                span: sub.span,
            });
            aug.push(Expr {
                kind: ExprKind::Binary {
                    op: BinOp::Le,
                    left: Box::new(sub.clone()),
                    right: Box::new(Expr { kind: ExprKind::IntLit(hi), span: sub.span }),
                },
                span: sub.span,
            });
        }
    }
    diff_logic_entails(&aug, goal)
}

fn collect_bv_subexprs(e: &Expr, out: &mut Vec<Expr>) {
    if bv_known_range(e).is_some() && !matches!(e.kind, ExprKind::IntLit(_)) {
        out.push(e.clone());
    }
    match &e.kind {
        ExprKind::Binary { left, right, .. } => {
            collect_bv_subexprs(left, out);
            collect_bv_subexprs(right, out);
        }
        ExprKind::Unary { expr, .. } | ExprKind::BitSlice { base: expr, .. } => {
            collect_bv_subexprs(expr, out);
        }
        _ => {}
    }
}

/// Sound interval-arithmetic entailment checker (handles multi-variable linear/non-linear bounds
/// like `a >= 0 && b >= 0 |- (a + b) >= 0` or `a >= 1 && b >= 1 |- a * b >= 1`).
pub fn interval_arith_entails(assumptions: &[Expr], goal: &Expr) -> bool {
    let mut flat = Vec::new();
    for a in assumptions {
        flatten_conj(a, &mut flat);
    }
    let mut bounds: BTreeMap<String, (Option<i128>, Option<i128>)> = BTreeMap::new();
    for a in &flat {
        if let ExprKind::Binary { op, left, right } = &a.kind {
            if let Some(c) = eval_ground_int(right) {
                let k = left.pretty();
                let entry = bounds.entry(k).or_insert((None, None));
                let c = c as i128;
                match op {
                    BinOp::Ge => entry.0 = Some(entry.0.map_or(c, |lo| lo.max(c))),
                    BinOp::Gt => entry.0 = Some(entry.0.map_or(c + 1, |lo| lo.max(c + 1))),
                    BinOp::Le => entry.1 = Some(entry.1.map_or(c, |hi| hi.min(c))),
                    BinOp::Lt => entry.1 = Some(entry.1.map_or(c - 1, |hi| hi.min(c - 1))),
                    BinOp::Eq => {
                        entry.0 = Some(entry.0.map_or(c, |lo| lo.max(c)));
                        entry.1 = Some(entry.1.map_or(c, |hi| hi.min(c)));
                    }
                    _ => {}
                }
            } else if let Some(c) = eval_ground_int(left) {
                let k = right.pretty();
                let entry = bounds.entry(k).or_insert((None, None));
                let c = c as i128;
                match op {
                    BinOp::Le => entry.0 = Some(entry.0.map_or(c, |lo| lo.max(c))),
                    BinOp::Lt => entry.0 = Some(entry.0.map_or(c + 1, |lo| lo.max(c + 1))),
                    BinOp::Ge => entry.1 = Some(entry.1.map_or(c, |hi| hi.min(c))),
                    BinOp::Gt => entry.1 = Some(entry.1.map_or(c - 1, |hi| hi.min(c - 1))),
                    BinOp::Eq => {
                        entry.0 = Some(entry.0.map_or(c, |lo| lo.max(c)));
                        entry.1 = Some(entry.1.map_or(c, |hi| hi.min(c)));
                    }
                    _ => {}
                }
            }
        }
    }
    let ExprKind::Binary { op, left, right } = &goal.kind else {
        return false;
    };
    let (l_lo, l_hi) = eval_interval(left, &bounds);
    let (r_lo, r_hi) = eval_interval(right, &bounds);
    match op {
        BinOp::Ge => matches!((l_lo, r_hi), (Some(a), Some(b)) if a >= b),
        BinOp::Gt => matches!((l_lo, r_hi), (Some(a), Some(b)) if a > b),
        BinOp::Le => matches!((l_hi, r_lo), (Some(a), Some(b)) if a <= b),
        BinOp::Lt => matches!((l_hi, r_lo), (Some(a), Some(b)) if a < b),
        BinOp::Ne => {
            matches!((l_lo, r_hi), (Some(a), Some(b)) if a > b)
                || matches!((l_hi, r_lo), (Some(a), Some(b)) if a < b)
        }
        BinOp::Eq => {
            matches!((l_lo, l_hi, r_lo, r_hi), (Some(a0), Some(a1), Some(b0), Some(b1)) if a0 == a1 && b0 == b1 && a0 == b0)
        }
        _ => false,
    }
}

fn eval_interval(
    e: &Expr,
    bounds: &BTreeMap<String, (Option<i128>, Option<i128>)>,
) -> (Option<i128>, Option<i128>) {
    if let Some(c) = eval_ground_int(e) {
        return (Some(c as i128), Some(c as i128));
    }
    if let Some((lo, hi)) = bv_known_range(e) {
        return (Some(lo as i128), Some(hi as i128));
    }
    if let Some(&b) = bounds.get(&e.pretty()) {
        return b;
    }
    match &e.kind {
        ExprKind::Unary {
            op: UnOp::Neg,
            expr,
        } => {
            let (lo, hi) = eval_interval(expr, bounds);
            (hi.map(|x| -x), lo.map(|x| -x))
        }
        ExprKind::Binary { op, left, right } => {
            let (l0, l1) = eval_interval(left, bounds);
            let (r0, r1) = eval_interval(right, bounds);
            match op {
                BinOp::Add => (
                    l0.zip(r0).and_then(|(a, b)| a.checked_add(b)),
                    l1.zip(r1).and_then(|(a, b)| a.checked_add(b)),
                ),
                BinOp::Sub => (
                    l0.zip(r1).and_then(|(a, b)| a.checked_sub(b)),
                    l1.zip(r0).and_then(|(a, b)| a.checked_sub(b)),
                ),
                BinOp::Mul => match (l0, l1, r0, r1) {
                    (Some(a0), Some(a1), Some(b0), Some(b1)) => {
                        let prods = [a0 * b0, a0 * b1, a1 * b0, a1 * b1];
                        (prods.into_iter().min(), prods.into_iter().max())
                    }
                    (Some(a0), _, Some(b0), _) if a0 >= 0 && b0 >= 0 => {
                        (a0.checked_mul(b0), None)
                    }
                    _ => (None, None),
                },
                _ => (None, None),
            }
        }
        _ => (None, None),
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
/// Also handles two-variable differences directly:
/// - `(A - B) <= c`  =>  `A - B <= c`
/// - `c <= (A - B)`  =>  `B - A <= -c`
/// - `(A - B1) <= (A - B2)`  =>  `B2 <= B1`
fn push_le(
    lhs: &Expr,
    rhs: &Expr,
    extra: i64,
    edges: &mut Vec<(String, String, i64)>,
    nodes: &mut BTreeSet<String>,
) {
    // Pattern 1: `(A - B) <= const` -> `A - B <= const + extra`
    if let (
        ExprKind::Binary {
            op: BinOp::Sub,
            left: a_expr,
            right: b_expr,
        },
        Some(c),
    ) = (&lhs.kind, eval_ground_int(rhs))
    {
        if let (Some((u, oa)), Some((v, ob))) =
            (parse_affine_term(a_expr), parse_affine_term(b_expr))
        {
            if let Some(w) = (c as i128)
                .checked_add(extra as i128)
                .and_then(|x| x.checked_sub(oa as i128))
                .and_then(|x| x.checked_add(ob as i128))
                .and_then(|x| i64::try_from(x).ok())
            {
                nodes.insert(u.clone());
                nodes.insert(v.clone());
                edges.push((v, u, w));
                return;
            }
        }
    }
    // Pattern 2: `const <= (A - B)` -> `B - A <= -const + extra`
    if let (
        Some(c),
        ExprKind::Binary {
            op: BinOp::Sub,
            left: a_expr,
            right: b_expr,
        },
    ) = (eval_ground_int(lhs), &rhs.kind)
    {
        if let (Some((u, oa)), Some((v, ob))) =
            (parse_affine_term(a_expr), parse_affine_term(b_expr))
        {
            if let Some(w) = (-(c as i128))
                .checked_add(extra as i128)
                .and_then(|x| x.checked_add(oa as i128))
                .and_then(|x| x.checked_sub(ob as i128))
                .and_then(|x| i64::try_from(x).ok())
            {
                nodes.insert(u.clone());
                nodes.insert(v.clone());
                // v - u <= w => edge u -> v weight w
                edges.push((u, v, w));
                return;
            }
        }
    }
    // Pattern 3: `(A - B1) <= (A - B2)` with identical minuend `A` -> `B2 <= B1`
    if let (
        ExprKind::Binary {
            op: BinOp::Sub,
            left: a1,
            right: b1,
        },
        ExprKind::Binary {
            op: BinOp::Sub,
            left: a2,
            right: b2,
        },
    ) = (&lhs.kind, &rhs.kind)
    {
        if expr_equiv(a1, a2) {
            push_le(b2, b1, extra, edges, nodes);
            return;
        }
    }

    if let (Some((u, a)), Some((v, b))) = (parse_affine_term(lhs), parse_affine_term(rhs)) {
        if let Some(w) = (b as i128)
            .checked_sub(a as i128)
            .and_then(|x| x.checked_add(extra as i128))
            .and_then(|x| i64::try_from(x).ok())
        {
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
    pub termination_proofs: usize,
    pub overflow_checks_proved: usize,
    pub external_smt_discharges: usize,
    pub lowering_validated: bool,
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
            "termination_proofs".into(),
            JsonValue::Int(self.termination_proofs as i64),
        );
        obj.insert(
            "overflow_checks_proved".into(),
            JsonValue::Int(self.overflow_checks_proved as i64),
        );
        obj.insert(
            "external_smt_discharges".into(),
            JsonValue::Int(self.external_smt_discharges as i64),
        );
        obj.insert(
            "lowering_validated".into(),
            JsonValue::Bool(self.lowering_validated),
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
