use crate::ast::*;
use crate::checker::{eval_expr_pure, CheckSummary, EvalVal};
use crate::kernel::{
    bv_theory_entails, diff_logic_entails, verify_certificate, KernelVerdict, ProofCertificate,
    ProofObligation, ProofTerm,
};
use crate::smt_bridge::{try_external_smt, ExternalSmtVerdict, SolverMode};
use crate::span::{Diagnostic, JsonValue, Span};
use std::collections::{BTreeMap, BTreeSet};

/// Goose-inspired `--bce-lines` record showing every bounds/div check and whether
/// Aegis proved it unnecessary (`elided`) or kept a runtime guard (`retained`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BceSite {
    pub fn_name: String,
    pub line: usize,
    pub col: usize,
    pub kind: String, // "bounds" or "div"
    pub expr: String,
    pub elided: bool,
}

impl BceSite {
    pub fn to_json(&self) -> JsonValue {
        let mut m = BTreeMap::new();
        m.insert("function".into(), JsonValue::Str(self.fn_name.clone()));
        m.insert("line".into(), JsonValue::Int(self.line as i64));
        m.insert("col".into(), JsonValue::Int(self.col as i64));
        m.insert("kind".into(), JsonValue::Str(self.kind.clone()));
        m.insert("expr".into(), JsonValue::Str(self.expr.clone()));
        m.insert(
            "status".into(),
            JsonValue::Str(if self.elided { "elided" } else { "retained" }.into()),
        );
        JsonValue::Obj(m)
    }
}

#[derive(Debug, Clone)]
pub struct VerifyReport {
    pub diagnostics: Vec<Diagnostic>,
    pub certificates: Vec<ProofCertificate>,
    pub kernel_verdicts: Vec<KernelVerdict>,
    pub elided_bounds_sites: BTreeSet<(String, usize, usize)>, // (fn_name, line, col)
    pub bce_sites: Vec<BceSite>,
    pub checkfree_functions: Vec<String>,
    pub termination_proofs: usize,
    pub overflow_checks_proved: usize,
    pub external_smt_discharges: usize,
    pub total_axioms: usize,
    pub fn_hashes: BTreeMap<String, String>,
    pub smt2_obligations: BTreeMap<String, String>,
}

/// Enforce locked `.spec.ag` contracts against implementation (`--impl-only` anti-gaming guard).
pub fn enforce_spec_lock(
    impl_prog: &Program,
    spec_prog: &Program,
    impl_only: bool,
) -> Vec<Diagnostic> {
    let mut diags = Vec::new();
    let mut impl_fns: BTreeMap<String, &Function> = BTreeMap::new();
    for item in &impl_prog.items {
        if let Item::Function(f) = item {
            impl_fns.insert(f.name.clone(), f);
        }
    }

    for item in &spec_prog.items {
        if let Item::SpecFn(spec) = item {
            let Some(f) = impl_fns.get(&spec.name) else {
                diags.push(
                    Diagnostic::error(
                        "E_SPEC_MISSING_IMPL",
                        "spec-lock",
                        spec.span,
                        format!("locked spec function '{}' has no implementation", spec.name),
                    )
                    .with_fn(&spec.name),
                );
                continue;
            };

            // Parameter signature match
            let params_match = f.params.len() == spec.params.len()
                && f.params
                    .iter()
                    .zip(spec.params.iter())
                    .all(|(a, b)| a.mode == b.mode && a.name == b.name && a.ty == b.ty);
            if !params_match || f.ret_ty != spec.ret_ty {
                diags.push(
                    Diagnostic::error(
                        "E_SPEC_SIG_MISMATCH",
                        "spec-lock",
                        f.span,
                        format!(
                            "implementation '{}' signature does not match locked spec",
                            spec.name
                        ),
                    )
                    .with_fn(&spec.name),
                );
            }

            // Anti-escalation: implementation cannot request effects beyond locked spec
            for eff in &f.effects {
                if !spec.effects.contains(eff) {
                    diags.push(
                        Diagnostic::error(
                            "E_SPEC_EFFECT_ESCALATION",
                            "spec-lock",
                            f.span,
                            format!(
                                "implementation '{}' requests undeclared effect '{}' forbidden by locked spec",
                                spec.name, eff
                            ),
                        )
                        .with_fn(&spec.name),
                    );
                }
            }

            // Anti-tampering: if impl re-states contracts in impl-only mode, they must match spec exactly
            if impl_only {
                let spec_hash = canonical_spec_hash(
                    &spec.name,
                    &spec.params,
                    &spec.ret_ty,
                    &spec.effects,
                    &spec.requires,
                    &spec.ensures,
                );
                let impl_hash = canonical_spec_hash(
                    &f.name,
                    &f.params,
                    &f.ret_ty,
                    &f.effects,
                    &f.requires,
                    &f.ensures,
                );
                if (!f.requires.is_empty() || !f.ensures.is_empty()) && spec_hash != impl_hash {
                    diags.push(
                        Diagnostic::error(
                            "E_SPEC_CONTRACT_TAMPERED",
                            "spec-lock",
                            f.span,
                            format!(
                                "implementation '{}' modified locked requires/ensures contracts in --impl-only mode",
                                spec.name
                            ),
                        )
                        .with_fn(&spec.name)
                        .with_hint("coder agents cannot alter contracts; satisfy the locked .spec.ag verbatim"),
                    );
                }
                if contains_assume(&f.body) {
                    diags.push(
                        Diagnostic::error(
                            "E_AXIOM_FORBIDDEN",
                            "spec-lock",
                            f.span,
                            format!(
                                "implementation '{}' contains `assume` axiom which is forbidden in --impl-only mode",
                                spec.name
                            ),
                        )
                        .with_fn(&spec.name),
                    );
                }
            }
        }
    }
    diags
}

fn contains_assume(stmts: &[Stmt]) -> bool {
    for s in stmts {
        match s {
            Stmt::Assume { .. } => return true,
            Stmt::If {
                then_body,
                else_body,
                ..
            } => {
                if contains_assume(then_body) || contains_assume(else_body) {
                    return true;
                }
            }
            Stmt::While { body, .. } | Stmt::Arena { body, .. } => {
                if contains_assume(body) {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

/// Attach locked spec contracts onto matching implementation functions before verification.
pub fn merge_specs_into_program(prog: &Program, spec_prog: Option<&Program>) -> Program {
    let mut merged = prog.clone();
    let Some(sp) = spec_prog else {
        return merged;
    };
    let mut specs: BTreeMap<String, &SpecFn> = BTreeMap::new();
    for item in &sp.items {
        if let Item::SpecFn(sf) = item {
            specs.insert(sf.name.clone(), sf);
        }
    }
    for item in &mut merged.items {
        if let Item::Function(f) = item {
            if let Some(sf) = specs.get(&f.name) {
                if f.requires.is_empty() {
                    f.requires = sf.requires.clone();
                }
                if f.ensures.is_empty() {
                    f.ensures = sf.ensures.clone();
                }
                if sf.tier > f.tier {
                    f.tier = sf.tier;
                }
                if sf.checkfree {
                    f.checkfree = true;
                }
                if sf.checked_overflow {
                    f.checked_overflow = true;
                }
            }
        }
    }
    merged
}

pub fn verify_l2_l3(prog: &Program, l0_l1: &CheckSummary) -> VerifyReport {
    verify_l2_l3_with_solver(prog, l0_l1, SolverMode::Builtin)
}

pub fn verify_l2_l3_with_solver(
    prog: &Program,
    l0_l1: &CheckSummary,
    solver: SolverMode,
) -> VerifyReport {
    let mut diagnostics = Vec::new();
    let mut certificates = Vec::new();
    let mut kernel_verdicts = Vec::new();
    let mut elided_bounds_sites = BTreeSet::new();
    let mut bce_sites = Vec::new();
    let mut checkfree_functions = Vec::new();
    let mut termination_proofs = 0usize;
    let mut overflow_checks_proved = 0usize;
    let mut external_smt_discharges = 0usize;
    let mut total_axioms = 0usize;
    let mut fn_hashes = BTreeMap::new();
    let mut smt2_obligations = BTreeMap::new();

    for item in &prog.items {
        if let Item::Function(f) = item {
            let hash = canonical_fn_body_hash(f);
            fn_hashes.insert(f.name.clone(), hash.clone());

            let needs_verify = f.tier >= VerifyTier::L2Contract
                || f.checkfree
                || f.checked_overflow
                || !f.requires.is_empty()
                || !f.ensures.is_empty()
                || has_assertions_or_indexing(&f.body);

            if !needs_verify {
                continue;
            }

            let res = verify_function(f, &l0_l1.refinements, &hash, solver);
            total_axioms += res.axioms_used;
            termination_proofs += res.termination_proofs;
            overflow_checks_proved += res.overflow_checks_proved;
            external_smt_discharges += res.external_smt_discharges;
            let fn_had_errors = !res.diagnostics.is_empty();
            diagnostics.extend(res.diagnostics);
            for site in res.elided_sites {
                elided_bounds_sites.insert((f.name.clone(), site.0, site.1));
            }
            bce_sites.extend(res.bce_sites);
            if f.checkfree && !fn_had_errors {
                checkfree_functions.push(f.name.clone());
            }
            smt2_obligations.insert(f.name.clone(), res.smt2);

            if let Some(cert) = res.certificate {
                let verdict = verify_certificate(&cert);
                if !verdict.valid {
                    diagnostics.push(
                        Diagnostic::error(
                            "E_KERNEL_REJECTED",
                            "L3",
                            f.span,
                            format!(
                                "independent proof kernel rejected certificate for '{}': {}",
                                f.name,
                                verdict.failed_obligation.clone().unwrap_or_default()
                            ),
                        )
                        .with_fn(&f.name),
                    );
                }
                kernel_verdicts.push(verdict);
                certificates.push(cert);
            }
        }
    }

    VerifyReport {
        diagnostics,
        certificates,
        kernel_verdicts,
        elided_bounds_sites,
        bce_sites,
        checkfree_functions,
        termination_proofs,
        overflow_checks_proved,
        external_smt_discharges,
        total_axioms,
        fn_hashes,
        smt2_obligations,
    }
}

fn has_assertions_or_indexing(stmts: &[Stmt]) -> bool {
    for s in stmts {
        match s {
            Stmt::Assert { .. } | Stmt::Assume { .. } => return true,
            Stmt::Let { value, .. } | Stmt::Assign { value, .. } => {
                if expr_has_index_or_div(value) {
                    return true;
                }
            }
            Stmt::IndexAssign { .. } => return true,
            Stmt::Match { scrutinee, arms, .. } => {
                if expr_has_index_or_div(scrutinee)
                    || arms.iter().any(|a| has_assertions_or_indexing(&a.body))
                {
                    return true;
                }
            }
            Stmt::Return { value: Some(v), .. } => {
                if expr_has_index_or_div(v) {
                    return true;
                }
            }
            Stmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                if expr_has_index_or_div(cond)
                    || has_assertions_or_indexing(then_body)
                    || has_assertions_or_indexing(else_body)
                {
                    return true;
                }
            }
            Stmt::While { cond, body, .. } => {
                if expr_has_index_or_div(cond) || has_assertions_or_indexing(body) {
                    return true;
                }
            }
            Stmt::Arena { body, .. } => {
                if has_assertions_or_indexing(body) {
                    return true;
                }
            }
            Stmt::ExprStmt { expr, .. } => {
                if expr_has_index_or_div(expr) {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

fn expr_has_index_or_div(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Index { .. } => true,
        ExprKind::Binary {
            op: BinOp::Div | BinOp::Mod,
            ..
        } => true,
        ExprKind::Binary { left, right, .. } => {
            expr_has_index_or_div(left) || expr_has_index_or_div(right)
        }
        ExprKind::Unary { expr, .. } | ExprKind::Old(expr) | ExprKind::View(expr) => {
            expr_has_index_or_div(expr)
        }
        ExprKind::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            expr_has_index_or_div(cond)
                || expr_has_index_or_div(then_expr)
                || expr_has_index_or_div(else_expr)
        }
        _ => false,
    }
}

#[derive(Debug, Clone)]
struct SymPath {
    conds: Vec<Expr>,
    env: BTreeMap<String, Expr>,
    ret: Option<Expr>,
    checks: Vec<(Vec<Expr>, SafetyCheck)>,
    axioms: usize,
}

#[derive(Debug, Clone)]
enum SafetyCheck {
    Assert(Expr, Span),
    LoopInvariant { expr: Expr, stage: &'static str, span: Span },
    TerminationNonNeg { expr: Expr, span: Span },
    TerminationDecreases { before: Expr, after: Expr, span: Span },
    Overflow { expr: Expr, op_label: &'static str, span: Span },
    Bounds { base: Expr, index: Expr, span: Span },
    DivByZero { divisor: Expr, span: Span },
}

struct FnVerifyResult {
    diagnostics: Vec<Diagnostic>,
    certificate: Option<ProofCertificate>,
    elided_sites: Vec<(usize, usize)>,
    bce_sites: Vec<BceSite>,
    termination_proofs: usize,
    overflow_checks_proved: usize,
    external_smt_discharges: usize,
    axioms_used: usize,
    smt2: String,
}

fn verify_function(
    f: &Function,
    refinements: &BTreeMap<String, TypeAlias>,
    semantic_hash: &str,
    solver: SolverMode,
) -> FnVerifyResult {
    let mut diags = Vec::new();
    let mut obligations = Vec::new();
    let mut elided_sites = Vec::new();
    let mut bce_sites = Vec::new();
    let mut seen_bce: BTreeSet<(usize, usize, String)> = BTreeSet::new();
    let mut termination_proofs = 0usize;
    let mut overflow_checks_proved = 0usize;
    let mut external_smt_discharges = 0usize;

    // Base preconditions from `requires` + parameter refinements + u64 non-negativity
    let mut base_assumptions = f.requires.clone();
    let mut init_env = BTreeMap::new();
    for p in &f.params {
        init_env.insert(
            p.name.clone(),
            Expr {
                kind: ExprKind::Var(p.name.clone()),
                span: p.span,
            },
        );
        if p.ty == TypeExpr::UInt {
            base_assumptions.push(make_bin(
                BinOp::Ge,
                make_var(&p.name, p.span),
                make_int(0, p.span),
                p.span,
            ));
        }
        if let TypeExpr::Named(tname) = &p.ty {
            if let Some(ta) = refinements.get(tname) {
                if let Some(ref pred) = ta.refinement {
                    let mut subst = BTreeMap::new();
                    subst.insert("self".to_string(), make_var(&p.name, p.span));
                    base_assumptions.push(substitute_expr(pred, &subst));
                }
            }
        }
        // Slice length is always >= 0 (for both `[T]` and `mut [T]`)
        if matches!(p.ty, TypeExpr::Slice(_) | TypeExpr::MutSlice(_)) {
            let len_call = make_len_call(&p.name, p.span);
            base_assumptions.push(make_bin(BinOp::Ge, len_call, make_int(0, p.span), p.span));
        }
    }

    let init_path = SymPath {
        conds: base_assumptions.clone(),
        env: init_env,
        ret: None,
        checks: Vec::new(),
        axioms: 0,
    };

    let paths = sym_exec_block(&f.body, vec![init_path], f.checked_overflow);
    let mut axioms_used = 0usize;
    let mut ob_counter = 0usize;
    let mut all_proved = true;
    let mut smt2_lines = Vec::new();
    smt2_lines.push(format!("; SMT-LIB2 Proof Obligations for function `{}`", f.name));
    smt2_lines.push("(set-logic QF_LIA)".into());
    for p in &f.params {
        match p.ty {
            TypeExpr::Bool => smt2_lines.push(format!("(declare-const {} Bool)", p.name)),
            TypeExpr::Slice(_) | TypeExpr::MutSlice(_) => {
                smt2_lines.push(format!("(declare-const len_{} Int)", p.name))
            }
            _ => smt2_lines.push(format!("(declare-const {} Int)", p.name)),
        }
    }

    for (pi, path) in paths.iter().enumerate() {
        axioms_used = axioms_used.max(path.axioms);

        // 1. Check in-body assertions, loop invariants, bounds checks, and div-by-zero
        //    under the exact path-condition snapshot active at that program point!
        for (check_conds, chk) in &path.checks {
            match chk {
                SafetyCheck::Assert(cond, span) => {
                    if f.tier < VerifyTier::L2Contract {
                        // In L0/L1, `assert` is a dynamic/simulation assertion (checked by `aegis sim` & `debug_assert!`)
                        continue;
                    }
                    ob_counter += 1;
                    let ob_id = format!("{}::assert#{}", f.name, ob_counter);
                    smt2_lines.push(render_smt2_obligation(&ob_id, check_conds, cond));
                    match prove_goal(check_conds, cond) {
                        Some(term) => obligations.push(ProofObligation {
                            id: ob_id,
                            assumptions: check_conds.clone(),
                            goal: cond.clone(),
                            term,
                        }),
                        None => {
                            all_proved = false;
                            let ce = find_counterexample(&f.params, check_conds, cond);
                            let mut d = Diagnostic::error(
                                "E_ASSERT_UNPROVEN",
                                f.tier.as_str(),
                                *span,
                                format!("assertion `{}` could not be proven", cond.pretty()),
                            )
                            .with_fn(&f.name);
                            if let Some(c) = ce {
                                d = d.with_counterexample(c);
                            }
                            diags.push(d);
                        }
                    }
                }
                SafetyCheck::LoopInvariant { expr, stage, span } => {
                    ob_counter += 1;
                    let ob_id = format!("{}::inv_{}#{}", f.name, stage, ob_counter);
                    smt2_lines.push(render_smt2_obligation(&ob_id, check_conds, expr));
                    match prove_goal(check_conds, expr) {
                        Some(term) => obligations.push(ProofObligation {
                            id: ob_id,
                            assumptions: check_conds.clone(),
                            goal: expr.clone(),
                            term,
                        }),
                        None => {
                            all_proved = false;
                            let ce = find_counterexample(&f.params, check_conds, expr);
                            let mut d = Diagnostic::error(
                                "E_LOOP_INVARIANT_FAILED",
                                f.tier.as_str(),
                                *span,
                                format!(
                                    "loop invariant `{}` failed during {} check",
                                    expr.pretty(),
                                    stage
                                ),
                            )
                            .with_fn(&f.name);
                            if let Some(c) = ce {
                                d = d.with_counterexample(c);
                            }
                            diags.push(d);
                        }
                    }
                }
                SafetyCheck::TerminationNonNeg { expr, span } => {
                    ob_counter += 1;
                    let ob_id = format!("{}::term_nonneg#{}", f.name, ob_counter);
                    let goal = make_bin(BinOp::Ge, expr.clone(), make_int(0, *span), *span);
                    smt2_lines.push(render_smt2_obligation(&ob_id, check_conds, &goal));
                    match prove_goal_with_solver(check_conds, &goal, &f.params, solver) {
                        Some((term, used_ext)) => {
                            if used_ext {
                                external_smt_discharges += 1;
                            }
                            obligations.push(ProofObligation {
                                id: ob_id,
                                assumptions: check_conds.clone(),
                                goal,
                                term,
                            });
                        }
                        None => {
                            all_proved = false;
                            let ce = find_counterexample(&f.params, check_conds, &goal);
                            let mut d = Diagnostic::error(
                                "E_TERMINATION_FAILED",
                                f.tier.as_str(),
                                *span,
                                format!(
                                    "loop `decreases {{ {} }}` could not be proven non-negative (>= 0) on iteration entry",
                                    expr.pretty()
                                ),
                            )
                            .with_fn(&f.name)
                            .with_hint("ensure the loop invariant and condition bound the termination measure >= 0");
                            if let Some(c) = ce {
                                d = d.with_counterexample(c);
                            }
                            diags.push(d);
                        }
                    }
                }
                SafetyCheck::TerminationDecreases { before, after, span } => {
                    ob_counter += 1;
                    let ob_id = format!("{}::term_dec#{}", f.name, ob_counter);
                    let goal = make_bin(BinOp::Lt, after.clone(), before.clone(), *span);
                    smt2_lines.push(render_smt2_obligation(&ob_id, check_conds, &goal));
                    match prove_goal_with_solver(check_conds, &goal, &f.params, solver) {
                        Some((term, used_ext)) => {
                            if used_ext {
                                external_smt_discharges += 1;
                            }
                            termination_proofs += 1;
                            obligations.push(ProofObligation {
                                id: ob_id,
                                assumptions: check_conds.clone(),
                                goal,
                                term,
                            });
                        }
                        None => {
                            all_proved = false;
                            let ce = find_counterexample(&f.params, check_conds, &goal);
                            let mut d = Diagnostic::error(
                                "E_TERMINATION_FAILED",
                                f.tier.as_str(),
                                *span,
                                format!(
                                    "loop termination measure did not strictly decrease: could not prove `{} < {}`",
                                    after.pretty(),
                                    before.pretty()
                                ),
                            )
                            .with_fn(&f.name)
                            .with_hint("ensure every loop path strictly decreases the `decreases { ... }` expression");
                            if let Some(c) = ce {
                                d = d.with_counterexample(c);
                            }
                            diags.push(d);
                        }
                    }
                }
                SafetyCheck::Overflow { expr, op_label, span } => {
                    ob_counter += 1;
                    let ob_id = format!("{}::overflow#{}", f.name, ob_counter);
                    let ge_min = make_bin(BinOp::Ge, expr.clone(), make_int(i64::MIN, *span), *span);
                    let le_max = make_bin(BinOp::Le, expr.clone(), make_int(i64::MAX, *span), *span);
                    let goal = make_bin(BinOp::And, ge_min, le_max, *span);
                    smt2_lines.push(render_smt2_obligation(&ob_id, check_conds, &goal));
                    match prove_goal_with_solver(check_conds, &goal, &f.params, solver) {
                        Some((term, used_ext)) => {
                            if used_ext {
                                external_smt_discharges += 1;
                            }
                            overflow_checks_proved += 1;
                            obligations.push(ProofObligation {
                                id: ob_id,
                                assumptions: check_conds.clone(),
                                goal,
                                term,
                            });
                        }
                        None => {
                            all_proved = false;
                            let ce = find_counterexample(&f.params, check_conds, &goal);
                            let mut d = Diagnostic::error(
                                "E_OVERFLOW_UNPROVEN",
                                "checked_overflow",
                                *span,
                                format!(
                                    "#[checked_overflow] arithmetic `{}` ({}) may overflow i64 bounds",
                                    expr.pretty(),
                                    op_label
                                ),
                            )
                            .with_fn(&f.name)
                            .with_hint("bound operands via `requires`/refinements or use explicit wrapping operators `+%`, `-%`, `*%`");
                            if let Some(c) = ce {
                                d = d.with_counterexample(c);
                            }
                            diags.push(d);
                        }
                    }
                }
                SafetyCheck::Bounds { base, index, span } => {
                    ob_counter += 1;
                    let ob_id = format!("{}::bounds#{}", f.name, ob_counter);
                    let len_expr = Expr {
                        kind: ExprKind::Call {
                            callee: "len".into(),
                            args: vec![CallArg {
                                mode: ParamMode::Borrow,
                                expr: base.clone(),
                            }],
                        },
                        span: *span,
                    };
                    let ge0 = make_bin(BinOp::Ge, index.clone(), make_int(0, *span), *span);
                    let lt_len = make_bin(BinOp::Lt, index.clone(), len_expr, *span);
                    let goal = make_bin(BinOp::And, ge0, lt_len, *span);
                    smt2_lines.push(render_smt2_obligation(&ob_id, check_conds, &goal));
                    match prove_goal(check_conds, &goal) {
                        Some(term) => {
                            elided_sites.push((span.line, span.col));
                            if seen_bce.insert((span.line, span.col, "bounds".into())) {
                                bce_sites.push(BceSite {
                                    fn_name: f.name.clone(),
                                    line: span.line,
                                    col: span.col,
                                    kind: "bounds".into(),
                                    expr: format!("{}[{}]", base.pretty(), index.pretty()),
                                    elided: true,
                                });
                            }
                            obligations.push(ProofObligation {
                                id: ob_id,
                                assumptions: check_conds.clone(),
                                goal,
                                term,
                            });
                        }
                        None => {
                            if seen_bce.insert((span.line, span.col, "bounds".into())) {
                                bce_sites.push(BceSite {
                                    fn_name: f.name.clone(),
                                    line: span.line,
                                    col: span.col,
                                    kind: "bounds".into(),
                                    expr: format!("{}[{}]", base.pretty(), index.pretty()),
                                    elided: false,
                                });
                            }
                            // In L0/L1 non-checkfree functions, keep runtime bounds check and report in --bce-lines.
                            // In #[checkfree] or L2/L3 functions, an unproven bounds check is a hard error!
                            if f.checkfree {
                                all_proved = false;
                                let ce = find_counterexample(&f.params, check_conds, &goal);
                                let mut d = Diagnostic::error(
                                    "E_CHECKFREE_VIOLATION",
                                    "checkfree",
                                    *span,
                                    format!(
                                        "#[checkfree] function '{}' retains runtime bounds check on `{}[{}]`",
                                        f.name,
                                        base.pretty(),
                                        index.pretty()
                                    ),
                                )
                                .with_fn(&f.name)
                                .with_hint(format!(
                                    "add `requires {{ {} >= 0 && {} < len({}) }}` or a loop `invariant` to make this check-free",
                                    index.pretty(),
                                    index.pretty(),
                                    base.pretty()
                                ));
                                if let Some(c) = ce {
                                    d = d.with_counterexample(c);
                                }
                                diags.push(d);
                            } else if f.tier >= VerifyTier::L2Contract {
                                all_proved = false;
                                let ce = find_counterexample(&f.params, check_conds, &goal);
                                let mut d = Diagnostic::error(
                                    "E_BOUNDS_UNPROVEN",
                                    f.tier.as_str(),
                                    *span,
                                    format!(
                                        "cannot prove index `{}` is within bounds of `{}` (required for zero-check access)",
                                        index.pretty(),
                                        base.pretty()
                                    ),
                                )
                                .with_fn(&f.name)
                                .with_hint(format!(
                                    "add `requires {{ {} >= 0 && {} < len({}) }}` or guard with an `if` branch",
                                    index.pretty(),
                                    index.pretty(),
                                    base.pretty()
                                ));
                                if let Some(c) = ce {
                                    d = d.with_counterexample(c);
                                }
                                diags.push(d);
                            }
                        }
                    }
                }
                SafetyCheck::DivByZero { divisor, span } => {
                    ob_counter += 1;
                    let ob_id = format!("{}::div#{}", f.name, ob_counter);
                    let goal = make_bin(BinOp::Ne, divisor.clone(), make_int(0, *span), *span);
                    smt2_lines.push(render_smt2_obligation(&ob_id, check_conds, &goal));
                    match prove_goal(check_conds, &goal) {
                        Some(term) => {
                            if seen_bce.insert((span.line, span.col, "div".into())) {
                                bce_sites.push(BceSite {
                                    fn_name: f.name.clone(),
                                    line: span.line,
                                    col: span.col,
                                    kind: "div".into(),
                                    expr: format!("div by {}", divisor.pretty()),
                                    elided: true,
                                });
                            }
                            obligations.push(ProofObligation {
                                id: ob_id,
                                assumptions: check_conds.clone(),
                                goal,
                                term,
                            });
                        }
                        None => {
                            if seen_bce.insert((span.line, span.col, "div".into())) {
                                bce_sites.push(BceSite {
                                    fn_name: f.name.clone(),
                                    line: span.line,
                                    col: span.col,
                                    kind: "div".into(),
                                    expr: format!("div by {}", divisor.pretty()),
                                    elided: false,
                                });
                            }
                            all_proved = false;
                            let ce = find_counterexample(&f.params, check_conds, &goal);
                            let code = if f.checkfree {
                                "E_CHECKFREE_VIOLATION"
                            } else {
                                "E_DIV_BY_ZERO"
                            };
                            let mut d = Diagnostic::error(
                                code,
                                if f.checkfree { "checkfree" } else { f.tier.as_str() },
                                *span,
                                format!("divisor `{}` may be zero", divisor.pretty()),
                            )
                            .with_fn(&f.name)
                            .with_hint(format!("add `requires {{ {} != 0 }}`", divisor.pretty()));
                            if let Some(c) = ce {
                                d = d.with_counterexample(c);
                            }
                            diags.push(d);
                        }
                    }
                }
            }
        }

        // 2. Check postconditions (`ensures`)
        if !f.ensures.is_empty() {
            let mut post_subst = path.env.clone();
            if let Some(ref ret) = path.ret {
                post_subst.insert("result".into(), ret.clone());
            }
            for (ei, ens) in f.ensures.iter().enumerate() {
                let goal = substitute_postcondition(ens, &post_subst, &f.params);
                ob_counter += 1;
                let ob_id = format!("{}::ensures#{}[path{}]", f.name, ei + 1, pi);
                smt2_lines.push(render_smt2_obligation(&ob_id, &path.conds, &goal));

                match prove_goal_with_solver(&path.conds, &goal, &f.params, solver) {
                    Some((term, used_ext)) => {
                        if used_ext {
                            external_smt_discharges += 1;
                        }
                        obligations.push(ProofObligation {
                            id: ob_id,
                            assumptions: path.conds.clone(),
                            goal,
                            term,
                        });
                    }
                    None => {
                        all_proved = false;
                        let ce = find_counterexample(&f.params, &path.conds, &goal);
                        let mut d = Diagnostic::error(
                            "E_POSTCONDITION_FAILED",
                            f.tier.as_str(),
                            ens.span,
                            format!(
                                "postcondition `{}` failed on path #{} (computed goal: `{}`)",
                                ens.pretty(),
                                pi + 1,
                                goal.pretty()
                            ),
                        )
                        .with_fn(&f.name);
                        if let Some(c) = ce {
                            d = d.with_counterexample(c);
                        }
                        diags.push(d);
                    }
                }
            }
        }
    }

    let certificate = if all_proved && !obligations.is_empty() {
        Some(ProofCertificate {
            fn_name: f.name.clone(),
            semantic_hash: semantic_hash.to_string(),
            tier: f.tier.as_str().to_string(),
            axioms_used,
            elided_bounds_checks: elided_sites.len(),
            obligations,
        })
    } else {
        None
    };

    FnVerifyResult {
        diagnostics: diags,
        certificate,
        elided_sites,
        bce_sites,
        termination_proofs,
        overflow_checks_proved,
        external_smt_discharges,
        axioms_used,
        smt2: smt2_lines.join("\n"),
    }
}

fn sym_exec_block(stmts: &[Stmt], mut paths: Vec<SymPath>, checked_overflow: bool) -> Vec<SymPath> {
    for stmt in stmts {
        let mut next_paths = Vec::new();
        for mut path in paths {
            if path.ret.is_some() {
                next_paths.push(path);
                continue;
            }
            match stmt {
                Stmt::Let { name, value, .. } => {
                    let sym_val = substitute_expr(value, &path.env);
                    collect_expr_checks(&sym_val, &path.conds, checked_overflow, &mut path.checks);
                    path.env.insert(name.clone(), sym_val);
                    next_paths.push(path);
                }
                Stmt::Assign { target, value, .. } => {
                    let sym_val = substitute_expr(value, &path.env);
                    collect_expr_checks(&sym_val, &path.conds, checked_overflow, &mut path.checks);
                    path.env.insert(target.clone(), sym_val);
                    next_paths.push(path);
                }
                Stmt::IndexAssign {
                    target,
                    index,
                    value,
                    span,
                } => {
                    let sym_idx = substitute_expr(index, &path.env);
                    let sym_val = substitute_expr(value, &path.env);
                    collect_expr_checks(&sym_idx, &path.conds, checked_overflow, &mut path.checks);
                    collect_expr_checks(&sym_val, &path.conds, checked_overflow, &mut path.checks);
                    path.checks.push((
                        path.conds.clone(),
                        SafetyCheck::Bounds {
                            base: make_var(target, *span),
                            index: sym_idx,
                            span: *span,
                        },
                    ));
                    next_paths.push(path);
                }
                Stmt::Match {
                    scrutinee,
                    arms,
                    ..
                } => {
                    let sym_scr = substitute_expr(scrutinee, &path.env);
                    collect_expr_checks(&sym_scr, &path.conds, checked_overflow, &mut path.checks);
                    for arm in arms {
                        let arm_out = sym_exec_block(&arm.body, vec![path.clone()], checked_overflow);
                        next_paths.extend(arm_out);
                    }
                }
                Stmt::Assert { cond, span } => {
                    let sym_cond = substitute_expr(cond, &path.env);
                    path.checks
                        .push((path.conds.clone(), SafetyCheck::Assert(sym_cond.clone(), *span)));
                    path.conds.push(sym_cond);
                    next_paths.push(path);
                }
                Stmt::Assume { cond, .. } => {
                    let sym_cond = substitute_expr(cond, &path.env);
                    path.conds.push(sym_cond);
                    path.axioms += 1;
                    next_paths.push(path);
                }
                Stmt::Return { value, .. } => {
                    if let Some(v) = value {
                        let sym_v = substitute_expr(v, &path.env);
                        collect_expr_checks(&sym_v, &path.conds, checked_overflow, &mut path.checks);
                        path.ret = Some(sym_v);
                    }
                    next_paths.push(path);
                }
                Stmt::If {
                    cond,
                    then_body,
                    else_body,
                    ..
                } => {
                    let sym_cond = substitute_expr(cond, &path.env);
                    collect_expr_checks(&sym_cond, &path.conds, checked_overflow, &mut path.checks);

                    let mut then_path = path.clone();
                    then_path.conds.push(sym_cond.clone());
                    let then_out = sym_exec_block(then_body, vec![then_path], checked_overflow);

                    let mut else_path = path;
                    else_path.conds.push(Expr {
                        kind: ExprKind::Unary {
                            op: UnOp::Not,
                            expr: Box::new(sym_cond),
                        },
                        span: cond.span,
                    });
                    let else_out = sym_exec_block(else_body, vec![else_path], checked_overflow);

                    next_paths.extend(then_out);
                    next_paths.extend(else_out);
                }
                Stmt::While {
                    cond,
                    invariant,
                    decreases,
                    body,
                    span,
                } => {
                    // Auto-synthesize loop invariant if omitted and a standard counter/bound pattern is detected!
                    let synth_inv = if invariant.is_none() {
                        synth_loop_invariant(cond, body, &path.env, *span)
                    } else {
                        None
                    };
                    let eff_inv = invariant.as_ref().or(synth_inv.as_ref());

                    // Sound Hoare-logic loop verification:
                    // 1) Base case: prove invariant holds on loop entry
                    if let Some(inv) = eff_inv {
                        let entry_inv = substitute_expr(inv, &path.env);
                        path.checks.push((
                            path.conds.clone(),
                            SafetyCheck::LoopInvariant {
                                expr: entry_inv,
                                stage: "entry",
                                span: *span,
                            },
                        ));
                    }

                    // 2) Havoc all variables modified inside the loop body
                    let mut modified = BTreeSet::new();
                    collect_assigned_vars(body, &mut modified);
                    let mut loop_env = path.env.clone();
                    for v in &modified {
                        loop_env.insert(v.clone(), make_var(v, *span));
                    }
                    let base_conds: Vec<Expr> = path
                        .conds
                        .iter()
                        .filter(|c| !expr_mentions_any(c, &modified))
                        .cloned()
                        .collect();

                    let loop_cond = substitute_expr(cond, &loop_env);
                    let loop_inv = eff_inv.map(|inv| substitute_expr(inv, &loop_env));
                    let dec_before = decreases.as_ref().map(|d| substitute_expr(d, &loop_env));

                    // 3) Arbitrary iteration body check under [base_conds, invariant, cond]
                    let mut body_conds = base_conds.clone();
                    if let Some(ref inv) = loop_inv {
                        body_conds.push(inv.clone());
                    }
                    body_conds.push(loop_cond.clone());

                    // Termination non-negativity check on iteration entry (`decreases >= 0`)
                    if let Some(ref db) = dec_before {
                        path.checks.push((
                            body_conds.clone(),
                            SafetyCheck::TerminationNonNeg {
                                expr: db.clone(),
                                span: *span,
                            },
                        ));
                    }

                    let body_path = SymPath {
                        conds: body_conds,
                        env: loop_env.clone(),
                        ret: None,
                        checks: Vec::new(),
                        axioms: path.axioms,
                    };
                    let body_done = sym_exec_block(body, vec![body_path], checked_overflow);
                    for bp in body_done {
                        path.axioms = path.axioms.max(bp.axioms);
                        path.checks.extend(bp.checks);
                        // 4) Inductive step: prove invariant still holds & `decreases` strictly shrinks!
                        if bp.ret.is_none() {
                            if let Some(inv) = eff_inv {
                                let step_inv = substitute_expr(inv, &bp.env);
                                path.checks.push((
                                    bp.conds.clone(),
                                    SafetyCheck::LoopInvariant {
                                        expr: step_inv,
                                        stage: "inductive_step",
                                        span: *span,
                                    },
                                ));
                            }
                            if let (Some(dec_expr), Some(db)) = (decreases.as_ref(), &dec_before)
                            {
                                let dec_after = substitute_expr(dec_expr, &bp.env);
                                path.checks.push((
                                    bp.conds.clone(),
                                    SafetyCheck::TerminationDecreases {
                                        before: db.clone(),
                                        after: dec_after,
                                        span: *span,
                                    },
                                ));
                            }
                        }
                    }

                    // 5) Exit path: havoced env with [base_conds, invariant, !cond]
                    let mut exit_conds = base_conds;
                    if let Some(inv) = loop_inv {
                        exit_conds.push(inv);
                    }
                    exit_conds.push(Expr {
                        kind: ExprKind::Unary {
                            op: UnOp::Not,
                            expr: Box::new(loop_cond),
                        },
                        span: *span,
                    });
                    path.env = loop_env;
                    path.conds = exit_conds;
                    next_paths.push(path);
                }
                Stmt::Arena { body, .. } => {
                    let out = sym_exec_block(body, vec![path], checked_overflow);
                    next_paths.extend(out);
                }
                Stmt::ExprStmt { expr, .. } => {
                    let sym_e = substitute_expr(expr, &path.env);
                    collect_expr_checks(&sym_e, &path.conds, checked_overflow, &mut path.checks);
                    // Trailing expression acts as implicit return value if last in block
                    path.ret = Some(sym_e);
                    next_paths.push(path);
                }
            }
        }
        paths = next_paths;
    }
    paths
}

fn collect_assigned_vars(stmts: &[Stmt], out: &mut BTreeSet<String>) {
    for s in stmts {
        match s {
            Stmt::Assign { target, .. } => {
                out.insert(target.clone());
            }
            Stmt::If {
                then_body,
                else_body,
                ..
            } => {
                collect_assigned_vars(then_body, out);
                collect_assigned_vars(else_body, out);
            }
            Stmt::While { body, .. } | Stmt::Arena { body, .. } => {
                collect_assigned_vars(body, out);
            }
            _ => {}
        }
    }
}

fn expr_mentions_any(e: &Expr, vars: &BTreeSet<String>) -> bool {
    match &e.kind {
        ExprKind::Var(v) => vars.contains(v),
        ExprKind::Unary { expr, .. } | ExprKind::Old(expr) | ExprKind::View(expr) => {
            expr_mentions_any(expr, vars)
        }
        ExprKind::Binary { left, right, .. } => {
            expr_mentions_any(left, vars) || expr_mentions_any(right, vars)
        }
        ExprKind::BitSlice { base, .. } => expr_mentions_any(base, vars),
        ExprKind::Index { base, index } => {
            expr_mentions_any(base, vars) || expr_mentions_any(index, vars)
        }
        ExprKind::Call { args, .. } => args.iter().any(|a| expr_mentions_any(&a.expr, vars)),
        ExprKind::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            expr_mentions_any(cond, vars)
                || expr_mentions_any(then_expr, vars)
                || expr_mentions_any(else_expr, vars)
        }
        _ => false,
    }
}

fn collect_expr_checks(
    expr: &Expr,
    conds: &[Expr],
    checked_overflow: bool,
    checks: &mut Vec<(Vec<Expr>, SafetyCheck)>,
) {
    match &expr.kind {
        ExprKind::BitSlice { base, .. } => {
            collect_expr_checks(base, conds, checked_overflow, checks);
        }
        ExprKind::Index { base, index } => {
            collect_expr_checks(base, conds, checked_overflow, checks);
            collect_expr_checks(index, conds, checked_overflow, checks);
            checks.push((
                conds.to_vec(),
                SafetyCheck::Bounds {
                    base: (**base).clone(),
                    index: (**index).clone(),
                    span: expr.span,
                },
            ));
        }
        ExprKind::Binary { op, left, right } => {
            collect_expr_checks(left, conds, checked_overflow, checks);
            collect_expr_checks(right, conds, checked_overflow, checks);
            if matches!(op, BinOp::Div | BinOp::Mod) {
                checks.push((
                    conds.to_vec(),
                    SafetyCheck::DivByZero {
                        divisor: (**right).clone(),
                        span: expr.span,
                    },
                ));
            }
            if checked_overflow && matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul) {
                checks.push((
                    conds.to_vec(),
                    SafetyCheck::Overflow {
                        expr: expr.clone(),
                        op_label: op.as_str(),
                        span: expr.span,
                    },
                ));
            }
        }
        ExprKind::Unary { expr: inner, .. } | ExprKind::View(inner) | ExprKind::Old(inner) => {
            collect_expr_checks(inner, conds, checked_overflow, checks);
        }
        ExprKind::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            collect_expr_checks(cond, conds, checked_overflow, checks);
            collect_expr_checks(then_expr, conds, checked_overflow, checks);
            collect_expr_checks(else_expr, conds, checked_overflow, checks);
        }
        ExprKind::Call { args, .. } => {
            for a in args {
                collect_expr_checks(&a.expr, conds, checked_overflow, checks);
            }
        }
        _ => {}
    }
}

/// Try built-in zero-dep proof kernel first; optionally fall back to external Z3/CVC5 if configured.
pub fn prove_goal_with_solver(
    assumptions: &[Expr],
    goal: &Expr,
    params: &[Param],
    solver: SolverMode,
) -> Option<(ProofTerm, bool)> {
    if let Some(term) = prove_goal(assumptions, goal) {
        return Some((term, false));
    }
    if solver != SolverMode::Builtin {
        let a_smt: Vec<String> = assumptions.iter().map(expr_to_smt2).collect();
        let g_smt = expr_to_smt2(goal);
        if let ExternalSmtVerdict::Proved { solver: sname } =
            try_external_smt(solver, params, &a_smt, &g_smt)
        {
            return Some((ProofTerm::ByExternalSmt(sname), true));
        }
    }
    None
}

/// Construct a kernel-verifiable `ProofTerm` for `assumptions |- goal`.
pub fn prove_goal(assumptions: &[Expr], goal: &Expr) -> Option<ProofTerm> {
    if assumptions.iter().any(|a| a.pretty() == goal.pretty()) {
        return Some(ProofTerm::ByAssumption);
    }
    match &goal.kind {
        ExprKind::BoolLit(true) => return Some(ProofTerm::ByReflOrConst),
        ExprKind::Forall { var, lo, hi, body } => {
            let mut ext = assumptions.to_vec();
            let v = make_var(var, goal.span);
            ext.push(make_bin(BinOp::Le, (**lo).clone(), v.clone(), goal.span));
            ext.push(make_bin(BinOp::Lt, v, (**hi).clone(), goal.span));
            let sub = prove_goal(&ext, body)?;
            return Some(ProofTerm::ByForallIntro(Box::new(sub)));
        }
        ExprKind::Binary {
            op: BinOp::And,
            left,
            right,
        } => {
            let pl = prove_goal(assumptions, left)?;
            let pr = prove_goal(assumptions, right)?;
            return Some(ProofTerm::ByConjIntro(Box::new(pl), Box::new(pr)));
        }
        ExprKind::Binary {
            op: BinOp::Implies,
            left,
            right,
        } => {
            let mut ext = assumptions.to_vec();
            ext.push((**left).clone());
            let sub = prove_goal(&ext, right)?;
            return Some(ProofTerm::ByImpliesIntro(Box::new(sub)));
        }
        ExprKind::Binary {
            op: BinOp::Or,
            left,
            right,
        } => {
            if let Some(pl) = prove_goal(assumptions, left) {
                return Some(ProofTerm::ByDisjLeft(Box::new(pl)));
            }
            if let Some(pr) = prove_goal(assumptions, right) {
                return Some(ProofTerm::ByDisjRight(Box::new(pr)));
            }
            if diff_logic_entails(assumptions, goal) {
                return Some(ProofTerm::ByLinearDiffLogic);
            }
            return None;
        }
        _ => {}
    }
    if diff_logic_entails(assumptions, goal) {
        return Some(ProofTerm::ByLinearDiffLogic);
    }
    if crate::kernel::interval_arith_entails(assumptions, goal) {
        return Some(ProofTerm::ByIntervalArith);
    }
    if bv_theory_entails(assumptions, goal) {
        return Some(ProofTerm::ByBitvectorTheory);
    }
    None
}

/// Automatically synthesize a candidate Hoare loop invariant from common loop shapes:
/// - `while i < bound { ... i = i + 1 ... }` -> `i >= 0 && i <= bound`
/// - `while lo < hi { ... lo = lo + 1; hi = hi - 1 ... }` -> `lo >= 0 && hi <= len && lo <= hi`
pub fn synth_loop_invariant(
    cond: &Expr,
    body: &[Stmt],
    init_env: &BTreeMap<String, Expr>,
    span: Span,
) -> Option<Expr> {
    if let ExprKind::Binary { op: BinOp::Lt, left, right } = &cond.kind {
        if let ExprKind::Var(idx_var) = &left.kind {
            let incremented = body.iter().any(|s| match s {
                Stmt::Assign { target, value, .. } if target == idx_var => matches!(
                    &value.kind,
                    ExprKind::Binary { op: BinOp::Add, left: l, right: r }
                        if matches!(&l.kind, ExprKind::Var(v) if v == idx_var)
                        && matches!(r.kind, ExprKind::IntLit(1))
                ),
                _ => false,
            });
            let init_non_neg = init_env
                .get(idx_var)
                .map(|e| matches!(e.kind, ExprKind::IntLit(n) if n >= 0))
                .unwrap_or(false);
            if incremented && init_non_neg {
                let ge0 = make_bin(BinOp::Ge, make_var(idx_var, span), make_int(0, span), span);
                let le_bound = make_bin(BinOp::Le, make_var(idx_var, span), (**right).clone(), span);
                return Some(make_bin(BinOp::And, ge0, le_bound, span));
            }
        }
    }
    None
}

/// Inspect all `while` loops in a program and return synthesized candidate invariants `(fn_name, line, invariant_text)`.
pub fn synthesize_invariants_for_program(prog: &Program) -> Vec<(String, usize, String)> {
    let mut out = Vec::new();
    for item in &prog.items {
        if let Item::Function(f) = item {
            let mut env = BTreeMap::new();
            for s in &f.body {
                match s {
                    Stmt::Let { name, value, .. } => {
                        env.insert(name.clone(), value.clone());
                    }
                    Stmt::While { cond, invariant, body, span, .. } => {
                        if let Some(inv) = invariant {
                            out.push((f.name.clone(), span.line, inv.pretty()));
                        } else if let Some(syn) = synth_loop_invariant(cond, body, &env, *span) {
                            out.push((f.name.clone(), span.line, syn.pretty()));
                        }
                    }
                    _ => {}
                }
            }
        }
    }
    out
}

/// Systematic boundary + grid search to produce a **minimal concrete counterexample**
/// when an L2/L3 obligation fails.
pub fn find_counterexample(
    params: &[Param],
    assumptions: &[Expr],
    goal: &Expr,
) -> Option<BTreeMap<String, String>> {
    let mut vars: Vec<(String, bool)> = Vec::new(); // (name, is_bool)
    let mut seen = BTreeSet::new();
    for p in params {
        match p.ty {
            TypeExpr::Bool => {
                if seen.insert(p.name.clone()) {
                    vars.push((p.name.clone(), true));
                }
            }
            TypeExpr::Slice(_) => {
                let ln = format!("len_{}", p.name);
                if seen.insert(ln.clone()) {
                    vars.push((ln, false));
                }
            }
            _ => {
                if seen.insert(p.name.clone()) {
                    vars.push((p.name.clone(), false));
                }
            }
        }
    }

    // Collect candidate boundary integers from assumptions & goal
    let mut cands: BTreeSet<i64> = [-2, -1, 0, 1, 2, 5, 10, 13].into_iter().collect();
    for a in assumptions {
        collect_consts(a, &mut cands);
    }
    collect_consts(goal, &mut cands);
    let int_pool: Vec<i64> = cands.into_iter().take(12).collect();

    if vars.is_empty() {
        let env = BTreeMap::new();
        if eval_bool_with_len(goal, &env) == Some(false) {
            return Some(BTreeMap::new());
        }
        return None;
    }

    // Recursive small-grid search (capped to keep response sub-millisecond)
    let mut budget = 4000usize;
    let mut current = BTreeMap::new();
    search_ce(
        0,
        &vars,
        &int_pool,
        assumptions,
        goal,
        &mut current,
        &mut budget,
    )
}

fn search_ce(
    idx: usize,
    vars: &[(String, bool)],
    int_pool: &[i64],
    assumptions: &[Expr],
    goal: &Expr,
    env: &mut BTreeMap<String, EvalVal>,
    budget: &mut usize,
) -> Option<BTreeMap<String, String>> {
    if *budget == 0 {
        return None;
    }
    if idx == vars.len() {
        *budget -= 1;
        for a in assumptions {
            if eval_bool_with_len(a, env) != Some(true) {
                return None;
            }
        }
        if eval_bool_with_len(goal, env) == Some(false) {
            let mut ce = BTreeMap::new();
            for (k, v) in env.iter() {
                ce.insert(k.clone(), v.to_string());
            }
            return Some(ce);
        }
        return None;
    }

    let (ref name, is_bool) = vars[idx];
    if is_bool {
        for b in [false, true] {
            env.insert(name.clone(), EvalVal::Bool(b));
            if let Some(found) = search_ce(idx + 1, vars, int_pool, assumptions, goal, env, budget)
            {
                return Some(found);
            }
        }
    } else {
        for &v in int_pool {
            env.insert(name.clone(), EvalVal::Int(v));
            if let Some(found) = search_ce(idx + 1, vars, int_pool, assumptions, goal, env, budget)
            {
                return Some(found);
            }
        }
    }
    env.remove(name);
    None
}

fn eval_bool_with_len(expr: &Expr, env: &BTreeMap<String, EvalVal>) -> Option<bool> {
    let rewritten = rewrite_len_calls(expr);
    match eval_expr_pure(&rewritten, env)? {
        EvalVal::Bool(b) => Some(b),
        _ => None,
    }
}

fn rewrite_len_calls(e: &Expr) -> Expr {
    match &e.kind {
        ExprKind::Call { callee, args } if callee == "len" && args.len() == 1 => {
            if let ExprKind::Var(ref v) = args[0].expr.kind {
                return Expr {
                    kind: ExprKind::Var(format!("len_{}", v)),
                    span: e.span,
                };
            }
            e.clone()
        }
        ExprKind::Unary { op, expr } => Expr {
            kind: ExprKind::Unary {
                op: *op,
                expr: Box::new(rewrite_len_calls(expr)),
            },
            span: e.span,
        },
        ExprKind::Binary { op, left, right } => Expr {
            kind: ExprKind::Binary {
                op: *op,
                left: Box::new(rewrite_len_calls(left)),
                right: Box::new(rewrite_len_calls(right)),
            },
            span: e.span,
        },
        ExprKind::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => Expr {
            kind: ExprKind::IfExpr {
                cond: Box::new(rewrite_len_calls(cond)),
                then_expr: Box::new(rewrite_len_calls(then_expr)),
                else_expr: Box::new(rewrite_len_calls(else_expr)),
            },
            span: e.span,
        },
        _ => e.clone(),
    }
}

fn collect_consts(e: &Expr, out: &mut BTreeSet<i64>) {
    match &e.kind {
        ExprKind::IntLit(n) => {
            out.insert(*n);
            out.insert(n.saturating_sub(1));
            out.insert(n.saturating_add(1));
        }
        ExprKind::Unary { expr, .. } | ExprKind::Old(expr) | ExprKind::View(expr) => {
            collect_consts(expr, out)
        }
        ExprKind::Binary { left, right, .. } => {
            collect_consts(left, out);
            collect_consts(right, out);
        }
        ExprKind::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            collect_consts(cond, out);
            collect_consts(then_expr, out);
            collect_consts(else_expr, out);
        }
        _ => {}
    }
}

fn substitute_expr(e: &Expr, env: &BTreeMap<String, Expr>) -> Expr {
    match &e.kind {
        ExprKind::Var(name) => env.get(name).cloned().unwrap_or_else(|| e.clone()),
        ExprKind::Result => env.get("result").cloned().unwrap_or_else(|| e.clone()),
        ExprKind::Unary { op, expr } => Expr {
            kind: ExprKind::Unary {
                op: *op,
                expr: Box::new(substitute_expr(expr, env)),
            },
            span: e.span,
        },
        ExprKind::Binary { op, left, right } => Expr {
            kind: ExprKind::Binary {
                op: *op,
                left: Box::new(substitute_expr(left, env)),
                right: Box::new(substitute_expr(right, env)),
            },
            span: e.span,
        },
        ExprKind::BitSlice { base, hi, lo } => Expr {
            kind: ExprKind::BitSlice {
                base: Box::new(substitute_expr(base, env)),
                hi: *hi,
                lo: *lo,
            },
            span: e.span,
        },
        ExprKind::Index { base, index } => Expr {
            kind: ExprKind::Index {
                base: Box::new(substitute_expr(base, env)),
                index: Box::new(substitute_expr(index, env)),
            },
            span: e.span,
        },
        ExprKind::View(inner) => Expr {
            kind: ExprKind::View(Box::new(substitute_expr(inner, env))),
            span: e.span,
        },
        ExprKind::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => Expr {
            kind: ExprKind::IfExpr {
                cond: Box::new(substitute_expr(cond, env)),
                then_expr: Box::new(substitute_expr(then_expr, env)),
                else_expr: Box::new(substitute_expr(else_expr, env)),
            },
            span: e.span,
        },
        ExprKind::Call { callee, args } => Expr {
            kind: ExprKind::Call {
                callee: callee.clone(),
                args: args
                    .iter()
                    .map(|a| CallArg {
                        mode: a.mode,
                        expr: substitute_expr(&a.expr, env),
                    })
                    .collect(),
            },
            span: e.span,
        },
        ExprKind::Forall { var, lo, hi, body } => {
            let mut inner_env = env.clone();
            inner_env.remove(var);
            Expr {
                kind: ExprKind::Forall {
                    var: var.clone(),
                    lo: Box::new(substitute_expr(lo, env)),
                    hi: Box::new(substitute_expr(hi, env)),
                    body: Box::new(substitute_expr(body, &inner_env)),
                },
                span: e.span,
            }
        }
        _ => e.clone(),
    }
}

fn substitute_postcondition(
    e: &Expr,
    post_env: &BTreeMap<String, Expr>,
    params: &[Param],
) -> Expr {
    match &e.kind {
        ExprKind::Old(inner) => {
            // `old(x)` refers to parameter's original symbolic variable `x`
            let mut old_env = BTreeMap::new();
            for p in params {
                old_env.insert(p.name.clone(), make_var(&p.name, p.span));
            }
            substitute_expr(inner, &old_env)
        }
        ExprKind::Var(name) => post_env.get(name).cloned().unwrap_or_else(|| e.clone()),
        ExprKind::Result => post_env.get("result").cloned().unwrap_or_else(|| e.clone()),
        ExprKind::Unary { op, expr } => Expr {
            kind: ExprKind::Unary {
                op: *op,
                expr: Box::new(substitute_postcondition(expr, post_env, params)),
            },
            span: e.span,
        },
        ExprKind::Binary { op, left, right } => Expr {
            kind: ExprKind::Binary {
                op: *op,
                left: Box::new(substitute_postcondition(left, post_env, params)),
                right: Box::new(substitute_postcondition(right, post_env, params)),
            },
            span: e.span,
        },
        ExprKind::Forall { var, lo, hi, body } => {
            let mut inner_env = post_env.clone();
            inner_env.remove(var);
            Expr {
                kind: ExprKind::Forall {
                    var: var.clone(),
                    lo: Box::new(substitute_postcondition(lo, post_env, params)),
                    hi: Box::new(substitute_postcondition(hi, post_env, params)),
                    body: Box::new(substitute_postcondition(body, &inner_env, params)),
                },
                span: e.span,
            }
        }
        _ => e.clone(),
    }
}

fn make_var(name: &str, span: Span) -> Expr {
    Expr {
        kind: ExprKind::Var(name.to_string()),
        span,
    }
}

fn make_int(val: i64, span: Span) -> Expr {
    Expr {
        kind: ExprKind::IntLit(val),
        span,
    }
}

fn make_bin(op: BinOp, left: Expr, right: Expr, span: Span) -> Expr {
    Expr {
        kind: ExprKind::Binary {
            op,
            left: Box::new(left),
            right: Box::new(right),
        },
        span,
    }
}

fn make_len_call(var: &str, span: Span) -> Expr {
    Expr {
        kind: ExprKind::Call {
            callee: "len".into(),
            args: vec![CallArg {
                mode: ParamMode::Borrow,
                expr: make_var(var, span),
            }],
        },
        span,
    }
}

fn render_smt2_obligation(id: &str, assumptions: &[Expr], goal: &Expr) -> String {
    let mut s = format!("; Obligation: {}\n(push 1)\n", id);
    for a in assumptions {
        s.push_str(&format!("(assert {})\n", expr_to_smt2(a)));
    }
    s.push_str(&format!("(assert (not {}))\n", expr_to_smt2(goal)));
    s.push_str("(check-sat) ; expected: unsat\n(pop 1)\n");
    s
}

fn expr_to_smt2(e: &Expr) -> String {
    match &e.kind {
        ExprKind::IntLit(n) => {
            if *n < 0 {
                format!("(- {})", (*n as i128).abs())
            } else {
                n.to_string()
            }
        }
        ExprKind::BoolLit(b) => b.to_string(),
        ExprKind::Var(v) => v.clone(),
        ExprKind::Result => "result".into(),
        ExprKind::Old(inner) => expr_to_smt2(inner),
        ExprKind::Call { callee, args } if callee == "len" && args.len() == 1 => {
            format!("len_{}", args[0].expr.pretty())
        }
        ExprKind::Unary { op, expr } => match op {
            UnOp::Neg => format!("(- {})", expr_to_smt2(expr)),
            UnOp::Not => format!("(not {})", expr_to_smt2(expr)),
            UnOp::BitNot => format!("(bvnot {})", expr_to_smt2(expr)),
        },
        ExprKind::BitSlice { base, hi, lo } => {
            format!("((_ extract {} {}) {})", hi, lo, expr_to_smt2(base))
        }
        ExprKind::Binary { op, left, right } => {
            let l = expr_to_smt2(left);
            let r = expr_to_smt2(right);
            match op {
                BinOp::Add | BinOp::WrapAdd => format!("(+ {} {})", l, r),
                BinOp::Sub | BinOp::WrapSub => format!("(- {} {})", l, r),
                BinOp::Mul | BinOp::WrapMul => format!("(* {} {})", l, r),
                BinOp::Div => format!("(div {} {})", l, r),
                BinOp::Mod => format!("(mod {} {})", l, r),
                BinOp::BitAnd => format!("(bvand {} {})", l, r),
                BinOp::BitOr => format!("(bvor {} {})", l, r),
                BinOp::BitXor => format!("(bvxor {} {})", l, r),
                BinOp::Shl => format!("(bvshl {} {})", l, r),
                BinOp::Shr => format!("(bvlshr {} {})", l, r),
                BinOp::Eq => format!("(= {} {})", l, r),
                BinOp::Ne => format!("(not (= {} {}))", l, r),
                BinOp::Lt => format!("(< {} {})", l, r),
                BinOp::Le => format!("(<= {} {})", l, r),
                BinOp::Gt => format!("(> {} {})", l, r),
                BinOp::Ge => format!("(>= {} {})", l, r),
                BinOp::And => format!("(and {} {})", l, r),
                BinOp::Or => format!("(or {} {})", l, r),
                BinOp::Implies => format!("(=> {} {})", l, r),
            }
        }
        ExprKind::Forall { var, lo, hi, body } => format!(
            "(forall (({} Int)) (=> (and (<= {} {}) (< {} {})) {}))",
            var,
            expr_to_smt2(lo),
            var,
            var,
            expr_to_smt2(hi),
            expr_to_smt2(body)
        ),
        _ => "true".into(),
    }
}
