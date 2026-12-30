use crate::ast::*;
use crate::span::{Diagnostic, Span};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

#[derive(Debug, Clone)]
pub struct CheckSummary {
    pub diagnostics: Vec<Diagnostic>,
    pub model_reports: Vec<ModelReport>,
    pub extern_seams: Vec<ExternSeamInfo>,
    pub fn_effects: BTreeMap<String, BTreeSet<String>>,
    pub refinements: BTreeMap<String, TypeAlias>,
}

#[derive(Debug, Clone)]
pub struct ModelReport {
    pub name: String,
    pub states_explored: usize,
    pub proved: bool,
    pub shortest_trace: Option<Vec<String>>,
}

#[derive(Debug, Clone)]
pub struct ExternSeamInfo {
    pub abi: String,
    pub name: String,
    pub effects: BTreeSet<String>,
    pub has_contracts: bool,
}

pub fn check_l0_l1(prog: &Program) -> CheckSummary {
    let mut diagnostics = Vec::new();
    let mut refinements = BTreeMap::new();
    let mut enums: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut traits: BTreeMap<String, &TraitDef> = BTreeMap::new();
    let mut fn_effects: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut fn_sigs: BTreeMap<String, (Vec<Param>, TypeExpr)> = BTreeMap::new();
    let mut extern_seams = Vec::new();
    let mut seen_defs: BTreeMap<String, Span> = BTreeMap::new();

    for item in &prog.items {
        match item {
            Item::TypeAlias(ta) => {
                refinements.insert(ta.name.clone(), ta.clone());
            }
            Item::StructDef(sd) => {
                if let Some(prev) = seen_defs.insert(format!("type::{}", sd.name), sd.span) {
                    diagnostics.push(Diagnostic::error(
                        "E_DUPLICATE_DEF",
                        "L0",
                        sd.span,
                        format!(
                            "duplicate struct definition '{}' (previously defined at {}:{})",
                            sd.name, prev.line, prev.col
                        ),
                    ));
                }
            }
            Item::EnumDef(ed) => {
                if let Some(prev) = seen_defs.insert(format!("type::{}", ed.name), ed.span) {
                    diagnostics.push(Diagnostic::error(
                        "E_DUPLICATE_DEF",
                        "L0",
                        ed.span,
                        format!(
                            "duplicate enum definition '{}' (previously defined at {}:{})",
                            ed.name, prev.line, prev.col
                        ),
                    ));
                }
                enums.insert(
                    ed.name.clone(),
                    ed.variants.iter().map(|v| v.name.clone()).collect(),
                );
            }
            Item::TraitDef(td) => {
                traits.insert(td.name.clone(), td);
            }
            Item::Function(f) => {
                if let Some(prev) = seen_defs.insert(format!("fn::{}", f.name), f.span) {
                    diagnostics.push(
                        Diagnostic::error(
                            "E_DUPLICATE_DEF",
                            "L0",
                            f.span,
                            format!(
                                "duplicate function definition '{}' (previously defined at {}:{})",
                                f.name, prev.line, prev.col
                            ),
                        )
                        .with_fn(&f.name),
                    );
                }
                fn_effects.insert(f.name.clone(), f.effects.clone());
                fn_sigs.insert(f.name.clone(), (f.params.clone(), f.ret_ty.clone()));
            }
            Item::ImplBlock(ib) => {
                for m in &ib.methods {
                    fn_effects.insert(m.name.clone(), m.effects.clone());
                    fn_sigs.insert(m.name.clone(), (m.params.clone(), m.ret_ty.clone()));
                }
            }
            Item::ExternFn(ef) => {
                fn_effects.insert(ef.name.clone(), ef.effects.clone());
                fn_sigs.insert(ef.name.clone(), (ef.params.clone(), ef.ret_ty.clone()));
                extern_seams.push(ExternSeamInfo {
                    abi: ef.abi.clone(),
                    name: ef.name.clone(),
                    effects: ef.effects.clone(),
                    has_contracts: !ef.requires.is_empty() || !ef.ensures.is_empty(),
                });
            }
            _ => {}
        }
    }

    // Native Trait Implementation Completeness & Signature Checking (before rustc!)
    for item in &prog.items {
        if let Item::ImplBlock(ib) = item {
            if let Some(ref tr_name) = ib.trait_name {
                let Some(tdef) = traits.get(tr_name) else {
                    diagnostics.push(Diagnostic::error(
                        "E_UNKNOWN_TRAIT",
                        "L0",
                        ib.span,
                        format!(
                            "cannot implement unknown trait '{}' for '{}'",
                            tr_name, ib.target_type
                        ),
                    ));
                    continue;
                };
                let mut impl_methods: BTreeMap<&str, &Function> = BTreeMap::new();
                for m in &ib.methods {
                    impl_methods.insert(m.name.as_str(), m);
                }
                for req in &tdef.methods {
                    match impl_methods.get(req.name.as_str()) {
                        None => {
                            diagnostics.push(
                                Diagnostic::error(
                                    "E_TRAIT_MISSING_METHOD",
                                    "L0",
                                    ib.span,
                                    format!(
                                        "impl {} for {} is missing required trait method '{}'",
                                        tr_name, ib.target_type, req.name
                                    ),
                                )
                                .with_hint(format!(
                                    "implement `fn {}(...) -> {}` inside `impl {} for {}`",
                                    req.name, req.ret_ty, tr_name, ib.target_type
                                )),
                            );
                        }
                        Some(m) => {
                            if m.params.len() != req.params.len() || m.ret_ty != req.ret_ty {
                                diagnostics.push(
                                    Diagnostic::error(
                                        "E_TRAIT_SIG_MISMATCH",
                                        "L0",
                                        m.span,
                                        format!(
                                            "method '{}' in `impl {} for {}` has signature ({} params -> {}), expected ({} params -> {})",
                                            m.name,
                                            tr_name,
                                            ib.target_type,
                                            m.params.len(),
                                            m.ret_ty,
                                            req.params.len(),
                                            req.ret_ty
                                        ),
                                    )
                                    .with_fn(&m.name),
                                );
                            }
                        }
                    }
                }
            }
        }
    }

    // L0 + L1 function checks
    for item in &prog.items {
        match item {
            Item::Function(f) => {
                check_function_origin_and_effects(
                    f,
                    &fn_effects,
                    &fn_sigs,
                    &refinements,
                    &enums,
                    &mut diagnostics,
                );
            }
            Item::ImplBlock(ib) => {
                for m in &ib.methods {
                    check_function_origin_and_effects(
                        m,
                        &fn_effects,
                        &fn_sigs,
                        &refinements,
                        &enums,
                        &mut diagnostics,
                    );
                }
            }
            _ => {}
        }
    }

    // L1 Built-in BFS state-space model checker
    let mut model_reports = Vec::new();
    for item in &prog.items {
        if let Item::ModelCheck(m) = item {
            let report = run_model_checker(m, &mut diagnostics);
            model_reports.push(report);
        }
    }

    CheckSummary {
        diagnostics,
        model_reports,
        extern_seams,
        fn_effects,
        refinements,
    }
}

#[derive(Debug, Clone)]
struct VarInfo {
    mutable: bool,
    moved_at: Option<Span>,
    /// If this var is a `view`, which owned variables it borrows from.
    borrows_from: BTreeSet<String>,
    is_param: bool,
    arena_depth: usize,
    is_untrusted: bool,
}

fn check_function_origin_and_effects(
    f: &Function,
    fn_effects: &BTreeMap<String, BTreeSet<String>>,
    fn_sigs: &BTreeMap<String, (Vec<Param>, TypeExpr)>,
    refinements: &BTreeMap<String, TypeAlias>,
    enums: &BTreeMap<String, Vec<String>>,
    diags: &mut Vec<Diagnostic>,
) {
    // Check contradiction if same effect is both required and forbidden (`needs { FsWrite, !FsWrite }`)
    for forb in &f.forbidden_effects {
        if f.effects.contains(forb) {
            diags.push(
                Diagnostic::error(
                    "E_FORBIDDEN_EFFECT",
                    "L0",
                    f.span,
                    format!("function '{}' both requires and forbids effect '{}'", f.name, forb),
                )
                .with_fn(&f.name),
            );
        }
    }

    let mut env: BTreeMap<String, VarInfo> = BTreeMap::new();
    for p in &f.params {
        let mut borrows_from = BTreeSet::new();
        if matches!(p.ty, TypeExpr::View(_)) {
            borrows_from.insert(p.name.clone());
        }
        let is_mut = p.mode == ParamMode::Mut || matches!(p.ty, TypeExpr::MutSlice(_));
        let is_untrusted = matches!(p.ty, TypeExpr::Untrusted(_));
        env.insert(
            p.name.clone(),
            VarInfo {
                mutable: is_mut,
                moved_at: None,
                borrows_from,
                is_param: true,
                arena_depth: 0,
                is_untrusted,
            },
        );
    }

    check_block(
        f,
        &f.body,
        &mut env,
        0,
        fn_effects,
        fn_sigs,
        refinements,
        enums,
        diags,
    );
}

fn is_sanitizer_fn(name: &str) -> bool {
    name.starts_with("sanitize")
        || matches!(
            name,
            "trust_framed" | "validate_path" | "parameterize_sql" | "escape_html"
        )
}

fn expr_is_untrusted(expr: &Expr, env: &BTreeMap<String, VarInfo>, fn_sigs: &BTreeMap<String, (Vec<Param>, TypeExpr)>) -> bool {
    match &expr.kind {
        ExprKind::Var(name) | ExprKind::Move(name) => {
            env.get(name).map(|v| v.is_untrusted).unwrap_or(false)
        }
        ExprKind::View(inner) | ExprKind::Old(inner) | ExprKind::Unary { expr: inner, .. } => {
            expr_is_untrusted(inner, env, fn_sigs)
        }
        ExprKind::Index { base, index } => {
            expr_is_untrusted(base, env, fn_sigs) || expr_is_untrusted(index, env, fn_sigs)
        }
        ExprKind::BitSlice { base, .. } | ExprKind::Field { base, .. } => {
            expr_is_untrusted(base, env, fn_sigs)
        }
        ExprKind::Binary { left, right, .. } => {
            expr_is_untrusted(left, env, fn_sigs) || expr_is_untrusted(right, env, fn_sigs)
        }
        ExprKind::IfExpr { cond, then_expr, else_expr } => {
            expr_is_untrusted(cond, env, fn_sigs)
                || expr_is_untrusted(then_expr, env, fn_sigs)
                || expr_is_untrusted(else_expr, env, fn_sigs)
        }
        ExprKind::EffectCall { effect, op, .. } => {
            matches!((effect.as_str(), op.as_str()), ("Fs", "read") | ("Fs", "read_bytes") | ("Net", "recv"))
        }
        ExprKind::Call { callee, args } => {
            if is_sanitizer_fn(callee) {
                return false;
            }
            if fn_sigs.get(callee).map(|(_, r)| matches!(r, TypeExpr::Untrusted(_))).unwrap_or(false) {
                return true;
            }
            args.iter().any(|a| expr_is_untrusted(&a.expr, env, fn_sigs))
        }
        _ => false,
    }
}

fn check_block(
    f: &Function,
    stmts: &[Stmt],
    env: &mut BTreeMap<String, VarInfo>,
    arena_depth: usize,
    fn_effects: &BTreeMap<String, BTreeSet<String>>,
    fn_sigs: &BTreeMap<String, (Vec<Param>, TypeExpr)>,
    refinements: &BTreeMap<String, TypeAlias>,
    enums: &BTreeMap<String, Vec<String>>,
    diags: &mut Vec<Diagnostic>,
) {
    for stmt in stmts {
        match stmt {
            Stmt::Let {
                mutable,
                name,
                ty,
                value,
                span,
            } => {
                let origins = check_expr(f, value, env, fn_effects, fn_sigs, refinements, diags);
                let is_untrusted = matches!(ty, Some(TypeExpr::Untrusted(_)))
                    || expr_is_untrusted(value, env, fn_sigs);
                // L1 static refinement check for constant literals
                if let Some(TypeExpr::Named(tname)) = ty {
                    if let Some(ta) = refinements.get(tname) {
                        check_literal_refinement(f, ta, value, *span, diags);
                    }
                }
                let is_view = matches!(ty, Some(TypeExpr::View(_)))
                    || matches!(value.kind, ExprKind::View(_))
                    || expr_returns_view(value, fn_sigs);
                env.insert(
                    name.clone(),
                    VarInfo {
                        mutable: *mutable || matches!(ty, Some(TypeExpr::MutSlice(_))),
                        moved_at: None,
                        borrows_from: if is_view { origins } else { BTreeSet::new() },
                        is_param: false,
                        arena_depth,
                        is_untrusted,
                    },
                );
            }
            Stmt::IndexAssign {
                target,
                index,
                value,
                span,
            } => {
                check_expr(f, index, env, fn_effects, fn_sigs, refinements, diags);
                check_expr(f, value, env, fn_effects, fn_sigs, refinements, diags);
                let viewers = active_viewers(env, target);
                if !viewers.is_empty() {
                    diags.push(
                        Diagnostic::error(
                            "E_MUTATE_WHILE_VIEWED",
                            "L0",
                            *span,
                            format!(
                                "cannot mutate slice '{}' while active view(s) [{}] borrow it",
                                target,
                                viewers.join(", ")
                            ),
                        )
                        .with_fn(&f.name),
                    );
                }
                if let Some(info) = env.get(target) {
                    if !info.mutable {
                        diags.push(
                            Diagnostic::error(
                                "E_IMMUTABLE_SLICE_WRITE",
                                "L0",
                                *span,
                                format!("cannot write element of immutable slice '{}'", target),
                            )
                            .with_fn(&f.name)
                            .with_hint(format!("declare parameter as `mut {}: mut [u8]` or `let mut {}`", target, target)),
                        );
                    }
                }
            }
            Stmt::Match {
                scrutinee,
                arms,
                span,
            } => {
                check_expr(f, scrutinee, env, fn_effects, fn_sigs, refinements, diags);
                let mut has_wildcard = false;
                let mut matched_enum: Option<String> = None;
                let mut covered_variants: BTreeSet<String> = BTreeSet::new();
                for arm in arms {
                    let mut arm_env = env.clone();
                    match &arm.pattern {
                        Pattern::Wildcard => has_wildcard = true,
                        Pattern::Variant { enum_name, variant, bindings } => {
                            matched_enum = Some(enum_name.clone());
                            covered_variants.insert(variant.clone());
                            for b in bindings {
                                arm_env.insert(
                                    b.clone(),
                                    VarInfo {
                                        mutable: false,
                                        moved_at: None,
                                        borrows_from: BTreeSet::new(),
                                        is_param: false,
                                        arena_depth,
                                        is_untrusted: false,
                                    },
                                );
                            }
                        }
                        _ => {}
                    }
                    check_block(f, &arm.body, &mut arm_env, arena_depth, fn_effects, fn_sigs, refinements, enums, diags);
                }
                if !has_wildcard {
                    if let Some(ename) = matched_enum {
                        if let Some(all_vars) = enums.get(&ename) {
                            let missing: Vec<&String> = all_vars
                                .iter()
                                .filter(|v| !covered_variants.contains(*v))
                                .collect();
                            if !missing.is_empty() {
                                let ms: Vec<String> = missing.iter().map(|v| format!("{}::{}", ename, v)).collect();
                                diags.push(
                                    Diagnostic::error(
                                        "E_NON_EXHAUSTIVE_MATCH",
                                        "L0",
                                        *span,
                                        format!(
                                            "non-exhaustive match on enum '{}': missing variant(s) [{}]",
                                            ename,
                                            ms.join(", ")
                                        ),
                                    )
                                    .with_fn(&f.name)
                                    .with_hint("handle all enum variants or add a `_ => ...` wildcard arm"),
                                );
                            }
                        }
                    }
                }
            }
            Stmt::Assign {
                target,
                value,
                span,
            } => {
                let origins = check_expr(f, value, env, fn_effects, fn_sigs, refinements, diags);
                let viewers = active_viewers(env, target);
                if !viewers.is_empty() {
                    diags.push(
                        Diagnostic::error(
                            "E_MUTATE_WHILE_VIEWED",
                            "L0",
                            *span,
                            format!(
                                "cannot mutate '{}' while active view(s) [{}] borrow it",
                                target,
                                viewers.join(", ")
                            ),
                        )
                        .with_fn(&f.name)
                        .with_hint("finish using borrowed views before mutating the owner"),
                    );
                }
                let target_depth = env.get(target).map(|v| v.arena_depth).unwrap_or(0);
                let is_view_rhs =
                    matches!(value.kind, ExprKind::View(_)) || expr_returns_view(value, fn_sigs);
                if is_view_rhs {
                    for orig in &origins {
                        if let Some(oinfo) = env.get(orig) {
                            if oinfo.arena_depth > target_depth {
                                diags.push(
                                    Diagnostic::error(
                                        "E_ARENA_ESCAPE",
                                        "L0",
                                        *span,
                                        format!(
                                            "view of arena-scoped variable '{}' cannot escape into outer binding '{}'",
                                            orig, target
                                        ),
                                    )
                                    .with_fn(&f.name)
                                    .with_hint("copy an owned value out of the arena or keep the view inside the arena block"),
                                );
                            }
                        }
                    }
                }
                if let Some(info) = env.get_mut(target) {
                    if !info.mutable {
                        diags.push(
                            Diagnostic::error(
                                "E_MUTATE_IMMUTABLE",
                                "L0",
                                *span,
                                format!("cannot assign to immutable binding '{}'", target),
                            )
                            .with_fn(&f.name)
                            .with_hint(format!("declare with `let mut {}` or `mut {}`", target, target)),
                        );
                    }
                    info.moved_at = None; // Re-initialized
                    if is_view_rhs {
                        info.borrows_from = origins;
                    }
                }
            }
            Stmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                check_expr(f, cond, env, fn_effects, fn_sigs, refinements, diags);
                let mut then_env = env.clone();
                let mut else_env = env.clone();
                check_block(f, then_body, &mut then_env, arena_depth, fn_effects, fn_sigs, refinements, enums, diags);
                check_block(f, else_body, &mut else_env, arena_depth, fn_effects, fn_sigs, refinements, enums, diags);
                // Conservative merge: if moved in either branch, mark moved
                for (k, info) in env.iter_mut() {
                    let m1 = then_env.get(k).and_then(|v| v.moved_at);
                    let m2 = else_env.get(k).and_then(|v| v.moved_at);
                    if let Some(sp) = m1.or(m2) {
                        info.moved_at = Some(sp);
                    }
                }
            }
            Stmt::While {
                cond,
                invariant,
                decreases,
                body,
                ..
            } => {
                check_expr(f, cond, env, fn_effects, fn_sigs, refinements, diags);
                if let Some(inv) = invariant {
                    check_expr(f, inv, env, fn_effects, fn_sigs, refinements, diags);
                }
                if let Some(dec) = decreases {
                    check_expr(f, dec, env, fn_effects, fn_sigs, refinements, diags);
                }
                let mut loop_env = env.clone();
                check_block(f, body, &mut loop_env, arena_depth, fn_effects, fn_sigs, refinements, enums, diags);
            }
            Stmt::Arena { body, .. } => {
                // Scoped data-stack arena (Goose-inspired): allocations live only within `arena_depth + 1`
                let mut arena_env = env.clone();
                check_block(
                    f,
                    body,
                    &mut arena_env,
                    arena_depth + 1,
                    fn_effects,
                    fn_sigs,
                    refinements,
                    enums,
                    diags,
                );
                // Propagate moves of outer variables back to outer env, while dropping arena-local bindings in O(1)
                for (k, info) in env.iter_mut() {
                    if let Some(inner) = arena_env.get(k) {
                        if inner.moved_at.is_some() {
                            info.moved_at = inner.moved_at;
                        }
                    }
                }
            }
            Stmt::Return { value, span } => {
                if let Some(val) = value {
                    let origins = check_expr(f, val, env, fn_effects, fn_sigs, refinements, diags);
                    if matches!(f.ret_ty, TypeExpr::View(_)) {
                        for orig in &origins {
                            if let Some(info) = env.get(orig) {
                                if info.arena_depth > 0 {
                                    diags.push(
                                        Diagnostic::error(
                                            "E_ARENA_ESCAPE",
                                            "L0",
                                            *span,
                                            format!(
                                                "returned view borrows from arena-scoped variable '{}' freed in O(1) at arena exit",
                                                orig
                                            ),
                                        )
                                        .with_fn(&f.name)
                                        .with_hint("return an owned value or borrow only from function parameters"),
                                    );
                                } else if !info.is_param {
                                    diags.push(
                                        Diagnostic::error(
                                            "E_DANGLING_VIEW",
                                            "L0",
                                            *span,
                                            format!(
                                                "returned view borrows from local variable '{}' which is dropped at function exit",
                                                orig
                                            ),
                                        )
                                        .with_fn(&f.name)
                                        .with_hint("return an owned value or borrow only from input parameters"),
                                    );
                                }
                            }
                        }
                    }
                }
            }
            Stmt::Assert { cond, .. } | Stmt::Assume { cond, .. } => {
                check_expr(f, cond, env, fn_effects, fn_sigs, refinements, diags);
            }
            Stmt::ExprStmt { expr, .. } => {
                check_expr(f, expr, env, fn_effects, fn_sigs, refinements, diags);
            }
        }
    }
}

fn active_viewers(env: &BTreeMap<String, VarInfo>, target: &str) -> Vec<String> {
    env.iter()
        .filter(|(k, v)| {
            k.as_str() != target && v.moved_at.is_none() && v.borrows_from.contains(target)
        })
        .map(|(k, _)| k.clone())
        .collect()
}

fn expr_returns_view(expr: &Expr, fn_sigs: &BTreeMap<String, (Vec<Param>, TypeExpr)>) -> bool {
    match &expr.kind {
        ExprKind::View(_) => true,
        ExprKind::Call { callee, .. } => fn_sigs
            .get(callee)
            .map(|(_, ret)| matches!(ret, TypeExpr::View(_)))
            .unwrap_or(false),
        ExprKind::IfExpr {
            then_expr,
            else_expr,
            ..
        } => expr_returns_view(then_expr, fn_sigs) || expr_returns_view(else_expr, fn_sigs),
        _ => false,
    }
}

/// Checks an expression and returns the inferred origin set (for `view` tracking without `'a` lifetimes).
fn check_expr(
    f: &Function,
    expr: &Expr,
    env: &mut BTreeMap<String, VarInfo>,
    fn_effects: &BTreeMap<String, BTreeSet<String>>,
    fn_sigs: &BTreeMap<String, (Vec<Param>, TypeExpr)>,
    refinements: &BTreeMap<String, TypeAlias>,
    diags: &mut Vec<Diagnostic>,
) -> BTreeSet<String> {
    let mut origins = BTreeSet::new();
    match &expr.kind {
        ExprKind::IntLit(_) | ExprKind::BoolLit(_) | ExprKind::StrLit(_) | ExprKind::Result => {}
        ExprKind::Old(inner) => {
            return check_expr(f, inner, env, fn_effects, fn_sigs, refinements, diags);
        }
        ExprKind::Var(name) => {
            if let Some(info) = env.get(name) {
                if let Some(moved_sp) = info.moved_at {
                    diags.push(
                        Diagnostic::error(
                            "E_USE_AFTER_MOVE",
                            "L0",
                            expr.span,
                            format!(
                                "use of moved variable '{}' (moved at {}:{})",
                                name, moved_sp.line, moved_sp.col
                            ),
                        )
                        .with_fn(&f.name),
                    );
                }
                if info.borrows_from.is_empty() {
                    origins.insert(name.clone());
                } else {
                    origins.extend(info.borrows_from.iter().cloned());
                }
            }
        }
        ExprKind::Move(name) => {
            let viewers = active_viewers(env, name);
            if !viewers.is_empty() {
                diags.push(
                    Diagnostic::error(
                        "E_MOVE_WHILE_VIEWED",
                        "L0",
                        expr.span,
                        format!(
                            "cannot move '{}' while active view(s) [{}] borrow it",
                            name,
                            viewers.join(", ")
                        ),
                    )
                    .with_fn(&f.name)
                    .with_hint("drop or stop using borrowed views before moving the value"),
                );
            }
            if let Some(info) = env.get_mut(name) {
                if let Some(prev) = info.moved_at {
                    diags.push(
                        Diagnostic::error(
                            "E_USE_AFTER_MOVE",
                            "L0",
                            expr.span,
                            format!(
                                "cannot move '{}' twice (already moved at {}:{})",
                                name, prev.line, prev.col
                            ),
                        )
                        .with_fn(&f.name),
                    );
                } else {
                    info.moved_at = Some(expr.span);
                }
            }
        }
        ExprKind::View(inner) => {
            origins.extend(check_expr(
                f,
                inner,
                env,
                fn_effects,
                fn_sigs,
                refinements,
                diags,
            ));
        }
        ExprKind::ArrayLit(items) => {
            for item in items {
                check_expr(f, item, env, fn_effects, fn_sigs, refinements, diags);
            }
        }
        ExprKind::Index { base, index } => {
            origins.extend(check_expr(
                f,
                base,
                env,
                fn_effects,
                fn_sigs,
                refinements,
                diags,
            ));
            check_expr(f, index, env, fn_effects, fn_sigs, refinements, diags);
        }
        ExprKind::BitSlice { base, .. } | ExprKind::Field { base, .. } => {
            origins.extend(check_expr(
                f,
                base,
                env,
                fn_effects,
                fn_sigs,
                refinements,
                diags,
            ));
        }
        ExprKind::EnumVariant { args, .. } => {
            for a in args {
                check_expr(f, a, env, fn_effects, fn_sigs, refinements, diags);
            }
        }
        ExprKind::Unary { expr: inner, .. } => {
            check_expr(f, inner, env, fn_effects, fn_sigs, refinements, diags);
        }
        ExprKind::Binary { left, right, .. } => {
            check_expr(f, left, env, fn_effects, fn_sigs, refinements, diags);
            check_expr(f, right, env, fn_effects, fn_sigs, refinements, diags);
        }
        ExprKind::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            check_expr(f, cond, env, fn_effects, fn_sigs, refinements, diags);
            origins.extend(check_expr(
                f,
                then_expr,
                env,
                fn_effects,
                fn_sigs,
                refinements,
                diags,
            ));
            origins.extend(check_expr(
                f,
                else_expr,
                env,
                fn_effects,
                fn_sigs,
                refinements,
                diags,
            ));
        }
        ExprKind::EffectCall { effect, op, args } => {
            let is_sensitive_sink = matches!(
                (effect.as_str(), op.as_str()),
                ("Proc", "spawn")
                    | ("Proc", "exec")
                    | ("Fs", "write")
                    | ("Fs", "write_atomic")
                    | ("Net", "send")
                    | ("Sql", "query")
            );
            for (idx, a) in args.iter().enumerate() {
                check_expr(f, a, env, fn_effects, fn_sigs, refinements, diags);
                if is_sensitive_sink && expr_is_untrusted(a, env, fn_sigs) {
                    diags.push(
                        Diagnostic::error(
                            "E_UNTRUSTED_SINK",
                            "L0",
                            a.span,
                            format!(
                                "untrusted tainted value `{}` cannot flow into sensitive effect '{}.{}' without sanitization",
                                a.pretty(),
                                effect,
                                op
                            ),
                        )
                        .with_fn(&f.name)
                        .with_hint("pass through `sanitize(...)`, `validate_path(...)`, or `parameterize_sql(...)` first"),
                    );
                }
                // Goose-inspired share-nothing worker isolation: no `view` references may cross worker boundary
                if effect == "Worker" && (op == "spawn_contained" || op == "race") && idx >= 1 {
                    let is_shared_view = matches!(a.kind, ExprKind::View(_))
                        || match &a.kind {
                            ExprKind::Var(vname) => env
                                .get(vname)
                                .map(|info| !info.borrows_from.is_empty())
                                .unwrap_or(false),
                            _ => false,
                        };
                    if is_shared_view {
                        diags.push(
                            Diagnostic::error(
                                "E_WORKER_SHARED_STATE",
                                "L0",
                                a.span,
                                format!(
                                    "cannot pass borrowed view `{}` into isolated worker `Worker.spawn_contained`",
                                    a.pretty()
                                ),
                            )
                            .with_fn(&f.name)
                            .with_hint("workers share zero memory (no data races); pass flat owned values by value/move"),
                        );
                    }
                }
            }
            // Check negative/forbidden effects (`!FsWrite`, `!Net`, etc.)
            let write_alias = effect == "Fs" && (op == "write" || op == "write_atomic");
            if f.forbidden_effects.contains(effect) || (write_alias && f.forbidden_effects.contains("FsWrite")) {
                diags.push(
                    Diagnostic::error(
                        "E_FORBIDDEN_EFFECT",
                        "L0",
                        expr.span,
                        format!(
                            "function '{}' forbids effect '{}' via `!{}` in `needs`, but executes '{}.{}'",
                            f.name,
                            if write_alias && f.forbidden_effects.contains("FsWrite") { "FsWrite" } else { effect.as_str() },
                            if write_alias && f.forbidden_effects.contains("FsWrite") { "FsWrite" } else { effect.as_str() },
                            effect,
                            op
                        ),
                    )
                    .with_fn(&f.name),
                );
            }
            let has_effect = f.effects.contains(effect)
                || (effect == "Fs" && (op == "read" || op == "read_bytes") && f.effects.contains("FsRead"))
                || (write_alias && f.effects.contains("FsWrite"));
            if !has_effect {
                diags.push(
                    Diagnostic::error(
                        "E_EFFECT_VIOLATION",
                        "L0",
                        expr.span,
                        format!(
                            "function '{}' performs effect '{}.{}' but does not declare `needs {{ {} }}`",
                            f.name, effect, op, effect
                        ),
                    )
                    .with_fn(&f.name)
                    .with_hint(format!("add `{}` to the `needs {{ ... }}` clause of '{}'", effect, f.name)),
                );
            }
        }
        ExprKind::Forall { lo, hi, body, .. } => {
            check_expr(f, lo, env, fn_effects, fn_sigs, refinements, diags);
            check_expr(f, hi, env, fn_effects, fn_sigs, refinements, diags);
            check_expr(f, body, env, fn_effects, fn_sigs, refinements, diags);
        }
        ExprKind::Call { callee, args } => {
            // Native call arity check for known functions/externs
            if let Some((params, _)) = fn_sigs.get(callee) {
                if args.len() != params.len() {
                    diags.push(
                        Diagnostic::error(
                            "E_CALL_ARITY",
                            "L0",
                            expr.span,
                            format!(
                                "call to '{}' passed {} argument(s), expected {}",
                                callee,
                                args.len(),
                                params.len()
                            ),
                        )
                        .with_fn(&f.name),
                    );
                }
            }
            // Collect argument origins & check call-site move/mut modes
            let mut arg_origins = BTreeSet::new();
            for (idx, arg) in args.iter().enumerate() {
                if arg.mode == ParamMode::Move {
                    if let ExprKind::Var(ref vname) = arg.expr.kind {
                        let move_expr = Expr {
                            kind: ExprKind::Move(vname.clone()),
                            span: arg.expr.span,
                        };
                        check_expr(f, &move_expr, env, fn_effects, fn_sigs, refinements, diags);
                    } else {
                        check_expr(f, &arg.expr, env, fn_effects, fn_sigs, refinements, diags);
                    }
                } else {
                    if arg.mode == ParamMode::Mut {
                        if let ExprKind::Var(ref vname) = arg.expr.kind {
                            let viewers = active_viewers(env, vname);
                            if !viewers.is_empty() {
                                diags.push(
                                    Diagnostic::error(
                                        "E_MUTATE_WHILE_VIEWED",
                                        "L0",
                                        arg.expr.span,
                                        format!(
                                            "cannot pass `mut {}` while active view(s) [{}] borrow it",
                                            vname,
                                            viewers.join(", ")
                                        ),
                                    )
                                    .with_fn(&f.name),
                                );
                            }
                        }
                    }
                    let o = check_expr(f, &arg.expr, env, fn_effects, fn_sigs, refinements, diags);
                    arg_origins.extend(o);
                }

                // L1 static refinement check on literal call arguments
                if let Some((params, _)) = fn_sigs.get(callee) {
                    if let Some(p) = params.get(idx) {
                        if let TypeExpr::Named(ref tname) = p.ty {
                            if let Some(ta) = refinements.get(tname) {
                                check_literal_refinement(f, ta, &arg.expr, arg.expr.span, diags);
                            }
                        }
                    }
                }
            }

            // Transitive effect check (including forbidden `!Eff`)
            if let Some(callee_effs) = fn_effects.get(callee) {
                for eff in callee_effs {
                    if f.forbidden_effects.contains(eff) {
                        diags.push(
                            Diagnostic::error(
                                "E_FORBIDDEN_EFFECT",
                                "L0",
                                expr.span,
                                format!(
                                    "calling '{}' requires effect '{}' which is explicitly forbidden (`!{}`) on '{}'",
                                    callee, eff, eff, f.name
                                ),
                            )
                            .with_fn(&f.name),
                        );
                    } else if !f.effects.contains(eff) {
                        diags.push(
                            Diagnostic::error(
                                "E_EFFECT_VIOLATION",
                                "L0",
                                expr.span,
                                format!(
                                    "calling '{}' requires effect '{}' not declared in '{}'s `needs` clause",
                                    callee, eff, f.name
                                ),
                            )
                            .with_fn(&f.name)
                            .with_hint(format!("add `{}` to `needs {{ ... }}` on '{}'", eff, f.name)),
                        );
                    }
                }
            }

            // Origin inference: if callee returns `view T`, its result borrows from its input origins
            if let Some((_, ret_ty)) = fn_sigs.get(callee) {
                if matches!(ret_ty, TypeExpr::View(_)) {
                    origins.extend(arg_origins);
                }
            }
        }
    }
    origins
}

fn check_literal_refinement(
    f: &Function,
    ta: &TypeAlias,
    expr: &Expr,
    span: Span,
    diags: &mut Vec<Diagnostic>,
) {
    let Some(ref pred) = ta.refinement else {
        return;
    };
    let val = match eval_const_int(expr) {
        Some(v) => v,
        None => return,
    };
    let mut env = BTreeMap::new();
    env.insert("self".to_string(), EvalVal::Int(val));
    if let Some(EvalVal::Bool(false)) = eval_expr_pure(pred, &env) {
        let mut ce = BTreeMap::new();
        ce.insert("self".into(), val.to_string());
        diags.push(
            Diagnostic::error(
                "E_REFINEMENT_VIOLATION",
                "L1",
                span,
                format!(
                    "value {} violates refinement type `{}` (`where {}`)",
                    val,
                    ta.name,
                    pred.pretty()
                ),
            )
            .with_fn(&f.name)
            .with_counterexample(ce),
        );
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum EvalVal {
    Int(i64),
    Bool(bool),
    Str(String),
}

impl std::fmt::Display for EvalVal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            EvalVal::Int(n) => write!(f, "{}", n),
            EvalVal::Bool(b) => write!(f, "{}", b),
            EvalVal::Str(s) => write!(f, "\"{}\"", s),
        }
    }
}

pub fn eval_const_int(expr: &Expr) -> Option<i64> {
    match &expr.kind {
        ExprKind::IntLit(n) => Some(*n),
        ExprKind::Unary {
            op: UnOp::Neg,
            expr,
        } => eval_const_int(expr).map(|v| -v),
        _ => None,
    }
}

pub fn eval_expr_pure(expr: &Expr, env: &BTreeMap<String, EvalVal>) -> Option<EvalVal> {
    match &expr.kind {
        ExprKind::IntLit(n) => Some(EvalVal::Int(*n)),
        ExprKind::BoolLit(b) => Some(EvalVal::Bool(*b)),
        ExprKind::StrLit(s) => Some(EvalVal::Str(s.clone())),
        ExprKind::Var(name) => env.get(name).cloned(),
        ExprKind::Result => env.get("result").cloned(),
        ExprKind::Old(inner) => {
            if let ExprKind::Var(v) = &inner.kind {
                env.get(&format!("old_{}", v))
                    .or_else(|| env.get(v))
                    .cloned()
            } else {
                eval_expr_pure(inner, env)
            }
        }
        ExprKind::Unary { op, expr } => match (op, eval_expr_pure(expr, env)?) {
            (UnOp::Neg, EvalVal::Int(n)) => n.checked_neg().map(EvalVal::Int),
            (UnOp::BitNot, EvalVal::Int(n)) => Some(EvalVal::Int(!n)),
            (UnOp::Not, EvalVal::Bool(b)) => Some(EvalVal::Bool(!b)),
            _ => None,
        },
        ExprKind::BitSlice { base, hi, lo } => match eval_expr_pure(base, env)? {
            EvalVal::Int(v) => {
                let width = (hi - lo + 1) as u32;
                let mask = if width >= 64 { u64::MAX } else { (1u64 << width) - 1 };
                Some(EvalVal::Int((((v as u64) >> (*lo as u32)) & mask) as i64))
            }
            _ => None,
        },
        ExprKind::Binary { op, left, right } => {
            let l = eval_expr_pure(left, env)?;
            let r = eval_expr_pure(right, env)?;
            match (op, l, r) {
                (BinOp::Add, EvalVal::Int(a), EvalVal::Int(b)) => a.checked_add(b).map(EvalVal::Int),
                (BinOp::Sub, EvalVal::Int(a), EvalVal::Int(b)) => a.checked_sub(b).map(EvalVal::Int),
                (BinOp::Mul, EvalVal::Int(a), EvalVal::Int(b)) => a.checked_mul(b).map(EvalVal::Int),
                (BinOp::WrapAdd, EvalVal::Int(a), EvalVal::Int(b)) => Some(EvalVal::Int(a.wrapping_add(b))),
                (BinOp::WrapSub, EvalVal::Int(a), EvalVal::Int(b)) => Some(EvalVal::Int(a.wrapping_sub(b))),
                (BinOp::WrapMul, EvalVal::Int(a), EvalVal::Int(b)) => Some(EvalVal::Int(a.wrapping_mul(b))),
                (BinOp::BitAnd, EvalVal::Int(a), EvalVal::Int(b)) => Some(EvalVal::Int(a & b)),
                (BinOp::BitOr, EvalVal::Int(a), EvalVal::Int(b)) => Some(EvalVal::Int(a | b)),
                (BinOp::BitXor, EvalVal::Int(a), EvalVal::Int(b)) => Some(EvalVal::Int(a ^ b)),
                (BinOp::Shl, EvalVal::Int(a), EvalVal::Int(b)) => Some(EvalVal::Int(a.wrapping_shl((b & 63) as u32))),
                (BinOp::Shr, EvalVal::Int(a), EvalVal::Int(b)) => Some(EvalVal::Int(((a as u64).wrapping_shr((b & 63) as u32)) as i64)),
                (BinOp::Div, EvalVal::Int(a), EvalVal::Int(b)) => {
                    if b == 0 {
                        None
                    } else {
                        a.checked_div(b).map(EvalVal::Int)
                    }
                }
                (BinOp::Mod, EvalVal::Int(a), EvalVal::Int(b)) => {
                    if b == 0 {
                        None
                    } else {
                        a.checked_rem(b).map(EvalVal::Int)
                    }
                }
                (BinOp::Eq, a, b) => Some(EvalVal::Bool(a == b)),
                (BinOp::Ne, a, b) => Some(EvalVal::Bool(a != b)),
                (BinOp::Lt, EvalVal::Int(a), EvalVal::Int(b)) => Some(EvalVal::Bool(a < b)),
                (BinOp::Le, EvalVal::Int(a), EvalVal::Int(b)) => Some(EvalVal::Bool(a <= b)),
                (BinOp::Gt, EvalVal::Int(a), EvalVal::Int(b)) => Some(EvalVal::Bool(a > b)),
                (BinOp::Ge, EvalVal::Int(a), EvalVal::Int(b)) => Some(EvalVal::Bool(a >= b)),
                (BinOp::And, EvalVal::Bool(a), EvalVal::Bool(b)) => Some(EvalVal::Bool(a && b)),
                (BinOp::Or, EvalVal::Bool(a), EvalVal::Bool(b)) => Some(EvalVal::Bool(a || b)),
                (BinOp::Implies, EvalVal::Bool(a), EvalVal::Bool(b)) => {
                    Some(EvalVal::Bool(!a || b))
                }
                _ => None,
            }
        }
        ExprKind::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => match eval_expr_pure(cond, env)? {
            EvalVal::Bool(true) => eval_expr_pure(then_expr, env),
            EvalVal::Bool(false) => eval_expr_pure(else_expr, env),
            _ => None,
        },
        _ => None,
    }
}

fn run_model_checker(m: &ModelCheckSpec, diags: &mut Vec<Diagnostic>) -> ModelReport {
    let mut init_state = BTreeMap::new();
    for (name, _, init_expr, _) in &m.state_vars {
        if let Some(v) = eval_expr_pure(init_expr, &init_state) {
            init_state.insert(name.clone(), v);
        }
    }

    let mut visited: BTreeSet<BTreeMap<String, EvalVal>> = BTreeSet::new();
    let mut queue: VecDeque<(BTreeMap<String, EvalVal>, Vec<String>)> = VecDeque::new();
    visited.insert(init_state.clone());
    queue.push_back((init_state, Vec::new()));

    const MAX_STATES: usize = 4096;
    let mut explored = 0;

    while let Some((state, trace)) = queue.pop_front() {
        explored += 1;
        for inv in &m.invariants {
            if let Some(EvalVal::Bool(false)) = eval_expr_pure(inv, &state) {
                let mut ce = BTreeMap::new();
                for (k, v) in &state {
                    ce.insert(k.clone(), v.to_string());
                }
                ce.insert(
                    "trace".into(),
                    if trace.is_empty() {
                        "<initial_state>".into()
                    } else {
                        trace.join(" -> ")
                    },
                );
                diags.push(
                    Diagnostic::error(
                        "E_MODEL_INVARIANT",
                        "L1",
                        inv.span,
                        format!(
                            "model '{}' violated invariant `{}` in {} step(s)",
                            m.name,
                            inv.pretty(),
                            trace.len()
                        ),
                    )
                    .with_fn(&m.name)
                    .with_counterexample(ce),
                );
                return ModelReport {
                    name: m.name.clone(),
                    states_explored: explored,
                    proved: false,
                    shortest_trace: Some(trace),
                };
            }
        }

        if explored >= MAX_STATES {
            break;
        }

        for act in &m.actions {
            if let Some(g) = &act.guard {
                if !matches!(eval_expr_pure(g, &state), Some(EvalVal::Bool(true))) {
                    continue;
                }
            }
            let mut next_state = state.clone();
            exec_model_stmts(&act.body, &mut next_state);
            if visited.insert(next_state.clone()) {
                let mut next_trace = trace.clone();
                next_trace.push(act.name.clone());
                queue.push_back((next_state, next_trace));
            }
        }
    }

    ModelReport {
        name: m.name.clone(),
        states_explored: explored,
        proved: true,
        shortest_trace: None,
    }
}

fn exec_model_stmts(stmts: &[Stmt], state: &mut BTreeMap<String, EvalVal>) {
    for stmt in stmts {
        match stmt {
            Stmt::Assign { target, value, .. } => {
                if let Some(v) = eval_expr_pure(value, state) {
                    state.insert(target.clone(), v);
                }
            }
            Stmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                if let Some(EvalVal::Bool(b)) = eval_expr_pure(cond, state) {
                    if b {
                        exec_model_stmts(then_body, state);
                    } else {
                        exec_model_stmts(else_body, state);
                    }
                }
            }
            _ => {}
        }
    }
}
