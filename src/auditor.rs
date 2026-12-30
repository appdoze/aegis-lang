/// AI Anti-Gaming Specification Mutation Auditor (`aegis audit-spec`).
/// Automatically synthesizes adversarial/mutated implementations and checks
/// whether a function's `ensures` contract rejects them. If a trivial or broken
/// mutant still passes verification, emits `E_SPEC_TOO_WEAK`.
use crate::ast::*;
use crate::checker::check_l0_l1;
use crate::span::{Diagnostic, JsonValue};
use crate::verifier::verify_l2_l3;
use std::collections::BTreeMap;

#[derive(Debug, Clone)]
pub struct SpecAuditResult {
    pub fn_name: String,
    pub mutants_tested: usize,
    pub mutants_killed: usize,
    pub surviving_mutants: Vec<String>,
    pub strength_pct: f64,
}

impl SpecAuditResult {
    pub fn to_json(&self) -> JsonValue {
        let mut m = BTreeMap::new();
        m.insert("function".into(), JsonValue::Str(self.fn_name.clone()));
        m.insert("mutants_tested".into(), JsonValue::Int(self.mutants_tested as i64));
        m.insert("mutants_killed".into(), JsonValue::Int(self.mutants_killed as i64));
        m.insert("strength_pct".into(), JsonValue::Float(self.strength_pct));
        m.insert(
            "surviving_mutants".into(),
            JsonValue::Arr(self.surviving_mutants.iter().cloned().map(JsonValue::Str).collect()),
        );
        JsonValue::Obj(m)
    }
}

pub fn audit_specs(prog: &Program) -> (Vec<SpecAuditResult>, Vec<Diagnostic>) {
    let mut results = Vec::new();
    let mut diags = Vec::new();
    let l0_l1 = check_l0_l1(prog);

    for item in &prog.items {
        let Item::Function(f) = item else { continue };
        if f.ensures.is_empty() {
            continue;
        }

        let mutants = generate_mutants(f);
        let mut killed = 0usize;
        let mut surviving = Vec::new();

        for (label, mutant_fn) in &mutants {
            let mut mutated_prog = Program { items: Vec::new() };
            for orig_item in &prog.items {
                if let Item::TypeAlias(_) = orig_item {
                    mutated_prog.items.push(orig_item.clone());
                }
            }
            mutated_prog.items.push(Item::Function(mutant_fn.clone()));
            let rep = verify_l2_l3(&mutated_prog, &l0_l1);
            let failed = rep.diagnostics.iter().any(|d| d.code == "E_POSTCONDITION_FAILED");
            if failed {
                killed += 1;
            } else {
                surviving.push(label.clone());
            }
        }

        let tested = mutants.len();
        let strength = if tested == 0 {
            100.0
        } else {
            (killed as f64 / tested as f64) * 100.0
        };

        if !surviving.is_empty() {
            let mut ce = BTreeMap::new();
            ce.insert("surviving_mutants".into(), surviving.join("; "));
            diags.push(
                Diagnostic::warning(
                    "E_SPEC_TOO_WEAK",
                    "audit-spec",
                    f.span,
                    format!(
                        "contract on '{}' allowed {} adversarial mutant(s) to pass verification (strength {:.0}%)",
                        f.name,
                        surviving.len(),
                        strength
                    ),
                )
                .with_fn(&f.name)
                .with_counterexample(ce)
                .with_hint("strengthen `ensures` so it uniquely constrains the intended behavior rather than a trivial bound or tautology"),
            );
        }

        results.push(SpecAuditResult {
            fn_name: f.name.clone(),
            mutants_tested: tested,
            mutants_killed: killed,
            surviving_mutants: surviving,
            strength_pct: strength,
        });
    }

    (results, diags)
}

fn generate_mutants(f: &Function) -> Vec<(String, Function)> {
    let mut out = Vec::new();

    // 1. Constant-return adversarial mutants (catches tautologies like `ensures { true }` or `ensures { result >= 0 }`)
    match f.ret_ty {
        TypeExpr::Int
        | TypeExpr::UInt
        | TypeExpr::FixedInt { .. }
        | TypeExpr::EndianInt { .. }
        | TypeExpr::Named(_) => {
            for c in [0i64, 1, 42] {
                let mut m = f.clone();
                m.body = vec![Stmt::Return {
                    value: Some(Expr {
                        kind: ExprKind::IntLit(c),
                        span: f.span,
                    }),
                    span: f.span,
                }];
                out.push((format!("constant_return({})", c), m));
            }
            // Also return first numeric parameter verbatim if there are >= 2 params
            if f.params.len() >= 2 {
                let p0 = &f.params[0];
                let mut m = f.clone();
                m.body = vec![Stmt::Return {
                    value: Some(Expr {
                        kind: ExprKind::Var(p0.name.clone()),
                        span: f.span,
                    }),
                    span: f.span,
                }];
                out.push((format!("always_return_param({})", p0.name), m));
            }
        }
        TypeExpr::Bool => {
            for b in [true, false] {
                let mut m = f.clone();
                m.body = vec![Stmt::Return {
                    value: Some(Expr {
                        kind: ExprKind::BoolLit(b),
                        span: f.span,
                    }),
                    span: f.span,
                }];
                out.push((format!("constant_return({})", b), m));
            }
        }
        _ => {}
    }

    // 2. Branch-swap mutant if top-level body has an `if`
    if let Some(Stmt::If {
        cond,
        then_body,
        else_body,
        span,
    }) = f.body.first()
    {
        if !else_body.is_empty() {
            let mut m = f.clone();
            m.body[0] = Stmt::If {
                cond: cond.clone(),
                then_body: else_body.clone(),
                else_body: then_body.clone(),
                span: *span,
            };
            out.push(("swap_if_else_branches".into(), m));
        }
    }

    // 3. Off-by-one return mutant (+1) for integer functions
    if matches!(f.ret_ty, TypeExpr::Int | TypeExpr::UInt) {
        if let Some(Stmt::Return {
            value: Some(v),
            span,
        }) = f.body.last()
        {
            let mut m = f.clone();
            let last_idx = m.body.len() - 1;
            m.body[last_idx] = Stmt::Return {
                value: Some(Expr {
                    kind: ExprKind::Binary {
                        op: BinOp::Add,
                        left: Box::new(v.clone()),
                        right: Box::new(Expr {
                            kind: ExprKind::IntLit(1),
                            span: *span,
                        }),
                    },
                    span: *span,
                }),
                span: *span,
            };
            out.push(("off_by_one_return(+1)".into(), m));
        }
    }

    // 4. Deep AST-level semantic mutations (relational boundaries, arithmetic ops, logical ops)
    collect_ast_mutants(f, &mut out, 8);

    out
}

fn collect_ast_mutants(f: &Function, out: &mut Vec<(String, Function)>, max_extra: usize) {
    let mut added = 0usize;
    for (si, stmt) in f.body.iter().enumerate() {
        if added >= max_extra {
            break;
        }
        match stmt {
            Stmt::If {
                cond,
                then_body,
                else_body,
                span,
            } => {
                for (label, mcond) in mutate_expr_shallow(cond) {
                    if added >= max_extra {
                        break;
                    }
                    let mut m = f.clone();
                    m.body[si] = Stmt::If {
                        cond: mcond,
                        then_body: then_body.clone(),
                        else_body: else_body.clone(),
                        span: *span,
                    };
                    out.push((format!("ast_if_cond({})", label), m));
                    added += 1;
                }
            }
            Stmt::Return {
                value: Some(v),
                span,
            } => {
                for (label, mv) in mutate_expr_shallow(v) {
                    if added >= max_extra {
                        break;
                    }
                    let mut m = f.clone();
                    m.body[si] = Stmt::Return {
                        value: Some(mv),
                        span: *span,
                    };
                    out.push((format!("ast_return({})", label), m));
                    added += 1;
                }
            }
            Stmt::Let {
                mutable,
                name,
                ty,
                value,
                span,
            } => {
                for (label, mv) in mutate_expr_shallow(value) {
                    if added >= max_extra {
                        break;
                    }
                    let mut m = f.clone();
                    m.body[si] = Stmt::Let {
                        mutable: *mutable,
                        name: name.clone(),
                        ty: ty.clone(),
                        value: mv,
                        span: *span,
                    };
                    out.push((format!("ast_let_{}({})", name, label), m));
                    added += 1;
                }
            }
            _ => {}
        }
    }
}

fn mutate_expr_shallow(e: &Expr) -> Vec<(String, Expr)> {
    let mut out = Vec::new();
    if let ExprKind::Binary { op, left, right } = &e.kind {
        let flipped = match op {
            BinOp::Lt => Some(("<_to_>=", BinOp::Ge)),
            BinOp::Le => Some(("<=_to_>", BinOp::Gt)),
            BinOp::Gt => Some((">_to_<=", BinOp::Le)),
            BinOp::Ge => Some((">=_to_<", BinOp::Lt)),
            BinOp::Eq => Some(("==_to_!=", BinOp::Ne)),
            BinOp::Ne => Some(("!=_to_==", BinOp::Eq)),
            BinOp::Add => Some(("+_to_-", BinOp::Sub)),
            BinOp::Sub => Some(("-_to_+", BinOp::Add)),
            BinOp::Mul => Some(("*_to_+", BinOp::Add)),
            BinOp::And => Some(("&&_to_||", BinOp::Or)),
            BinOp::Or => Some(("||_to_&&", BinOp::And)),
            _ => None,
        };
        if let Some((lbl, new_op)) = flipped {
            out.push((
                lbl.to_string(),
                Expr {
                    kind: ExprKind::Binary {
                        op: new_op,
                        left: left.clone(),
                        right: right.clone(),
                    },
                    span: e.span,
                },
            ));
        }
    }
    out
}
