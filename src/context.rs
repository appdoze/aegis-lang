/// Semantic Context Slicer (`aegis context --fn <name>`).
/// Computes the minimal context window an AI coding agent needs to edit a target
/// function: its signature/contracts, referenced refinement/struct types, and
/// callee *signatures only* (omitting unrelated function bodies).
use crate::ast::*;
use crate::span::JsonValue;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone)]
pub struct ContextSlice {
    pub target_fn: String,
    pub slice_text: String,
    pub full_source_bytes: usize,
    pub slice_bytes: usize,
    pub reduction_pct: f64,
    pub referenced_types: Vec<String>,
    pub referenced_callees: Vec<String>,
    pub required_effects: Vec<String>,
}

impl ContextSlice {
    pub fn to_json(&self) -> JsonValue {
        let mut m = BTreeMap::new();
        m.insert("target_fn".into(), JsonValue::Str(self.target_fn.clone()));
        m.insert("slice_text".into(), JsonValue::Str(self.slice_text.clone()));
        m.insert("full_source_bytes".into(), JsonValue::Int(self.full_source_bytes as i64));
        m.insert("slice_bytes".into(), JsonValue::Int(self.slice_bytes as i64));
        m.insert("reduction_pct".into(), JsonValue::Float(self.reduction_pct));
        m.insert(
            "referenced_types".into(),
            JsonValue::Arr(self.referenced_types.iter().cloned().map(JsonValue::Str).collect()),
        );
        m.insert(
            "referenced_callees".into(),
            JsonValue::Arr(self.referenced_callees.iter().cloned().map(JsonValue::Str).collect()),
        );
        m.insert(
            "required_effects".into(),
            JsonValue::Arr(self.required_effects.iter().cloned().map(JsonValue::Str).collect()),
        );
        JsonValue::Obj(m)
    }
}

pub fn build_context_slice(
    prog: &Program,
    full_src: &str,
    fn_name: &str,
) -> Result<ContextSlice, String> {
    let mut target: Option<&Function> = None;
    let mut all_fns: BTreeMap<String, &Function> = BTreeMap::new();
    let mut all_externs: BTreeMap<String, &ExternFn> = BTreeMap::new();
    let mut all_types: BTreeMap<String, &TypeAlias> = BTreeMap::new();
    let mut all_structs: BTreeMap<String, &StructDef> = BTreeMap::new();

    for item in &prog.items {
        match item {
            Item::Function(f) => {
                if f.name == fn_name {
                    target = Some(f);
                }
                all_fns.insert(f.name.clone(), f);
            }
            Item::ExternFn(ef) => {
                all_externs.insert(ef.name.clone(), ef);
            }
            Item::TypeAlias(ta) => {
                all_types.insert(ta.name.clone(), ta);
            }
            Item::StructDef(sd) => {
                all_structs.insert(sd.name.clone(), sd);
            }
            _ => {}
        }
    }

    let f = target.ok_or_else(|| format!("function '{}' not found", fn_name))?;
    let mut ref_types = BTreeSet::new();
    let mut ref_callees = BTreeSet::new();

    for p in &f.params {
        collect_named_types(&p.ty, &mut ref_types);
    }
    collect_named_types(&f.ret_ty, &mut ref_types);
    collect_callees_block(&f.body, &mut ref_callees);

    let mut slice = String::new();
    slice.push_str(&format!("// Minimal Aegis Context Slice for `{}`\n", f.name));

    for tn in &ref_types {
        if let Some(ta) = all_types.get(tn) {
            if let Some(ref pred) = ta.refinement {
                slice.push_str(&format!("type {} = {} where {}\n", ta.name, ta.base, pred.pretty()));
            } else {
                slice.push_str(&format!("type {} = {}\n", ta.name, ta.base));
            }
        }
        if let Some(sd) = all_structs.get(tn) {
            slice.push_str(&format!("struct {} {{ ... }}\n", sd.name));
        }
    }

    for cn in &ref_callees {
        if cn == &f.name {
            continue;
        }
        if let Some(cf) = all_fns.get(cn) {
            slice.push_str(&format!(
                "// callee contract:\nspec {}\n",
                canonical_fn_signature(
                    &cf.name,
                    &cf.params,
                    &cf.ret_ty,
                    &cf.effects,
                    &cf.requires,
                    &cf.ensures
                )
            ));
        } else if let Some(ef) = all_externs.get(cn) {
            slice.push_str(&format!(
                "extern \"{}\" {}\n",
                ef.abi,
                canonical_fn_signature(
                    &ef.name,
                    &ef.params,
                    &ef.ret_ty,
                    &ef.effects,
                    &ef.requires,
                    &ef.ensures
                )
            ));
        }
    }

    slice.push_str(&format!(
        "\n// Target signature (tier {}):\n{}\n",
        f.tier.as_str(),
        canonical_fn_signature(
            &f.name,
            &f.params,
            &f.ret_ty,
            &f.effects,
            &f.requires,
            &f.ensures
        )
    ));

    let full_len = full_src.len().max(1);
    let slice_len = slice.len();
    let reduction = if slice_len >= full_len {
        0.0
    } else {
        ((full_len - slice_len) as f64 / full_len as f64) * 100.0
    };

    Ok(ContextSlice {
        target_fn: fn_name.to_string(),
        slice_text: slice,
        full_source_bytes: full_src.len(),
        slice_bytes: slice_len,
        reduction_pct: reduction,
        referenced_types: ref_types.into_iter().collect(),
        referenced_callees: ref_callees.into_iter().collect(),
        required_effects: f.effects.iter().cloned().collect(),
    })
}

fn collect_named_types(ty: &TypeExpr, out: &mut BTreeSet<String>) {
    match ty {
        TypeExpr::Named(n) => {
            out.insert(n.clone());
        }
        TypeExpr::View(inner)
        | TypeExpr::Slice(inner)
        | TypeExpr::MutSlice(inner)
        | TypeExpr::Untrusted(inner) => collect_named_types(inner, out),
        TypeExpr::Generic(name, args) => {
            out.insert(name.clone());
            for a in args {
                collect_named_types(a, out);
            }
        }
        _ => {}
    }
}

fn collect_callees_block(stmts: &[Stmt], out: &mut BTreeSet<String>) {
    for s in stmts {
        match s {
            Stmt::Let { value, .. }
            | Stmt::Assign { value, .. }
            | Stmt::ExprStmt { expr: value, .. } => collect_callees_expr(value, out),
            Stmt::IndexAssign { index, value, .. } => {
                collect_callees_expr(index, out);
                collect_callees_expr(value, out);
            }
            Stmt::Return { value: Some(v), .. } => collect_callees_expr(v, out),
            Stmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                collect_callees_expr(cond, out);
                collect_callees_block(then_body, out);
                collect_callees_block(else_body, out);
            }
            Stmt::Match {
                scrutinee, arms, ..
            } => {
                collect_callees_expr(scrutinee, out);
                for arm in arms {
                    collect_callees_block(&arm.body, out);
                }
            }
            Stmt::While { cond, body, .. } => {
                collect_callees_expr(cond, out);
                collect_callees_block(body, out);
            }
            Stmt::Arena { body, .. } => {
                collect_callees_block(body, out);
            }
            _ => {}
        }
    }
}

fn collect_callees_expr(e: &Expr, out: &mut BTreeSet<String>) {
    match &e.kind {
        ExprKind::Call { callee, args } => {
            if callee != "len" {
                out.insert(callee.clone());
            }
            for a in args {
                collect_callees_expr(&a.expr, out);
            }
        }
        ExprKind::Binary { left, right, .. } => {
            collect_callees_expr(left, out);
            collect_callees_expr(right, out);
        }
        ExprKind::Unary { expr, .. } | ExprKind::View(expr) | ExprKind::Old(expr) => {
            collect_callees_expr(expr, out)
        }
        ExprKind::Index { base, index } => {
            collect_callees_expr(base, out);
            collect_callees_expr(index, out);
        }
        ExprKind::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            collect_callees_expr(cond, out);
            collect_callees_expr(then_expr, out);
            collect_callees_expr(else_expr, out);
        }
        _ => {}
    }
}
