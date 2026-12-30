/// Built-In Shrinking Property Tester (`aegis proptest`).
/// Tests `ensures` contracts (including nonlinear arithmetic and bounded `forall`)
/// across randomized inputs satisfying `requires`, and delta-shrinks any failing
/// input to a minimal concrete counterexample.
use crate::ast::*;
use crate::span::JsonValue;
use std::collections::BTreeMap;

#[derive(Debug, Clone)]
pub struct ProptestConfig {
    pub cases: usize,
    pub seed: u64,
}

impl Default for ProptestConfig {
    fn default() -> Self {
        Self {
            cases: 200,
            seed: 0xAE61_5400,
        }
    }
}

#[derive(Debug, Clone)]
pub struct ProptestResult {
    pub fn_name: String,
    pub cases_run: usize,
    pub passed: bool,
    pub failing_inputs: Option<BTreeMap<String, String>>,
    pub failure_reason: Option<String>,
    pub shrink_steps: usize,
}

impl ProptestResult {
    pub fn to_json(&self) -> JsonValue {
        let mut m = BTreeMap::new();
        m.insert("function".into(), JsonValue::Str(self.fn_name.clone()));
        m.insert("cases_run".into(), JsonValue::Int(self.cases_run as i64));
        m.insert("passed".into(), JsonValue::Bool(self.passed));
        m.insert("shrink_steps".into(), JsonValue::Int(self.shrink_steps as i64));
        if let Some(fi) = &self.failing_inputs {
            let mut im = BTreeMap::new();
            for (k, v) in fi {
                im.insert(k.clone(), JsonValue::Str(v.clone()));
            }
            m.insert("minimal_counterexample".into(), JsonValue::Obj(im));
        }
        if let Some(r) = &self.failure_reason {
            m.insert("failure_reason".into(), JsonValue::Str(r.clone()));
        }
        JsonValue::Obj(m)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum Val {
    Int(i64),
    Bool(bool),
    Arr(Vec<i64>),
    Unit,
}

impl std::fmt::Display for Val {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Val::Int(n) => write!(f, "{}", n),
            Val::Bool(b) => write!(f, "{}", b),
            Val::Arr(xs) => {
                let ps: Vec<String> = xs.iter().map(|x| x.to_string()).collect();
                write!(f, "[{}]", ps.join(", "))
            }
            Val::Unit => write!(f, "()"),
        }
    }
}

struct Rng(u64);
impl Rng {
    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
        z ^ (z >> 31)
    }

    fn gen_i64(&mut self, non_neg: bool) -> i64 {
        let bucket = self.next_u64() % 10;
        if bucket == 0 {
            return 0;
        }
        if bucket == 1 {
            return if non_neg { 1 } else { -1 };
        }
        let mag = (self.next_u64() % 128) as i64;
        if !non_neg && (self.next_u64() % 2 == 0) {
            -mag
        } else {
            mag
        }
    }
}

pub fn run_proptests(
    prog: &Program,
    fn_filter: Option<&str>,
    cfg: &ProptestConfig,
) -> Result<Vec<ProptestResult>, String> {
    let mut fns: BTreeMap<String, &Function> = BTreeMap::new();
    for item in &prog.items {
        if let Item::Function(f) = item {
            fns.insert(f.name.clone(), f);
        }
    }

    let targets: Vec<&Function> = if let Some(name) = fn_filter {
        let f = *fns
            .get(name)
            .ok_or_else(|| format!("function '{}' not found", name))?;
        vec![f]
    } else {
        fns.values()
            .copied()
            .filter(|f| !f.ensures.is_empty() && f.effects.is_empty())
            .collect()
    };

    let mut results = Vec::new();
    for f in targets {
        results.push(test_one_fn(f, &fns, cfg));
    }
    Ok(results)
}

fn test_one_fn(
    f: &Function,
    fns: &BTreeMap<String, &Function>,
    cfg: &ProptestConfig,
) -> ProptestResult {
    let mut rng = Rng(cfg.seed);
    let mut valid_cases = 0usize;
    let max_attempts = cfg.cases * 8;

    for _ in 0..max_attempts {
        if valid_cases >= cfg.cases {
            break;
        }
        let mut inputs = BTreeMap::new();
        for p in &f.params {
            let v = match &p.ty {
                TypeExpr::Bool => Val::Bool(rng.next_u64() % 2 == 1),
                TypeExpr::UInt => Val::Int(rng.gen_i64(true)),
                TypeExpr::Slice(_) | TypeExpr::MutSlice(_) => {
                    let len = (rng.next_u64() % 8) as usize;
                    let mut arr = Vec::with_capacity(len);
                    for _ in 0..len {
                        arr.push(rng.gen_i64(false));
                    }
                    Val::Arr(arr)
                }
                _ => Val::Int(rng.gen_i64(false)),
            };
            inputs.insert(p.name.clone(), v);
        }

        if !satisfies_requires(f, &inputs, fns) {
            continue;
        }
        valid_cases += 1;

        if let Err(reason) = check_case(f, &inputs, fns) {
            // Delta-shrink the failing input toward minimal values!
            let (shrunk, shrink_steps, final_reason) = shrink_inputs(f, inputs, reason, fns);
            let mut str_map = BTreeMap::new();
            for (k, v) in shrunk {
                str_map.insert(k, v.to_string());
            }
            return ProptestResult {
                fn_name: f.name.clone(),
                cases_run: valid_cases,
                passed: false,
                failing_inputs: Some(str_map),
                failure_reason: Some(final_reason),
                shrink_steps,
            };
        }
    }

    ProptestResult {
        fn_name: f.name.clone(),
        cases_run: valid_cases,
        passed: true,
        failing_inputs: None,
        failure_reason: None,
        shrink_steps: 0,
    }
}

fn shrink_inputs(
    f: &Function,
    mut best: BTreeMap<String, Val>,
    mut best_reason: String,
    fns: &BTreeMap<String, &Function>,
) -> (BTreeMap<String, Val>, usize, String) {
    let mut steps = 0usize;
    let keys: Vec<String> = best.keys().cloned().collect();
    for _round in 0..12 {
        let mut improved = false;
        for k in &keys {
            let cur = best.get(k).cloned().unwrap();
            let candidates = shrink_val(&cur);
            for cand in candidates {
                let mut trial = best.clone();
                trial.insert(k.clone(), cand);
                if satisfies_requires(f, &trial, fns) {
                    if let Err(r) = check_case(f, &trial, fns) {
                        best = trial;
                        best_reason = r;
                        steps += 1;
                        improved = true;
                        break;
                    }
                }
            }
        }
        if !improved {
            break;
        }
    }
    (best, steps, best_reason)
}

fn shrink_val(v: &Val) -> Vec<Val> {
    match v {
        Val::Int(0) => vec![],
        Val::Int(n) => {
            let mut c = vec![Val::Int(0)];
            if *n < 0 {
                c.push(Val::Int(-*n));
            }
            let half = *n / 2;
            if half != *n && half != 0 {
                c.push(Val::Int(half));
            }
            let step = if *n > 0 { *n - 1 } else { *n + 1 };
            if step != *n && step != 0 {
                c.push(Val::Int(step));
            }
            c
        }
        Val::Bool(true) => vec![Val::Bool(false)],
        Val::Bool(false) => vec![],
        Val::Arr(xs) if xs.is_empty() => vec![],
        Val::Arr(xs) => {
            let mut c = vec![Val::Arr(vec![])];
            if xs.len() > 1 {
                c.push(Val::Arr(xs[..xs.len() - 1].to_vec()));
            }
            c
        }
        Val::Unit => vec![],
    }
}

fn satisfies_requires(
    f: &Function,
    inputs: &BTreeMap<String, Val>,
    fns: &BTreeMap<String, &Function>,
) -> bool {
    for r in &f.requires {
        if eval_expr(r, inputs, inputs, fns) != Ok(Val::Bool(true)) {
            return false;
        }
    }
    true
}

fn check_case(
    f: &Function,
    inputs: &BTreeMap<String, Val>,
    fns: &BTreeMap<String, &Function>,
) -> Result<(), String> {
    let mut env = inputs.clone();
    let mut fuel = 10_000usize;
    let ret = exec_block(&f.body, &mut env, inputs, fns, &mut fuel)?.unwrap_or(Val::Unit);
    env.insert("result".into(), ret.clone());
    for ens in &f.ensures {
        match eval_expr(ens, &env, inputs, fns)? {
            Val::Bool(true) => {}
            Val::Bool(false) => {
                return Err(format!(
                    "postcondition `{}` failed (result = {})",
                    ens.pretty(),
                    ret
                ));
            }
            _ => return Err("postcondition did not evaluate to bool".into()),
        }
    }
    Ok(())
}

fn exec_block(
    stmts: &[Stmt],
    env: &mut BTreeMap<String, Val>,
    old_env: &BTreeMap<String, Val>,
    fns: &BTreeMap<String, &Function>,
    fuel: &mut usize,
) -> Result<Option<Val>, String> {
    for stmt in stmts {
        if *fuel == 0 {
            return Err("proptest fuel exhausted (possible non-termination)".into());
        }
        *fuel -= 1;
        match stmt {
            Stmt::Let { name, value, .. } => {
                let v = eval_expr(value, env, old_env, fns)?;
                env.insert(name.clone(), v);
            }
            Stmt::Assign { target, value, .. } => {
                let v = eval_expr(value, env, old_env, fns)?;
                env.insert(target.clone(), v);
            }
            Stmt::IndexAssign {
                target,
                index,
                value,
                ..
            } => {
                let idx = match eval_expr(index, env, old_env, fns)? {
                    Val::Int(i) => i,
                    _ => return Err("non-int index".into()),
                };
                let val = match eval_expr(value, env, old_env, fns)? {
                    Val::Int(v) => v,
                    _ => return Err("non-int slice elem".into()),
                };
                if let Some(Val::Arr(arr)) = env.get_mut(target) {
                    if idx < 0 || (idx as usize) >= arr.len() {
                        return Err(format!("index {} out of bounds (len {})", idx, arr.len()));
                    }
                    arr[idx as usize] = val;
                }
            }
            Stmt::Assert { cond, .. } => {
                if eval_expr(cond, env, old_env, fns)? != Val::Bool(true) {
                    return Err(format!("assertion `{}` failed", cond.pretty()));
                }
            }
            Stmt::Assume { .. } => {}
            Stmt::Return { value, .. } => {
                let v = match value {
                    Some(e) => eval_expr(e, env, old_env, fns)?,
                    None => Val::Unit,
                };
                return Ok(Some(v));
            }
            Stmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                if eval_expr(cond, env, old_env, fns)? == Val::Bool(true) {
                    if let Some(r) = exec_block(then_body, env, old_env, fns, fuel)? {
                        return Ok(Some(r));
                    }
                } else if let Some(r) = exec_block(else_body, env, old_env, fns, fuel)? {
                    return Ok(Some(r));
                }
            }
            Stmt::While { cond, body, .. } => {
                while eval_expr(cond, env, old_env, fns)? == Val::Bool(true) {
                    if *fuel == 0 {
                        return Err("loop exceeded proptest fuel".into());
                    }
                    *fuel -= 1;
                    if let Some(r) = exec_block(body, env, old_env, fns, fuel)? {
                        return Ok(Some(r));
                    }
                }
            }
            Stmt::Arena { body, .. } => {
                let outer_keys: Vec<String> = env.keys().cloned().collect();
                let mut inner = env.clone();
                let ret = exec_block(body, &mut inner, old_env, fns, fuel)?;
                for k in outer_keys {
                    if let Some(v) = inner.get(&k) {
                        env.insert(k, v.clone());
                    }
                }
                if let Some(r) = ret {
                    return Ok(Some(r));
                }
            }
            Stmt::ExprStmt { expr, .. } => {
                let _ = eval_expr(expr, env, old_env, fns)?;
            }
            Stmt::Match { .. } => {}
        }
    }
    Ok(None)
}

fn eval_expr(
    e: &Expr,
    env: &BTreeMap<String, Val>,
    old_env: &BTreeMap<String, Val>,
    fns: &BTreeMap<String, &Function>,
) -> Result<Val, String> {
    match &e.kind {
        ExprKind::IntLit(n) => Ok(Val::Int(*n)),
        ExprKind::BoolLit(b) => Ok(Val::Bool(*b)),
        ExprKind::Var(v) | ExprKind::Move(v) => env
            .get(v)
            .cloned()
            .ok_or_else(|| format!("undefined var '{}'", v)),
        ExprKind::Result => env
            .get("result")
            .cloned()
            .ok_or_else(|| "result undefined".into()),
        ExprKind::Old(inner) => eval_expr(inner, old_env, old_env, fns),
        ExprKind::View(inner) => eval_expr(inner, env, old_env, fns),
        ExprKind::Index { base, index } => {
            let b = eval_expr(base, env, old_env, fns)?;
            let i = eval_expr(index, env, old_env, fns)?;
            match (b, i) {
                (Val::Arr(xs), Val::Int(idx)) => {
                    if idx < 0 || (idx as usize) >= xs.len() {
                        Err(format!("index {} out of bounds (len {})", idx, xs.len()))
                    } else {
                        Ok(Val::Int(xs[idx as usize]))
                    }
                }
                _ => Err("invalid index".into()),
            }
        }
        ExprKind::Forall { var, lo, hi, body } => {
            let Val::Int(l) = eval_expr(lo, env, old_env, fns)? else {
                return Err("forall lo must be int".into());
            };
            let Val::Int(h) = eval_expr(hi, env, old_env, fns)? else {
                return Err("forall hi must be int".into());
            };
            let mut inner = env.clone();
            let capped_hi = h.min(l.saturating_add(128));
            for i in l..capped_hi {
                inner.insert(var.clone(), Val::Int(i));
                if eval_expr(body, &inner, old_env, fns)? != Val::Bool(true) {
                    return Ok(Val::Bool(false));
                }
            }
            Ok(Val::Bool(true))
        }
        ExprKind::Unary { op, expr } => match (op, eval_expr(expr, env, old_env, fns)?) {
            (UnOp::Neg, Val::Int(n)) => n
                .checked_neg()
                .map(Val::Int)
                .ok_or_else(|| "negation overflow".into()),
            (UnOp::Not, Val::Bool(b)) => Ok(Val::Bool(!b)),
            (UnOp::BitNot, Val::Int(n)) => Ok(Val::Int(!n)),
            _ => Err("invalid unary op".into()),
        },
        ExprKind::Binary { op, left, right } => {
            let l = eval_expr(left, env, old_env, fns)?;
            let r = eval_expr(right, env, old_env, fns)?;
            match (op, l, r) {
                (BinOp::Add, Val::Int(a), Val::Int(b)) => a
                    .checked_add(b)
                    .map(Val::Int)
                    .ok_or_else(|| "addition overflow".into()),
                (BinOp::Sub, Val::Int(a), Val::Int(b)) => a
                    .checked_sub(b)
                    .map(Val::Int)
                    .ok_or_else(|| "subtraction overflow".into()),
                (BinOp::Mul, Val::Int(a), Val::Int(b)) => a
                    .checked_mul(b)
                    .map(Val::Int)
                    .ok_or_else(|| "multiplication overflow".into()),
                (BinOp::WrapAdd, Val::Int(a), Val::Int(b)) => Ok(Val::Int(a.wrapping_add(b))),
                (BinOp::WrapSub, Val::Int(a), Val::Int(b)) => Ok(Val::Int(a.wrapping_sub(b))),
                (BinOp::WrapMul, Val::Int(a), Val::Int(b)) => Ok(Val::Int(a.wrapping_mul(b))),
                (BinOp::Div, Val::Int(a), Val::Int(b)) => {
                    if b == 0 {
                        Err("division by zero".into())
                    } else {
                        a.checked_div(b)
                            .map(Val::Int)
                            .ok_or_else(|| "division overflow".into())
                    }
                }
                (BinOp::Mod, Val::Int(a), Val::Int(b)) => {
                    if b == 0 {
                        Err("modulo by zero".into())
                    } else {
                        a.checked_rem(b)
                            .map(Val::Int)
                            .ok_or_else(|| "modulo overflow".into())
                    }
                }
                (BinOp::BitAnd, Val::Int(a), Val::Int(b)) => Ok(Val::Int(a & b)),
                (BinOp::BitOr, Val::Int(a), Val::Int(b)) => Ok(Val::Int(a | b)),
                (BinOp::BitXor, Val::Int(a), Val::Int(b)) => Ok(Val::Int(a ^ b)),
                (BinOp::Eq, a, b) => Ok(Val::Bool(a == b)),
                (BinOp::Ne, a, b) => Ok(Val::Bool(a != b)),
                (BinOp::Lt, Val::Int(a), Val::Int(b)) => Ok(Val::Bool(a < b)),
                (BinOp::Le, Val::Int(a), Val::Int(b)) => Ok(Val::Bool(a <= b)),
                (BinOp::Gt, Val::Int(a), Val::Int(b)) => Ok(Val::Bool(a > b)),
                (BinOp::Ge, Val::Int(a), Val::Int(b)) => Ok(Val::Bool(a >= b)),
                (BinOp::And, Val::Bool(a), Val::Bool(b)) => Ok(Val::Bool(a && b)),
                (BinOp::Or, Val::Bool(a), Val::Bool(b)) => Ok(Val::Bool(a || b)),
                (BinOp::Implies, Val::Bool(a), Val::Bool(b)) => Ok(Val::Bool(!a || b)),
                _ => Err("type mismatch in binary op".into()),
            }
        }
        ExprKind::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            if eval_expr(cond, env, old_env, fns)? == Val::Bool(true) {
                eval_expr(then_expr, env, old_env, fns)
            } else {
                eval_expr(else_expr, env, old_env, fns)
            }
        }
        ExprKind::Call { callee, args } => {
            if callee == "len" && args.len() == 1 {
                return match eval_expr(&args[0].expr, env, old_env, fns)? {
                    Val::Arr(xs) => Ok(Val::Int(xs.len() as i64)),
                    _ => Err("len expects slice".into()),
                };
            }
            let f = *fns
                .get(callee)
                .ok_or_else(|| format!("unknown fn '{}'", callee))?;
            let mut child = BTreeMap::new();
            for (p, a) in f.params.iter().zip(args.iter()) {
                child.insert(p.name.clone(), eval_expr(&a.expr, env, old_env, fns)?);
            }
            let mut fuel = 2000usize;
            let child_old = child.clone();
            Ok(exec_block(&f.body, &mut child, &child_old, fns, &mut fuel)?
                .unwrap_or(Val::Unit))
        }
        _ => Ok(Val::Unit),
    }
}
