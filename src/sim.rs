/// Built-in Deterministic Effect Simulation Runtime (`aegis sim`).
/// Because all non-determinism (Clock, Rng, Net, Fs) is routed through Blood-style
/// typed effects, any Aegis function can run deterministically under fault injection
/// with 1-seed exact replay.
use crate::ast::*;
use crate::span::JsonValue;
use std::collections::BTreeMap;

#[derive(Debug, Clone)]
pub struct SimConfig {
    pub seeds: u64,
    pub start_seed: u64,
    pub fault_drop_rate: f64,
    pub clock_skew_max: i64,
    pub max_steps: usize,
}

impl Default for SimConfig {
    fn default() -> Self {
        Self {
            seeds: 20,
            start_seed: 0xAE61_5000,
            fault_drop_rate: 0.15,
            clock_skew_max: 25,
            max_steps: 10_000,
        }
    }
}

#[derive(Debug, Clone)]
pub struct SimOutcome {
    pub fn_name: String,
    pub seeds_run: u64,
    pub passed: bool,
    pub failing_seed: Option<u64>,
    pub failure_reason: Option<String>,
    pub trace: Vec<String>,
    pub final_return: Option<String>,
}

impl SimOutcome {
    pub fn to_json(&self) -> JsonValue {
        let mut m = BTreeMap::new();
        m.insert("function".into(), JsonValue::Str(self.fn_name.clone()));
        m.insert("seeds_run".into(), JsonValue::Int(self.seeds_run as i64));
        m.insert("passed".into(), JsonValue::Bool(self.passed));
        if let Some(s) = self.failing_seed {
            m.insert("failing_seed".into(), JsonValue::Str(format!("0x{:x}", s)));
            m.insert(
                "replay_cmd".into(),
                JsonValue::Str(format!("aegis sim <file> --fn {} --seed 0x{:x}", self.fn_name, s)),
            );
        }
        if let Some(r) = &self.failure_reason {
            m.insert("failure_reason".into(), JsonValue::Str(r.clone()));
        }
        if let Some(ret) = &self.final_return {
            m.insert("return_value".into(), JsonValue::Str(ret.clone()));
        }
        m.insert(
            "trace".into(),
            JsonValue::Arr(self.trace.iter().cloned().map(JsonValue::Str).collect()),
        );
        JsonValue::Obj(m)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum SimVal {
    Int(i64),
    Bool(bool),
    Str(String),
    Arr(Vec<SimVal>),
    Variant(String, String, Vec<SimVal>),
    Unit,
}

impl std::fmt::Display for SimVal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            SimVal::Int(n) => write!(f, "{}", n),
            SimVal::Bool(b) => write!(f, "{}", b),
            SimVal::Str(s) => write!(f, "\"{}\"", s),
            SimVal::Arr(xs) => {
                let parts: Vec<String> = xs.iter().map(|x| x.to_string()).collect();
                write!(f, "[{}]", parts.join(", "))
            }
            SimVal::Variant(e, v, args) => {
                if args.is_empty() {
                    write!(f, "{}::{}", e, v)
                } else {
                    let parts: Vec<String> = args.iter().map(|x| x.to_string()).collect();
                    write!(f, "{}::{}({})", e, v, parts.join(", "))
                }
            }
            SimVal::Unit => write!(f, "()"),
        }
    }
}

struct SplitMix64(u64);
impl SplitMix64 {
    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
        z ^ (z >> 31)
    }

    fn next_f64(&mut self) -> f64 {
        (self.next_u64() >> 11) as f64 / ((1u64 << 53) as f64)
    }
}

struct SimRuntime<'a> {
    fns: BTreeMap<String, &'a Function>,
    rng: SplitMix64,
    clock_ms: i64,
    fs: BTreeMap<String, SimVal>,
    trace: Vec<String>,
    fault_drop_rate: f64,
    clock_skew_max: i64,
    steps: usize,
    max_steps: usize,
}

pub fn run_simulation(prog: &Program, fn_name: &str, cfg: &SimConfig) -> Result<SimOutcome, String> {
    let mut fns = BTreeMap::new();
    for item in &prog.items {
        if let Item::Function(f) = item {
            fns.insert(f.name.clone(), f);
        }
    }
    let target = fns
        .get(fn_name)
        .copied()
        .ok_or_else(|| format!("function '{}' not found", fn_name))?;

    let mut last_trace = Vec::new();
    let mut last_ret = None;

    for offset in 0..cfg.seeds {
        let seed = cfg.start_seed.wrapping_add(offset);
        let mut rt = SimRuntime {
            fns: fns.clone(),
            rng: SplitMix64(seed),
            clock_ms: 1000,
            fs: BTreeMap::new(),
            trace: Vec::new(),
            fault_drop_rate: cfg.fault_drop_rate,
            clock_skew_max: cfg.clock_skew_max,
            steps: 0,
            max_steps: cfg.max_steps,
        };

        let mut env = BTreeMap::new();
        for p in &target.params {
            let val = match p.ty {
                TypeExpr::Bool => SimVal::Bool(rt.rng.next_u64() % 2 == 1),
                TypeExpr::Int | TypeExpr::UInt | TypeExpr::Named(_) => {
                    SimVal::Int((rt.rng.next_u64() % 16) as i64)
                }
                TypeExpr::Str => SimVal::Str("sim_input".into()),
                _ => SimVal::Int(0),
            };
            env.insert(p.name.clone(), val);
        }

        match rt.exec_fn(target, env) {
            Ok(v) => {
                last_trace = rt.trace;
                last_ret = Some(v.to_string());
            }
            Err(reason) => {
                return Ok(SimOutcome {
                    fn_name: fn_name.to_string(),
                    seeds_run: offset + 1,
                    passed: false,
                    failing_seed: Some(seed),
                    failure_reason: Some(reason),
                    trace: rt.trace,
                    final_return: None,
                });
            }
        }
    }

    Ok(SimOutcome {
        fn_name: fn_name.to_string(),
        seeds_run: cfg.seeds,
        passed: true,
        failing_seed: None,
        failure_reason: None,
        trace: last_trace,
        final_return: last_ret,
    })
}

impl<'a> SimRuntime<'a> {
    fn exec_fn(
        &mut self,
        f: &Function,
        mut env: BTreeMap<String, SimVal>,
    ) -> Result<SimVal, String> {
        let res = self.exec_block(&f.body, &mut env)?;
        Ok(res.unwrap_or(SimVal::Unit))
    }

    fn exec_block(
        &mut self,
        stmts: &[Stmt],
        env: &mut BTreeMap<String, SimVal>,
    ) -> Result<Option<SimVal>, String> {
        for stmt in stmts {
            self.steps += 1;
            if self.steps > self.max_steps {
                return Err(format!("simulation step limit ({}) exceeded", self.max_steps));
            }
            match stmt {
                Stmt::Let { name, value, .. } => {
                    let v = self.eval_expr(value, env)?;
                    env.insert(name.clone(), v);
                }
                Stmt::Assign { target, value, .. } => {
                    let v = self.eval_expr(value, env)?;
                    env.insert(target.clone(), v);
                }
                Stmt::IndexAssign {
                    target,
                    index,
                    value,
                    ..
                } => {
                    let idx_v = self.eval_expr(index, env)?;
                    let val_v = self.eval_expr(value, env)?;
                    let SimVal::Int(idx) = idx_v else {
                        return Err("slice index must be integer".into());
                    };
                    if let Some(SimVal::Arr(xs)) = env.get_mut(target) {
                        if idx < 0 || (idx as usize) >= xs.len() {
                            return Err(format!("index {} out of bounds (len {})", idx, xs.len()));
                        }
                        xs[idx as usize] = val_v;
                    } else {
                        return Err(format!("'{}' is not an indexable slice", target));
                    }
                }
                Stmt::Match {
                    scrutinee, arms, ..
                } => {
                    let sv = self.eval_expr(scrutinee, env)?;
                    for arm in arms {
                        let matched = match (&arm.pattern, &sv) {
                            (Pattern::Wildcard, _) => true,
                            (Pattern::IntLit(n), SimVal::Int(v)) => *n == *v,
                            (Pattern::BoolLit(b), SimVal::Bool(v)) => *b == *v,
                            (Pattern::Variant { variant, bindings, .. }, SimVal::Variant(_, vv, args)) => {
                                if variant == vv {
                                    for (b, a) in bindings.iter().zip(args.iter()) {
                                        env.insert(b.clone(), a.clone());
                                    }
                                    true
                                } else {
                                    false
                                }
                            }
                            _ => false,
                        };
                        if matched {
                            if let Some(r) = self.exec_block(&arm.body, env)? {
                                return Ok(Some(r));
                            }
                            break;
                        }
                    }
                }
                Stmt::Assert { cond, span } => {
                    let v = self.eval_expr(cond, env)?;
                    if v != SimVal::Bool(true) {
                        return Err(format!(
                            "assertion failed at {}:{}: `{}` evaluated to {}",
                            span.line,
                            span.col,
                            cond.pretty(),
                            v
                        ));
                    }
                }
                Stmt::Assume { .. } => {}
                Stmt::Return { value, .. } => {
                    let v = match value {
                        Some(e) => self.eval_expr(e, env)?,
                        None => SimVal::Unit,
                    };
                    return Ok(Some(v));
                }
                Stmt::If {
                    cond,
                    then_body,
                    else_body,
                    ..
                } => {
                    let c = self.eval_expr(cond, env)?;
                    if c == SimVal::Bool(true) {
                        if let Some(r) = self.exec_block(then_body, env)? {
                            return Ok(Some(r));
                        }
                    } else if let Some(r) = self.exec_block(else_body, env)? {
                        return Ok(Some(r));
                    }
                }
                Stmt::While { cond, body, .. } => {
                    while self.eval_expr(cond, env)? == SimVal::Bool(true) {
                        self.steps += 1;
                        if self.steps > self.max_steps {
                            return Err("loop exceeded simulation step budget".into());
                        }
                        if let Some(r) = self.exec_block(body, env)? {
                            return Ok(Some(r));
                        }
                    }
                }
                Stmt::Arena { body, .. } => {
                    // O(1) scoped arena: inner bindings are dropped on exit, outer mutations persist
                    let outer_keys: Vec<String> = env.keys().cloned().collect();
                    let mut inner_env = env.clone();
                    let ret = self.exec_block(body, &mut inner_env)?;
                    for k in outer_keys {
                        if let Some(v) = inner_env.get(&k) {
                            env.insert(k, v.clone());
                        }
                    }
                    if let Some(r) = ret {
                        return Ok(Some(r));
                    }
                }
                Stmt::ExprStmt { expr, .. } => {
                    let _ = self.eval_expr(expr, env)?;
                }
            }
        }
        Ok(None)
    }

    fn eval_expr(&mut self, expr: &Expr, env: &BTreeMap<String, SimVal>) -> Result<SimVal, String> {
        match &expr.kind {
            ExprKind::IntLit(n) => Ok(SimVal::Int(*n)),
            ExprKind::BoolLit(b) => Ok(SimVal::Bool(*b)),
            ExprKind::StrLit(s) => Ok(SimVal::Str(s.clone())),
            ExprKind::Var(name) | ExprKind::Move(name) => env
                .get(name)
                .cloned()
                .ok_or_else(|| format!("undefined variable '{}'", name)),
            ExprKind::View(inner) | ExprKind::Old(inner) => self.eval_expr(inner, env),
            ExprKind::ArrayLit(items) => {
                let mut out = Vec::new();
                for it in items {
                    out.push(self.eval_expr(it, env)?);
                }
                Ok(SimVal::Arr(out))
            }
            ExprKind::Index { base, index } => {
                let b = self.eval_expr(base, env)?;
                let i = self.eval_expr(index, env)?;
                match (b, i) {
                    (SimVal::Arr(xs), SimVal::Int(idx)) => {
                        if idx < 0 || (idx as usize) >= xs.len() {
                            Err(format!("index {} out of bounds (len {})", idx, xs.len()))
                        } else {
                            Ok(xs[idx as usize].clone())
                        }
                    }
                    _ => Err("invalid index operation".into()),
                }
            }
            ExprKind::Unary { op, expr } => {
                let v = self.eval_expr(expr, env)?;
                match (op, v) {
                    (UnOp::Neg, SimVal::Int(n)) => Ok(SimVal::Int(-n)),
                    (UnOp::Not, SimVal::Bool(b)) => Ok(SimVal::Bool(!b)),
                    (UnOp::BitNot, SimVal::Int(n)) => Ok(SimVal::Int(!n)),
                    _ => Err("invalid unary operand".into()),
                }
            }
            ExprKind::BitSlice { base, hi, lo } => {
                let SimVal::Int(v) = self.eval_expr(base, env)? else {
                    return Err("bit-slice expects integer".into());
                };
                let width = hi.saturating_sub(*lo) + 1;
                let mask = if width >= 64 {
                    u64::MAX
                } else {
                    (1u64 << width) - 1
                };
                let extracted = ((v as u64) >> (*lo as u32)) & mask;
                Ok(SimVal::Int(extracted as i64))
            }
            ExprKind::EnumVariant {
                enum_name,
                variant,
                args,
            } => {
                let mut evals = Vec::new();
                for a in args {
                    evals.push(self.eval_expr(a, env)?);
                }
                Ok(SimVal::Variant(enum_name.clone(), variant.clone(), evals))
            }
            ExprKind::Binary { op, left, right } => {
                let l = self.eval_expr(left, env)?;
                let r = self.eval_expr(right, env)?;
                match (op, l, r) {
                    (BinOp::Add, SimVal::Int(a), SimVal::Int(b)) => Ok(SimVal::Int(a + b)),
                    (BinOp::Sub, SimVal::Int(a), SimVal::Int(b)) => Ok(SimVal::Int(a - b)),
                    (BinOp::Mul, SimVal::Int(a), SimVal::Int(b)) => Ok(SimVal::Int(a * b)),
                    (BinOp::WrapAdd, SimVal::Int(a), SimVal::Int(b)) => {
                        Ok(SimVal::Int(a.wrapping_add(b)))
                    }
                    (BinOp::WrapSub, SimVal::Int(a), SimVal::Int(b)) => {
                        Ok(SimVal::Int(a.wrapping_sub(b)))
                    }
                    (BinOp::WrapMul, SimVal::Int(a), SimVal::Int(b)) => {
                        Ok(SimVal::Int(a.wrapping_mul(b)))
                    }
                    (BinOp::BitAnd, SimVal::Int(a), SimVal::Int(b)) => Ok(SimVal::Int(a & b)),
                    (BinOp::BitOr, SimVal::Int(a), SimVal::Int(b)) => Ok(SimVal::Int(a | b)),
                    (BinOp::BitXor, SimVal::Int(a), SimVal::Int(b)) => Ok(SimVal::Int(a ^ b)),
                    (BinOp::Shl, SimVal::Int(a), SimVal::Int(b)) => {
                        Ok(SimVal::Int(a.wrapping_shl((b & 63) as u32)))
                    }
                    (BinOp::Shr, SimVal::Int(a), SimVal::Int(b)) => {
                        Ok(SimVal::Int(((a as u64).wrapping_shr((b & 63) as u32)) as i64))
                    }
                    (BinOp::Div, SimVal::Int(a), SimVal::Int(b)) => {
                        if b == 0 {
                            Err("division by zero".into())
                        } else {
                            Ok(SimVal::Int(a / b))
                        }
                    }
                    (BinOp::Mod, SimVal::Int(a), SimVal::Int(b)) => {
                        if b == 0 {
                            Err("modulo by zero".into())
                        } else {
                            Ok(SimVal::Int(a % b))
                        }
                    }
                    (BinOp::Eq, a, b) => Ok(SimVal::Bool(a == b)),
                    (BinOp::Ne, a, b) => Ok(SimVal::Bool(a != b)),
                    (BinOp::Lt, SimVal::Int(a), SimVal::Int(b)) => Ok(SimVal::Bool(a < b)),
                    (BinOp::Le, SimVal::Int(a), SimVal::Int(b)) => Ok(SimVal::Bool(a <= b)),
                    (BinOp::Gt, SimVal::Int(a), SimVal::Int(b)) => Ok(SimVal::Bool(a > b)),
                    (BinOp::Ge, SimVal::Int(a), SimVal::Int(b)) => Ok(SimVal::Bool(a >= b)),
                    (BinOp::And, SimVal::Bool(a), SimVal::Bool(b)) => Ok(SimVal::Bool(a && b)),
                    (BinOp::Or, SimVal::Bool(a), SimVal::Bool(b)) => Ok(SimVal::Bool(a || b)),
                    (BinOp::Implies, SimVal::Bool(a), SimVal::Bool(b)) => {
                        Ok(SimVal::Bool(!a || b))
                    }
                    _ => Err("type mismatch in binary expression".into()),
                }
            }
            ExprKind::IfExpr {
                cond,
                then_expr,
                else_expr,
            } => {
                if self.eval_expr(cond, env)? == SimVal::Bool(true) {
                    self.eval_expr(then_expr, env)
                } else {
                    self.eval_expr(else_expr, env)
                }
            }
            ExprKind::EffectCall { effect, op, args } => {
                // Blood/Goose structured concurrency race: run two isolated workers deterministically
                if effect == "Worker" && op == "race" && args.len() >= 2 {
                    let f1 = match &args[0].kind {
                        ExprKind::Var(n) | ExprKind::StrLit(n) => n.clone(),
                        _ => return Err("Worker.race expects function names".into()),
                    };
                    let f2 = match &args[1].kind {
                        ExprKind::Var(n) | ExprKind::StrLit(n) => n.clone(),
                        _ => return Err("Worker.race expects function names".into()),
                    };
                    // Deterministic coin flip on which worker wins the race first
                    let order = if self.rng.next_u64() % 2 == 0 {
                        (f1, f2)
                    } else {
                        (f2, f1)
                    };
                    let first_ok = self.spawn_contained_worker(&order.0, &[])?;
                    if first_ok == SimVal::Bool(true) {
                        self.trace.push(format!("Worker.race -> winner={}", order.0));
                        return Ok(SimVal::Bool(true));
                    }
                    let second_ok = self.spawn_contained_worker(&order.1, &[])?;
                    if second_ok == SimVal::Bool(true) {
                        self.trace.push(format!("Worker.race -> winner={}", order.1));
                        return Ok(SimVal::Bool(true));
                    }
                    self.trace.push("Worker.race -> BOTH_FAILED".into());
                    return Ok(SimVal::Bool(false));
                }
                // Goose-inspired share-nothing isolated worker with contained fault recovery
                if effect == "Worker" && op == "spawn_contained" {
                    let Some(first) = args.first() else {
                        return Err("Worker.spawn_contained requires a target function name".into());
                    };
                    let worker_name = match &first.kind {
                        ExprKind::Var(n) | ExprKind::StrLit(n) => n.clone(),
                        _ => {
                            return Err(
                                "first argument to Worker.spawn_contained must be a function name"
                                    .into(),
                            )
                        }
                    };
                    let mut pass_args = Vec::new();
                    for a in &args[1..] {
                        pass_args.push(self.eval_expr(a, env)?);
                    }
                    return self.spawn_contained_worker(&worker_name, &pass_args);
                }
                let mut eval_args = Vec::new();
                for a in args {
                    eval_args.push(self.eval_expr(a, env)?);
                }
                self.dispatch_effect(effect, op, &eval_args)
            }
            ExprKind::Call { callee, args } => {
                if callee == "len" && args.len() == 1 {
                    return match self.eval_expr(&args[0].expr, env)? {
                        SimVal::Arr(xs) => Ok(SimVal::Int(xs.len() as i64)),
                        SimVal::Str(s) => Ok(SimVal::Int(s.len() as i64)),
                        _ => Err("len() expects slice or str".into()),
                    };
                }
                let f = *self
                    .fns
                    .get(callee)
                    .ok_or_else(|| format!("unknown function '{}'", callee))?;
                let mut child_env = BTreeMap::new();
                for (p, a) in f.params.iter().zip(args.iter()) {
                    let v = self.eval_expr(&a.expr, env)?;
                    child_env.insert(p.name.clone(), v);
                }
                self.exec_fn(f, child_env)
            }
            _ => Ok(SimVal::Unit),
        }
    }

    fn spawn_contained_worker(
        &mut self,
        worker_name: &str,
        args: &[SimVal],
    ) -> Result<SimVal, String> {
        let f = *self
            .fns
            .get(worker_name)
            .ok_or_else(|| format!("unknown worker function '{}'", worker_name))?;
        let child_seed = self.rng.next_u64();
        let mut child_rt = SimRuntime {
            fns: self.fns.clone(),
            rng: SplitMix64(child_seed),
            clock_ms: self.clock_ms,
            fs: BTreeMap::new(), // Strictly isolated memory/FS (zero shared mutable state)
            trace: Vec::new(),
            fault_drop_rate: self.fault_drop_rate,
            clock_skew_max: self.clock_skew_max,
            steps: 0,
            max_steps: self.max_steps,
        };
        let mut child_env = BTreeMap::new();
        for (p, val) in f.params.iter().zip(args.iter()) {
            child_env.insert(p.name.clone(), val.clone());
        }
        match child_rt.exec_fn(f, child_env) {
            Ok(_) => {
                self.trace.push(format!(
                    "Worker.spawn_contained({}) -> OK (seed=0x{:x})",
                    worker_name, child_seed
                ));
                Ok(SimVal::Bool(true))
            }
            Err(why) => {
                self.trace.push(format!(
                    "Worker.spawn_contained({}) -> CONTAINED_FAIL(\"{}\")",
                    worker_name, why
                ));
                Ok(SimVal::Bool(false))
            }
        }
    }

    fn dispatch_effect(
        &mut self,
        effect: &str,
        op: &str,
        args: &[SimVal],
    ) -> Result<SimVal, String> {
        match (effect, op) {
            ("Clock", "now") => {
                let skew = if self.clock_skew_max > 0 {
                    (self.rng.next_u64() % (self.clock_skew_max as u64 + 1)) as i64
                } else {
                    0
                };
                self.clock_ms += 1 + skew;
                self.trace.push(format!("Clock.now() -> {}ms", self.clock_ms));
                Ok(SimVal::Int(self.clock_ms))
            }
            ("Clock", "sleep") => {
                let delta = match args.first() {
                    Some(SimVal::Int(n)) => *n,
                    _ => 1,
                };
                self.clock_ms += delta;
                self.trace
                    .push(format!("Clock.sleep({}) -> {}ms", delta, self.clock_ms));
                Ok(SimVal::Unit)
            }
            ("Rng", "next") => {
                let bound = match args.first() {
                    Some(SimVal::Int(n)) if *n > 0 => *n as u64,
                    _ => 100,
                };
                let val = (self.rng.next_u64() % bound) as i64;
                self.trace.push(format!("Rng.next({}) -> {}", bound, val));
                Ok(SimVal::Int(val))
            }
            ("Net", "send") => {
                let dropped = self.rng.next_f64() < self.fault_drop_rate;
                let target = args
                    .first()
                    .map(|v| v.to_string())
                    .unwrap_or_else(|| "peer".into());
                self.trace.push(format!(
                    "Net.send({}) -> {}",
                    target,
                    if dropped { "DROPPED" } else { "DELIVERED" }
                ));
                Ok(SimVal::Bool(!dropped))
            }
            ("Fs", "write") => {
                if let (Some(SimVal::Str(k)), Some(v)) = (args.first(), args.get(1)) {
                    self.fs.insert(k.clone(), v.clone());
                    self.trace.push(format!("Fs.write(\"{}\", {})", k, v));
                }
                Ok(SimVal::Bool(true))
            }
            ("Fs", "read") => {
                if let Some(SimVal::Str(k)) = args.first() {
                    let v = self.fs.get(k).cloned().unwrap_or(SimVal::Int(0));
                    self.trace.push(format!("Fs.read(\"{}\") -> {}", k, v));
                    return Ok(v);
                }
                Ok(SimVal::Int(0))
            }
            _ => Err(format!("unsupported simulated effect {}.{}", effect, op)),
        }
    }
}
