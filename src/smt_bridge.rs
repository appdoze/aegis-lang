/// Pluggable External SMT Solver Bridge (`--solver auto|builtin|z3|cvc5`).
/// Keeps Aegis's zero-dependency built-in kernel as the instant offline fast path,
/// and optionally dispatches nonlinear/quantified SMT-LIB2 obligations to `z3` or `cvc5`
/// if installed on `PATH`.
use crate::ast::{Expr, Param, TypeExpr};
use std::collections::BTreeMap;
use std::io::Write;
use std::process::{Command, Stdio};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SolverMode {
    Builtin,
    Auto,
    Z3,
    Cvc5,
}

impl SolverMode {
    pub fn parse(s: &str) -> Option<Self> {
        match s.to_ascii_lowercase().as_str() {
            "builtin" => Some(SolverMode::Builtin),
            "auto" => Some(SolverMode::Auto),
            "z3" => Some(SolverMode::Z3),
            "cvc5" => Some(SolverMode::Cvc5),
            _ => None,
        }
    }

    pub fn as_str(&self) -> &'static str {
        match self {
            SolverMode::Builtin => "builtin",
            SolverMode::Auto => "auto",
            SolverMode::Z3 => "z3",
            SolverMode::Cvc5 => "cvc5",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ExternalSmtVerdict {
    Proved { solver: String },
    Counterexample { solver: String, model: BTreeMap<String, String> },
    Unknown,
    Unavailable,
}

/// Try proving `assumptions |- goal` via an external SMT-LIB2 solver (`z3` or `cvc5`).
pub fn try_external_smt(
    mode: SolverMode,
    params: &[Param],
    assumptions_smt2: &[String],
    goal_smt2: &str,
) -> ExternalSmtVerdict {
    if mode == SolverMode::Builtin {
        return ExternalSmtVerdict::Unavailable;
    }

    let mut script = String::new();
    script.push_str("(set-option :produce-models true)\n");
    script.push_str("(set-logic ALL)\n");
    for p in params {
        match p.ty {
            TypeExpr::Bool => script.push_str(&format!("(declare-const {} Bool)\n", p.name)),
            TypeExpr::Slice(_) | TypeExpr::MutSlice(_) => {
                script.push_str(&format!("(declare-const len_{} Int)\n", p.name))
            }
            _ => script.push_str(&format!("(declare-const {} Int)\n", p.name)),
        }
    }
    for a in assumptions_smt2 {
        script.push_str(&format!("(assert {})\n", a));
    }
    script.push_str(&format!("(assert (not {}))\n", goal_smt2));
    script.push_str("(check-sat)\n(get-model)\n");

    let candidates: Vec<(&str, &[&str])> = match mode {
        SolverMode::Builtin => vec![],
        SolverMode::Z3 => vec![("z3", &["-in", "-T:2"])],
        SolverMode::Cvc5 => vec![("cvc5", &["--lang", "smt2", "--tlimit=2000"])],
        SolverMode::Auto => vec![
            ("z3", &["-in", "-T:2"]),
            ("cvc5", &["--lang", "smt2", "--tlimit=2000"]),
        ],
    };

    for (bin, args) in candidates {
        let Ok(mut child) = Command::new(bin)
            .args(args)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()
        else {
            continue;
        };
        if let Some(mut stdin) = child.stdin.take() {
            let _ = stdin.write_all(script.as_bytes());
        }
        let Ok(output) = child.wait_with_output() else {
            continue;
        };
        let stdout = String::from_utf8_lossy(&output.stdout);
        let first_line = stdout.lines().next().unwrap_or("").trim();
        if first_line == "unsat" {
            return ExternalSmtVerdict::Proved {
                solver: bin.to_string(),
            };
        } else if first_line == "sat" {
            let model = parse_simple_smt_model(&stdout);
            return ExternalSmtVerdict::Counterexample {
                solver: bin.to_string(),
                model,
            };
        } else {
            return ExternalSmtVerdict::Unknown;
        }
    }

    ExternalSmtVerdict::Unavailable
}

fn parse_simple_smt_model(stdout: &str) -> BTreeMap<String, String> {
    let mut out = BTreeMap::new();
    let lines: Vec<&str> = stdout.lines().collect();
    for (idx, line) in lines.iter().enumerate() {
        let trimmed = line.trim();
        if let Some(rest) = trimmed.strip_prefix("(define-fun ") {
            if let Some(name) = rest.split_whitespace().next() {
                if let Some(next_line) = lines.get(idx + 1) {
                    let val = next_line.trim().trim_end_matches(')').trim();
                    if !val.is_empty() {
                        out.insert(name.to_string(), val.to_string());
                    }
                }
            }
        }
    }
    out
}

/// Helper to check whether `expr` contains nonlinear or quantified constructs where
/// external SMT fallback is especially valuable.
pub fn expr_needs_advanced_smt(e: &Expr) -> bool {
    use crate::ast::{BinOp, ExprKind};
    match &e.kind {
        ExprKind::Forall { .. } => true,
        ExprKind::Binary { op, left, right } => {
            if matches!(op, BinOp::Mul | BinOp::Div | BinOp::Mod)
                && !matches!(left.kind, ExprKind::IntLit(_))
                && !matches!(right.kind, ExprKind::IntLit(_))
            {
                return true;
            }
            expr_needs_advanced_smt(left) || expr_needs_advanced_smt(right)
        }
        ExprKind::Unary { expr, .. } | ExprKind::Old(expr) | ExprKind::View(expr) => {
            expr_needs_advanced_smt(expr)
        }
        _ => false,
    }
}
