/// Native Compiler-as-an-Agent-Oracle MCP Server (`aegis mcp`).
/// Speaks JSON-RPC 2.0 over stdio so AI coding agents can call `aegis_check`,
/// `aegis_context`, `aegis_audit_spec`, and `aegis_sim` directly as tools.
use crate::proptest::ProptestConfig;
use crate::sim::SimConfig;
use crate::smt_bridge::SolverMode;
use crate::span::{parse_json, JsonValue};
use crate::{
    run_audit_source, run_build_source, run_check_source_with_solver, run_context_source,
    run_proptest_source, run_sim_source, run_synth_invariants_source,
};
use std::collections::BTreeMap;
use std::io::{self, BufRead, Write};

pub fn run_mcp_stdio() -> io::Result<()> {
    let stdin = io::stdin();
    let mut stdout = io::stdout();
    for line in stdin.lock().lines() {
        let line = line?;
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        let resp = handle_mcp_request(trimmed);
        writeln!(stdout, "{}", resp.to_string_compact())?;
        stdout.flush()?;
    }
    Ok(())
}

pub fn handle_mcp_request(raw: &str) -> JsonValue {
    let req = match parse_json(raw) {
        Ok(JsonValue::Obj(map)) => map,
        Ok(_) => return rpc_error(JsonValue::Null, -32600, "request must be a JSON object"),
        Err(e) => return rpc_error(JsonValue::Null, -32700, &format!("parse error: {}", e)),
    };

    let id = req.get("id").cloned().unwrap_or(JsonValue::Null);
    let method = match req.get("method") {
        Some(JsonValue::Str(m)) => m.as_str(),
        _ => return rpc_error(id, -32600, "missing method"),
    };

    match method {
        "initialize" => {
            let mut caps = BTreeMap::new();
            caps.insert("tools".into(), JsonValue::Obj(BTreeMap::new()));
            let mut info = BTreeMap::new();
            info.insert("name".into(), JsonValue::Str("aegis-oracle".into()));
            info.insert("version".into(), JsonValue::Str("0.4.0".into()));
            let mut res = BTreeMap::new();
            res.insert("protocolVersion".into(), JsonValue::Str("2024-11-05".into()));
            res.insert("capabilities".into(), JsonValue::Obj(caps));
            res.insert("serverInfo".into(), JsonValue::Obj(info));
            rpc_ok(id, JsonValue::Obj(res))
        }
        "tools/list" => {
            let tools = vec![
                tool_def(
                    "aegis_check",
                    "Run L0-L3 verification (origins, effects, refinements, model checking, SMT contracts, proof kernel) and return structured diagnostics + trust receipt.",
                ),
                tool_def(
                    "aegis_context",
                    "Extract a minimal semantic context slice (types, effects, callee contracts) for a single target function to minimize LLM token usage.",
                ),
                tool_def(
                    "aegis_audit_spec",
                    "Run deep AST specification mutation auditing to detect weak or tautological contracts (E_SPEC_TOO_WEAK).",
                ),
                tool_def(
                    "aegis_proptest",
                    "Run shrinking property-based fuzz testing against requires/ensures contracts (including nonlinear math & forall) and return minimal counterexamples.",
                ),
                tool_def(
                    "aegis_sim",
                    "Run deterministic effect simulation with fault injection and seed-reproducible failure traces.",
                ),
                tool_def(
                    "aegis_synth_invariant",
                    "Automatically synthesize Hoare loop invariants for while loops (counter/bounds patterns).",
                ),
                tool_def(
                    "aegis_build",
                    "Verify and emit zero-copy Rust code, trust receipt, and optional SMT2 obligations.",
                ),
            ];
            let mut res = BTreeMap::new();
            res.insert("tools".into(), JsonValue::Arr(tools));
            rpc_ok(id, JsonValue::Obj(res))
        }
        "tools/call" => {
            let Some(JsonValue::Obj(params)) = req.get("params") else {
                return rpc_error(id, -32602, "missing params object");
            };
            let tool_name = match params.get("name") {
                Some(JsonValue::Str(s)) => s.as_str(),
                _ => return rpc_error(id, -32602, "missing tool name"),
            };
            let args = match params.get("arguments") {
                Some(JsonValue::Obj(m)) => m,
                _ => return rpc_error(id, -32602, "missing arguments object"),
            };
            let result = dispatch_tool(tool_name, args);
            let mut text_block = BTreeMap::new();
            text_block.insert("type".into(), JsonValue::Str("text".into()));
            text_block.insert("text".into(), JsonValue::Str(result.to_string_pretty()));
            let mut res = BTreeMap::new();
            res.insert("content".into(), JsonValue::Arr(vec![JsonValue::Obj(text_block)]));
            rpc_ok(id, JsonValue::Obj(res))
        }
        other => rpc_error(id, -32601, &format!("method '{}' not found", other)),
    }
}

fn dispatch_tool(name: &str, args: &BTreeMap<String, JsonValue>) -> JsonValue {
    let source = match args.get("source") {
        Some(JsonValue::Str(s)) => s.as_str(),
        _ => return error_obj("missing required string argument 'source'"),
    };
    match name {
        "aegis_check" => {
            let spec_src = match args.get("spec_source") {
                Some(JsonValue::Str(s)) => Some(s.as_str()),
                _ => None,
            };
            let impl_only = matches!(args.get("impl_only"), Some(JsonValue::Bool(true)));
            let solver = match args.get("solver") {
                Some(JsonValue::Str(s)) => SolverMode::parse(s).unwrap_or(SolverMode::Builtin),
                _ => SolverMode::Builtin,
            };
            run_check_source_with_solver(source, spec_src, impl_only, solver).to_json()
        }
        "aegis_proptest" => {
            let fn_filter = match args.get("fn_name") {
                Some(JsonValue::Str(s)) => Some(s.as_str()),
                _ => None,
            };
            let mut cfg = ProptestConfig::default();
            if let Some(JsonValue::Int(n)) = args.get("cases") {
                cfg.cases = (*n).max(1) as usize;
            }
            match run_proptest_source(source, fn_filter, &cfg) {
                Ok(res) => JsonValue::Arr(res.iter().map(|r| r.to_json()).collect()),
                Err(e) => error_obj(&e),
            }
        }
        "aegis_context" => {
            let fn_name = match args.get("fn_name") {
                Some(JsonValue::Str(s)) => s.as_str(),
                _ => return error_obj("missing required string argument 'fn_name'"),
            };
            match run_context_source(source, fn_name) {
                Ok(slice) => slice.to_json(),
                Err(e) => error_obj(&e),
            }
        }
        "aegis_audit_spec" => match run_audit_source(source) {
            Ok((results, diags)) => {
                let mut m = BTreeMap::new();
                m.insert(
                    "results".into(),
                    JsonValue::Arr(results.iter().map(|r| r.to_json()).collect()),
                );
                m.insert(
                    "diagnostics".into(),
                    JsonValue::Arr(diags.iter().map(|d| d.to_json()).collect()),
                );
                JsonValue::Obj(m)
            }
            Err(d) => d.to_json(),
        },
        "aegis_sim" => {
            let fn_name = match args.get("fn_name") {
                Some(JsonValue::Str(s)) => s.as_str(),
                _ => return error_obj("missing required string argument 'fn_name'"),
            };
            let mut cfg = SimConfig::default();
            if let Some(JsonValue::Int(s)) = args.get("seeds") {
                cfg.seeds = (*s).max(1) as u64;
            }
            if let Some(JsonValue::Float(p)) = args.get("fault_drop") {
                cfg.fault_drop_rate = *p;
            }
            match run_sim_source(source, fn_name, &cfg) {
                Ok(out) => out.to_json(),
                Err(e) => error_obj(&e),
            }
        }
        "aegis_synth_invariant" => match run_synth_invariants_source(source) {
            Ok(invs) => {
                let mut arr = Vec::new();
                for (fn_name, line, inv) in invs {
                    let mut im = BTreeMap::new();
                    im.insert("function".into(), JsonValue::Str(fn_name));
                    im.insert("line".into(), JsonValue::Int(line as i64));
                    im.insert("invariant".into(), JsonValue::Str(inv));
                    arr.push(JsonValue::Obj(im));
                }
                let mut m = BTreeMap::new();
                m.insert("invariants".into(), JsonValue::Arr(arr));
                JsonValue::Obj(m)
            }
            Err(d) => d.to_json(),
        },
        "aegis_build" => {
            let spec_src = match args.get("spec_source") {
                Some(JsonValue::Str(s)) => Some(s.as_str()),
                _ => None,
            };
            let impl_only = matches!(args.get("impl_only"), Some(JsonValue::Bool(true)));
            match run_build_source(source, spec_src, impl_only) {
                Ok((rust_code, receipt, _smt)) => {
                    let mut m = BTreeMap::new();
                    m.insert("ok".into(), JsonValue::Bool(true));
                    m.insert("rust_code".into(), JsonValue::Str(rust_code));
                    m.insert("trust_receipt".into(), receipt.to_json());
                    JsonValue::Obj(m)
                }
                Err(outcome) => outcome.to_json(),
            }
        }
        other => error_obj(&format!("unknown tool '{}'", other)),
    }
}

fn tool_def(name: &str, desc: &str) -> JsonValue {
    let mut m = BTreeMap::new();
    m.insert("name".into(), JsonValue::Str(name.into()));
    m.insert("description".into(), JsonValue::Str(desc.into()));
    JsonValue::Obj(m)
}

fn error_obj(msg: &str) -> JsonValue {
    let mut m = BTreeMap::new();
    m.insert("error".into(), JsonValue::Str(msg.into()));
    JsonValue::Obj(m)
}

fn rpc_ok(id: JsonValue, result: JsonValue) -> JsonValue {
    let mut m = BTreeMap::new();
    m.insert("jsonrpc".into(), JsonValue::Str("2.0".into()));
    m.insert("id".into(), id);
    m.insert("result".into(), result);
    JsonValue::Obj(m)
}

fn rpc_error(id: JsonValue, code: i64, message: &str) -> JsonValue {
    let mut err = BTreeMap::new();
    err.insert("code".into(), JsonValue::Int(code));
    err.insert("message".into(), JsonValue::Str(message.into()));
    let mut m = BTreeMap::new();
    m.insert("jsonrpc".into(), JsonValue::Str("2.0".into()));
    m.insert("id".into(), id);
    m.insert("error".into(), JsonValue::Obj(err));
    JsonValue::Obj(m)
}
