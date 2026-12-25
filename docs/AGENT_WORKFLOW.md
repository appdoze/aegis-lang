# AI Agent & MCP Workflow Guide

Aegis is built from the ground up for **two-role AI engineering**:
1. **Human / Spec-Auditor Agent** writes and locks `.spec.ag` contracts and audits contract strength (`aegis audit-spec`).
2. **Coder Agent** implements `.ag` bodies under `--impl-only` lock using structured JSON diagnostics, semantic context slices, deterministic simulation, and the MCP oracle.

---

## Recommended Agent Loop

```text
1. Author .spec.ag        -> Define signatures, `needs` effects, `requires`, `ensures`
2. aegis audit-spec       -> Confirm contracts kill adversarial mutants (no E_SPEC_TOO_WEAK)
3. aegis context --fn X   -> Give Coder Agent only the minimal semantic slice (~85% fewer tokens)
4. Coder Agent writes X   -> Runs `aegis check --spec ... --impl-only --json`
5. Fix counterexamples    -> Exact failing inputs / shortest model traces / failing sim seeds
6. aegis build --emit-smt -> Emit verified Rust/LLVM code + signed `trust.json` receipt
```

---

## Running Aegis as an MCP Server (`aegis mcp`)

Aegis speaks **JSON-RPC 2.0 over stdio** implementing the Model Context Protocol (`initialize`, `tools/list`, `tools/call`).

### Example MCP Server Config
```json
{
  "mcpServers": {
    "aegis": {
      "command": "cargo",
      "args": ["run", "--quiet", "--manifest-path", "/path/to/aegis/Cargo.toml", "--", "mcp"]
    }
  }
}
```

### Exposed MCP Tools
| Tool | Arguments | Purpose |
| :--- | :--- | :--- |
| `aegis_check` | `source`, optional `spec_source`, optional `impl_only` | Full L0–L3 check + JSON diagnostics + signed `trust.json` |
| `aegis_context` | `source`, `fn_name` | Extract minimal semantic context slice & token savings |
| `aegis_audit_spec` | `source` | Mutation-audit specs to detect weak/tautological contracts |
| `aegis_sim` | `source`, `fn_name`, optional `seeds`, `fault_drop` | Deterministic fault-injection simulation with replay seeds |

### Sample JSON-RPC Session
```json
{"jsonrpc":"2.0","id":1,"method":"initialize"}
{"jsonrpc":"2.0","id":2,"method":"tools/list"}
{"jsonrpc":"2.0","id":3,"method":"tools/call","params":{"name":"aegis_check","arguments":{"source":"fn ok(x: i64) -> i64 requires { x >= 0 } ensures { result >= 0 } { return x }"}}}
```

---

## Interpreting `trust.json`

Every verified build emits a signed `trust.json` receipt that CI or human reviewers can gate merges on:
- `all_verified: true` — zero L0–L3 errors and all kernel certificates valid
- `impl_only_locked: true` — coder agent verified against locked `.spec.ag`
- `axioms_used: 0` — zero `assume` shortcuts
- `elided_bounds_checks` — count of runtime array bounds checks proven unnecessary
- `capabilities` — exact union of side effects (`Net`, `Fs`, `Clock`, `Rng`) used anywhere in the module
- `extern_seams` — explicit list of all FFI boundaries into Rust/C
- `receipt_signature_sha256` — tamper-evident digest binding program hash, verification verdict, axiom count, and bounds elision count
