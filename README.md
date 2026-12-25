# Aegis — An AI-Native Verified Systems Programming Language

[![CI](https://github.com/appdoze/aegis-lang/actions/workflows/ci.yml/badge.svg)](https://github.com/appdoze/aegis-lang/actions/workflows/ci.yml)
[![Zero Dependencies](https://img.shields.io/badge/dependencies-0%20external%20crates-brightgreen)](#)
[![License](https://img.shields.io/badge/license-MIT%20%2F%20Apache--2.0-orange)](LICENSE)

**Aegis** is a next-generation, AI-native systems programming language and verification toolchain designed for an era where AI coding agents write the majority of software and humans own **intent, specifications, capability boundaries, and trust receipts**.

Aegis fuses the strongest architectural ideas from **Blood** and **Rattle** while preserving **Rust/LLVM's** production speed and ecosystem—wrapped in brand-new **anti-gaming AI guardrails** and a **Compiler-as-an-Agent-Oracle (MCP)** interface.

---

## Why Aegis? (Rust vs. Blood vs. Rattle vs. Aegis)

| Dimension | Rust | Blood | Rattle | **Aegis** |
| :--- | :--- | :--- | :--- | :--- |
| **Memory Safety** | Ownership + `'a` lifetimes | Origin inference (`view T`), no `'a` | Ownership + linear types | **Origin inference (`view T`), no `'a` lifetimes** |
| **Side Effects** | Implicit | Typed `needs { ... }` | Implicit | **Typed `needs { ... }` + Deterministic Fault Sim** |
| **Verification** | Types + unit tests | Refinements + model checker | End-to-end AnTT proofs | **4-Level Graduated Ladder (L0 → L3) + Tiny Kernel** |
| **Anti-AI-Gaming** | None | None | Manual review of specs | **Locked `--impl-only` specs + `E_SPEC_TOO_WEAK` mutation audit** |
| **Agent Interface** | Human stderr text | Fast incremental CLI | Agent skill files | **Native MCP Oracle (`aegis mcp`), JSON counterexamples, `aegis context`** |
| **Backend & Ecosystem** | LLVM + `crates.io` | Dev + LLVM + WASM | x86-64 Linux only | **Rust/LLVM lowering + proven bounds elision + `extern "rust"` seams** |
| **Bootstrap Cost** | Heavy | Moderate | 4–6 hrs / 32 GiB RAM | **Zero external crates · builds offline in ~4 seconds** |

---

## Core Features

### 1. 4-Level Graduated Verification Ladder
Instead of forcing formal proofs for throwaway glue code *or* leaving critical kernels with only unit tests, every function opts into the rigor it needs:

- **L0 — Origin & Effect Safety (Default):** GC-free memory safety with compile-time origin inference (`view T`, no `'a` annotations), explicit call-site `mut` / `move`, and transitive typed effects (`needs { Net, Clock, Rng, Fs }`).
- **L1 — Refinements & Built-in Model Checking:** `type Month = i64 where self >= 1 && self <= 12` checked statically on literals and propagated to the verifier, plus a built-in BFS state-space `model` checker that prints the **shortest counterexample trace** when an invariant breaks.
- **L2 — Symbolic Contract Verifier (`#[contract]`):** Verifies `requires`, `ensures`, division-by-zero, and array bounds using a built-in difference-logic/Bellman-Ford solver, emits **minimal concrete counterexamples** on failure, elides proven runtime bounds checks, and exports `.smt2` obligations for external Z3/CVC5 cross-checking.
- **L3 — Tiny Audited Proof Kernel (`#[verified]`, `#[verified_binary]`):** An independent, minimal proof-term checker (`src/kernel.rs`, ~350 LOC) re-validates every obligation from scratch and emits a SHA-256-signed **`trust.json` Trust Receipt**.

### 2. Anti-Gaming AI Guardrails
- **Cryptographically Locked Specs (`--spec ... --impl-only`):** Humans or a Spec-Auditor Agent own `.spec.ag`. Coder agents running in `--impl-only` mode are hard-blocked from weakening `requires`/`ensures` (`E_SPEC_CONTRACT_TAMPERED`), escalating `needs` capabilities (`E_SPEC_EFFECT_ESCALATION`), or smuggling `assume` axioms (`E_AXIOM_FORBIDDEN`).
- **Spec Mutation Auditing (`aegis audit-spec`):** Automatically synthesizes adversarial mutants (`constant_return(0/1/42)`, swapped branches, off-by-one returns) and checks whether the contract kills them—flagging hollow/tautological specs with `E_SPEC_TOO_WEAK`.

### 3. Built-In Deterministic Effect Simulation (`aegis sim`)
Because all non-determinism (`Clock`, `Rng`, `Net`, `Fs`) flows through typed effects, any concurrent or distributed Aegis function can execute inside a **deterministic discrete-event simulator** with configurable packet drops and clock skew—producing exact 1-seed replays (`--seed 0xae615002`) whenever an assertion fails.

### 4. Compiler-as-an-Agent-Oracle (`aegis context` & `aegis mcp`)
- **`aegis context <file> --fn <name>`** extracts the minimal semantic slice (types, effects, and callee signatures only), cutting LLM prompt size by 70–85%+.
- **`aegis mcp`** runs a native **Model Context Protocol (JSON-RPC 2.0 over stdio)** server exposing `aegis_check`, `aegis_context`, `aegis_audit_spec`, and `aegis_sim` directly to coding agents.

### 5. Zero-Overhead Rust/LLVM Lowering (`aegis build`)
Lowers verified Aegis code to clean, compilable Rust:
- Automatically synthesizes minimal Rust `'a` lifetimes from lifetime-free `view T`.
- Emits bounds-check-elided `/* AEGIS PROVEN IN-BOUNDS */ unsafe { *buf.get_unchecked(...) }` **only** on sites backed by L2/L3 proof certificates.
- Preserves contracted `extern "rust"` FFI seams and logs every seam transparently in `trust.json`.

---

## Quick Start

Requires only a standard Rust toolchain (`rustc` + `cargo`). Zero crates are downloaded.

```bash
git clone https://github.com/appdoze/aegis-lang.git
cd aegis-lang

# Run the full integration test suite (10 tests, ~0.01s)
cargo test
```

### Try the Showcase Examples

```bash
# 1. Verify safe_math.ag against its locked specification (--impl-only)
cargo run --quiet -- check examples/safe_math.ag --spec examples/safe_math.spec.ag --impl-only

# 2. Emit structured JSON diagnostics + SHA-256 signed Trust Receipt
cargo run --quiet -- check examples/safe_math.ag --spec examples/safe_math.spec.ag --impl-only --json

# 3. Audit contracts for hollow/weak AI-generated specs (catches E_SPEC_TOO_WEAK)
cargo run --quiet -- audit-spec examples/weak_spec.ag

# 4. Slice minimal LLM context for editing a single function (~85% byte reduction)
cargo run --quiet -- context examples/safe_math.ag --fn clamp

# 5. Run deterministic effect simulation with 25% packet-drop fault injection
cargo run --quiet -- sim examples/consensus_sim.ag --fn run_round --seeds 25 --fault-drop 0.25

# 6. Watch deterministic failure capture + exact seed replay
cargo run --quiet -- sim examples/consensus_sim.ag --fn fragile_round --seeds 20 --fault-drop 0.35

# 7. Lower verified Aegis to native Rust + trust.json + SMT-LIB2 obligations
cargo run --quiet -- build examples/safe_math.ag --spec examples/safe_math.spec.ag --impl-only --out target/aegis_out --emit-smt
rustc --crate-type lib target/aegis_out/generated.rs -o target/aegis_out/libaegis_gen.rlib
```

---

## Example Code

### Locked Specification (`examples/safe_math.spec.ag`)
```aegis
#[verified]
spec fn clamp(x: i64, lo: i64, hi: i64) -> i64
    requires { lo <= hi }
    ensures  { result >= lo && result <= hi }
    ensures  { (x < lo ==> result == lo) && (x > hi ==> result == hi) }

#[verified_binary]
spec fn safe_at(buf: [i64], idx: i64) -> i64
    requires { idx >= 0 && idx < len(buf) }

spec fn longer(x: str, y: str) -> view str
```

### Implementation (`examples/safe_math.ag`)
```aegis
type Month = i64 where self >= 1 && self <= 12

#[verified_binary]
fn safe_at(buf: [i64], idx: i64) -> i64
    requires { idx >= 0 && idx < len(buf) }
{
    return buf[idx] // Bounds check proved & elided at compile time
}

// No 'a lifetime annotations needed: origin inference checks safety statically
fn longer(x: str, y: str) -> view str {
    if len(x) >= len(y) { return view x } else { return view y }
}

// Built-in BFS state-space model checking
model Airlock {
    state { inner: bool = false, outer: bool = false }
    action open_inner when { !outer } { inner = true }
    action close_inner { inner = false }
    action open_outer when { !inner } { outer = true }
    action close_outer { outer = false }
    invariant { !(inner && outer) }
}
```

---

## Repository Structure

```text
aegis/
├── src/
│   ├── ast.rs         # Canonical AST & content-addressed semantic hashing
│   ├── lexer.rs       # Span-accurate tokenizer
│   ├── parser.rs      # Recursive-descent & Pratt parser
│   ├── checker.rs     # L0 origin/effect checker, L1 refinements & BFS model checker
│   ├── verifier.rs    # L2 symbolic executor, spec-lock enforcer, SMT-LIB2 exporter
│   ├── kernel.rs      # L3 tiny independent proof-term kernel + trust.json receipt
│   ├── auditor.rs     # Anti-gaming spec mutation auditor (E_SPEC_TOO_WEAK)
│   ├── sim.rs         # Deterministic effect simulator with fault injection
│   ├── codegen.rs     # Zero-overhead Rust/LLVM lowering with elided bounds checks
│   ├── context.rs     # Semantic context slicer for LLM token reduction
│   ├── mcp.rs         # Native JSON-RPC 2.0 MCP server (`aegis mcp`)
│   ├── hash.rs        # Pure-Rust SHA-256
│   └── span.rs        # Spans, structured diagnostics, zero-dep JSON codec
├── examples/          # Showcase .ag and .spec.ag programs
├── tests/             # End-to-end integration test suite
├── docs/
│   ├── ARCHITECTURE.md    # Full system architecture & trust-boundary design
│   ├── LANGUAGE_GUIDE.md  # Syntax, types, effects, contracts, and model checking
│   └── AGENT_WORKFLOW.md  # Operating Aegis with AI coding agents & MCP
├── AGENTS.md          # Built-in AI coding agent skill/instructions for this repo
└── .github/workflows/ci.yml
```

---

## Documentation

- [Architecture Specification](docs/ARCHITECTURE.md)
- [Language Guide](docs/LANGUAGE_GUIDE.md)
- [AI Agent & MCP Workflow Guide](docs/AGENT_WORKFLOW.md)
- [Agent Skill Instructions (`AGENTS.md`)](AGENTS.md)
- [Contributing Guide](CONTRIBUTING.md)

---

## Roadmap

- **v0.1 (Current Prototype):** Zero-dependency parser, L0 origin & typed-effect checker, L1 refinements & BFS model checker, L2 symbolic/difference-logic contract verifier, L3 tiny proof kernel & `trust.json`, `--impl-only` spec-lock, `audit-spec`, `context`, deterministic `sim`, Rust/LLVM lowering, and `aegis mcp`.
- **v0.2:** Generics, algebraic enums/pattern matching, loop-invariant induction, and optional Z3/CVC5 backend bridge for nonlinear arithmetic & bitvectors.
- **v0.3:** Persistent content-addressed semantic proof cache (`~/.aegis/proof_cache`), multi-file modules, and automatic Cargo crate seam generator for `extern "rust"`.
- **v0.4:** Translation validation / verified x86-64 & WASM-core kernel emitter for `#[verified_binary]` functions.

## License

Dual-licensed under either **MIT** or **Apache-2.0** at your option. See [LICENSE](LICENSE).
