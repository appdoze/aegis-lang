# Aegis — An AI-Native Verified Systems Programming Language

[![CI](https://github.com/appdoze/aegis-lang/actions/workflows/ci.yml/badge.svg)](https://github.com/appdoze/aegis-lang/actions/workflows/ci.yml)
[![Zero Dependencies](https://img.shields.io/badge/dependencies-0%20external%20crates-brightgreen)](#)
[![License](https://img.shields.io/badge/license-MIT%20%2F%20Apache--2.0-orange)](LICENSE)

**Aegis** is a next-generation, AI-native systems programming language and verification toolchain designed for an era where AI coding agents write the majority of software and humans own **intent, specifications, capability boundaries, and trust receipts**.

Aegis fuses the strongest architectural ideas from **Blood**, **Rattle**, and **Goose** while preserving **Rust/LLVM's** production speed and ecosystem—wrapped in brand-new **anti-gaming AI guardrails** and a **Compiler-as-an-Agent-Oracle (MCP)** interface.

> **Current Status (`v0.4.0` — Limitation-Crushing Verification Upgrade):** Working end-to-end compiler, verifier, offline `QF_BV`/Linear-MBA/`forall` proof kernel, loop termination (`decreases`) & `#[checked_overflow]` proofs, pluggable `--solver z3|cvc5|auto` bridge, deep AST mutation auditor, built-in shrinking `proptest`, `aegis.toml` manifest + Cargo seam generator, CSIR-to-Rust lowering validation, real `Clock`/`Fs`/`Rng`/`Net`/`Proc`/`Worker` OS lowering, and MCP server (**0 external crates**, builds offline in ~3s, **26/26 integration tests passing**). Not production-ready yet—see [**Current Status & Strengths**](docs/STATUS_AND_STRENGTHS.md) and [**Limitations & Trust Boundaries**](docs/LIMITATIONS.md).

### Where Aegis Shines Today
- **Zero-`unsafe` speed on complex loops:** Proven **1.44×–1.52× faster than idiomatic Safe Rust** (up to **18.3 GB/s**) on 2-pointer array kernels (`symmetric_pair_diff`), with `9/9` bounds checks proven elided (`--bce-lines`).
- **Catches real logic & off-by-one bugs at compile time:** Hoare-logic loop invariants catch subtle inductive bugs (like even-length boundary errors) and off-by-one indexing (`E_CHECKFREE_VIOLATION`) with concrete counterexamples.
- **Stops AI reward-hacking:** `--impl-only` locks `.spec.ag` against tampering/axioms/effect escalation, and `audit-spec` flags hollow contracts (`E_SPEC_TOO_WEAK`).
- **No `'a` lifetime friction:** Origin-inferred `view T` catches dangling/mutated views statically and auto-synthesizes Rust `'a` lifetimes during lowering.
- **Deterministic fault simulation & model checking:** Typed `needs` effects enable 1-seed reproducible network/worker fault replays (`aegis sim`) and built-in BFS protocol proofs (`Airlock`, `CircuitBreaker`).
- **Built for AI context windows:** `aegis context` cuts prompt size by **85%–97%** (`4867 -> 152 bytes` on `AegisStream`), and `aegis mcp` serves structured compiler tools over JSON-RPC 2.0.

---

## Why Aegis? (Rust vs. Blood vs. Rattle vs. Goose vs. Aegis)

| Dimension | Rust | Blood | Rattle | Goose | **Aegis** |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **Memory Safety** | Ownership + `'a` lifetimes | Origin inference (`view T`), no `'a` | Ownership + linear types | Zero-heap data stacks, no `'a` | **Origin inference (`view T`) + opt-in O(1) `arena` scopes** |
| **Bounds Checks** | Runtime unless LLVM elides | Loop-elided SIMD | Proof-erased | `checkfree fn` + `--bce-lines` | **`#[checkfree]` + `--bce-lines` + L2/L3 proof elision** |
| **Concurrency** | Shared mem + Send/Sync | Structured scopes | Single-threaded preview | Share-nothing `spawn_contained` | **Typed `needs` + isolated `Worker.spawn_contained` + Deterministic Sim** |
| **Verification** | Types + unit tests | Refinements + model checker | End-to-end AnTT proofs | Bounds + loader check | **4-Level Graduated Ladder (L0 → L3) + Tiny Kernel (`trust.json`)** |
| **Anti-AI-Gaming** | None | None | Manual spec review | None | **Locked `--impl-only` specs + `E_SPEC_TOO_WEAK` mutation audit** |
| **Agent Interface** | Human stderr text | Fast incremental CLI | Agent skill files | Single-file C + TinyCC | **Native MCP Oracle (`aegis mcp`), JSON counterexamples, `aegis context`** |
| **Bootstrap Cost** | Heavy | Moderate | 4–6 hrs / 32 GiB RAM | C++ compiler + C backend | **Zero external crates · builds offline in ~4 seconds** |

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

### 6. Goose-Inspired Performance & Isolation Guarantees (`v0.2`)
- **`#[checkfree]` + `--bce-lines`:** Any function marked `#[checkfree]` fails compilation (`E_CHECKFREE_VIOLATION`) if *any* runtime bounds or division check survives proof elision. `--bce-lines` (and JSON/MCP output) reports every `ELIDED` vs. `RETAINED` site line-by-line.
- **Opt-In O(1) Scoped Arenas (`arena scratch { ... }`):** Real bump-pointer `AegisArena` with compile-time escape prevention (`E_ARENA_ESCAPE`) and O(1) bulk teardown.
- **Share-Nothing Contained Workers (`Worker.spawn_contained`):** Isolated actors with zero shared mutable state (`E_WORKER_SHARED_STATE` rejects passing borrowed `view`s). Worker crashes/assertions are safely contained and returned to the supervisor in both `aegis sim` and lowered Rust (`catch_unwind`).

### 7. Binary Systems, Offline `QF_BV` Bitvector Kernel & Taint Security (New in `v0.3.0`)
- **Bit-Exact Binary Types & Zero-Copy Layouts:** Fixed-width integers (`u8`..`i32`), explicit endianness (`u16le`/`u16be`/`u32le`/`u32be`/`u64le`/`u64be`), floats (`f32`/`f64`), portable SIMD (`u8x16`/`u8x32`/`i64x4`), hex/binary literals (`0xFF`, `0b1010`), bitwise (`&`, `|`, `^`, `~`, `<<`, `>>`), wrapping (`+%`, `-%`, `*%`), bit-slicing (`insn[31..24]`), mutable slices (`mut [T]` + `buf[i] = v`), and `#[layout_binary]` structs that auto-generate bounds-verified zero-copy `load_verified(buf, off)` readers.
- **Offline `QF_BV` Bitvector & Linear-MBA Proof Kernel (`src/kernel.rs`):** Proves known-bits bounds (`0 <= (b & 0xFF) <= 255`, `0 <= insn[31..24] <= 255`) for zero-bounds-check S-box/opcode indexing, multi-variable interval arithmetic, and exact 1–3 variable Linear-MBA identities (e.g. `(a ^ b) + 2 * (a & b) == a + b`) with **zero external SMT dependencies**.
- **Automatic Loop-Invariant Synthesis (`aegis synth-invariant`):** Automatically synthesizes Hoare invariants for standard counter/bounds loops (`while i < n`) so `#[checkfree]` in-place loops verify without boilerplate.
- **ADTs, Generics, Traits, Multi-File Imports & Proof Cache:** `enum` / `#[packed_enum]` with exhaustive `match` (`E_NON_EXHAUSTIVE_MATCH`), generics `<T, U>`, `trait` & `impl` blocks, recursive `import "mod.ag"`, and a content-addressed `.aegis_proof_cache` (`aegis cache stats|clear`).
- **Compile-Time `Untrusted<T>` Taint Firewall & Capability Locks:** Blocks unsanitized untrusted inputs from reaching sensitive sinks (`Fs.write`, `Proc.spawn`, `Net.send`, `Sql.query` -> `E_UNTRUSTED_SINK`), enforces negative capability locks (`!FsWrite` -> `E_FORBIDDEN_EFFECT`), tracks `Fuel(N)`/`Alloc(N)` budgets and `raises { Err }`, and lowers `Clock`, `Fs`, `Rng`, `Worker` to real Rust `std` OS handlers.

---

## Quick Start

Requires only a standard Rust toolchain (`rustc` + `cargo`). Zero crates are downloaded.

```bash
git clone https://github.com/appdoze/aegis-lang.git
cd aegis-lang

# Run the full integration test suite (20 tests, ~0.2s)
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

# 7. Goose-fusion v0.2 showcase: #[checkfree], --bce-lines, O(1) arena, contained workers
cargo run --quiet -- check examples/goose_fusion.ag --bce-lines
cargo run --quiet -- sim examples/goose_fusion.ag --fn supervise_workers --seeds 10

# 8. Binary Kernel v0.3 showcase (QF_BV bitvector elision, Linear-MBA, layout_binary, mut slices, Untrusted<T>)
cargo run --quiet -- check examples/binary_kernel.ag --bce-lines
cargo run --quiet -- synth-invariant examples/binary_kernel.ag
cargo run --quiet -- build examples/binary_kernel.ag --out target/aegis_v03_out --emit-smt
rustc --crate-type lib target/aegis_v03_out/generated.rs -o target/aegis_v03_out/libaegis_v03.rlib

# 9. Lower verified Aegis to native Rust + trust.json + SMT-LIB2 obligations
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

## Benchmarks & Honest Limits (`AegisStream`)

We built a real telemetry/analytics app ([apps/aegis_stream](apps/aegis_stream)) in Aegis and benchmarked it head-to-head against **idiomatic Safe Rust** on **20 million `i64` samples (~152 MB)** compiled with `rustc -C opt-level=3 -C target-cpu=native` (bit-identical outputs verified, 3 independent runs):

| Kernel (20M `i64`s / 152 MB) | Safe Rust | **Aegis** | Speedup | Why |
| :--- | :--- | :--- | :--- | :--- |
| `symmetric_pair_diff` *(2-ptr `lo_i`/`hi_i`)* | `11.8–13.3 ms` | **`8.2–9.1 ms`** | **1.44×–1.52×** | Aegis proves & elides both converging bounds checks; LLVM keeps Safe Rust's. |
| `rolling_window4_checksum` *(4-tap `i..i+3`)* | `13.7–18.7 ms` | **`13.9–14.7 ms`** | **0.98×–1.27×** | 4 proven-elided accesses + SCEV-friendly `usize` lowering. |
| `scan_spike_count` *(2-idx delta)* | `12.2–14.0 ms` | **`13.0–14.3 ms`** | **0.85×–1.07×** | Tie (branch / memory-bandwidth bound). |
| `clamped_sum` *(1-idx + `arena`)* | `9.3–12.7 ms` | **`9.7–12.8 ms`** | **0.92×–1.00×** | Tie (LLVM already auto-elides simple `0..n` checks in Safe Rust). |

See [docs/LIMITATIONS.md](docs/LIMITATIONS.md) for a candid breakdown of what Aegis **cannot** do yet, its current Trusted Computing Base (TCB), and why it is not ready for production.

---

## Documentation

- [**Current Status & Where Aegis Shines**](docs/STATUS_AND_STRENGTHS.md)
- [**Limitations & Trust Boundaries**](docs/LIMITATIONS.md)
- [**Ideas & Future Research Directions**](docs/IDEAS_AND_ROADMAP.md)
- [Architecture Specification](docs/ARCHITECTURE.md)
- [Language Guide](docs/LANGUAGE_GUIDE.md)
- [AI Agent & MCP Workflow Guide](docs/AGENT_WORKFLOW.md)
- [Agent Skill Instructions (`AGENTS.md`)](AGENTS.md)
- [Contributing Guide](CONTRIBUTING.md)

---

## Roadmap

- **v0.1:** Zero-dependency parser, L0 origin & typed-effect checker, L1 refinements & BFS model checker, L2 symbolic/difference-logic contract verifier, L3 tiny proof kernel & `trust.json`, `--impl-only` spec-lock, `audit-spec`, `context`, deterministic `sim`, Rust/LLVM lowering, and `aegis mcp`.
- **v0.2:** Goose-inspired `#[checkfree]` + `--bce-lines` bounds-check elimination guarantees, opt-in O(1) scoped `arena` regions with `E_ARENA_ESCAPE` prevention, and share-nothing isolated `Worker.spawn_contained` actors with fault containment in `aegis sim` and Rust codegen.
- **v0.3 (Current):** Bit-exact binary types (`u8`..`u64be`, bit-slices, `#[layout_binary]`, portable SIMD), mutable slices (`mut [T]`), `enum`/`#[packed_enum]` + exhaustive `match`, generics/traits/impls, offline `QF_BV` bitvector + Linear-MBA + interval proof kernel, automatic loop-invariant synthesis (`aegis synth-invariant`), `Untrusted<T>` taint firewall, negative capability locks (`!FsWrite`) + `Fuel`/`Alloc`/`raises`, real OS effect handlers & bump-pointer `AegisArena`, multi-file `import`, content-addressed proof cache, and expanded `aegis mcp` (`aegis_synth_invariant`, `aegis_build`).
- **v0.4:** Translation validation / verified x86-64 & WASM-core kernel emitter for `#[verified_binary]` functions, full monomorphizing type-checker for higher-kinded generics, and optional external Z3/CVC5 invocation bridge.

## License

Dual-licensed under either **MIT** or **Apache-2.0** at your option. See [LICENSE](LICENSE).
