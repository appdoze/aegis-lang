# Aegis Current Status & Where It Shines Today

This document gives a clear, evidence-backed snapshot of **where Aegis (`v0.4.0`) stands right now** and **what it already does demonstrably well** (for the flip side—gaps, TCB, and caveats—see [LIMITATIONS.md](LIMITATIONS.md)).

---

## 1. Where Aegis Is At Currently (`v0.4.0`)

Aegis is a **working, self-contained, zero-dependency compiler & verification prototype**—not yet production-ready, but far beyond a paper design:

| Metric / Component | Current State |
| :--- | :--- |
| **Toolchain Bootstrap** | Pure `std` Rust (**0 external crates**), compiles offline in ~3s |
| **Verification Pipeline** | Full **L0 → L3** ladder live: origin inference, native trait completeness & call-arity checks, typed & negative (`!Eff`) effects, `Untrusted<T>` taint firewall, refinements, exhaustive `match`, BFS model checker, Hoare-logic loop invariants + auto-synthesizer + `decreases` termination proofs, `#[checked_overflow]` proofs, `forall` universal introduction, difference-logic + interval + offline `QF_BV`/Linear-MBA kernel (`src/kernel.rs`), pluggable `--solver z3\|cvc5\|auto` bridge, deep AST mutation auditor, built-in shrinking `proptest`, and content-addressed `.aegis_proof_cache` |
| **CLI Commands Live** | `check` (`--manifest`, `--spec`, `--impl-only`, `--bce-lines`, `--solver`, `--no-cache`, `--json`), `audit-spec`, `proptest`, `context`, `sim`, `synth-invariant`, `cache [stats\|clear]`, `build` (`--manifest`, `--emit-smt`), `mcp` |
| **Native Lowering** | Emits warning-free, translation-validated (`lowering_validated: true`) Rust/LLVM code + companion `Cargo.toml`, proven bounds-check elision (`get_unchecked` / `get_unchecked_mut`), zero-copy `#[layout_binary]` `load_verified` readers, automatic `'a` lifetime synthesis, bump-pointer `AegisArena`, `Untrusted<T>`, real `Clock`/`Fs`/`Rng`/`Net`/`Proc`/`Worker` OS handlers, and `Worker.race` / `spawn_contained` |
| **Test Suite & CI** | **26 / 26** end-to-end integration tests passing in `0.25s` (including live `rustc` compilation of generated Rust) + GitHub Actions CI |
| **Showcase Software** | `apps/aegis_stream` (20M-sample telemetry & risk engine) + 6 focused examples (`safe_math`, `weak_spec`, `consensus_sim`, `goose_fusion`, `binary_kernel`, `v04_verified_engine` + `aegis.toml`) |

---

## 2. Where Aegis Currently Shines

### 1. Zero-`unsafe` Speed on Non-Trivial Indexing Loops (`1.44×–1.52×` Faster Than Safe Rust)
When an algorithm uses converging pointers or multi-index stencils, LLVM often cannot prove away Safe Rust's runtime bounds checks. In [AegisStream](../apps/aegis_stream) (20,000,000 `i64` samples / ~152 MB, `rustc -C opt-level=3 -C target-cpu=native`):
- **`symmetric_pair_diff` (2-pointer `lo_i` / `hi_i`):** Aegis ran in **8.2–9.1 ms (up to 18.3 GB/s)** vs. Safe Rust's **11.8–13.3 ms** (**1.44×–1.52× faster**), with bit-identical output and **zero `unsafe`** written by the author.
- **`--bce-lines` transparency:** Aegis proved all **9 / 9** bounds checks across 4 `#[checkfree]` kernels (`0 retained`), turning any accidentally un-elided check into a compile error (`E_CHECKFREE_VIOLATION`).

### 2. Catching Real Logic & Off-by-One Bugs Before Code Ever Runs
Aegis's Hoare-logic verifier + contract solver already catches real bugs that compile cleanly in Rust, Go, and C++:
- **Inductive loop bugs:** While writing `symmetric_pair_diff`, an initial invariant `lo_i <= hi_i` was immediately rejected on the `inductive_step` because even-length arrays break `1 <= 0` on the final step (`lo_i <= hi_i + 1` is required).
- **Off-by-one loops & div-by-zero:** `while i <= len(buf)` and unguarded `a / b` fail at compile time with concrete counterexamples instead of panicking in production.

### 3. Defending Against AI Agent Reward-Hacking
Aegis is one of the first toolchains with **compiler-enforced anti-gaming guardrails**:
- **Locked `.spec.ag` (`--impl-only`):** Coder agents literally cannot weaken contracts (`E_SPEC_CONTRACT_TAMPERED`), escalate IO capabilities (`E_SPEC_EFFECT_ESCALATION`), or smuggle `assume` shortcuts (`E_AXIOM_FORBIDDEN`).
- **Automated Spec Mutation Auditing (`aegis audit-spec`):** Immediately caught hollow specs in both `weak_abs` (25% kill rate — `return 0/1/42` survived) and `AegisStream`'s `scan_spike_count` (20%), while confirming `strong_max` and `clamp_reading` at **100% (5/5 mutants killed)**.
- **Signed `trust.json` Receipts:** Summarizes verification verdicts, kernel certificate hashes, axiom count (`0`), capabilities, elided vs. retained bounds checks, proved models, and `extern "rust"` FFI seams in one auditable JSON artifact.

### 4. Ergonomic Memory Safety Without `'a` Lifetimes
Writing borrowed views like `fn alert_route(primary: str, fallback: str) -> view str` requires zero `'a` lifetime syntax. Aegis statically catches `E_MOVE_WHILE_VIEWED`, `E_MUTATE_WHILE_VIEWED`, `E_DANGLING_VIEW`, and `E_ARENA_ESCAPE`, and automatically synthesizes minimal Rust `&'a str` lifetimes during `aegis build`.

### 5. Deterministic Fault Simulation & Built-In Protocol Model Checking
Because side effects (`Net`, `Clock`, `Rng`, `Fs`, `Worker`) are typed via `needs { ... }`:
- **`aegis sim`** runs concurrent/effectful logic under seeded packet drops and clock skew, reproducing any crash deterministically from a single seed (`--seed 0xae615002`)—and isolates worker panics cleanly via `Worker.spawn_contained` (`E_WORKER_SHARED_STATE` prevents shared-memory races statically).
- **Built-in BFS `model` checking** proves protocol invariants (`Airlock`, `CircuitBreaker`) in milliseconds or outputs the shortest failing action trace (`E_MODEL_INVARIANT`).

### 6. Dramatic LLM Token Savings & Native MCP Integration
- **`aegis context`** slices only the types, effects, and callee signatures needed to edit one function—reducing context by **85.3%** on `examples/safe_math.ag` and **96.9%** (`4867 -> 152 bytes`) on `apps/aegis_stream/stream_core.ag`.
- **`aegis mcp`** exposes the entire compiler (`aegis_check`, `aegis_context`, `aegis_audit_spec`, `aegis_sim`, `aegis_synth_invariant`, `aegis_build`) directly to AI agents as structured JSON-RPC 2.0 tools.

### 7. Zero-Copy Binary Analysis & Taint-Safe Systems Kernels (New in `v0.3.0`)
- **Offline `QF_BV` bitvector bounds elision & Linear-MBA verification:** `examples/binary_kernel.ag` proves 256-entry S-box/opcode indexing (`sbox[b & 0xFF]`, `sbox[insn[31..24]]`) and obfuscated Linear-MBA equivalence (`(a ^ b) + 2 * (a & b) == a + b`) with **0 retained bounds checks** and **0 external SMT crates**.
- **In-place `mut [T]` loops with zero boilerplate:** Auto-synthesizes Hoare invariants for `xor_patch_in_place` and emits proven `get_unchecked_mut`.
- **Compile-time taint & capability firewall:** Rejects unsanitized `Untrusted<str>` flows into `Fs.write`/`Proc.spawn`/`Net.send`/`Sql.query` (`E_UNTRUSTED_SINK`) and enforces negative capability locks like `!FsWrite` (`E_FORBIDDEN_EFFECT`).

---

## 3. Best Fits for Trying Aegis Right Now

- **Researching AI-native language design & formal verification workflows** (testing how coding agents perform with locked specs, mutation-audited contracts, and MCP compiler oracles).
- **Prototyping verified hot numerical/array kernels** (`#[checkfree]` loops compiled to Rust `.rlib` and linked into a host Rust binary).
- **Modeling small state machines & fault-tolerant retry logic** (`model` BFS verification + `aegis sim` deterministic fault injection).
