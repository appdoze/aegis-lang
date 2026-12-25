# Aegis Language Guide

Aegis uses a **canonical, low-ambiguity syntax** optimized for both human spec review and AI agent generation.

---

## 1. Primitive & Composite Types

| Aegis Type | Description | Lowered Rust Type |
| :--- | :--- | :--- |
| `i64` | Signed 64-bit integer | `i64` |
| `u64` | Non-negative integer (auto-assumes `>= 0` in verifier) | `i64` (checked non-negative) |
| `bool` | Boolean (`true`, `false`) | `bool` |
| `str` | UTF-8 string slice | `&str` |
| `[T]` | Contiguous slice with `len(x)` | `&[T]` |
| `view T` | Origin-inferred borrowed view (no `'a` lifetimes) | `&'a T` (auto-synthesized) |
| `()` | Unit type | `()` |

### Refinement Types (`L1`)
Attach compile-time predicates directly to type aliases using `where`:

```aegis
type Month = i64 where self >= 1 && self <= 12
type Port  = i64 where self >= 1 && self <= 65535
```

- Literal values passed to refinement-typed bindings or calls are validated immediately (`E_REFINEMENT_VIOLATION`).
- Refinement predicates on function parameters are automatically injected as preconditions into the L2/L3 verifier.

---

## 2. Memory Safety Without `'a` Lifetimes (`L0`)

Aegis enforces ownership and borrowing using **origin inference** and **explicit call-site modes**:

- **Borrow (default):** `x: str` — read-only borrow.
- **Mutable borrow:** `mut x: i64` — explicit mutation at both signature and call site.
- **Move (linear/affine transfer):** `move x` — consumes ownership; subsequent uses fail with `E_USE_AFTER_MOVE`.
- **Borrowed Views (`view T`):**
  ```aegis
  fn longer(x: str, y: str) -> view str {
      if len(x) >= len(y) { return view x } else { return view y }
  }
  ```
  - Moving or mutating an owner while an active `view` borrows from it triggers `E_MOVE_WHILE_VIEWED` or `E_MUTATE_WHILE_VIEWED`.
  - Returning a `view` of a local variable triggers `E_DANGLING_VIEW`.

---

## 3. Typed Effects (`needs { ... }`)

Every side effect must be explicitly declared in the function signature:

```aegis
fn sync_peer(peer: i64) -> bool
    needs { Net, Clock }
{
    let t = Clock.now()
    return Net.send(peer, t)
}
```

- Pure functions omit `needs` and cannot call effectful functions directly or transitively (`E_EFFECT_VIOLATION`).
- Supported simulated effects: `Net.send(peer, msg)`, `Clock.now()`, `Clock.sleep(ms)`, `Rng.next(bound)`, `Fs.write(key, val)`, `Fs.read(key)`.

---

## 4. Verification Tiers & Contracts (`L2` / `L3`)

Annotate functions with their required verification tier:

| Attribute | Meaning |
| :--- | :--- |
| *(none)* / `#[safe]` | L0 origin & effect safety |
| `#[tested]` | L1 refinements + testing/model checking |
| `#[contract]` | L2 symbolic contract + bounds + div-by-zero verification |
| `#[verified]` | L3 independent proof-term kernel certification |
| `#[verified_binary]` | L3 certification + zero-bounds-check verified lowering target |

### Contract Clauses
```aegis
#[verified]
fn clamp(x: i64, lo: i64, hi: i64) -> i64
    requires { lo <= hi }
    ensures  { result >= lo && result <= hi }
    ensures  { (x < lo ==> result == lo) && (x > hi ==> result == hi) }
{
    if x < lo { return lo }
    if x > hi { return hi }
    return x
}
```

- `requires { ... }`: Preconditions assumed on entry.
- `ensures { ... }`: Postconditions proven on every exit path (supports `result`, `old(x)`, and logical implication `==>`).
- `assert <cond>`: Checked symbolically in L2/L3 and dynamically in `aegis sim`.
- `assume <cond>`: Introduces an explicit axiom (tracked in `trust.json` and **forbidden** in `--impl-only` mode).

---

## 5. Built-In State-Space Model Checking (`L1`)

Model concurrent or stateful protocols directly inside `.ag` files:

```aegis
model Airlock {
    state { inner: bool = false, outer: bool = false }
    action open_inner when { !outer } { inner = true }
    action close_inner { inner = false }
    action open_outer when { !inner } { outer = true }
    action close_outer { outer = false }
    invariant { !(inner && outer) }
}
```

The compiler explores reachable states via BFS and reports the **shortest action trace** if any invariant fails (`E_MODEL_INVARIANT`).

---

## 6. Contracted Rust/C FFI Seams

Integrate existing Rust crates without hiding trust boundaries:

```aegis
extern "rust" fn external_crc32(data: [i64]) -> i64
    needs {}
```

Every `extern` seam is recorded explicitly in the generated `trust.json` Trust Receipt.

---

## 7. Goose-Inspired Guarantees (`v0.2`)

### `#[checkfree]` & `--bce-lines`
Mark hot-path functions `#[checkfree]` to make any surviving runtime bounds or division check a hard compile error (`E_CHECKFREE_VIOLATION`), and inspect exact sites with `aegis check --bce-lines`:

```aegis
#[checkfree]
#[verified]
fn fast_sum_pair(buf: [i64], idx: i64) -> i64
    requires { idx >= 0 && idx + 1 < len(buf) }
{
    return buf[idx] + buf[idx + 1] // Both checks guaranteed ELIDED
}
```

### Opt-In O(1) Scoped Arenas (`arena { ... }`)
```aegis
arena scratch {
    let tmp = x * 2
    total = tmp + 10
} // Freed in O(1); escaping views are rejected with E_ARENA_ESCAPE
```

### Share-Nothing Contained Workers (`Worker.spawn_contained`)
```aegis
fn supervise() -> bool needs { Worker } {
    return Worker.spawn_contained(flaky_worker, 1)
}
```
Workers cannot receive borrowed `view` references (`E_WORKER_SHARED_STATE`), eliminating data races by construction. Failures inside a worker are contained and return `false` to the supervisor.
