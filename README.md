# LinearTreeCalc (`ltc`)

A minimal, zero-dependency Rust programming language and high-throughput runtime for the **129-rule `intrinsic_edit_capture_minimal_change` linear tree calculus** (`Research/tree_calculus_intrinsic_edit_research.zip`, `tree_calculus_edit_rules_129.json`, SHA-256 `ae63fbb2feac4d5bebcf5070489377462374028598a811c52e08f7f7413fae49`).

Everything in the language compiles down directly to raw binary trees of a single leaf primitive and left-associative application:

```
t ::= Δ | t t
```

Closed normal forms are the native trees `L = Δ`, `S(x) = Δ x`, `F(x, y) = Δ x y`. There are **no built-in operations, no lambdas, no `let` bindings, and no hidden abstractions** in the language or parser—every tag, maker, combinator, data encoding, and loop lives as plain definitions in the standard library.

---

## Language Specification

### Expressions

The entire expression grammar consists of four constructs:

| Construct | Syntax | Meaning |
|---|---|---|
| Leaf primitive | `Δ` | The sole calculus primitive |
| Application | `a b` | Left-associative binary application (`a b c` = `((a b) c)`) |
| Grouping | `(e)` | Explicit parenthesization |
| Reference | `name` / `mod.name` | Direct tree substitution of a defined or imported binding |

Comments start with `#` and run to the end of the line.

### Top-Level Statements

| Statement | Behavior |
|---|---|
| `def name = expr` | Binds `name` to the **exact unreduced raw tree** of `expr` (strictly literal; never auto-reduced). |
| `norm def name = expr` | Evaluates `expr` to its native normal form at load time and binds `name` to the result. |
| `import <path> [as <alias>]` | Loads a `.ltc` module under its stem name or `<alias>` (`alias.symbol`). |
| `from <path> import a, b [as c]` | Imports selected symbols (or `*`) directly into scope. |
| `import bin "<file>" as <name>` | Decodes a Catalan-bijectively serialized raw tree file directly into `<name>`. |
| `eval expr` | Evaluates `expr` when executing a file via `ltc run`. |

---

## The 129-Rule Calculus Basis

Generated directly from `tree_calculus_edit_rules_129.json` via [`ltc/tools/gen_rules.py`](ltc/tools/gen_rules.py):

- **48 successful clauses + 81 fallback guards** (3,656 fixed syntactic nodes total; max LHS 27, max RHS 31).
- **Strictly linear and confluent (labelled diamond)**: every metavariable appears once on each side; every complete normalization of a term produces the same normal form, rule-label histogram, cumulative physical allocations/reclamations, and intrinsic ordered-forest edit distance.
- **Native zero-contraction currying**: `Capture(f, x) = F(F(L, f), x)` with `Δ (F(L, f)) g x -> f (F(g, x))`, so `Curry(f) = S(F(L, f))` satisfies `Curry(f) x = Capture(f, x)` by literal equality in zero reductions.
- **Shared `Join`/`Lift` tag**: both `Join` and `Lift` use `S(F(L, L))` (7 fixed syntactic nodes), reducing `Copy.F`'s edit distance and right-hand size relative to the 125-rule basis.
- **Two-clause native iteration**: `Repeat(p) = F(F(F(L, S(L)), p), L)` and `Repeat.Handoff` drive loops natively without lambda encodings (`S(v)` stops and returns `F(P(p), v)`; `F(L, x)` continues with state `x`).
- **Canonical fallback**: any saturated native application `Δ a p z` outside the 48 successful clauses reduces to `F(a, F(p, z))` (edit cost 4; 4 reclaimed, 6 allocated).

---

## Standard Library (`ltc/std/`)

All standard library modules are written **100% point-free** in `.ltc` using only `Δ`, application, `def`/`norm def`, and imports (and are bundled into the `ltc` binary with `-L` override support):

- [`ltc/std/tags.ltc`](ltc/std/tags.ltc) — `L`, `S`, `F` (all ordinary `def`s equal to `Δ`), all closed tags (`tag_<Role>`), zero-step literal makers (`mk_<Role> = Δ tag_<Role>`), unit/single-payload operators (`I`, `Copy`, `Lift`, `Interchange`, `Eval`, `Swap`, `Associate`, `Unassociate`, `Pop`, `UnitLeft`, `UnitRight`, `Inspect`, `Rebuild`, `ObserveRoot`, `Erase`, `Unapply`, `OnLeft`, `OnRight`, `OnStem`), native-curried pair operators (`B`, `C`, `Tensor`, `Join`, `Partial`, `Delay`), `Curry`, `RA`, `Rot`, `Case`, `CaseEnv`, and `Repeat`.
- [`ltc/std/pair.ltc`](ltc/std/pair.ltc) — `pair`, `fst`, `snd`, `swap`, `assoc`, `unassoc`, `bimap`, `map_fst`, `map_snd`, `uncurry`, `curry`, `dup`, `apply`, `fanout`.
- [`ltc/std/combinators.ltc`](ltc/std/combinators.ltc) — `id`, `const`, `compose`, `flip`, `apply_to`, `rot`, `force`, `stop`, `cont`, `loop`, `erase2`, `drop1`, `drop2`, `case3`, `case_env`.
- [`ltc/std/bool.ltc`](ltc/std/bool.ltc) — `false` (`Δ`), `true` (`Δ Δ`), `not`, `and`, `or`, `xor`, `if_env`.
- [`ltc/std/nat.ltc`](ltc/std/nat.ltc) — unary naturals (`0 = Δ`, `n + 1 = Δ n`), `n0..n10`, `is_zero`, `pred`, `add`, `sub`, `mul`, `le`, `lt`, `eq`, `tree_size` (all iterative via `Repeat`).
- [`ltc/std/list.ltc`](ltc/std/list.ltc) — `nil` (`Δ`), `cons` (`Δ`), `is_nil`, `head`, `tail`, `length`, `rev_append`, `reverse`, `append`, `foldl`, `map_list` (all iterative via `Repeat`).
- [`ltc/std/prelude.ltc`](ltc/std/prelude.ltc) — re-exports the common definitions from all modules above.

### Example (Iterative Fibonacci via `Repeat`, [`ltc/examples/fibonacci.ltc`](ltc/examples/fibonacci.ltc))

```text
from std/prelude import *

# fib_next: F(a, b) -> F(b, add a b)
norm def fib_next =
  B Swap
    (B (OnLeft (Unapply add))
      (B Unassociate (OnRight Copy)))

norm def fib_step =
  B (Unapply
      (C (C (C case_env (B stop fst))
            (B (C (B (B cont) F)) fib_next))
         (drop2 (B stop fst))))
    Swap

norm def fib = B (loop fib_step) (C F (F n0 n1))

eval fib n10
```

More examples: [`ltc/examples/factorial.ltc`](ltc/examples/factorial.ltc), [`ltc/examples/tree_ops.ltc`](ltc/examples/tree_ops.ltc).

---

## Bijective Raw-Tree Serialization

Implemented in [`ltc/src/catalan.rs`](ltc/src/catalan.rs) and [`ltc/src/bigint.rs`](ltc/src/bigint.rs) (zero external dependencies):

1. Every raw binary tree `t` with `n` internal `App` nodes (`2n + 1` total records) is ranked into a unique integer:
   $$N(t) = \left(\sum_{k=0}^{n-1} C_k\right) + \operatorname{rank}(t), \qquad 0 \le \operatorname{rank}(t) < C_n$$
   where $C_k$ is the $k$-th Catalan number.
2. $N(t) \in \mathbb{N}_{\ge 0}$ is encoded in big-endian **bijective base-256** (`0 ↔ []`, `1..=256 ↔ [0x00]..=[0xFF]`, `257.. ↔ [0x00, 0x00]..`).

This establishes a total bijection `RawTerm ↔ Vec<u8>`: every raw tree serializes to a unique byte sequence with zero wasted bits, and **every arbitrary byte sequence decodes to a valid raw tree**.

---

## Execution Engine

Implemented in [`ltc/src/vm.rs`](ltc/src/vm.rs) and [`ltc/src/rules_gen.rs`](ltc/src/rules_gen.rs):

- **Subtree-closed static tag automaton**: all 19 closed native subtrees across the 48 successful rules are stored as immortal static nodes (`1..=19`), maintained in O(1) via `STEM_STATE[20]` and `FORK_STATE[20][20]` (400 bytes in L1 cache).
- **Linear arena**: dynamic `S`/`F` nodes are 8-byte `(u32, u32)` structs uniquely owned under strict linearity and recycled via an O(1) free-list (no GC, no reference counting, no parent pointers).
- **Zero-recursion tail-call spine machine**: compiled `dispatch_apply` switches on static tag IDs, checks generic `Capture`/`Repeat`, and falls directly through to the canonical fallback. Sustains **~50–54 million contractions/sec** on a single core.
- **Exact telemetry (`--stats`)**: reports step count, primary ordered-forest edit distance, two-block edit-cost upper bound, physical record allocations/reclamations, peak live arena nodes, and top rule counts.

---

## Quickstart & CLI

Requires Rust (`cargo`). Zero external crates.

```bash
cd ltc
cargo build --release

# Run examples
./target/release/ltc run examples/factorial.ltc --format nat --stats
./target/release/ltc run examples/fibonacci.ltc --format nat --stats
./target/release/ltc run examples/tree_ops.ltc --format lsf --stats

# Evaluate a single expression (std/prelude loaded by default; use -m to pick modules)
./target/release/ltc eval "mul n6 n7" --format nat --stats

# Inspect a definition's raw tree, metrics, and Catalan hex without reducing
./target/release/ltc inspect std/tags.ltc Join

# Bijective Catalan encode / decode
./target/release/ltc encode examples/fibonacci.ltc fib -o /tmp/fib.bin
./target/release/ltc decode /tmp/fib.bin --format raw
./target/release/ltc decode --hex deadbeef --eval --stats

# Interactive REPL and built-in benchmark
./target/release/ltc repl
./target/release/ltc bench
```

Output formats (`--format`): `raw` (default, pure `Δ` and application), `lsf` (`L`/`S`/`F` abbreviations), `hex` (Catalan bijective bytes), `nat`, `bool`, `list`.

---

## Verification

```bash
# Rust unit + integration tests (debug runs full linear arena leak checks)
cd ltc && cargo test && cargo test --release

# Cross-verify all 22 Repeat iteration runs & 23 compiler runs against
# Research/tree_calculus_intrinsic_edit_research.zip (output, work, edit costs, alloc/reclaim)
python3 ltc/tools/verify_against_research.py

# Regenerate ltc/src/rules_gen.rs and ltc/std/tags.ltc directly from the verified research JSON
python3 ltc/tools/gen_rules.py
```

---

## Research Archive

All calculus search code, formal proofs, rule tables, and benchmark archives live under [`Research/`](Research/), including:

- `Research/tree_calculus_intrinsic_edit_research.zip` — the 129-rule intrinsic-edit calculus implemented on this branch (`ltc-129`).
- `Research/tree_layer_calculus_research.zip` — the 125-rule `balanced_capture` calculus (implemented on branch `ltc-125`).
- `Research/balanced_tree_calculus.zip`, `Research/lateral_tree_calculus_research.zip`, `Research/space_scheduling_tree_calculus.zip`, and earlier search reports/Lean proofs under `Research/proposals/` and `Research/synthesis/`.
