# `ltc` — 129-Rule Intrinsic-Edit Linear Tree Calculus

A zero-dependency Rust implementation of the **129-rule `intrinsic_edit_capture_minimal_change` linear tree calculus** from `Research/tree_calculus_intrinsic_edit_research.zip` (`tree_calculus_edit_rules_129.json`, SHA-256 `ae63fbb2feac4d5bebcf5070489377462374028598a811c52e08f7f7413fae49`).

## Design Principles

- **Strictly minimal language — zero built-ins, zero lambdas**:
  - The sole expression primitive is `Δ`. There are **no** lambdas, **no** `let`, **no** parameterized `def`s, and **no** built-in `L`/`S`/`F` or operator keywords.
  - Expression grammar is just `Δ`, identifiers (`name` or `mod.name`), left-associative juxtaposition (`a b`), and parentheses (`(e)`).
  - Top-level statements:
    - `def name = expr` — strictly literal raw tree binding (never auto-reduced).
    - `norm def name = expr` — reduces `expr` to its native normal form at load time and binds `name`.
    - `import <path> [as <alias>]`, `from <path> import ...`, `import bin "<file>" as <name>`.
    - `eval expr` — top-level evaluation entry point.
- **Pure point-free standard library (`std/`)**:
  - All tags, makers, combinators, booleans, pairs, unary naturals, lists, and loops are defined purely in `.ltc` using `Δ`, application, native zero-contraction currying (`Capture`/`Curry`), `Case`/`CaseEnv`, and two-clause `Repeat`.
- **Bijective Catalan Raw-Tree Serialization (`src/catalan.rs`, `src/bigint.rs`)**:
  - Exact bijection `RawTerm <-> BigUint <-> Vec<u8>` via iterative Catalan ranking/unranking (`N(t) = sum_{k<n} C_k + rank(t)`) composed with big-endian **bijective base-256**.
  - Every raw binary tree maps to a unique byte slice, and every arbitrary byte slice decodes to a unique raw tree.
- **Linear Arena Spine VM (`src/vm.rs`, `src/rules_gen.rs`)**:
  - All closed native subtrees across the 48 successful clauses are subtree-closed and stored as immortal static nodes with O(1) L1-resident `STEM_STATE` and `FORK_STATE` tables.
  - Dynamic `S`/`F` nodes are 8-byte `(u32, u32)` records recycled via a free-list under strict linear ownership (zero GC, zero refcounting, zero parent pointers).
  - All 48 successful clauses (including `Join` sharing `S(F(L, L))` with `Lift`, plus generic `Capture` and `Repeat`) are generated directly from `tree_calculus_edit_rules_129.json` into a zero-recursion, tail-call-optimized `dispatch_apply`, falling through directly to the canonical fallback `F(a, F(p, z))`.
  - `--stats` reports strategy-independent **primary ordered-forest edit distance** and **two-block edit-cost upper bound** alongside physical record budgets and rule histograms.

## Standard Library (`std/`)

- `std/tags.ltc` — `L`, `S`, `F` (all defined as `Δ`), all closed tags (`tag_<Role>`, with `Join`/`Lift` sharing `S(F(L, L))`), zero-step literal makers (`mk_<Role> = Δ tag_<Role>`), unit/single-payload ops, native-curried pair ops (`B`, `C`, `Tensor`, `Join`, `Partial`, `Delay`), `Curry`, `RA`, `Rot`, `Case`, `CaseEnv`, and `Repeat`.
- `std/pair.ltc` — `pair`, `fst`, `snd`, `swap`, `assoc`, `unassoc`, `bimap`, `map_fst`, `map_snd`, `uncurry`, `curry`, `dup`, `apply`, `fanout`.
- `std/combinators.ltc` — `id`, `const`, `compose`, `flip`, `apply_to`, `rot`, `force`, `stop`, `cont`, `loop`, `erase2`, `drop1`, `drop2`, `case3`, `case_env`.
- `std/bool.ltc` — `false` (`Δ`), `true` (`Δ Δ`), `not`, `and`, `or`, `xor`, `if_env`.
- `std/nat.ltc` — unary naturals (`0 = Δ`, `n+1 = Δ n`), `n0..n10`, `is_zero`, `pred`, `add`, `sub`, `mul`, `le`, `lt`, `eq`, `tree_size` (all iterative via native `Repeat`).
- `std/list.ltc` — `nil` (`Δ`), `cons` (`Δ`), `is_nil`, `head`, `tail`, `length`, `rev_append`, `reverse`, `append`, `foldl`, `map_list` (all iterative via native `Repeat`).
- `std/prelude.ltc` — re-exports the stdlib modules.

## Building & CLI Usage

```bash
cd ltc
cargo build --release

# Run pure point-free examples
./target/release/ltc run examples/factorial.ltc --format nat --stats
./target/release/ltc run examples/fibonacci.ltc --format nat --stats
./target/release/ltc run examples/tree_ops.ltc --format lsf --stats

# Evaluate expressions
./target/release/ltc eval "mul n6 n7" --format nat --stats

# Inspect raw tree definitions without reducing
./target/release/ltc inspect std/tags.ltc Join

# Bijective Catalan serialization / deserialization
./target/release/ltc encode examples/fibonacci.ltc fib -o /tmp/fib.bin
./target/release/ltc decode /tmp/fib.bin --format raw
./target/release/ltc decode --hex deadbeef --eval --stats

# Interactive REPL and benchmark
./target/release/ltc repl
./target/release/ltc bench
```

## Verification

```bash
# Rust unit + integration tests (debug with leak assertions & release)
cd ltc && cargo test && cargo test --release

# Cross-verify against Research/tree_calculus_intrinsic_edit_research.zip (22 Repeat runs + 23 compiler runs)
python3 ltc/tools/verify_against_research.py

# Regenerate src/rules_gen.rs and std/tags.ltc from tree_calculus_edit_rules_129.json
python3 ltc/tools/gen_rules.py
```
