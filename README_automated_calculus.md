# Automated search for elementary intensional tree calculi

The complete mathematical report is `automated_tree_calculus_search.md`.
All runtime calculi use only `Delta` and binary application. Their closed
normal forms are the same native leaf/stem/fork trees. The implementation and
search programs use Python's standard library; the release was checked with
Python3.12.

## Reproduce the release verification

Run from the extracted package root:

```sh
python3 verify_automated_calculus.py --examples --output reproduced_verification.json
```

The supplied `verification_automated_results.json` records the completed run:

- Five implementations;1095 kernel assertions and360 compiler assertions.
- 1190 explicit heap runs with both FIFO and LIFO schedules.
- 120 symbolic induction certificates covering117 distinct literal rule tables.
- 235585 enumerated native templates across five rule tables;92 positive
  routing certificates independently replayed.
- 85 selected program examples rerun against the concrete implementations.

The native-template census is saved evidence. The verifier replays its
positive certificates and checks its completion flags; it does not regenerate
the census unless `--search` is supplied. Similarly, it audits saved search
counts and benchmark frontiers; exhaustive exclusion claims depend on the
specified enumerators and their stated finite bounds.

The mathematical normal-form, confluence, storage and full native-domain
completeness proofs are in the report. The checkers are independent Python
implementations, not proof-assistant-kernel certificates.

## Concrete implementations

| Name | Kernel | Expanded primitive rules | Largest literal RHS | Matching depth |
|---|---|---|---:|---:|
| Preserved C11-55 | `cost_native_next.py` | `native_11_rules.json` |55 |7 |
| Selected C11-41 | `cost_native_synth.py` | `synth_11_rules.json` |41 |6 |
| Selected C11-37 | `cost_native_law37.py` | `law37_11_rules.json` |37 |7 |
| Balanced C11-37 | `cost_native_balanced.py` | `balanced_11_rules.json` |37 |5 |
| Balanced C11-31 | `cost_native_balanced31.py` | `balanced31_11_rules.json` |31 |5 |

Each kernel has matching `_heap.py` and `_programs.py` files. Every candidate
has11 unconditional rules. A literal RHS count excludes substituted
parameters and counts every `Delta`/application position separately.

For example:

```sh
python3 cost_native_balanced31.py --self-test
python3 cost_native_balanced31_heap.py --self-test
python3 cost_native_balanced31_programs.py --size-examples
python3 cost_native_balanced31_programs.py --equal-examples
python3 cost_native_balanced31_heap.py --copy-depth 100
```

The last command takes309 primitive contractions: a depth100 unary tree has
101 native vertices. This count is a theorem-backed reduction count, not a
Python instruction count.

## Run any certified table on the explicit heap

`elementary_tree_heap.py` loads an expanded table into an isolated heap
namespace. Different loaded machines do not mutate one another's rules.

```sh
python3 elementary_tree_heap.py --copy-depth 100
python3 elementary_tree_heap.py --certificate research/auto_induction_payload31_certificates.json --copy-depth 100 --check-each
python3 elementary_tree_heap.py --certificate research/auto_algebra_law25_certificates.json --copy-depth 12
```

The default uses selected37. `--check-each` performs full diagnostic heap
traversals between contractions; those traversals are excluded from the
elementary runtime-cost model. The normal runtime matches bounded patterns,
transfers each parameter root once, allocates a fixed RHS tree, frees the
fixed LHS records, and updates a bounded set of queue entries.

For a user-supplied closed term, pass its literal JSON file with `--term` and
its expanded table with `--rules`. JSON syntax is `"Delta"` for the constant
and `["app",left,right]` for application. `--output-term` writes the resulting
literal tree. Variables occur only in compile-time proof/rule templates.

## Independent proof replay

```sh
python3 -O research/auto_induction_law_certificate.py --check research/auto_induction_payload31_certificates.json
python3 -O research/auto_induction_law_certificate.py --check research/auto_algebra_one_constant_adapters_certificates.json
python3 -O research/auto_induction_law_batch.py --check research/auto_induction_law37_all_certificates.json
python3 research/derive_allocation_costs.py
python3 research/auto_intensional_guard.py
```

The distribution checker accepts only literal primitive contractions and
induction on the exact immediate symbolic children. It checks the three
constructor cases, the exact output expression, and separate normal
substitution/copy programs. Every certificate is tied to its rule-table hash.

`native_pattern_coverage.py` partitions all native argument triples at the
maximum constructor depths inspected by a finite table. It checks39 prefix
classes for the control-descending partitions and27 for the balanced
partition. These classes cover arbitrary finite subtrees through independent
holes; they are not a finite-size input test.

## Repeat the principal design-space searches

```sh
python3 verify_automated_calculus.py --search --search-directory reproduced_search --output reproduced_search_verification.json
```

This reruns the two fixed-law encoding searches, both zero-extra-Delta law
searches, both one-extra-Delta law searches, the restricted two/three/four
extra-Delta searches, and all five native-template enumerations. Results go
to a separate directory. Search progress is printed while it runs.

The principal zero/one-Delta runs cover4,147,200 configuration settings. A
configuration setting is not a distinct calculus: different coefficient
names or synthesis descriptions can give the same literal rules. Grouping
uses exact expanded rules modulo rule-metavariable renaming only.

The detailed grammar, parameter bounds and separate smaller experiments are
documented in `research/auto_algebra_search_report.md`,
`research/auto_partition_proof.md`, and
`research/automated_search_boundaries.md`. Full search and certificate
producers are supplied. No SMT solver or e-graph library is required.

## Benchmark scope

The design-space study sized720 calculus/basis choices and executed1632
program examples. It executed every41-literal tie and selected size-frontier
subsets of the larger37/31 families. Runtime dominance is claimed only over
those executed subsets, for the supplied compiler, programs, inputs and FIFO
peak measurements.

```sh
python3 research/auto_search_scope_audit.py
python3 research/auto_tied_benchmarks.py
python3 research/auto_law37_benchmarks.py
python3 research/auto_partition_payload_benchmarks.py
python3 research/auto_constant_benchmarks.py
```

These benchmark commands reproduce the saved experiments and may replace
their result files in an extracted working copy. The audit independently
recomputes each Pareto frontier using named coordinates. Size-dominated
systems that were not executed are not treated as runtime-dominated.

## Interpretation

Selected41 and selected37 remain the main practical alternatives under the
supplied compiler. Balanced31 improves primitive clause size and matching
depth. The25/27/29 constructions shift syntax from the fork clause to the
leaf clause while keeping total distribution-rule syntax fixed; their known
substitution programs cost more.

No global minimality or canonicality claim is made. The search fixes the
first dispatch test, the five behavioral roles and their parameter arities,
and an explicit inverse-application synthesis grammar. Its bounded frontiers
do not cover arbitrary right sides, arbitrary native helper programs,
different role assignments, or unbounded search rectangles.

The manifest gives every supplied file's byte count and SHA256. The prior
C11-55 report and implementation are preserved separately in the package.
