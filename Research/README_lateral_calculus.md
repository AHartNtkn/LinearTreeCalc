# Strategy-oblivious elementary tree calculi

Read `strategy_oblivious_tree_calculus.md` for the current result, acceptance criterion, complete common-argument20 rules, proofs, and comparisons.

## Accepted and excluded designs

The strict20, strict21, and strict22 variants have eleven balanced, orthogonal rules. Their labelled residual diamonds make every complete normalization's primitive-rule multiset invariant. The earlier selected37 and balanced31 bases remain relevant: smaller maximum primitive rules do not imply faster complete programs.

The nine-rule raw-syntax experiment is **excluded** under the strategy-oblivious-work requirement. Its files remain as an explicit counterexample and checked cost obstruction. Do not use its confluence proof as evidence of objective normalization work.

The latest compact presentation is `research/lateral_arity20_env.py`, with its expanded `..._rules.json`, universal `..._certificates.json`, and independently checked `..._case_certificates.json`. The main report prints all eleven rules without needing to read Python.

## Reproduction

Python 3.10 or later and its standard library suffice. Run from the extracted archive directory:

```sh
python3 -O verify_lateral_calculus.py --manifest --output reproduced_verification.json
python3 -O verify_lateral_calculus.py --examples --output reproduced_examples.json
```

The first command checks every release hash before running verification. Use a separate output name so the saved release result is not overwritten. The second additionally reruns 68 program examples: the 17-example local-compiler suite for each of strict21, strict22, strict20-continuation, and strict20-common-argument.

The default verification replays five distribution/adapter bundles, four common-argument case proofs, the exact nine-rule cycle, and the strict21/22 fusion certificates. It compares implementation rules and adapter trees with their saved proofs, verifies native pattern coverage, runs 380 copier executions and ten strict erasure executions under FIFO/LIFO, checks 360 compiler assertions, and replays four peak-storage witness executions. It checks the census of saved benchmark/search records without rerunning exhaustive synthesis. Checks remain active with `python -O`.

## File map

| Purpose | Files |
|---|---|
| Current complete report | `strategy_oblivious_tree_calculus.md` |
| Release verifier/result | `verify_lateral_calculus.py`, `verification_lateral_results.json` |
| Strict20 rules, kernels, proofs | `research/lateral_arity20*`, `research/lateral_arity20_env*` |
| Strict21/22 rules, kernels, proofs | `research/lateral_architecture_strict*` |
| Strategy-oblivious work and storage audit | `research/lateral_strategy_oblivious_cost.*`, `research/lateral_strategy_oblivious_strict.*` |
| Rejected nine-rule cost witness | `research/lateral_nine_cost_obstruction*` |
| Complete improved compiler and evidence | `research/lateral_compiler.py`, `research/lateral_compiler_report.md`, four `lateral_compiler*_results.json` files |
| Alternative physical storage implementation | `research/lateral_storage_heap.py`, `research/lateral_storage_report.md` |
| Bounded arity search and records | `research/lateral_arity_search.py`, `research/lateral_arity_{zero,one,two}_results.json` |
| Complete native machine/I/O proof | `automated_tree_calculus_search.md`, Appendix A; `research/native_11_io.md` |
| Previous complete checkpoint | `README_automated_calculus.md`, `verify_automated_calculus.py`, old source/results |
| Archive builder and payload hashes | `build_lateral_package.py`, `manifest_lateral_calculus.json` |

The historical joint benchmark JSON records six bases. The current CLI supports all accepted bases and explicit `--basis` selections. Historical evidence keeps its original scope; it is not silently relabelled as a new run.

## Scope

Universal results rest on the displayed proofs and independently replayed finite symbolic certificates. Heap and compiler tests check the implementations. This is not a proof-assistant formalization or a proof of global minimality.

Total elementary work and cumulative allocation/reclamation are strategy independent in the accepted calculi. Peak live memory and the existing Python queue's exact matcher count are not. The optional exact instruction-count construction in the report is an unimplemented padded word-RAM realization, not a wall-clock claim.
