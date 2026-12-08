# LinearTreeCalc

The [shared-dispatch proposals](proposals/shared-dispatch.md) implement full native tree computation with **three primitive roles**. The nine-rule table has **162 literal positions**, down from 222 in Selected 37, and needs at most two constructor tests per match. A seven-rule alternative removes the distributor test at the cost of a larger right side. The earlier Strict 20 and Strict 21 options remain on the [calculus-only Pareto frontier](calculus_frontier.csv).

```sh
python3 search_structure.py --output calculus_frontier.csv
python3 search_structure.py --new-only --max-rules 9 --improve-on selected37
```

The search synthesizes routing and distribution equations in Z3, checks their native induction cases, and compares expanded primitive tables. The [proposal](proposals/shared-dispatch.md) gives all nine clauses, the forwarding transformation, mathematical guarantees, proof scope, and reproduction commands.

## Minimum total literal count

The [eight verified minimum-cost candidates](minimum_literals.csv) tie at **162** across the 1,789 searched tables. Four also attain the best secondary coordinates among those ties. For the wider class of finite balanced linear Δ/application calculi, the global minimum is even and lies between **28 and 162**, inclusive. The [global candidate generator and lower-bound argument](proposals/literal-minimum.md) cover every possible minimizer in that class, including presentations with overlapping rules. The [24-literal exclusion](proposals/tier-24.md) accounts for 381,689,280 tables. The [26-literal exclusion](proposals/tier-26.md) accounts for all 3,911,483,520 candidates in the next tier.

```sh
python3 search_structure.py --min-total --output minimum_literals.csv
python3 investigate_tier24.py --output /tmp/tier-24.csv
python3 investigate_tier26.py --output /tmp/tier-26.csv
```

## Earlier five-role proposals

[Erased-first 37](proposals/erased-first-37.md) is an eleven-rule successor to Selected 37. It improves **117 of the 133 catalog coordinates and ties the other 16**. The primitive table is smaller, the copier uses fewer contractions on every native input, and all three compiled programs are smaller and execute every measured example in fewer contractions.

| Measure | Selected 37 | Erased-first 37 |
|---|---:|---:|
| Primitive rules / largest RHS / maximum pattern depth | 11 / 37 / 7 | 11 / 37 / 7 |
| Total literal positions across primitive rules | 222 | **216** |
| Copy contractions for a tree with ν constructors | 3ν + 4 | **3ν + 1** |
| Substitution prefix contractions | 3ν + 2 | **3ν** |
| Copy allocations, including initialization | 28ν + 30 | **28ν + 6** |
| Strip / Size / Equal program positions | 185 / 977 / 1,439 | **161 / 773 / 1,235** |
| Size(F(L,L)) contractions | 6,124 | **4,823** |
| Equal(F(L,L),F(L,L)) contractions | 5,613 | **4,780** |

Moving the operand to be erased into the operator's captured field turns the five-position tree `F(L,L)` into a one-step identity. Copying and substitution use that identity repeatedly. The case operator saves another six literal positions by erasing its two discarded handlers as a pair. A constant function takes one more routing step when applied. The source programs are recompiled because erasure orientation changes the meaning of some literal program trees. The [expanded rules](proposals/erased-first-37.json) can be inspected directly.

The same two changes strictly improve the separate 31-, 29-, 27- and 25-literal constructor-law parents on the catalog vector. Balanced 31 and Selected 41 retain advantages of their own. In particular, Selected 41's original Size program has 681 positions. The [archived proposals](CurrentState.md) and [mathematical report](automated_tree_calculus_search.md) give the starting point.

### Pareto frontiers

- [Earlier combined catalog](frontier.csv) contains every default option, including dominated alternatives. The search compared 36 eleven-rule kernels and their optional refinements, with at most three inspected constructors per input pattern and at most 15 primitive rules. Of 756 configurations, 169 are nondominated on the structural and recurrence coordinates (`static_pareto`), and 426 on the full vector including heap measurements (`pareto`).
- [Compiler workload frontier](workload_frontier.csv) compares these options with the archived 720 compiler/basis choices on their shared measures. There are 85 size-frontier labels among 1,476 sized entries and 23 execution-frontier labels among 852 measured entries. These workload measures omit primitive rule count and table size. The file contains the union of the two fronts. An empty execution flag means the entry lacks execution measurements.

All objectives are minimized. One option dominates another when it is no worse in every coordinate and strictly better in at least one. Equal vectors retain their labels, including when a named parent also has an archived benchmark ID. The [search description](synthesis/README.md) defines the coordinates, the bounded grammar and the preservation argument.

## Using the earlier distributor-specialization search

Requires Python 3.10+ and the `z3` executable on PATH. The search reads the bundled research ZIP automatically. The recorded run used Python 3.10.12 and Z3 4.8.12.

```sh
# Find strict improvements over Selected 37 while holding the rule budget to eleven.
python3 search_calculi.py --measure --max-rules 11 --improve-on selected37 --jobs 4

# Enumerate the structural and analytical costs without executing the workload suite.
python3 search_calculi.py --max-rules 11 --output /tmp/structural.csv

# Rebuild both published frontiers, including all heap measurements.
python3 search_calculi.py --measure --jobs 4 --output frontier.csv
python3 search_calculi.py --compare-archive frontier.csv --output workload_frontier.csv

# Ask for a Balanced 31 copier with at most 27 steps on the perfect tree.
python3 search_calculi.py --base balanced31 --max-rhs 52 --copy-bound full3 27

# Materialize a proposal, run its workloads, or execute a closed literal term.
python3 search_calculi.py --export packed-reversed-selected37 --output /tmp/rules.json
python3 search_calculi.py --bench packed-reversed-selected37
python3 search_calculi.py --run packed-reversed-selected37 --term input.json --schedule fifo
```

A closed term is the JSON string `"Delta"` or `["app", left, right]`. Options are named by parent and split prefixes. `+F+FL` splits the distributor's fork case, then the case with a fork followed in preorder by a leaf. `K.` denotes an eraser split. Set `--prefix` and `--max-rules` to explore larger families. Within the default grammar, the query above has exactly one solution. Lowering the bound to 26 makes it unsatisfiable.
