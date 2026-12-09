# Minimum total literal count

| Question | Result |
|---|---|
| Which verified tables minimize total literals in the completed search? | Eight distinct nine-rule tables tie at 162. Four have maximum RHS 27 and pattern depth 5. The other four have maximum RHS 35 and pattern depth 6 or 7. [All eight tables and their export IDs](../minimum_literals.csv) |
| How small can a valid table be across the full linear rule language? | Its total is even and at least 28. The verified 162-literal table gives an upper bound. |
| Where can the true minimizers be found? | The exact-cost families generated for even totals from 28 through 162 contain every globally minimum table up to variable names, clause names, and clause order. The first unresolved cost is 28. [24-literal exclusion](tier-24.md) · [26-literal exclusion](tier-26.md) |

The broad search permits **any finite set of unconditional first-order rules on Δ and binary application**. Both sides use exactly the same metavariables once each. It admits overlapping rules, variable-headed patterns, auxiliary rules for active subterms, any number of primitive roles, and any reduction strategy. An admissible table must retain the original native normal forms, full native computability, confluence, and strategy-independent elementary work. The work argument uses the project's positive lower bound per contraction. There is no bound on how many steps a derived program may take. [Mathematical requirements](../strategy_oblivious_tree_calculus.md)

## Why the family contains every minimum

For one rule let k count its parameters and d and e count its fixed Δ positions on the left and right. A binary tree with k+d leaves has k+d−1 applications. The two sides together therefore cost **2(k+d+e−1)** fixed positions. Its effect on the number of Δs in any instantiated closed term is exactly e−d. The terms substituted for the parameters cancel, even inside application contexts.

The literal count bounds the number of leaves, shapes, parameter arrangements, and rules. For each cost, the generator enumerates ordered binary left trees with Δ leaves and fresh holes, assigning parameter names in left-to-right order. A right tree with k holes and e copies of Δ has exactly **Catalan(k+e−1) × (k+e)! / e!** alternatives. Identical left sides may have several distinct right sides. In that case the generator chooses an unordered subset of the alternatives. Sorting the resulting clauses gives each table one index in one family. Duplicate identical rules can always be removed from a minimum. [Generator](../literal_candidates.py)

The Lean theorem `minimum_in_finite_pool` proves that a feasible incumbent puts a global minimizer in an explicit finite pool, even for a renaming-invariant semantic admissibility predicate with no supplied decision procedure. `tablePool_covers` proves bounded-table inclusion and `canonical_instances` proves that renaming preserves all ground root steps in both directions. This deliberately redundant Lean pool is independent of the smaller, indexed Python families. Completeness of the filters in the sense of retaining every admissible minimum follows from the arguments below. Every surviving family still requires a semantic decision. A successful bounded run of an example, or a timeout looking for a proof, cannot eliminate a possible minimizer.

## Why costs below 24 are excluded

1. **Native patterns.** No left side can have a native instance. If there are no three consecutive left edges anywhere in the pattern, replacing every hole with Δ gives a native instance. Thus every left side has at least four leaves, and each rule costs at least six literals. A rule matching a saturated native triple Δ a b c must expose its three application nodes at the root. All its proper subterms there are native. Its successful triples consequently form a product of three native argument-pattern languages. This also covers variable-headed rules. A pattern with its required three-left-edge chain only below the root may still occur in the table.
2. **Growth and erasure.** There must be an increasing rule for copying arbitrarily large inputs. Some rule must have RHS Δ or a single parameter to reach the constant-leaf output, since the last contraction producing Δ must occur at the root. Call such a rule an exit. It has at most one parameter, and decreases the Δ count. Moreover neither the nondecreasing rules nor the nonincreasing rules can alone cover every saturated native triple. If either cover existed, one could always select an innermost step of that sign on any nonnative closed term. Every reduction of a normalizing term terminates and gives the same normal form. Always choosing nondecreasing steps contradicts a constant-leaf computation on a large input. Always choosing nonincreasing steps contradicts copying a sufficiently large input. The counting identities and both sign obstructions are kernel-checked. [Lean proofs](LiteralBounds.lean)
3. **At least three rules.** With two rules, one must grow and the other must be an exit. The growing rule misses some triple by the sign obstruction. If its native product is nonempty, it misses a particular value in one coordinate and therefore misses the entire slice with that value fixed. If its product is empty, it misses every such slice. On native triples the exit fixes ground patterns in at least two coordinates, or has no matches. One of those coordinates is free in the missed slice. Choosing a different native tree there leaves a saturated triple irreducible. The same argument excludes one growing rule accompanied only by finitely many exits, by choosing fresh values at both free coordinates.
4. **Increasing rules cost at least ten.** At half-cost four, the only possible growing rule has four leaves on its left, all holes, and one Δ on its right. Its left side is the four-hole left comb, which covers every saturated native triple. The sign obstruction excludes it. Half-cost three cannot increase. Thus the table costs at least 10+6+6 = 22.
5. **Cost 22 is impossible.** The costs would have to be 10, 6, and 6. The ten-literal rule grows. Both six-literal rules have a four-leaf left comb and zero fixed RHS Δs. Both match Δ Δ Δ Δ. Neither can have four holes, since that left side would cover every triple. Hence both successors on this input have at most three leaves and are already native. One rule must be an exit, so one successor is Δ. Confluence forces the other successor to be Δ as well. Both six-literal rules must therefore be exits, already excluded in step 3. The next even total is 24.

The [24-literal exhaustion](tier-24.md) and [26-literal exhaustion](tier-26.md) rule out the next two even totals. The structural enumeration used to check this result starts at 22 independently of the improved public bound.

## Refining the list

The generator checks exact L/S/F coverage of the whole native triple domain and the two sign subfamilies by recursive pattern specialization. It also requires the greatest common divisor of all Δ-count changes to be one. A constant-leaf program on two native inputs whose Δ counts differ by one proves this condition. For each pair of overlapping linear left sides, it builds the smallest common ground instance. If every possible right side on each branch is already native there and the two counts differ, the entire family is incompatible with confluence. Native root arity and the number of new application nodes provide the sufficient check used for this rejection. The generator now also excludes families whose non-exit rules alone cover all saturated native triples, and families containing a rule with no Δ on either side. Both exclusions apply at every cost. These filters work before expanding the right sides.

Each CSV row describes a whole family. For example, `1*AAADDDX:0` means one rule with left pattern Δ Δ Δ x and zero fixed Δs on the right. Preorder symbols A, D, and X mean application, Δ, and a fresh parameter. `first_index` is zero-based within the tier. `tables` gives the exact number of right-side combinations. A family and its within-family index address a table directly, even near the upper bound.

```sh
# Publish all verified minimum ties, including those dominated on secondary coordinates.
python3 search_structure.py --min-total --output minimum_literals.csv

# Reproduce the two completed tier investigations.
python3 investigate_tier24.py --output /tmp/tier-24.csv
python3 investigate_tier26.py --output /tmp/tier-26.csv
python3 literal_candidates.py --total 26 --count

# Recover the family and exact within-family index of a known table.
python3 literal_candidates.py --check proposals/shared-dispatch-9.json
# The returned clauses and index_within_family can be supplied to --family and --offset.

# Export a verified minimum as literal rules, or check the lower-bound lemmas.
python3 search_structure.py --export shared9-00-120-pair0-10-3-0
lean +leanprover/lean4:v4.28.0 proposals/LiteralBounds.lean
```

To raise the global lower bound, all survivors in the lowest remaining tier need a sound exclusion. To establish a minimum at that tier, one survivor needs a proof of the full mathematical interface. To list *every* global minimizer, the remaining tables at the winning cost must also be classified. Within the completed shared-dispatch search and comparison catalog, exhaustive enumeration already settles these questions at 162.
