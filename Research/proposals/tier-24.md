# Complete exclusion of 24-literal calculi

None of the 381,689,280 tables in the original 156 families can implement the required calculus. The global minimum in the finite balanced linear Δ/application language is therefore **even and at least 26**. The nine-rule table at 162 remains a verified upper bound. The [family list](literal-tier-24.csv) retains the original offsets and assigns each table to its first decisive exclusion.

| Exclusion | Tables excluded | Tables left |
|---|---:|---:|
| Non-exit rules cover all saturated native triples | 31,147,200 | 350,542,080 |
| A rule uses only variables and application on both sides | 304,819,200 | 45,722,880 |
| A primitive gives incompatible native results on a specific substitution | 45,693,450 | 29,430 |
| Ground equations identify distinct native normal forms | 29,430 | **0** |

## A concrete failure

One table from family 3 has the following three rules, with application associating to the left and L denoting Δ.

```
L L L x       → x
L a (b c) d   → a b c d
h (u v) b c   → u (v (L h c b))
```

Start from `L (L L) (L L) L`. Choosing the second rule gives `L L L L L`, whose first four leaves contract to give `L L`. Choosing the third rule gives `L (L (L L L (L L)))`. The innermost exit gives `L (L (L L))`. These are different native trees. Confluence and the prescribed native normal forms cannot both hold. This particular table survives the earlier filters.

## Two whole-family obstructions

**Non-exit cover.** A rule producing Δ at the root must have a single variable or Δ as its entire right side. If the remaining rules cover all saturated native triples, an innermost evaluator can always use one of them on a nonnative term. Start it on a program computing the constant leaf. The initial application differs from Δ. Every selected root contraction still produces an application, and every contraction below the root preserves the application root. Yet the call has normal form Δ, and every reduction from a normalizing call terminates at its unique result under the project requirements. This contradiction removes 132 families.

**Pure rule.** For a proposed left side containing only variables and application, give every subexpression a distinct native program as its code. A code used as the left child of an application accepts the corresponding right-child code and returns its parent code. Every code also accepts a marker and returns its own distinct tag. The other inputs are undefined. Finite partial lookup functions are computable on native trees, so the required programs exist. Construct the parent and the right sibling before the left child, ensuring each lookup refers only to programs already constructed. The marker is Δ and no code equals Δ.

Assign the leaf codes to the rule variables. Linearity makes this a consistent substitution. The left side evaluates to the root code. Conversely, a pure expression over these same variables can evaluate to that root code only by reproducing the original application tree. To see this, normalize both children of an application. The only allowed transition between codes combines the designated siblings and returns their parent. Subterm normalization here follows from accessibility of a normalizing term. A distinct pure right side therefore contradicts the rule; an identical right side gives a repeatable self-step on a normalizing term. This removes six further families. [Lean proofs](Tier24.lean)

## Native substitutions and ground equations

The remaining 18 families each have a literal exit returning one of the three fields when the other two equal Δ. For each possible right side the checker evaluates the left and right on the same finite assignments. The values include L, S(L), F(L,L), native identity I, and native programs for constant functions returning L, K(L), K(K(L)), S(L), or I. Their existence follows from full native computability. The evaluator uses only native constructor formation, the specified identity/constant laws, and the current family's literal exit. An unknown application makes that evaluation inconclusive.

A known disagreement is decisive. Identity and constant programs must be native forks: leaves and stems act as injective constructors, and applying either to L cannot give L as identity requires. Identity differs from any constant, and constants with unequal outputs differ on L. Comparing explicit constructor fields gives further certified inequalities. The finite assignment set is sufficient to remove 45,693,450 tables. Exhaustiveness of the assignments is unnecessary because all unrefuted choices enter the next step.

For each remaining family, one quantifier-free SMT query represents every combination of its remaining right sides. The terms are the 626 closed binary trees with one through eight Δ leaves. Application is an uninterpreted binary function. The 216 native trees among them must be pairwise distinct. Each right-side choice contributes the conjunction of its matching ground rule equations whose endpoints fit this bound. The query takes the **disjunction of these complete choices for each rule**, so all its instances use the same selected right side.

Any admissible table would give a model: interpret each term by its class under contextual convertibility. Confluence ensures that distinct native normal forms belong to different classes. Consequently UNSAT excludes the whole family even though the query uses only small terms. Z3 returned UNSAT for families 3, 8, 13, 19, 39, and 44. A separate exhaustive congruence-closure calculation found a collision for each of their 1,948, 3,052, 4,446, 2,656, 14,832, and 2,496 concrete tables respectively.

Lean 4.28 checks the mathematical obstructions, the semantic evaluator's soundness, its native inequality criterion, and the ground congruence argument. The finite counting and the six UNSAT decisions are reproduced by the Python enumerator and Z3. [Implementation](../investigate_tier24.py)

## Reproduction

```sh
python3 investigate_tier24.py --output /tmp/tier-24.csv
cmp /tmp/tier-24.csv proposals/literal-tier-24.csv
python3 investigate_tier24.py --smt-family 3 --output /tmp/tier-24-family-3.smt2
z3 /tmp/tier-24-family-3.smt2
python3 literal_candidates.py --total 24 --count

mkdir -p /tmp/tier24-lean/proposals
lean +leanprover/lean4:v4.28.0 -o /tmp/tier24-lean/proposals/LiteralBounds.olean proposals/LiteralBounds.lean
LEAN_PATH=/tmp/tier24-lean lean +leanprover/lean4:v4.28.0 proposals/Tier24.lean
```

The investigation regenerates the original structural families without consulting the new lower bound or the published CSV. The public candidate generator incorporates the completed exclusion and applies the two whole-family obstructions at larger budgets. These conditions left 3,911,483,520 tables at cost 26. The [26-literal investigation](tier-26.md) subsequently excluded them all.
