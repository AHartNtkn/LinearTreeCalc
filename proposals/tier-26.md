# Exclusion of the 26-literal tier

All 3,911,483,520 candidates are excluded. The global minimum for finite balanced linear Δ/application tables is therefore even and lies between **28 and 162**, inclusive. The starting set consists of the 63 families that passed the structural and whole-family conditions established through cost 24. The [family list](literal-tier-26.csv) retains their original order, offsets and sizes.

| Original family IDs | Tables examined | Excluded by pure subterms and native substitutions | Excluded by ground equations | Remaining |
|---|---:|---:|---:|---:|
| 0–41 | 536,699,520 | 536,699,520 | 0 | 0 |
| 42–62 | 3,374,784,000 | 3,374,720,352 | 63,648 | 0 |
| **All** | **3,911,483,520** | **3,911,419,872** | **63,648** | **0** |

## Why a pure right side constrains the left side

A pure expression contains only variables and application. If one side of a valid rule is pure, every pure subexpression on the opposite side must occur literally, with the same variables, on the pure side. This applies in both directions even though rewriting is directed.

The [finite lookup construction](tier-24.md) assigns native codes to the variables of a linear pure expression. The expression normalizes to its root code, and the only pure expressions over those variables that normalize are its own subexpressions. If the pure expression is the right side, the left side reaches that root code by taking the primitive step first. Accessibility of every normalizing call then forces all of its subterms to normalize. If the pure expression is the left side, accessibility passes to the right side after taking the step. The same recognition argument applies in both cases. Lean checks the two directions in `pure_subterm_necessary` and `pure_subterm_necessary_of_pure_rhs`. [Proofs](Tier24.lean)

For example, family 0 contains the projection `Δ Δ Δ w → w` and a rule `Δ Δ (u v) w → R` with a pure right side. The subterm `u v` must occur in R. Balance leaves only `(u v) w` and `w (u v)`. Choose a native program u for the constant-Δ function, and put v = w = Δ. Reducing the left side inside its argument, then applying the projection, gives Δ. Either right side reduces to `Δ Δ`, a different native normal form. This eliminates all 181,440 tables in family 0 independently of their third rule.

## Exhausting the families

Every family has three rules and one projection exit. On a saturated call `Δ a b c`, that exit returns one field when the other two are Δ. For each other clause, the enumerator checks every canonical right-side choice until an empty clause domain eliminates its family. It applies the pure-subterm condition and substitutes native values for the variables. The values include Δ, its stem, its fork with two Δ children, native identity, and native constant functions. Assignments with at most two non-Δ variables directly exercise the projections. Further assignments use the [tier-24 probe](../investigate_tier24.py). Only a proved inequality of native outputs rejects a choice. In families 0–41 these checks leave a clause with no possible right side.

Each of the final 21 families gives one quantifier-free SMT query. The query uses the 2,056 closed binary terms with at most nine Δ leaves and requires the 539 native trees among them to be pairwise distinct. Each possible right side contributes all matching ground equations with both endpoints in the bound. Disjoining the complete sets of equations for each clause lets one query cover all its family's residual tables. Any admissible calculus would model the query by interpreting a term as its contextual convertibility class, since confluence keeps distinct native normal forms apart. All 21 queries were UNSAT.

For a concrete table that passes the subterm and substitution checks, take family 43 with right-side ranks `(0, 489, 3313)`. Its rules and two reductions are shown below. Application associates to the left.

```text
Δ Δ Δ x       → x
Δ a (b c) d   → a (Δ b c d)
h (u v) b c   → v (b (Δ h u c))

Δ (Δ Δ) (Δ Δ) Δ  →  Δ Δ (Δ Δ Δ Δ)    →  Δ Δ Δ
Δ (Δ Δ) (Δ Δ) Δ  →  Δ (Δ Δ (Δ Δ Δ Δ))  →  Δ (Δ Δ Δ)
```

The first result is a native fork and the second is a native stem. Both paths take exactly two steps.

A separate clause-family enumeration reproduced the starting set. An independent implementation reproduced every residual right-side choice and used congruence closure to find a pair of distinct equated native forms for each of the 63,648 tables. The finite enumeration and Z3 decisions run outside Lean. Lean 4.28 checks the subterm, probe soundness, and ground-congruence implications used to turn these exclusions into mathematical obstructions.

## Reproduction

The investigation regenerates its starting families from the rule grammar independently of both the public lower bound and the published CSV. [Enumerator and SMT exporter](../investigate_tier26.py)

```sh
python3 investigate_tier26.py --output /tmp/tier-26.csv
cmp /tmp/tier-26.csv proposals/literal-tier-26.csv
python3 investigate_tier26.py --smt-family 43 --output /tmp/family-43.smt2
z3 /tmp/family-43.smt2
python3 literal_candidates.py --total 26 --count

mkdir -p /tmp/tier26-lean/proposals
lean +leanprover/lean4:v4.28.0 -o /tmp/tier26-lean/proposals/LiteralBounds.olean proposals/LiteralBounds.lean
LEAN_PATH=/tmp/tier26-lean lean +leanprover/lean4:v4.28.0 proposals/Tier24.lean
```
