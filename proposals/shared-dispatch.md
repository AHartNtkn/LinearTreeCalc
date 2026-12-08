# Three primitive roles for linear tree calculus

The nine-rule proposal merges composition, exchange, and native case analysis into one primitive role. Its largest right side has 27 literal positions. The seven-rule proposal also removes the distributor's input test. It retains the same native computational interface and pays for the missing clauses in a larger fixed right side.

| Representative | Roles | Rules | Native test nodes | Worst tests | Pattern depth | Max LHS | Max RHS | Total literals |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Selected 37 | 5 | 11 | 5 | 3 | 7 | 13 | 37 | 222 |
| Earlier nine-rule Q dispatch | 5 | 9 | 4 | 3 | 7 | 12 | 922 | 1,052 |
| Lateral Strict 21 | 5 | 11 | 5 | 3 | 5 | 13 | 21 | 210 |
| Lateral Strict 20, both forms | 5 | 11 | 5 | 3 | 7 | 13 | 20 | 210 |
| Shared dispatch, direct | 3 | 9 | 4 | 2 | 5 | 10 | 27 | 162 |
| Shared dispatch, forwarded | 3 | 7 | 3 | 2 | 6 | 10 | 468 | 546 |
| Shared dispatch, shallower forwarded layout | 3 | 7 | 3 | 2 | 5 | 10 | 552 | 630 |

The last five rows give all five distinct Pareto vectors in the catalog. Each coordinate is minimized. A role counts a primitive operation family in the presentation (K/B/C/Q/G or E/D/T). Independently of that naming convention, the test-node and worst-test counts measure a complete decision tree on native argument triples. Each node inspects one L/S/F tag after the common saturated Δ head has been recognized. Raw pattern depth counts application edges from the root. Literal sizes count every fixed Δ and application position and omit transferred metavariables. Total literals counts both sides of every primitive. Costs of derived programs do not enter this order.

## The nine clauses

Application associates to the left. Write L = Δ, S(x) = Δ x, and F(x,y) = Δ x y. Lowercase letters range over arbitrary terms unless declared native. Define

```
E(e,r)      = F(L,e) r
D(f,g)      = F(S(f),g)
T(t;a,b,z)  = F(F(a,b),t) z
I           = F(L,L)
B(f,g)      = F(F(f,g),L)
C(f,g)      = F(F(f,I),S(g))
P(p,q)      = F(S(F(p,L)),F(q,L))
H(f)        = B(S(f),L)
```

| Label | Left | Right |
|---|---|---|
| E.L | E(L,r) | r |
| E.S | E(S(x),r) | E(x,r) |
| E.F | E(F(x,y),r) | E(x,E(y,r)) |
| T.L | T(L;a,b,z) | a (b z) |
| T.S | T(S(x);a,b,z) | b (a z) x |
| T.F | T(F(x,y);a,b,z) | z (a b) x y |
| D.L | D(f,g) L | P(f L,g L) |
| D.S | D(f,g) S(x) | D(B(f,L),B(g,L)) x |
| D.F | D(f,g) F(x,y) | D(H(f),H(g)) x y |

These abbreviations expand literally. All terms consist solely of application and Δ. At a saturated head, the first field's tag selects E, D, or T. E then inspects the second field, D the third, and T the second. [Expanded nine-rule table](shared-dispatch-9.json)

## Preservation

**Normal forms and work.** Every native triple matches exactly one clause, and no rule matches a head with fewer than three arguments. Induction on closed terms gives the normal forms exactly as L, S(native), and F(native,native). Unification of each expanded left pattern against every nonvariable subpattern of every left pattern finds no nontrivial overlap. Both sides use each parameter exactly once. Consequently two distinct simultaneous contractions commute in one step each with the labels exchanged. At nested positions the inner contraction has exactly one residual in the transferred parameter. The diamond gives confluence. Peeling any chosen step from a finite normalization shows that its remaining multiset loses exactly that label. Thus all complete reductions use the same counts of each primitive and every term with a normal form is strongly normalizing. With fixed finite tables, each primitive inspects and rebuilds boundedly many records. The archive's padded address-word RAM construction applies to exact elementary work with fixed per-rule charges. Peak space and wall time do not enter the theorem.

**Derived routing and case analysis.** E(e,r) reaches r in one contraction per constructor of native e. The retained r is arbitrary. I z reaches z in one step, B(f,g) z reaches f (g z) in one, and C(f,g) z reaches f z g in two. Use linear abstraction [x]t built from I, B, and C to define K(r) = [x]E(x,r). Then Q(a,b,c) = [v]T(v;K(a),K(b),K(c)) selects a, b x, or c x y on L, S(x), or F(x,y), respectively. The handlers are native. For example, the fork branch computes K(c) (K(a) K(b)) x y. The inner application can first reach a, then erasure of a yields c x y. This assumption permits each discarded handler to be consumed by finite steps. No finiteness assumption on the eventual result of applying the selected handler is needed.

**Distribution.** For arbitrary f,g and any native v with ν(v) constructors, the direct nine-rule table admits the exact prefix

```
D(f,g) v  →^(3ν(v)−2)  P(f v,g v).
```

Keep coefficient redexes suspended. At a stem, apply the hypothesis on x and reduce B twice. At a fork, apply the hypothesis on x to H(f),H(g). Since H(f) x reduces to F(f,S(x)), the literal result before applying y is D(B(f,S(x)),B(g,S(x))). Apply the hypothesis on y and reduce B twice. The costs satisfy p(L)=1, p(S(x))=3+p(x), p(F(x,y))=5+p(x)+p(y). Both recursive calls are on immediate children. A native decoder takes P(p,q) to p q in 42 steps for arbitrary p,q. Composition with D therefore gives a normal substitution template U(f,g) for native coefficients. For arbitrary coefficients, U(f,g) v reaches (f v)(g v) in exactly 3ν(v)+41 steps along the exhibited prefix. These are costs for this representative only. [Lean definitions and proofs](SharedDispatch.lean)

**Full native computability.** The copy program U(Δ,I) reaches F(v,v) on every native v in exactly 3ν(v)+42 contractions, including the final identity step. Its result is a literal tree. For any partial computable map on all finite native trees, the existing native abstraction, serializer, machine controller, and parser construction can now be instantiated with I,K,B,C,Q,U. Its inputs, outputs, and finite transition handlers meet the native assumptions above. Halting yields the exact native output. Nonhalting supplies an infinite sequence, which excludes a normal form by strong normalization of every weakly normalizing term. Conversely the finite effective rewrite table can enumerate reductions to recognize a defined output. This transfers the source's full-domain representation theorem, including inspection of normal programs as data. [Machine construction, §§5 and A](../automated_tree_calculus_search.md)

The Lean development checks the nine literal clauses, unrestricted confluence, normalization work for every per-label charge, strong normalization from a finite normalization, the exact native normal forms, and the I/K/B/C/Q/U and copy laws. The full machine representation follows by instantiating the source construction above.

## Removing the distributor test

For each direct D body Rᵢ, build a closed handler hᵢ by abstracting its constructor children in order, then f and g. Replace the three cases by one clause

```
D(f,g) z → T(z;K(hL),K(hS),K(hF)) f g.
```

Here T and D use the selected layout. In the smaller seven-rule representative, T(t;a,b,z) expands to F(F(b,t),a) z, D(f,g) to F(S(f),g), and the packing law is F(S(p),q). Its matching direct table uses the same layout and law. Selection followed by linear abstraction gives the exact corresponding direct RHS on open child and coefficient terms. Only closed unwanted handler trees are erased during this simulation. Consequently each old step lifts through any context to a nonempty finite sequence, and the same structural induction establishes distribution. The forwarded rule is itself balanced and linear, and its new partition passes both coverage and overlap checks. The residual-diamond argument therefore also applies to arbitrary reductions in this seven-rule system. Its independent Lean definition checks the exact three forwarding endpoints under arbitrary substitution, the distribution invariant D(p,q) v →* D(p v,q v), the closed native normal forms, erasure, case analysis, substitution, and literal copying. The labelled-work result for this table uses the finite overlap and linearity checks and the residual argument above. Both standalone Lean files check on 4.2 and 4.28, and their mathematical declarations, including private lemmas, are transitively axiom-free on 4.28. [Expanded seven-rule table](shared-dispatch-7.json) · [Seven-rule Lean proofs](ForwardedDispatch.lean)

## Reproducing and extending the search

```sh
python3 search_structure.py --output calculus_frontier.csv
python3 search_structure.py --all --output /tmp/all-calculi.csv
python3 search_structure.py --new-only --max-rules 7
python3 search_structure.py --new-only --max-rules 9 --improve-on selected37
python3 search_structure.py --new-only --max-rules 9 --max-rhs 27
python3 search_structure.py --export shared9-00-120-pair0-10-3-0
lean +leanprover/lean4:v4.28.0 proposals/SharedDispatch.lean
lean +leanprover/lean4:v4.28.0 proposals/ForwardedDispatch.lean
```

Python 3.10+ and the Z3 executable suffice for search. The outer enumeration chooses which field carries the control, the order of the two distributor coefficients, and one of six placements for the dispatcher fields. For each layout, Z3 chooses the three routing permutations subject to the exact composition, exchange, and native case endpoints. It chooses either application or a two-hole fork as the distribution result, the arm order, and up to two wrappers around each fork arm from S(□), F(L,□), F(□,L). Two independent cuts of the recursive target must reassemble exactly in Z3's free term datatype. A separate exact-cover constraint chooses whether each L/S/F input is consumed by a specialized D clause or the common forwarder. The rule budget is imposed inside Z3. The literal RHS budget is checked on expansion. Each SAT assignment is blocked and enumeration continues to UNSAT for that layout.

Every accepted new table passes independent native coverage, overlap, parameter-balance and open-term symbolic derivation checks. The checked induction steps can invoke a distribution hypothesis only on their specified immediate child. Exhaustion yields 416 new table descriptions. Comparison includes all 756 earlier search labels, all 720 archived basis labels using their actual primitive tables, the archived nine-rule Q forwarder, and five orthogonal lateral tables. The raw-syntax lateral nine-rule experiment fails strategy-independent work and is ineligible. The 1,898 labels describe 1,789 distinct primitive tables after clause order and metavariable renaming are removed. Of the 312 distinct new tables, eight are on the frontier alongside three earlier tables. The 11 frontier tables have 15 labels and five cost vectors. The CSV retains aliases. The grammar fixes the E traversal, dispatcher routing skeleton, and recursive scheme. Its seven-rule minimum is a bound within that grammar. [Frontier CSV](../calculus_frontier.csv) · [Lateral work criterion](../strategy_oblivious_tree_calculus.md)
