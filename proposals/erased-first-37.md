# Erased-first 37

Erased-first 37 has eleven linear primitive rules over Δ and binary application. Compared with Selected 37, it reduces total primitive syntax from 222 to 216 literal positions, the native copier from 43 to 25 positions, and the substitution template from 31 to 19 fixed positions. Both tables have maximum RHS 37, maximum LHS 13 and pattern depth seven. The complete [expanded rule table](erased-first-37.json) uses the same literal format as the archive. Its search ID is `packed-reversed-selected37`.

## Rules

Write `L = Δ`, `S x = Δ x` and `F(x,y) = Δ x y`. Application associates to the left. The following names abbreviate literal syntax.

```text
D(e,r)     = F(L,e) r
B(f,g)     = F(S f,g)
C(f,g)     = F(F(L,f),g)
Q(a,b,c)   = F(F(S a,b),c)
G(a,c;b,d) = F(F(F(a,c),d),b)
H(d)       = B(S(S d),L)
```

```text
D(L,r)             → r
D(S x,r)           → D(x,r)
D(F(x,y),r)        → D(x,D(y,r))

B(f,g) z           → f (g z)
C(f,g) z           → (f z) g

Q(a,b,c) L         → D(F(b,c),a)
Q(a,b,c) (S x)     → D(F(a,c),b x)
Q(a,b,c) F(x,y)    → D(F(a,b),c x y)

G(a,c;b,d) L       → (a (b L)) (c (d L))
G(a,c;b,d) (S x)   → G(a,c;B(b,L),B(d,L)) x
G(a,c;b,d) F(x,y)  → (G(L,S(S b);B(S(F(a,c)),H(d)),L) x) y
```

Every metavariable occurs once on each side. The dispatcher for B, C, Q and G is inherited from Selected 37. In the remaining branch the control is L, and matching the captured field against L, S or F partitions all native values. All proper fixed subterms of a left side are partial Δ applications. This gives nonoverlap, the single-residual diamond, and exactly the closed normal forms L, S and F. The bounded-pattern, unshared allocation model applies directly.

## Why the programs shrink

Erasing a finite native value `e` by `D(e,r)` takes exactly one contraction per constructor of `e`, uniformly in the retained term `r`. The leaf, stem and fork cases give the result by structural induction. Thus `I = F(L,L)` is a five-position normal program with `I z → z` even for an opaque `z`. The old identity required eleven positions and two contractions. A Q branch now combines the two unused handlers in one fork. One fork-erasure step recovers the two nested erasures, saving two literal positions in each primitive Q right side.

The three G rules and their routing proof are inherited literally. For arbitrary coefficients and any native value `v`, the structural induction gives

```text
G(a,c;b,d) v →* (a (b v)) (c (d v)).
```

For each stem there are three primitive steps outside the child call, for each fork there are five outside the two child calls, and each leaf costs one. Writing ν for the number of constructors gives a prefix of length `3ν − 2`. Set `U(p,q) = G(I,I;p,q)` and `Copy = G(I,I;L,I)`. Two identity contractions finish substitution at the exact term `(p v)(q v)`. Three finish copying at the literal tree `F(v,v)`.

| For every native input | Selected 37 | Erased-first 37 |
|---|---:|---:|
| Substitution prefix contractions | 3ν + 2 | **3ν** |
| Complete copying contractions | 3ν + 4 | **3ν + 1** |
| Copy records allocated, including initialization | 28ν + 30 | **28ν + 6** |

The allocation saving is 18 initial copier records and six RHS records from the three eliminated C contractions. Case analysis, B/C routing, normal constant abstractions and substitution supply the same ingredients for bracket abstraction and the archive's native-input completeness construction. A normal constant closure retaining `r` is `C(S L,r)`. Applied to a native `v`, it takes one routing step followed by ν erasures. The original constant closure took ν steps. Its template used four fixed positions, compared with ten for the new constant closure. A client using raw program trees must select the intended calculus. For instance, `F(L,L) (S L)` returns L in Selected 37 and S L here.

## Measured comparison

The same Strip, Size and Equal source terms were recompiled in each calculus. Numeric and tree outputs have identical literal representations. Equality uses the true and false projections of the respective basis. The full 17-example suite checked the expected outputs. All ten of the archive’s routing helpers compile to the same sizes in these two bases. As a separate cross-check, each equality result was applied to L and S L in both calculi, returning precisely L for true and S L for false. All five inputs matched. The equal-forks computation with this common literal output took 5,615 versus 4,783 contractions. Both FIFO and LIFO runs checked literal copy endpoints, counts and allocation against the recurrence.

| Measure | Selected 37 | Erased-first 37 |
|---|---:|---:|
| Strip program positions | 185 | 161 |
| Size program positions | 977 | 773 |
| Equal program positions | 1,439 | 1,235 |
| Size(F(L,L)) contractions | 6,124 | 4,823 |
| Size(F(L,L)) allocations including import | 47,211 | 37,178 |
| Size(F(L,L)) FIFO peak between contractions | 2,575 | 2,071 |
| Size(F(L,L)) matcher visits including initialization | 2,599,751 | 1,933,863 |
| Equal(F(L,L),F(L,L)) contractions | 5,613 | 4,780 |
| Equal(F(L,L),F(L,L)) allocations including import | 43,102 | 36,705 |
| Equal(F(L,L),F(L,L)) FIFO peak between contractions | 2,973 | 2,559 |
| Equal(F(L,L),F(L,L)) matcher visits including initialization | 2,134,782 | 1,720,918 |

On a perfect 15-constructor binary tree, Size fell from 39,994 to 31,505 contractions. Equality of two such trees, returning the common literal Boolean, fell from 34,985 to 29,965 contractions and from 271,263 to 232,282 allocated records. Comparing this tree with its stem-wrapped form took 719 versus 589 contractions.

The unpacked sibling `reversed-selected37` keeps the two nested erasures in Q. It uses 222 primitive literal positions, and saves one contraction and eight allocated records per Q use relative to the packed proposal. Both designs strictly dominate the archived Selected 37 on the 133 catalog coordinates. The all-input formulas above concern the stated adapters. Workload dominance concerns the measured inputs.
