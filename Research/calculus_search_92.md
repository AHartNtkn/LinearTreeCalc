# A five-rule calculus with 92 total literals

The new search found a calculus with **92 fixed literal positions across all five primitive rules**, counting both sides and expanding every abbreviation. The supplied nine-rule calculus has 162. This is a reduction of 70 positions, or approximately 43.2%.

The conclusion is an upper bound: the minimum is at most 92. No global lower bound matching 92 has been established. The searches below have explicit finite grammars and bounds.

The construction preserves the one-constant/application syntax, the entire native normal-form universe, elementary local reductions, strategy-independent complete work, and computability of every partial computable function on native trees. The independent checker is `core/verify_92.py`; the complete native-program construction is `eraser_free/native_completeness.md` and its executable code. No Lean verification is claimed.

## 1. Exact table and count

Application associates to the left. Runtime terms have only the constant Δ and binary application. Write

\[
L=\Delta,\qquad Sx=\Delta x,\qquad F(x,y)=\Delta xy.
\]

Define the following literal abbreviations:

\[
\begin{aligned}
E(e,r)&=F(L,e)r,\\
B(f,g)&=F(Sg,f),\\
G(a,b,d)&=F(F(a,b),d),\\
J&=F(L,SL),\\
M(a,b,d)&=B(S(Sd),B(L,B(Sa,B(b,J)))).
\end{aligned}
\]

In particular, the arguments in `B(f,g)` are stored in the order specified by `F(Sg,f)`.

The five primitive rules are:

| Rule | Left side | Right side | Left literals | Right literals | Total |
|---|---|---|---:|---:|---:|
| E.L | \(E(L,r)\) | \(r\) | 6 | 0 | 6 |
| E.S | \(E(Sx,r)\) | \(rx\) | 7 | 1 | 8 |
| E.F | \(E(F(x,y),r)\) | \(rxy\) | 8 | 2 | 10 |
| B | \(B(f,g)z\) | \(f(gz)\) | 6 | 2 | 8 |
| G | \(G(a,b,d)z\) | \(E(E(z,G(L,L,L)),M(a,b,d))\) | 7 | 53 | 60 |
| **Sum** | | | **34** | **58** | **92** |

The counting function is

\[
\ell(\Delta)=1,\qquad\ell(x)=0,\qquad
\ell(tu)=1+\ell(t)+\ell(u).
\]

For the large right side, \(\ell(M(a,b,d))=34\), \(\ell(G(L,L,L))=9\), and each E adds five fixed positions. Thus its expanded size is \(34+9+5+5=53\). All uses of B, G, J, E, S, and F are expanded in these counts. They are not additional primitive symbols.

Evidence: `core/certificate_92.json` records the expanded Δ/application table and every count. `core/verify.py` independently recounts the supplied benchmark as 72 left-side plus 90 right-side positions, totaling 162.

## 2. How the single distribution rule works

Let \(\nu(n)\) count the Δ leaves of a native tree. The central invariant is

\[
G(a,b,d)n\longrightarrow^{10\nu(n)}G(a,bn,dn),
\]

for every native n and arbitrary a, b, d. The displayed prefix postpones reductions in the coefficient applications bn and dn.

### A smaller projection with the required domain

For a term v whose root has shape L, Sx, or F(x,y),

\[
J(F(L,v))\to F(L,v)L=E(v,L)\to v.
\]

This takes two steps. It is not an open-variable identity for an opaque v: the final E step needs a visible constructor at v's root. The distribution induction guarantees that its argument v is native.

Five B steps give

\[
M(a,b,d)u q\to^5G(a,b(Ju),dq).
\]

Therefore

\[
M(a,b,d)F(L,v)q\to^7G(a,bv,dq)
\]

under the stated root-shape condition. The independent checker replays this lemma separately for L, Sx, and F(x,y), with arbitrary child and coefficient variables.

### Structural induction

After the G step, the inner expression is \(E(n,G(L,L,L))\).

* For \(n=L\), it reduces directly to \(G(L,L,L)\).
* For \(n=Sx\), it reduces to \(G(L,L,L)x\). The induction hypothesis on x returns \(G(L,Sx,Sx)\).
* For \(n=F(x,y)\), it reduces to \(G(L,L,L)x y\). The hypothesis on x returns \(G(L,Sx,Sx)y\). The hypothesis on y returns \(G(L,F(x,y),F(x,y))\).

The inner result is consequently \(G(L,n,n)=F(F(L,n),n)\). The outer E then returns \(M(a,b,d)F(L,n)n\), and the mapper law gives \(G(a,bn,dn)\).

The only inductive arguments are the original immediate children x and y. No hypothesis is applied to a constructed larger input. Each node contributes one G step, one inner E step, one outer E step, and seven mapper steps. Hence the total is exactly \(10\nu(n)\).

This replaces three specialized distribution clauses with one clause whose recursive calls become explicit only after shallow unapplication exposes the original children.

## 3. Native forms, local work, and strategy independence

The closed normal forms are exactly

\[
N ::= L\mid SN\mid F(N,N).
\]

At a saturated head \(\Delta u v w\), the root constructor of native u selects one of three cases. If u is L, the three E rules inspect v. If u is a stem, B applies. If u is a fork, G applies. No rule matches a head with fewer than three arguments. Structural induction on a closed normal term therefore establishes the claimed normal-form grammar.

The checker verifies every native argument triple by nine finite prefix classes: three root shapes of u times three root shapes of v; w is unrestricted. It also performs 165 nontrivial unification checks between each left pattern and each nonvariable subpattern of every left pattern. None unifies. Each metavariable appears exactly once on each side of its rule.

These facts establish the labelled residual diamond. Disjoint contractions commute. For contractions at different depths, the inner contraction lies within one substituted parameter tree and has exactly one residual after the outer contraction. Their labels exchange order, while both contractions remain required. There are no overlapping fixed-pattern cases.

Induction on a finite normalization then shows that every normalization has the same multiset of primitive labels and that every term having a normal form is strongly normalizing. Consequently any fixed positive cost assigned to each primitive gives the same total complete work under every reduction strategy.

Each primitive inspects and constructs a fixed number of records and transfers each parameter tree once. No primitive copies, erases, compares, or traverses an arbitrary parameter tree. The largest right side is 53 fixed positions; its size is independent of input size. The construction concerns total work, not equality of peak storage between schedules.

## 4. Copying, erasure, and full native case analysis

The smaller primitive table still supplies the full native computational interface. These derived programs are finite Δ/application trees, not extra rules.

Set

\[
I=F(L,L),\quad C(f,g)=B(F(L,Sg),f),\quad V(r)=C(SL,r).
\]

Then I is identity in one step, B composes in one step, and C exchanges arguments in two steps. V performs shallow unapplication in three steps:

\[
V(r)L\to^3r,\quad V(r)(Sx)\to^3rx,\quad
V(r)(F(x,y))\to^3rxy.
\]

The native decoder

\[
\operatorname{Decode}=V(V(SL))
\]

satisfies \(\operatorname{Decode}(G(L,p,q))\to^7pq\) for arbitrary p and q. Its syntax has 31 literals. Unlike the smaller mapper projection, this decoder does not require its p argument to be native.

Define

\[
U(f,g)=B(\operatorname{Decode},G(L,f,g)),\qquad
\operatorname{Copy}=U(L,I).
\]

Then \(U(f,g)n\to^{10\nu(n)+8}(fn)(gn)\), and Copy returns the literal tree \(F(n,n)\) in \(10\nu(n)+9\) contractions. Copy itself has 49 literal positions.

### General erasure without assuming a case operator

I, B, C, and U give native abstraction for expressions that use their bound variable. Native continuation programs suspend arbitrary applications while keeping the compiled program normal. The construction rejects an unused binder until erasure has been derived.

Using this compiler, construct a native suspension P with \(P(f,g)z\to^{10}fgz\). Form finite syntax in this order:

\[
\Theta(r)=P(r,r),\qquad
A=[r]V(\Theta(r)),\qquad R=\Theta(A).
\]

The brackets here denote the implemented eraser-free native compiler. A is built before R; this is not a cyclic syntax definition. The checked sizes are \(\nu(A)=71\) and \(\nu(R)=166\).

The abstraction and suspension laws give \(AA\to^{727}V(R)\) and

\[
RL\to^*R,\quad R(Sx)\to^*Rx,\quad
R(F(x,y))\to^*Rxy.
\]

Structural induction proves \(Rn\to^{740\nu(n)}R\) for every native n. Since R's size is now known, a literal tower of 166 V constructors consumes it:

\[
\operatorname{Erase}=B(V^{166}(L),R),\qquad
\operatorname{Erase}\ n\to^{740\nu(n)+499}L.
\]

This eraser has 2,661 literal positions. An alternative binary-power construction yields a 1,213-literal eraser with greater execution cost. These sizes do not enter the primitive-table objective.

### Selecting all three native shapes

After deriving erasure, define \(K(r)=B(V(r),\operatorname{Erase})\). It discards a native argument and returns r. The program

\[
\operatorname{Arity}(n)=V(K(K(I)))n
\]

returns \(K(K(I))\), \(K(I)\), or I for leaf, stem, and fork inputs. For native a, b, c, those three results satisfy

\[
s\ K(K(c))\ K(b)\ a\to^*a,\ b,\ c
\]

respectively. Thus the native compiler constructs

\[
Q(a,b,c)=[n]\left(
\bigl(\operatorname{Arity}(n)\ K(K(V(c)))\ K(V(b))\ K(a)\bigr)n
\right).
\]

It has the exact prefixes \(Q(a,b,c)L\to^*a\), \(Q(a,b,c)(Sx)\to^*bx\), and \(Q(a,b,c)(F(x,y))\to^*cxy\). The input is copied through U; native handlers not selected are erased by finite reductions. The selected handler application need not terminate for the prefix to exist.

The complete proof and runnable construction are in `eraser_free/native_completeness.md`. The native I/K/B/C/U/Q interface instantiates the serializer, finite tape-machine controller, parser, and recursion construction in `prior/automated_tree_calculus_search.md`, §§5 and A. This establishes computability on **all** native trees, including normal programs as data. Only that source's expressiveness construction is used here; its earlier implementation-specific cost bounds are not transferred.

## 5. What was searched

The new search allowed desired behaviors to be derived instead of assigning each one its own primitive role. It changed dispatch partitions, routing expressions, coefficient layouts, distribution invariants, and intermediate-domain requirements.

| Search | Explicit scope and executed checks |
|---|---|
| Supplied benchmark | Recounted all 162 positions; the witness enumerator recovers its native B and C definitions. |
| Generic four-variable routing | All 120 constant-free linear binary expressions, separately with recursive erasure and shallow unapplication; native witnesses searched through 10 Δ leaves. 15,841,952 and 13,588,100 template checks. |
| Routing with fixed constants | All 1,680 expressions with one extra Δ, native witnesses through 6 Δ: 2,411,018 checks. All 15,120 expressions with two extra Δ, witnesses through 4 Δ: 2,134,671 checks. |
| Generic three-variable routing | All 12 constant-free linear binary expressions in the stem mode, witnesses through 9 Δ: 424,104 checks. Only the two composition orientations supply both B and C within this bound. |
| Distributor templates | Enumerated native coefficient lifts and one-parameter contexts without a fixed list of wrapper forms; the certificates state their size, evaluation, and result-shape bounds. Also tested generating coefficient wrappers through existing leaf clauses. |
| Role and field placements | Both control fields, both composition parameter orders, all six G parameter placements, and two projection-domain choices: 48 configurations. Constructed specialized seven-rule and generic five-rule distribution tables. The generic minimum among these compiled tables is 92. |

The routing searches stop once the required minimal-size witnesses are found or their stated size bound is exhausted. In the two-extra-Δ experiment, 1,060 evaluations reached a reduction or recursion bound; they remain unresolved. The other listed routing runs reported no such failures. These are bounded synthesis results, not a global exclusion of smaller calculi.

The 92 result specifically requires two changes absent from the earlier search: a single generic distribution clause driven by shallow unapplication, and the smaller projection justified by its native intermediate argument.

### A smaller table rejected by the work requirement

A six-rule, 84-literal proposal merged the distributor's stem and fork clauses using a raw application pattern. It was rejected on the closed term \(D(I,I)(IL)\): two complete reductions reach the same normal tree in 23 and 4 steps. The longer path has greater counts for every primitive label it adds. No assignment of strictly positive per-rule charges makes those complete costs equal.

`distribution/verify_distributors.py` reproduces the counterexample. Its source-specific D and packing definitions are recorded in the certificate; this D is not an abbreviation in the final five-rule calculus.

## 6. Verification and reproduction

Python 3.10 or later and the standard library suffice. From the extracted bundle directory:

```bash
python3 core/verify_92.py
python3 core/verify_programs.py
python3 eraser_free/v92_core.py
python3 eraser_free/native_eraser.py --check-general --check-case
python3 eraser_free/native_eraser.py --compact-annihilator --check-general --check-case
python3 core/search_role_layouts.py
python3 dispatch/generic_route_search.py --baseline
python3 dispatch/ternary_route_search.py
```

`core/verify_92.py` checks the expanded table, parameter counts, all overlaps, native coverage, three symbolic mapper cases, and the three distribution induction cases. It additionally executes distribution on all 89 native trees with at most seven Δ leaves and copying on all 89 under leftmost, rightmost, and seeded random reduction: 267 complete copy runs with identical per-label counts.

`core/verify_programs.py` replaces the optimized evaluator's dispatcher with generic matching against the independently expanded five rules. It reproduces all three general-erasure and all three complete case executions, including their full primitive-label histograms.

For the direct eraser, the observed counts are 1,239, 1,979, and 2,719 on L, SL, and F(L,L). For the native case program Q(SL,SL,L):

| Input | Exact native result | Complete contractions |
|---|---|---:|
| L | SL | 2,989,751 |
| S(SL) | F(L,SL) | 2,985,334 |
| F(SL,L) | F(SL,L) | 1,995,727 |

The large-program checker memoizes equal symbolic calculations. Every reused result adds its complete contraction histogram again. A repeated reference in a syntax export denotes a separate literal tree unfolding; it does not denote runtime graph evaluation. The finite executions corroborate the construction; the structural proofs establish its unrestricted laws.

## 7. Comparison and remaining limit

| Metric | Supplied construction | New construction |
|---|---:|---:|
| Primitive rules | 9 | 5 |
| Total fixed literals, both sides | 162 | **92** |
| Largest fixed right side | 27 | 53 |
| Exhibited complete copy work | \(3\nu(n)+42\) | \(10\nu(n)+9\) |

The objective improved is total primitive-table syntax. Maximum clause size and derived-program execution cost are separate measurements. The evidence establishes an eligible five-rule calculus at 92 literals and documents the finite spaces searched. It does not establish that every eligible calculus needs at least 92 literals.
