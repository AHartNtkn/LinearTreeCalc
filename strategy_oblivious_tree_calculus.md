# Elementary tree calculi with strategy-oblivious work

## Result and acceptance criterion

The new requirement is imposed on the reduction relation itself. If a closed term has a normal form, all complete reductions from that term must perform the same total elementary work. Selecting a preferred scheduler, taking a minimum over strategies, or charging a potential that cancels real positive work does not establish this property.

The new eleven-rule choices satisfy a stronger condition: every complete reduction has the same multiset of primitive rule labels. The smallest primitive presentation developed here has a maximum of **20 literal positions on a right-hand side**, compared with 31 in the previous balanced presentation. A shallower presentation uses 21, and a fused variation uses 22. They retain the single constant/application syntax and exactly the original native normal forms. The nine-rule experiment is excluded: it admits terminating histories of unbounded length from one fixed term.

These are improvements on different coordinates. The 20-position presentation does not dominate the earlier selected37 basis in program execution costs. No global optimality or new complexity-class characterization is claimed.

The deliverable includes complete kernels, expanded rules, normal program compilers, mutable-tree executors, exact traces, independent certificate checkers, and bounded-search results. The mathematical arguments below distinguish universal conclusions from finite implementation checks.

## 1. What strategy-oblivious cost requires

Write a labelled elementary reduction as \(t\mathrel{\to_r}u\). Its work is the finite work actually implemented by the local kernel for \(r\). For unit contraction count, every label has work one. For a fixed structural event vector, coordinates can count parameter-root transfers, literal writes, allocations, and reclamations. An implementation can also have a fixed positive instruction count for each rule, under the model in Section 7.

For any two complete reductions from \(t\), require the same normal result and the same work. Divergent terms have infinite work when each step has a uniform positive lower bound. This does not require every term to normalize.

### 1.1 A necessary consequence: weak normalization implies strong normalization

**Theorem.** Suppose reduction is confluent, every step costs at least \(\epsilon>0\), and every complete normalization of a given term has the same finite additive work. Then every weakly normalizing term is strongly normalizing.

**Proof.** Let \(t\to^*n\) be a normalization with work \(W\). Any finite reduction prefix \(t\to^*u\) has a continuation to \(n\), by confluence and normality of \(n\). The prefix therefore costs at most \(W\). Its length is at most \(W/\epsilon\). An infinite reduction would have prefixes exceeding this bound. This is a contradiction. The argument permits state-dependent step costs as long as the lower bound and additivity hold. For a finite positive rule-cost table, take its minimum as \(\epsilon\). \(\square\)

Consequently, a successful context cannot discard a divergent active argument while also permitting arbitrarily many contextual reductions of that argument before disposal. Explicitly suspending a computation as a normal program is compatible with the theorem: disposing of that finite normal tree does not execute the suspended program.

### 1.2 Why the nine-rule experiment fails

The experiment replaced native-constructor erasure by raw application erasure:

\[
K_rL\to r,\qquad K_r(xy)\to K_{K_rx}y.
\]

For \(K_L(K_LL)\), structural erasure gives a complete trace with labels \(3K.A+4K.L\), while reducing the argument first gives \(2K.L\). Equal nonnegative fixed rule costs would imply

\[
3w(K.A)+2w(K.L)=0.
\]

Both erasure costs would have to vanish. The stronger certificate uses \(D=U(I,I)\) and \(\Omega=DD\). It replays an exact 163-step cycle from \(\Omega\) to itself and a 147-step erasure from \(K_L\Omega\) to \(L\). Therefore the same initial term has complete histories of lengths

\[
147+163k\qquad(k\ge0).
\]

The cycle labels are

\[
73B+36G.A+37G.L+3C+10K.L+2Q.2+2K.A.
\]

A telescoping term potential contributes zero around this literal cycle and cannot cancel its positive executed work. A scheduler cannot remove the alternative histories from the contextual reduction relation. The independent saved-trace checker is `research/lateral_nine_cost_obstruction.py`; a second, smaller erasure trace is checked by `research/lateral_strategy_oblivious_cost.py`.

## 2. Overlapping rules can be admitted

Orthogonality is one sufficient construction method. It is not the acceptance requirement.

### 2.1 Equal-work local joins

**Theorem.** Let a labelled reduction relation assign positive integer work to every step. Suppose every one-step peak

\[
t\mathrel{\to_a}u,\qquad t\mathrel{\to_b}v
\]

has finite joins \(u\to^*w\) and \(v\to^*w\), with respective work \(c,d\), satisfying

\[
a+c=b+d.
\]

If \(t\) has a complete normalization with work \(W\), every maximal reduction from \(t\) is finite, reaches that same normal form, and has work \(W\).

**Proof.** Induct on the work of an exhibited normalization. The zero case starts at a normal form. Otherwise let its first step be \(t\to_bv\), leaving normalization work \(W-b\). Compare any other step \(t\to_au\) using the assumed join. The induction hypothesis for \(v\) applies to its finite join to \(w\): that join costs \(d\le W-b\), and \(w\) normalizes to the exhibited normal form with work \(W-b-d\). Thus \(u\) has a normalization with work

\[
c+(W-b-d)=W-a<W.
\]

Apply induction to \(u\). Every first choice therefore leaves exactly its prescribed remaining work and the same result. Positive work precludes an infinite reduction. \(\square\)

For a finite table of positive rational rule costs, multiply by a common denominator. For finitely many positive real rule costs, the same proof is well founded using the uniform minimum step cost. Additional additive event coordinates are invariant when the local join equations hold componentwise; the positive work coordinate supplies the induction bound.

### 2.2 A finite certificate format for term rewriting

Assume every left pattern is linear and every rule parameter has exactly one position on each side. Disjoint redexes commute. A redex below a parameter of another redex has exactly one residual, so those peaks commute with identical labels. It remains to check the finite nonvariable critical overlaps.

For each **labelled** critical peak, supply literal finite join traces and an equality of their total work. Instantiating the join preserves the equality. The preceding theorem then proves objective normalization work. Peaks with syntactically equal reducts must still be checked: unequal incoming costs are not made equal by equality of the terms.

This gives a finite certificate acceptance problem. A bounded synthesis search can enumerate candidate joining traces and solve the resulting positive linear equalities. A separate checker needs only unification, literal replay, arithmetic, and the balanced-parameter check. Such a search is bounded by its trace grammar and depth; it would not establish exclusion outside those bounds.

Arbitrary finite equal-work joins establish the normalization theorem, but do not establish global confluence in parts of the relation having no normal form. For an explicit counterexample, take all-unit ground rules

\[
f\to a,\quad f\to b,\quad a\to f,\quad a\to d,
\quad b\to f,\quad b\to e,\quad d\to d',\quad d'\to d,\quad e\to e',\quad e'\to e.
\]

At \(f\), the two successors join at \(f\) in one step each. At \(a\), its successors \(f,d\) join at \(d\) in two steps each, through \(f\to a\to d\) and \(d\to d'\to d\); the \(b\) peak is symmetric. Yet \(f\to^*d\) and \(f\to^*e\) cannot join: their reachable sets are the disjoint pairs \(\{d,d'\}\) and \(\{e,e'\}\). Neither endpoint is normal. The example uses no identity rule.

For **both** global confluence and objective work, a sufficient finite condition is that the certified joins have at most one step on each side, with the same work equations. This gives a strong diamond on all terms. Alternatively, retain the more general finite joins and supply a separate global confluence proof.

A genuine all-unit overlap need not cause any problem: \(f(x)\to g(x)\), \(f(x)\to h(x)\), \(g(x)\to k(x)\), \(h(x)\to k(x)\) has two alternatives at the same position, with equal two-step histories. This example illustrates the criterion, rather than introducing additional primitive symbols into the proposed tree calculus.

## 3. The common-argument 20 calculus

### 3.1 Literal syntax and abbreviations

Terms have exactly the signature

\[
t ::= \Delta\mid tt.
\]

Application associates to the left. Define literal abbreviations

\[
L=\Delta,\qquad Sx=\Delta x,\qquad F(x,y)=\Delta xy,
\]

\[
\begin{aligned}
K&=SL,&K_r&=F(L,r),\\
B(f,g)&=F(Sf,g),&C(f,g)&=F(F(L,f),g),\\
G(a;b,d)&=F(F(Sa,b),d),&Q_4(k,a,b,c)&=F(F(F(k,a),b),c).
\end{aligned}
\]

These are finite literal trees, not additional constants or abstract machine states. Letters in rule schemas are metavariables, absent from closed runtime terms. \(K_r\) is literally \(Kr\). The semicolon in \(G\) only separates its coefficient arguments typographically.

### 3.2 All eleven rules

\[
\begin{aligned}
K_rL&\to r,\\
K_r(Sx)&\to K_rx,\\
K_r(F(x,y))&\to K_{K_rx}y,\\[2pt]
B(f,g)z&\to f(gz),\\
C(f,g)z&\to(fz)g,\\[2pt]
Q_4(k,a,b,c)L&\to(K_{K_ac}b)k,\\
Q_4(k,a,b,c)(Sx)&\to(K_{K_{bx}c}a)k,\\
Q_4(k,a,b,c)(F(x,y))&\to(K_{K_{(cx)y}b}a)k,\\[2pt]
G(a;b,d)L&\to G(a;bL,dL),\\
G(a;b,d)(Sx)&\to\bigl(G(a;S(Sb),S(Sd))L\bigr)x,\\
G(a;b,d)(F(x,y))&\to\bigl(G(a;S(Sb),S(Sd))(Sx)\bigr)y.
\end{aligned}
\]

Reduction is closed under every application context. Expanded JSON rules remove all abbreviations. Each parameter has exactly one position on each side. The maximum successful left pattern has 13 literal positions; the maximum right side has 20; the sum of right-side literal positions is 106; the maximum pattern depth is 7. Metavariable positions are excluded from these literal counts because their matched subtrees are transferred, not traversed or allocated afresh.

### 3.3 Normal forms, confluence, and objective work

The closed normal forms are exactly

\[
N ::= L\mid SN\mid F(N,N).
\]

For the forward direction, every proper argument of such a tree is normal by induction and its root has fewer than three arguments. None of the eleven patterns can match. Conversely take a closed normal term and normalize its proper-subterm argument structure by induction. If its left-associated head has three or more arguments, the first two native arguments select exactly one of K, B, C, G, or Q4. In K/G/Q4 modes, the third native argument selects exactly one constructor case. Thus the term has a redex, a contradiction. The finite native partition is independently checked on 39 symbolic prefix classes.

Unification of the expanded patterns finds no nontrivial nonvariable overlap. The checker examines 1,133 such pairs. The important universal fact is orthogonality of the finite table, not a sample of ground reductions.

For two distinct enabled contractions, disjoint positions commute. If one position extends the other, nonoverlap puts the inner redex below a parameter of the outer rule. That parameter is transferred once; the inner redex therefore has exactly one residual with the same label. The two reductions commute in one step each and exchange exactly the same labels. This proves a labelled residual diamond on all terms, including open proof templates.

Induction on one exhibited normalization shows that every first choice removes exactly one label from its remaining normalization multiset. Hence confluence, weak normalization implies strong normalization, and invariant complete rule multisets follow. Every fixed per-rule structural event vector is therefore strategy independent. This is stronger than merely assigning the same scalar cost to selected overlaps.

### 3.4 The change in recursive invariant

The distributor returns a tree of its own native program form:

\[
G(a;b,d)v\to^{P(v)}G(a;bv,dv),\qquad v\in N.
\]

It need not return an already-decoded pair or application after each recursive stage. This permits the smaller primitive rules.

Let \(s(v),f(v)\) count stem and fork constructors, and let \(\nu(v)=1+s(v)+2f(v)\). A native tree has \(2\nu(v)-1\) literal Delta/application positions. Since \((S(Sb))x=B(b,x)\) is a literal identity, native induction gives

\[
P(L)=1,\quad P(Sx)=4+P(x),\quad P(F(x,y))=7+P(x)+P(y),
\]

and therefore \(P(v)=4\nu(v)-3\). In the fork proof, expand the intermediate stem rule before applying induction: only the exact native children \(x,y\) are induction subjects. The saved checker rejects unrestricted use of an induction hypothesis on a constructed larger argument.

The displayed cost is a directed prefix, postponing evaluation of coefficient terms. Its endpoint can be active. It is not a claim that every arbitrary partial reduction reaches that literal endpoint at that time.

### 3.5 Copying, application, and case analysis

Let

\[
I=C(K,L),\qquad E=Q_4(L,L,L,S(SK)),
\]

\[
U(p,q)=B(E,G(I;p,q)),\qquad \mathrm{Copy}=U(L,I).
\]

The normal decoder \(E\) has 19 literal positions and satisfies \(E(F(u,v))\to^5uv\) for arbitrary terms \(u,v\). After the Q rule and two leaf erasures, its result is \((S(SK))uvL\); a B step and a leaf erasure finish the application.

Combining this decoder with the distribution theorem gives

\[
U(p,q)v\to^{4\nu(v)+6}(pv)(qv),
\]

\[
\mathrm{Copy}\ v\to^{4\nu(v)+8}F(v,v).
\]

The second target is normal, so **every complete copying reduction has that cost**. The two final subtrees use distinct stored records under the tree implementation. No primitive rule copies a parameter subtree. The copier itself has 55 literal syntax positions.

Ordinary three-handler case analysis is the normal template

\[
\overline Q(a,b,c)=Q_4(L,K_a,B(K,b),B(S(SK),c)).
\]

For normal handlers, its directed case costs are

\[
\begin{aligned}
\overline Q(a,b,c)L&\to^{12+\nu(b)+\nu(c)}a,\\
\overline Q(a,b,c)(Sx)&\to^{11+\nu(a)+\nu(c)}bx,\\
\overline Q(a,b,c)(F(x,y))&\to^{10+\nu(a)+\nu(b)}cxy.
\end{aligned}
\]

Unused handler syntax is erased through explicit reductions. The case operation does not have an implicit unbounded disposal cost. The common parameter of Q4 can instead be supplied directly after a selected handler's children. The supplied benchmark compiler uses the ordinary case adapter; direct exploitation of this argument in recursive handlers remains an untested compiler direction.

## 4. Structural completeness and its scope

For each partial computable function \(f:N\rightharpoonup N\), the calculus has a native normal program \(p\in N\) such that

\[
pv\to^*w\quad\Longleftrightarrow\quad f(v)=w
\qquad(v,w\in N).
\]

This uses the entire native normal-form domain, not only a designated numeral subset. Its construction consists of exact normal abstraction, native input serialization, a finite machine controller, and native output parsing. The complete serialization/controller/parser definitions and induction are included in `automated_tree_calculus_search.md`, Appendix A, and `research/native_11_io.md`. Their dependence on the basis is only through the normal K, B, C, case, and U laws proved here. Replacing those adapters therefore gives the same exact endpoints with the new explicit costs.

Normal abstraction proves, by induction on a finite source expression, that its output is native and that applying it to a native value has a directed prefix to exact substitution. Input serialization recursively observes the actual L/S/F structure. A finite controller handles its finite transition table using normal branches and suspended recursive calls. Only its halting branch invokes the native parser. A halting computation yields the specified native output. A nonhalting computation supplies an infinite elementary reduction; weak normalization implies strong normalization, so that application cannot have any normal form. Effectivity of the finite rules gives the converse computability implication.

Structural case analysis, decomposition/reconstruction, equality, size, arbitrary partial computable structural transformations, and program application consequently operate on actual native program trees. Size/equality/strip are implemented examples. A normal program supplied as input is directly inspectable by the same case operations. Self-evaluation is obtained by the complete computable evaluator construction, but this does not make the metalevel evaluation algorithm or its cost one primitive step. No new universal-cost bound for that evaluator is claimed.

The syntax of an active arbitrary term cannot be given an unrestricted structural tag while retaining contextual confluence and different tags for literal leaf/application forms: \(IL\) is an application but reduces to \(L\). A normal form tagger that exposes those different raw tags would produce an unjoinable peak. The reflection theorem concerns native normal programs, as in the original target.

## 5. The retained alternatives

All rows below have eleven rules, the same native normal-form grammar, bounded local implementations, and invariant complete primitive-label multisets. The names refer to maximum RHS literal size and distinguish encodings.

| Presentation | Max RHS | Sum RHS | Pattern depth | Copier syntax | Complete copy contractions |
|---|---:|---:|---:|---:|---:|
| Earlier selected37 | 37 | 118 | 7 | 43 | \(3\nu+4\) |
| Earlier balanced31 | 31 | 114 | 5 | 53 | \(3\nu+6-f\) |
| Strict21, four-parameter G | 21 | 106 | 5 | 63 | \(4\nu+10\) |
| Strict22, fused stem | 22 | 108 | 5 | 63 | \(14+3s+7f\) |
| Strict20, continuation Q4 | 20 | 106 | 7 | 69 | \(4\nu+10\) |
| Strict20, common-argument Q4 | 20 | 106 | 7 | 55 | \(4\nu+8\) |

The 21/22 presentations use the shallower literal definitions in `research/lateral_architecture_strict_report.md`. Their stem rules differ by an exact fusion: every Strict22 G.1 step expands to a Strict21 G.1 followed by G.0. All literal program encodings and other rules agree. For every normalizing literal term \(t\),

\[
T_{21}(t)=T_{22}(t)+m_{22}(G.1,t).
\]

Every other label count agrees except G.0, whose Strict21 count increases by the displayed amount. Under fresh-RHS allocation, the fusion saves eleven allocations and eleven reclamations per use. With matched-record reuse, it changes neither allocation nor reclamation totals, but still removes eleven literal rewrites. This universal comparison is proved by literal simulation and normal-form reachability in both directions; it is stronger than a benchmark comparison.

## 6. Other degrees of freedom that produced useful results

### 6.1 Arity assignment and returned native form

Moving from four distribution parameters/three case parameters to three distribution parameters/four case parameters produced the 20-position family. Giving Q4 a common argument rather than a continuation shortened its decoder from 33 to 19 positions and reduced its copy program from 69 to 55 positions. Its ordinary case adapter has higher fixed disposal overhead, so this is not a uniform execution improvement.

The earlier bounded arity search examined 6,912, 69,120, and 483,840 settings in its zero-, one-, and two-added-leaf grammars: 559,872 settings total. Their respective smallest assembly-frontier maxima were 40, 34, and 32. Those bounds concern the stated grammar, not every possible recursive invariant. The later 20-position construction changes that invariant. Search logs distinguish assembly candidates from independently certified complete calculi.

### 6.2 Compiler structure

The improved compiler routes an argument using B or C whenever all uses lie in one source application argument, even if there are multiple uses there. It introduces distribution only where both arguments need the value. When the independent argument is active, it suspends that argument alone. Unused thunk arguments use L instead of the larger identity program.

The B/C routing idea has prior bracket-abstraction literature [1,2]. The obligation particular to this calculus is that the emitted program is a native normal tree and its application reaches the exact literal substitution result. The proof is in `research/lateral_compiler_report.md`. This is a compiler construction, not an extensional equation identifying structurally distinct normal programs.

Selected measurements use Size on \(F(L,L)\) and Equal on two copies of that value. All entries are primitive contractions, so their complete reduction counts are strategy independent in the accepted calculi.

| Basis | Size syntax: old → local | Equal syntax: old → local | Size steps: old → local | Equal steps: old → local |
|---|---:|---:|---:|---:|
| Selected37 | 977 → 621 | 1,439 → 1,263 | 6,124 → 2,042 | 5,613 → 3,898 |
| Balanced31 | 1,205 → 845 | 2,149 → 1,953 | 6,929 → 2,583 | 7,748 → 5,654 |
| Strict21 | 1,445 → 965 | 2,395 → 2,127 | 11,283 → 3,932 | 11,441 → 8,171 |
| Strict22 | 1,445 → 965 | 2,395 → 2,127 | 9,897 → 3,467 | 10,076 → 7,220 |
| Strict20, continuation | 1,457 → 969 | 2,159 → 1,867 | 11,354 → 3,932 | 10,120 → 7,168 |
| Strict20, common argument | 1,261 → 885 | 2,113 → 1,877 | 9,820 → 3,594 | 10,118 → 7,289 |

The four completed compiler result files record 612 exact-result executions: 272 on the four earlier bases, 136 on arity34 and the rejected nine-rule experiment, 136 on strict21/22, and 68 on the two strict20 variants. The nine-rule rows are retained as rejected-design evidence. The numbers do not establish an asymptotic or universal ordering of the accepted bases.

### 6.3 Storage layout

With one uniform record per literal Delta/application position, a contraction reuses up to \(\min(L_r,R_r)\) matched literal records. It saves parameter-root addresses before rewriting those records. Allocation and reclamation counts then become \(\max(R_r-L_r,0)\) and \(\max(L_r-R_r,0)\). No parameter subtree is recursively traversed for reuse.

Alternatively, Delta can be an immediate tag and only application positions require allocated records. Every nonroot application record still has exactly one parent pointer. A closed tree with \(N\) literal positions has \((N-1)/2\) application records. The same reuse arithmetic uses application-position counts. These storage choices preserve the literal term and reduction relation; they introduce no pointer aliasing between the two outputs of copying.

For the common-argument20 copier, fresh-RHS allocation including initial program/input import is

\[
37\nu+55+f.
\]

For either Strict21 or Strict22, total allocation under matched literal reuse is \(12\nu+57\), or \(6\nu+28\) with immediate Delta. These are different protocols and must not be compared as if they were the same measure. Fixed-rule record reuse is also investigated for interaction nets by Mackie and Sato [3]; no translation or equivalence of their calculus with this one is inferred from that connection.

## 7. Physical work and the space limitation

The operational model is a mutable tree of fixed-size records with parent pointers, an explicit free list, and a bounded-cost queue of enabled redex roots. Each accepted rule matches a fixed pattern, transfers each parameter root once, rewrites a bounded number of literal records, and updates a bounded number of ancestors. A contraction never performs unbounded inspection, cloning, or recursive disposal. Import and final serialization are separately charged tree traversals.

Thus primitive count has an implementation whose work is bounded above and below by constant multiples of that count, after initialization. The existing Python queue implementations do not execute exactly the same number of matcher operations under different strategies. A verified selected37 example, Copy L, takes seven contractions under both FIFO and LIFO but 684 versus 658 matcher visits.

If exact instruction equality is required, the report `research/lateral_strategy_oblivious_cost.md` gives a construction on an ideal address-word RAM: unroll the fixed bounded kernel loops, use sentinels for absent ancestors, and pad finite branches with actually executed no-ops. Each successful rule kernel, including bounded queue maintenance and selection, then executes a fixed count. The labelled-multiset theorem makes that executed work invariant. This construction is not implemented by the current Python. It is neither a wall-clock theorem nor a bit-cost theorem, and does not make an arbitrarily expensive external strategy-selection algorithm free.

**Peak storage is not invariant.** In selected37, starting from the literal tree \(F(\mathrm{Copy}(SL),\mathrm{Copy}(SL))\), finishing one side before the other takes 20 contractions with a peak of 107 literal records. Taking both initial growth steps first gives the same labels and 20 contractions with a peak of 117. With immediate Delta, the corresponding peaks are 53 and 58 application records. Exact traces are included. Allocation and reclamation totals agree.

Accordingly this result meets strategy-oblivious **total elementary work**, and gives strategy-oblivious cumulative storage events. It does not establish strategy-oblivious peak memory. If peak live memory must also be a unique quantity for each program/input, these calculi do not yet meet that additional requirement. Defining a maximum over schedules would be an extra semantic definition, not evidence that actual peaks agree.

## 8. Reproduction and next search boundary

Run the release verifier with Python's standard library:

```sh
python3 -O verify_lateral_calculus.py
python3 -O verify_lateral_calculus.py --examples --output reproduced_lateral_results.json
```

It replays the saved universal induction/adapter certificates, checks the expanded implementations and native partitions, checks the cost obstruction, and runs finite heap/compiler checks. The optional example flag reruns the selected 17-example suites for the four new strict bases. This is independent symbolic checking plus implementation evidence, not a proof-assistant formalization or a global minimality proof. The archive includes the preceding complete machine/I/O proof and its dependencies.

The next search should vary recursive distribution laws, native decoder structure, and direct use of Q4's common argument jointly. Overlapping candidates should carry labelled equal-work critical-join certificates and an appropriate global confluence proof. Unit-cost equal-length joins are the first target; positive weights are useful only with an explicit bounded operational realization. Whole-program compiler and storage measurements remain separate coordinates. The current results justify retaining the small-rule20/21/22 choices and the faster measured selected37 choice, rather than declaring one unqualified winner.

## Primary literature

1. Wouter Swierstra, *A correct-by-construction conversion from lambda calculus to combinatory logic*, Journal of Functional Programming, 2023, Section 4. [Publisher article](https://www.cambridge.org/core/journals/journal-of-functional-programming/article/correctbyconstruction-conversion-from-lambda-calculus-to-combinatory-logic/B2A7BCF12A7A5D52B294C78A6F04191F).
2. D. A. Turner, *Another algorithm for bracket abstraction*, Journal of Symbolic Logic 44(2), 1979, 267–270. [DOI](https://doi.org/10.2307/2273733). Different formulations must not be silently equated; see Lukasz Czajka, *On the equivalence of different presentations of Turner's bracket abstraction algorithm* (2015), [arXiv](https://arxiv.org/abs/1510.03794).
3. Ian Mackie and Shinya Sato, *In-place Graph Rewriting with Interaction Nets*, EPTCS 225, 2016, 15–24. [Paper](https://arxiv.org/pdf/1609.03641), [DOI](https://doi.org/10.4204/EPTCS.225.4).
