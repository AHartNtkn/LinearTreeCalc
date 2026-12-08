# Self-form distribution with strategy-independent normalization cost

## Result

The raw-syntax nine-rule experiment does not satisfy the requirement that
normalization work be independent of reduction strategy. Two native-input
specializations repair that defect while retaining its simpler distribution
invariant. The principal specialization has eleven rules, maximum literal
RHS size 21, total literal RHS size 106, and matching depth five. A
22-literal specialization trades a slightly larger stem rule for fewer
reductions and allocations.

Both systems are orthogonal and transfer every rule parameter exactly once.
Their closed normal forms are the original native trees, and every complete
normalization has the same primitive-rule multiset. Consequently contraction
count and total allocation/reclamation are intrinsic to the starting term.
No claim of strategy-independent peak live storage is made.

## 1. Complete 21-literal calculus

Runtime syntax is still `t ::= Delta | t t`. Define literal abbreviations

\[
L=\Delta,\quad Sx=\Delta x,\quad F(x,y)=\Delta xy,
\]
\[
K_r=F(L,r),\quad B(f,g)=F(Sf,g),\quad C(f,g)=F(F(f,g),L),
\]
\[
Q(a,b,c)=F(F(a,b),Sc),\qquad G(a,c;b,d)=F(F(a,c),F(b,d)).
\]

The first eight rules are

\[
\begin{aligned}
K_rL&\to r,\\
K_r(Sx)&\to K_rx,\\
K_r(F(x,y))&\to K_{K_rx}y,\\
B(f,g)z&\to f(gz),\\
C(f,g)z&\to(fz)g,\\
Q(a,b,c)L&\to K_{K_ac}b,\\
Q(a,b,c)(Sx)&\to K_{K_{bx}c}a,\\
Q(a,b,c)(F(x,y))&\to K_{K_{(cx)y}b}a.
\end{aligned}
\]

The new three distribution rules are

\[
G(a,c;b,d)L\to G(a,c;bL,dL),
\tag{G0}
\]
\[
G(a,c;b,d)(Sx)\to
\bigl(G(a,c;S(Sb),S(Sd))L\bigr)x,
\tag{G1}
\]
\[
G(a,c;b,d)(F(x,y))\to
\bigl(G(a,c;S(Sb),S(Sd))(Sx)\bigr)y.
\tag{G2}
\]

Their fixed RHS sizes are 13, 20, and 21 respectively. The largest LHS has
13 fixed records; the sum of all LHS sizes is 104. The fixed RHS total is
106, versus 114 in the earlier balanced 31 presentation. Every parameter
has exactly one position in each side of its rule.

This is binary syntax recursion specialized to the stable native
constructors. In particular, no primitive pattern accepts an arbitrary
active application as data. That restriction is essential to the recovered
residual diamond.

## 2. Distribution theorem and exact prefixes

For every native normal tree v and arbitrary coefficient terms,

\[
G(a,c;b,d)v\to^{P(v)}G(a,c;bv,dv).
\tag{D}
\]

Coefficient reductions are postponed during this directed prefix. In the
stem case, G1 followed by G0 produces

\[
G(a,c;B(b,L),B(d,L))x,
\]

because `(S(Sb))L=B(b,L)` is literal tree equality. Apply induction to x
and contract B twice. Thus `P(Sx)=4+P(x)`.

For the fork, G2 followed by the stem computation on the exact literal left
subtree Sx produces

\[
G(a,c;B(b,Sx),B(d,Sx))y.
\]

Apply induction to y and contract B twice. This gives
`P(F(x,y))=7+P(x)+P(y)`. The independent certificate expands the stem
computation explicitly, so its only induction invocations are on the exact
native children x and y.

With s and f the native stem and fork counts,

\[
P(L)=1,\qquad P(v)=1+4s+8f=4\nu(v)-3.
\]

As in the nine-rule construction, put

\[
I=C(SL,L),\quad E=Q(L,L,I),\quad
R=Q(L,L,K_I),\quad J=Q(L,L,K_E),
\]
\[
U(p,q)=B(J,G(L,L;p,q)),\qquad
\mathrm{Copy}=B(R,G(L,L;I,I)).
\]

Strict native erasure takes `nu(v)` contractions, rather than the raw
syntax eraser's `2nu(v)-1`. The fixed decoder control F(L,L) therefore costs
three erasure contractions rather than five. Literal checking gives

\[
R(G(L,L;u,v))\to^8F(u,v),\qquad
J(G(L,L;u,v))\to^{11}uv.
\]

Consequently, for native v,

\[
U(p,q)v\to^{4\nu(v)+9}(pv)(qv),
\]
\[
\boxed{\mathrm{Copy}\ v\to^{4\nu(v)+10}F(v,v).}
\]

The U expression is a directed prefix to a possibly active target; it does
not give the total cost of arbitrary p and q. The copy target is normal, so
the labelled-diamond theorem below makes its count the cost of every complete
copying reduction. The copier has 63 syntax positions; U has 51 fixed
positions and its two parameter positions.

## 3. Labelled diamond and objective work

The eleven LHS patterns are unchanged from the earlier balanced native
partition. Independent first-order unification checks all 1,133 nontrivial
nonvariable overlaps and finds none. Every LHS is linear and every matched
parameter is transferred once to its RHS.

Consider two distinct coinitial contractions. At disjoint tree positions
they commute. If one is below the other, absence of nonvariable overlaps
places it below exactly one parameter of the outer rule. Exactly-once
transfer leaves exactly one residual inner redex, with the same rule label;
the outer redex also has one residual after the inner step. The two paths
therefore join with precisely the same two labels, in opposite order.

This proves a labelled one-step diamond on all terms, including open proof
templates. Induction on an exhibited normalization length shows that every
available step decreases the remaining length by one. The same induction,
using the commuting label pair, preserves the multiset of remaining labels.
Thus:

- The system is confluent.
- If a term has a normal form, every reduction strategy that keeps taking
  available steps reaches it.
- All complete reductions have the same length and rule-label multiset.
- Any fixed per-rule structural event vectors give the same total normalization events.
- Fixed RHS and LHS record counts give the same total allocation and
  reclamation under all complete reductions.

This is a sufficient construction, not a theorem that overlaps are forbidden
in every calculus with objective cost. A different system could instead prove
that its overlapping reductions have joins with equal work.

The closed normal forms are exactly `N ::= L | S N | F(N,N)`. Each of the
27 symbolic native argument triples matches exactly one rule. The independent
checker confirms both matches and the absence of latent matches requiring
additional information about a class's independent holes. Together with
induction on proper subterms, this proves the whole normal-form claim rather
than a bounded-tree test.

## 4. Exact allocation

For the 21-literal copier, the invariant primitive counts are

\[
\begin{aligned}
G.0&=1+s+2f,&G.1&=s+f,&G.2&=f,\\
B&=1+2s+4f,&C&=3,&K.0&=7,\\
K.2&=1,&Q.2&=1.
\end{aligned}
\]

All other counts are zero. Weighting these labels by literal RHS sizes gives
`43+37s+75f` new records during reduction. Initializing the complete input
application uses `65+2s+4f` records. Hence

\[
\operatorname{AllocatedTotal}(v)=108+39s+79f
=39\nu(v)+69+f.
\]

Reclamation is `103+35s+71f`; subtracting it leaves exactly
`5+4s+8f=4nu(v)+1` records for the final literal pair. The checker derives
these polynomials from the actual proof labels, independently of the kernel.

The fixed-record storage invariant and bounded local queue maintenance are
the same as in the earlier eleven-rule construction. A successful LHS
pattern has at most thirteen fixed literal positions. The finite dispatcher
has an input-independent bound on reads; a contraction allocates at most 21
literal records under the fresh-RHS protocol.
No parameter subtree is cloned, recursively freed, or structurally compared
in one step. Initial import and final serialization remain separate tree
traversals. The primitive work bound applies to every history; neither
physical queue bookkeeping counts nor peak live records are claimed identical
across all scheduling implementations.

## 5. The 22-literal specialization

Replace only G1 by

\[
G(a,c;b,d)(Sx)\to G(a,c;B(b,L),B(d,L))x.
\]

This contracts the earlier G1/G0 sequence into one elementary rule; its
expanded RHS has 22 fixed records. It is still a bounded balanced rewrite,
and the identical LHS table retains the same labelled diamond.

Its exact native recurrences are

\[
P(L)=1,\quad P(Sx)=3+P(x),\quad
P(F(x,y))=6+P(x)+P(y),
\]

so the distribution prefix is `1+3s+7f`, the U prefix `13+3s+7f`, and
the complete copy cost `14+3s+7f`. Total copying allocation is

\[
108+28s+68f=28\nu+80+12f.
\]

Relative to the 21-literal variant, the 22-literal variant saves exactly
`s+f` contractions and `11(s+f)` allocated records per copying computation.
It increases total RHS syntax from 106 to 108. These formulas make the
primitive-size/runtime trade-off explicit.

There is a stronger comparison for arbitrary programs, not just copying.
Every 22-variant G1 contraction expands to a 21-variant G1 contraction
followed by the displayed inner G0 contraction. The expanded RHS is literally
the 22-variant RHS. All other rules, the native program encodings, and all
normal forms are identical. Conversely, each 21-variant step is convertible
in the 22 system. Confluence therefore gives exactly the same normal-form
behavior for every term in the two calculi.

Let `g1(t)` be the number of G1 contractions in a complete 22-variant
normalization. Expanding that normalization and using the 21-variant label
invariance proves

\[
T_{21}(t)=T_{22}(t)+g1(t).
\]

The G0 count increases by g1(t); every other label count is unchanged. In
the reference implementation that allocates every fixed RHS record before
reclaiming the LHS records, the corresponding allocation and reclamation
totals each increase by `11*g1(t)`. This statement is about that allocation
protocol; a heap that overwrites matched records in place has different
allocation events. The contraction-count comparison is independent of that
heap choice. The 22 variant therefore has a universal nonincrease in
contractions for the same literal program and input, at the price of one
additional record in the largest primitive RHS.

## 6. Full-native completeness and strictness

The proved native U law, together with I and K, supplies the same normal
bracket compiler as the earlier eleven-rule report. B/C linear abstraction
and normal suspension are unchanged. Therefore the complete serializer,
finite machine controller, output collector, parser, and cleanup definitions
in `native_11_io.md` instantiate in either strict variant using its own U.
They do not assume the earlier G law.

For a halting machine, the finite native prefixes produce the exact output
tree. For a nonhalting machine, the explicit transition prefixes produce an
infinite elementary reduction. Here the labelled diamond does imply that
weak normalization entails strong normalization, so this infinite reduction
rules out every normal form. No root-guard repair or choice of a particular
normalizing runtime strategy is needed for that argument.

It follows that both variants represent exactly all partial computable
functions `N -> N`, over the entire native domain including executable normal
programs. Primitive structural reflection, self-inspection, and E's direct
evaluation of actual program trees are preserved. Copying and erasure remain
explicit finite traversals.

Strictness has returned: a divergent active argument cannot be erased to a
normal result. This is consistent with the objective-cost requirement. More
generally, suppose a confluent finite rule system has positive rule costs and
one total cost for every complete normalization. If a weakly normalizing term
had an infinite reduction, each finite prefix would still have a normalizing
continuation by confluence. With a positive minimum rule cost, those complete
histories would have arbitrarily large cost, contradicting the fixed total.
Thus objective positive work under unrestricted contextual reduction forces
weak normalization to imply strong normalization, independently of how that
property is proved.

## 7. Reproduction and measured trade-offs

For each variant, the complete kernel, explicit heap, and normal-program
compiler have matching names `lateral_architecture_strict21` or
`lateral_architecture_strict22`. Each has an expanded `_rules.json`, saved
`_certificates.json`, proof results, and execution results. The independent
checker is `lateral_architecture_strict_certificate.py`.

Each variant passes 179 kernel checks, 72 compiler checks, 230 heap runs, and
all 17 supplied program examples. Heap checks use both FIFO and LIFO and
verify the invariant copy count on every tested native input. On
`K_L(I L)` both schedules take three contractions with the same labels.

The independent proof checker verifies six native induction cases, four
adapters, normal-root coverage, all nonvariable overlaps, exact rule balance,
and allocation/reclamation polynomials. It passes with Python assertions
disabled. It is an independent executable checker, not a proof-assistant
kernel formalization.

Under the unchanged earlier compiler, both variants produce the same program
sizes: Strip 273, Size 1,445, Equal 2,395 syntax positions. FIFO measurements:

| Computation | Strict 21 contractions | Strict 22 contractions | Peak records, both |
|---|---:|---:|---:|
| Size F(L,L) | 11,283 | 9,897 | 3,535 |
| Equal F(L,L),F(L,L) | 11,441 | 10,076 | 5,255 |
| Strip S^8 L | 2,522 | 2,186 | 489 |

These tests do not show a runtime improvement over the previous selected37
basis. They establish a smaller primitive presentation satisfying objective
normalization cost. Compiler improvements are a separate comparison and can
change these program sizes and measured costs.

```sh
python3 research/lateral_architecture_strict21.py --self-test
python3 research/lateral_architecture_strict21_heap.py --self-test
python3 -O research/lateral_architecture_strict_certificate.py --variant 21
python3 research/lateral_architecture_strict21_programs.py --self-test --size-examples --equal-examples --strip-depth 8
```

Replace 21 by 22 to reproduce the other variant. Neither construction claims
global minimality in rule count, maximum rule size, total syntax, or execution
cost.
