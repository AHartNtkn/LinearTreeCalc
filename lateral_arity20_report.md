# Strict self-returning three-parameter distribution

## Result

Two concrete eleven-rule calculi specialize self-returning distribution to
the original native normal inputs. Both retain the labelled one-step
diamond, so complete normalization length, primitive-label multiset, total
allocation, and total reclamation are independent of reduction order.

They have maximum literal RHS size20, total literal RHS size106, maximum
matching depth7, and maximum matched literal size13. Their syntax is still
`t ::= Delta | t t`, and their closed normal forms are exactly the original
`N ::= L | S N | F(N,N)`.

The two systems differ in the meaning of the fourth case parameter:

| Quantity | Continuation case20 | Common-argument case20 |
|---|---:|---:|
| Distribution prefix |`4nu-3` |`4nu-3` |
| Supplied substitution prefix |`4nu+8` |`4nu+6` |
| Copier contractions |`4nu+10` |`4nu+8` |
| Substitution fixed literals |57 |43 |
| Copier syntax positions |69 |55 |
| Copier total allocations, including initialization |`37nu+71+f` |`37nu+55+f` |

Here `nu=1+s+2f` counts native constructors. The common-argument variant
improves the decoder and substitution adapter; its ordinary three-handler
case adapter has larger fixed erasure overheads. The program measurements
below expose that tradeoff.

## 1. Native program forms and complete rules

Use the literal abbreviations

\[
L=\Delta,\quad Sx=\Delta x,\quad F(x,y)=\Delta xy,\quad K=SL,
\]

\[
\begin{aligned}
K_r&=F(L,r),&B(f,g)&=F(Sf,g),\\
C(f,g)&=F(F(L,f),g),&G(a;b,d)&=F(F(Sa,b),d),\\
Q_4(k,a,b,c)&=F(F(F(k,a),b),c).
\end{aligned}
\]

K is the closed native program `SL`; `K_r` is the template `F(L,r)`, which
also equals the literal application K r. None of these names adds syntax.

The first five rules are

\[
\begin{aligned}
K_rL&\to r,&K_r(Sx)&\to K_rx,&
K_r(F(x,y))&\to K_{K_rx}y,\\
B(f,g)z&\to f(gz),&C(f,g)z&\to(fz)g.
\end{aligned}
\]

For the common-argument variant, case analysis has rules

\[
\begin{aligned}
Q_4(k,a,b,c)L&\to (K_{K_ac}b)k,\\
Q_4(k,a,b,c)(Sx)&\to (K_{K_{bx}c}a)k,\\
Q_4(k,a,b,c)(F(x,y))&\to (K_{K_{(cx)y}b}a)k.
\end{aligned}
\]

Thus k is supplied to the selected handler after its native children. For
the continuation variant only, replace each displayed RHS `r k` by `k r`.
Both orientations transfer every parameter exactly once.

The three distribution rules, common to both variants, are

\[
\begin{aligned}
G(a;b,d)L&\to G(a;bL,dL),\\
G(a;b,d)(Sx)&\to\bigl(G(a;S(Sb),S(Sd))L\bigr)x,\\
G(a;b,d)(F(x,y))&\to\bigl(G(a;S(Sb),S(Sd))(Sx)\bigr)y.
\end{aligned}
\]

Their literal RHS sizes are12,19,20. The stored input decomposition remains
native: no rule accepts every active application as if it were a normal
constructor. Consequently the erasure-of-divergence obstruction identified
in `lateral_strategy_oblivious_cost.md` does not apply.

## 2. Distribution law

For normal native v and arbitrary coefficient terms,

\[
G(a;b,d)v\to^{P(v)}G(a;bv,dv).
\]

In the stem case, the stem rule and leaf rule give
`G(a;B(b,L),B(d,L))x`, because `(S(Sb))L=B(b,L)` literally. Induction on x
and two B contractions establish `P(Sx)=4+P(x)`.

For the fork, the fork rule gives `(G(a;SSb,SSd)(Sx))y`. Expanding the stem
rule and then the leaf rule yields

\[
\bigl(G(a;B(S(Sb),L),B(S(Sd),L))x\bigr)y.
\]

Induction on the exact child x, followed by two B steps, gives
`G(a;B(b,Sx),B(d,Sx))y`. Induction on y and two further B contractions
finish the proof. The primitive fork overhead is7; only x and y are used
as induction subjects in the saved certificate.

Thus

\[
P(L)=1,\quad P(Sx)=4+P(x),\quad
P(F(x,y))=7+P(x)+P(y),\quad P(v)=4\nu(v)-3.
\]

## 3. The common-argument decoder and ordinary case adapter

Let `I=C(K,L)`. The optimized pair-application decoder is

\[
E=Q_4(L,L,L,S(SK)).
\]

It has19 syntax positions and obeys `E(F(u,v)) ->^5 u v` for arbitrary u,v.
After the case rule and two leaf erasures, the expression is
`(S(SK))u v L`. The first two arguments form the literal program
`B(K,u)v`; its B contraction gives `K_(u v)L`, and K.0 returns u v.

Define

\[
U(p,q)=B(E,G(I;p,q)),\qquad \mathrm{Copy}=U(L,I).
\]

The distribution endpoint of U is `E(G(I;pv,qv))`. E first produces
`B(I,pv)(qv)`; B and identity then give `(pv)(qv)`. Together with the
leading B there are9 additional contractions. Copy adds the two identity
contractions in its right branch, giving the exact costs in the table.

Ordinary three-handler case analysis is derived by

\[
\overline Q(a,b,c)=
Q_4(L,K_a,B(K,b),B(S(SK),c)).
\]

The selected wrappers have exact prefixes

\[
K_aL\to a,\qquad B(K,b)xL\to^2 bx,\qquad
B(S(SK),c)xyL\to^3 cxy.
\]

For normal handlers, erasing the two unselected wrappers gives the complete
directed case-prefix costs

\[
\begin{aligned}
\overline Q(a,b,c)L&\to^{12+\nu(b)+\nu(c)}a,\\
\overline Q(a,b,c)(Sx)&\to^{11+\nu(a)+\nu(c)}bx,\\
\overline Q(a,b,c)(F(x,y))&\to^{10+\nu(a)+\nu(b)}cxy.
\end{aligned}
\]

These are prefix statements to possibly active selected computations.
The independent case-adapter certificate checks the exact literal endpoints
and cost polynomials. It uses the normal-erasure theorem only after checking
the three strict K clauses and validating that each erased expression is a
native template over explicitly declared normal holes.

The continuation variant instead uses `Q(a,b,c)=Q4(I,a,b,c)` and
`E=Q(L,L,I)`. That E takes7 reductions and has33 positions. Its Q adapter
has less fixed erasure work, explaining why the common-argument change
does not improve every benchmark coordinate.

## 4. Strategy-oblivious work and completeness

For each table, the independent pattern audit checks1,133 nontrivial
overlaps and finds none. Every primitive parameter has one position on
each side. Disjoint contractions commute; a contraction below an outer
parameter has exactly one residual after that parameter is transferred.
The same two primitive labels occur on the commuting paths. Hence these
systems have the same labelled one-step diamond as the earlier strict
eleven-rule calculi.

Induction on an exhibited normalizing length gives confluence, weak
normalization implies strong normalization, and every complete reduction
has the same label multiset. Therefore unit work, positive rule-weighted
work, and fixed-record allocation/reclamation totals are strategy
independent. This does not imply equality of peak live storage or of the
bookkeeping performed by different queue implementations.

The39 symbolic native prefix classes establish exhaustive root coverage.
Induction on proper subterms then gives exactly the original native normal
forms. The complete earlier abstraction/controller proof applies using
the supplied normal Q and U adapters. In the strict systems, an infinite
machine simulation prefix again excludes a normal form by the recovered
strong-normalization implication; the nine-rule root-guard repair is not
needed here.

## 5. Exact copying allocation

For the common-argument copier, the invariant labels are

\[
\begin{aligned}
G.0&=\nu,&G.1&=s+f,&G.2&=f,\\
B&=2s+4f+3,&C&=2,&K.0&=5,&Q.2&=1.
\end{aligned}
\]

Weighting them by literal RHS sizes12,19,20,2,2,0,13 gives
`35+35s+71f` allocated records during reduction. The complete initial
application has `55+2nu` records. Thus

\[
\mathrm{AllocatedTotal}=37\nu+55+f.
\]

The final pair has `4nu+1` records, so reclamation is `33nu+54+f`.
The continuation variant has the same shape-dependent coefficients and16
additional total allocations. Both formulas were checked on every native
tree through six constructors with FIFO and LIFO scheduling.

## 6. Program measurements

Each variant passed76 copying heap runs,72 compiler assertions including39
beta examples, and17 exact-result program executions. Saved proof replay
also passes with Python optimization enabled. The supplied compiler still
uses derived ordinary Q; it has not been redesigned to exploit Q4's common
argument directly in recursive handlers.

| Metric | Continuation20 | Common-argument20 |
|---|---:|---:|
| Strip program positions |289 |289 |
| Size program positions |1,457 |1,261 |
| Equality program positions |2,159 |2,113 |
| Size F(L,L), contractions / FIFO peak |11,354 /3,427 |9,820 /2,995 |
| Equal F(L,L),F(L,L), contractions / FIFO peak |10,120 /4,271 |10,118 /4,253 |
| Strip S^8 L, contractions / FIFO peak |2,646 /473 |2,696 /455 |

The common-argument variant improves the reported decoder, substitution,
copying, size-program, and equality-program quantities, but its Strip
execution takes more contractions. Neither table establishes a universal
program-performance ordering.

## Reproduction

```sh
python3 research/lateral_arity20_verify.py
python3 research/lateral_arity20_env_verify.py
python3 research/lateral_arity20_env_case.py
python3 -O research/lateral_arity20_env_verify.py --check research/lateral_arity20_env_certificates.json
python3 -O research/lateral_arity20_env_case.py --check research/lateral_arity20_env_case_certificates.json
```

The implementation, expanded rules, induction certificates, and saved
results use the prefixes `lateral_arity20` and `lateral_arity20_env`.
No source or result of the earlier checkpoints was changed.
