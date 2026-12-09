# Strategy-oblivious elementary work: independent audit

## Conclusions

The eleven-rule native-constructor systems have a labelled residual diamond. Consequently every complete normalization has the same primitive-rule multiset. This proves strategy independence of contraction count and of fixed per-rule structural event vectors, including cumulative allocation and reclamation under either audited allocation protocol.

It does not prove equal peak live storage or equal instruction counts for the existing Python scheduler. Both fail in explicit examples below. An optional padded word-RAM implementation can make each successful contraction, including bounded queue maintenance, take a fixed number of instructions. That is an implementation construction, not a property already measured in Python.

The nine-rule raw-syntax experiment fails even the weaker requirement of strategy-independent strictly-positive additive primitive work. Its eraser admits two normalizations whose equality would force both erasure rules to have zero work.

The strict21 and strict22 alternatives restore the labelled diamond. Strict22 is a fusion of two strict21 steps, giving a universal normalization-work comparison for identical literal programs, rather than only benchmark comparisons. Under literal-record reuse their cumulative allocation counts are identical.

## 1. The exact invariant

Consider a finite first-order term rewriting system whose left patterns are linear, whose distinct nonvariable pattern positions have no overlaps, and in which every rule variable has exactly one position on each side. A position is a finite left/right path from the term root. Rule variables name arbitrary matched subtrees; they are proof variables, not additional runtime syntax.

Two distinct enabled contractions have a one-step commuting square with the same two rule labels exchanged:

* At disjoint positions, each rewrite leaves the other matched subtree unchanged.
* If one position extends the other, nonoverlap places the inner redex below a variable of the outer pattern. The variable's exactly-one RHS position transfers that subtree once. Thus the inner redex has exactly one residual, with the same label. Reducing the inner redex first preserves the outer match because matching stops at the variable.

To obtain normalization invariance, take an exhibited normalization of length n and an arbitrary enabled contraction. Commute that contraction past each step in the exhibited normalization until it is the same contraction as a step of the path. Its unique residual cannot persist to the normal endpoint. The resulting path starts with the arbitrary contraction and has the same n labels. Repeating the argument after the first step proves that every available contraction removes exactly one label from the remaining multiset. Every reduction therefore finishes after n steps with the same label multiset and the same normal form. This argument also proves that weak normalization implies strong normalization.

Let m_r(t) be the number of contractions labelled r in a complete normalization. For any fixed vector k_r associated with the actual local implementation of r,

\[
W(t)=\sum_r m_r(t)k_r
\]

is independent of the chosen enabled redexes. Useful coordinates include successful-pattern positions, parameter-root transfers, literal RHS writes, allocations, and reclamations. This statement does not make an unbounded rewrite elementary. The fixed vector exists here because each pattern and RHS is finite and each variable is transferred exactly once.

For a uniform record for each literal Delta and application, let L_r and R_r count nonvariable positions in rule r. Two audited protocols give different invariant vectors:

| Protocol | Allocation events per contraction | Reclamation events per contraction | Reused records |
|---|---:|---:|---:|
| Allocate the fixed RHS, then release the fixed LHS | R_r | L_r | 0 |
| Reuse fixed LHS records for the fixed RHS | max(R_r−L_r,0) | max(L_r−R_r,0) | min(L_r,R_r) |

The second protocol retags uniform records. With Delta stored as an immediate tag and records allocated only for applications, use application-position counts in the same formulas. All parameter subtrees retain their existing application records. No contraction traverses a parameter subtree to perform these operations.

These are allocation events, not requests for fresh addresses from the backing arena. Free-list reuse can satisfy an allocation event without extending the arena. The greatest address capacity required can vary with the peak live count.

## 2. Two implementation quantities that are not invariant

### 2.1 Existing matcher and queue overhead

In the earlier selected37 heap, `Copy L` gives:

| Measurement after initialization | FIFO | LIFO |
|---|---:|---:|
| Contractions | 7 | 7 |
| Primitive labels | G.0:1, C:3, K.0:3 | identical |
| Calls to `_find_rule` | 23 | 20 |
| Pattern visits | 684 | 658 |
| Allocations | 13 | 13 |
| Reclamations | 53 | 53 |

The same rule profile can cause different intermediate queue-refresh work. The current matcher also attempts multiple patterns, so the largest successful LHS is not the maximum total number of reads made by its dispatcher.

Nevertheless the rule table, pattern depths, fixed RHS sizes, ancestor-update depth, and record-field counts are fixed constants. Queue maintenance after a contraction visits only a bounded number of newly written records and ancestors. With bounded-cost ready-redex selection, the word-RAM work is therefore bounded above and below by positive constant multiples of the number of contractions, after initialization. This is a bounded-cost correspondence, not exact instruction equality for the existing code.

### 2.2 Peak live storage

Let u be `Copy (S L)` in selected37 and start with `F(u,u)`, where the two displayed u terms use distinct stored records. The initial term has 97 literal records. Normalizing each u takes ten contractions, its first G.1 step increases the live count by ten, and its later steps shrink it.

| Schedule | Contractions | Peak literal records | Peak application records with immediate Delta |
|---|---:|---:|---:|
| Finish the left u, then finish the right u | 20 | 107 | 53 |
| Take each u's first G.1 step before finishing either | 20 | 117 | 58 |

Both schedules have identical primitive multisets, allocation totals, reclamation totals, and normal results. This disproves strategy-independent peak storage for these systems; it does not claim an impossibility theorem for every conceivable calculus.

The complete traces and heap states for both counterexamples are checked by `lateral_strategy_oblivious_cost.py` and saved in its results JSON.

## 3. Why the nine-rule eraser cannot be repaired by positive rule costs

The nine-rule eraser uses

\[
K_rL\to r,\qquad K_r(xy)\to K_{K_rx}y.
\]

For the same closed term `K_L (K_L L)`, two complete normalizations end at L:

| First choice | Rule counts | Total contractions |
|---|---|---:|
| Inspect the argument's raw application syntax first | 3 K.A + 4 K.L | 7 |
| Contract the inner K.L first | 2 K.L | 2 |

If fixed nonnegative rule costs made these two histories equal, then

\[
3w(K.A)+2w(K.L)=0.
\]

Hence both erasure costs would be zero. No strictly-positive additive rule cost can restore strategy-independent normalization work. The saved trace checker verifies the exact term, both histories, labels, and final result.

A general constraint explains why strictness returns in the eleven-rule repair. Suppose a confluent reduction relation has the same finite additive work on all complete normalizations, and each step has cost at least epsilon > 0. If t normalizes with work W, confluence gives a normalizing continuation from every finite reduct of t. Every finite prefix therefore has work at most W and length at most W/epsilon. An infinite reduction is impossible. In a finite rule table with positive fixed rule costs, the required epsilon is their minimum.

Thus successful erasure of a divergent argument is incompatible with these assumptions when contextual reduction allows indefinitely reducing that argument first. This conclusion concerns strictly-positive strategy-oblivious work, not ownership.

The saved independent nine-rule audit supplies exactly such a closed example: with `D=U(I,I)` and `Omega=D D`, its certified positive-length macro cycle lifts to a finite nonempty elementary cycle. Hence `K_L Omega` has both an infinite reduction in its argument and a finite syntax-erasing reduction to L. Together with ground confluence, this rules out any strategy-independent normalization work with a uniform positive lower bound per elementary step, even if its step cost is allowed to depend on more than the rule label. The small seven-step/two-step example above is the simpler obstruction for fixed per-rule costs.

## 4. Optional exact instruction-count realization

Fix an ideal word-RAM whose words hold record addresses, whose record fields and free-list operations cost constant instructions, and whose selected redex address is supplied in bounded work. Import the initial term once and maintain parent pointers and an intrusive queue of enabled redex roots. A record has a fixed number of fields. Delta can use either its own record or an immediate tag.

For any one rule, successful matching, record reuse, RHS construction, and queue refresh have input-independent finite bounds. Unroll all loops controlled by rule syntax, pattern depth, or the bounded list of affected ancestors. Replace missing ancestor addresses with a reserved sentinel and guard writes to that sentinel. The resulting kernel has a finite acyclic control-flow graph. Its branches still depend on tags, queue positions, and empty-free-list tests, but none can trigger an unbounded traversal.

A finite acyclic instruction graph can be padded to equal path lengths: unfold it to a finite decision tree, compute each leaf's remaining instruction deficit, and insert that many actual no-op instructions before its return. This produces a fixed instruction count c_r for the kernel of rule r. Padding the different rule kernels further gives one common count C if desired. Ready-redex selection and bounded dispatch can be included in that same construction. Initialization and final serialization remain separately accounted finite traversals.

The labelled-diamond theorem then yields exact word-RAM kernel work sum_r c_r m_r(t), or C times the contraction count. The padding executes instructions; it is not an auxiliary price assigned to hidden tree copying or freeing.

This is an existence construction, not a claim that the Python programs already implement padded kernels. It is also not a wall-clock or bit-complexity theorem: an unbounded address space requires the stated word-RAM convention. A strategy that spends arbitrarily long deciding which enabled redex to choose adds its own work; no calculus can make that external decision procedure free. FIFO, LIFO, or a supplied valid redex address meet the bounded-selector assumption.

Exact padding is optional and can waste work. The primitive contraction count and fixed structural-event vector already give objective operational quantities, with a bounded physical-cost implementation.

## 5. Independent strict21/strict22 comparison

The architecture agent's strict variants use native-constructor input patterns again. Their exact LHS table is orthogonal, and every parameter is transferred once. The preceding strategy-invariance theorem therefore applies to every term, including open proof templates, whenever it has a normal form.

The only differing rule is G.1. In strict21 it is

\[
G(a,c;b,d)(Sx)\to (G(a,c;S(Sb),S(Sd))L)x.
\]

The G.0 contraction at the left child of this RHS gives literally

\[
G(a,c;B(b,L),B(d,L))x,
\]

which is the strict22 G.1 RHS. All other rule trees and all native program trees are identical. Expanding each strict22 G.1 into these two strict21 steps simulates every normalization. Conversely the extra strict21 intermediate term contracts to the same strict22 RHS using the common G.0 rule, so every strict21 step is strict22-convertible. Confluence and the identical normal-form grammar give the same normal-form reachability and results in both systems.

Write g1(t) for the invariant strict22 G.1 count. Labelled normalization invariance gives the universal relations

\[
T_{21}(t)=T_{22}(t)+g1(t),\qquad
m_{21}(G.0)=m_{22}(G.0)+g1(t),
\]

with every other label count equal. Per strict22 G.1, this fusion saves:

| Structural event | Strict21 minus strict22 |
|---|---:|
| Contractions | 1 |
| Successful-pattern positions | 15 |
| Parameter-root transfers | 4 |
| Fixed RHS literal writes | 11 |
| Fresh-RHS allocation events | 11 |
| Fresh-RHS reclamation events | 11 |
| Allocation events with literal reuse | 0 |
| Reclamation events with literal reuse | 0 |
| Rewritten/reused literal records | 11 |
| Allocation events with immediate Delta and reuse | 0 |
| Reclamation events with immediate Delta and reuse | 0 |
| Rewritten/reused application records | 7 |

This is a genuine trade-off between maximum primitive size and aggregate primitive work. Maximum literal RHS size rises from 21 to 22; total literal RHS syntax rises from 106 to 108. The allocator result is protocol-sensitive: fusion removes eleven intermediate literal writes, but reuse already avoids allocating those intermediate records afresh.

For either variant's complete copier on a native tree v with nu native nodes, the certified primitive-label polynomial gives

\[
\begin{aligned}
\text{reduction allocations with literal reuse}&=10\nu-6,\\
\text{initial literal records}&=63+2\nu,\\
\text{total literal-record allocations}&=12\nu+57,\\
\text{total application-record allocations with immediate Delta}&=6\nu+28.
\end{aligned}
\]

These include importing the literal program and input. Here nu = 1+s+2f, with s native stem nodes and f native fork nodes. Immediate-Delta allocation improves on selected37's `6nu+16+2f` when f >= 7, ties at f = 6, and exceeds it below that threshold. The earlier balanced31's `6nu+21−f` is smaller for every native input. This comparison concerns allocation events only, not all operation counts.

## 6. Reproduction and scope

Run from the project root:

```sh
python3 -O research/lateral_strategy_oblivious_cost.py
python3 -O research/lateral_strategy_oblivious_strict.py
```

The first checks the exact scheduling, peak-space, and nine-rule obstruction traces. The second independently checks both strict rule tables and saved induction certificates; replays the literal fusion diagram; derives the event-vector difference and copier allocation polynomials; and tests 76 paired cases, giving 152 heap runs. Each pair uses the same native input and either FIFO or LIFO scheduling in both variants. All checks pass with Python assertions disabled.

The mathematical conclusions rely on the displayed proofs and finite symbolic certificates. The finite heap tests detect implementation discrepancies; they are not used to infer the universal labelled-diamond or fusion theorems. No global minimality, strategy-independent peak space, or equal Python instruction count is claimed.
