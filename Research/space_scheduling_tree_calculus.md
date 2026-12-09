# Peak-space scheduling in the elementary tree calculi

## Results

The current calculus admits useful exact scheduling methods, but the tree grammar does not force an easy dependency order.

1. Executing any enabled non-growing contraction immediately preserves the minimum attainable peak at completed-rewrite boundaries. This includes zero-change rules.
2. Choosing the smallest positive size change afterward is not optimal. A 27-record native term has minimum peak 39, whereas every least-current-growth schedule reaches 41. An explicit family has an unbounded additive gap.
3. Every normalizing computation in the orthogonal, exactly-once systems has an exact finite event DAG. Its topological orders are precisely its reduction schedules. Edge histories must accumulate through collapsing rules; recording only the last writer is insufficient.
4. Exact optimization need branch only on positive-growth events. If their number is g, at most 2^g states suffice, with polynomial work per state once the event DAG is given.
5. Independent event chains admit an exact O(T log T) scheduler. Given a reduced decomposition into disjoint unions and ordinal sums, exact schedule construction takes O(T^2 log T); recognition and independent decomposition checking have additional polynomial costs. Both algorithms and checkers are implemented.
6. General native computations do not always have that order structure, even after eliminating non-growing choices: a 35-record term has an induced N among its positive events.
7. For the present 20-position calculus, a boundary-optimal schedule is within 20 literal records of allocation-before-reclamation optimality. An exact solver for that latter convention is also supplied.

No polynomial-time algorithm or hardness theorem is claimed for every event order realizable by the calculus. The N examples rule out one proposed tractable class, not all possible algorithms.

## 1. Precise model and source calculus

The concrete experiments use the previously supplied common-argument twenty-position calculus, whose frozen table is `prior/research/lateral_arity20_env_rules.json`. Runtime syntax is

\[
t ::= \Delta\mid tt.
\]

Each constant position and application position occupies a distinct stored record. Accordingly,

\[
|\Delta|=1,\qquad |uv|=1+|u|+|v|.
\]

Literal tree equality does not identify the stored records assigned to equal subtrees. Python immutable terms in the diagnostic algorithms are memoization keys; record counts always count syntax positions, including repeated equal subtrees.

The principal measure for a complete reduction \(\rho:t=t_0\to\cdots\to t_T=n\) is

\[
P_b(\rho)=\max_{0\le j\le T}|t_j|,
\qquad S_{\min}(t)=\min_\rho P_b(\rho).
\]

This counts completed-rewrite-boundary records. Section 9 treats transient allocation separately. Optimizer working memory and the storage of an offline schedule are not silently included in this count.

For reference, use native abbreviations

\[
\begin{aligned}
L&=\Delta,&Sx&=\Delta x,&F(x,y)&=\Delta xy,\\
K_r&=F(L,r),&B(f,g)&=F(Sf,g),&C(f,g)&=F(F(L,f),g),\\
G(a;b,d)&=F(F(Sa,b),d),&&Q_4(k,a,b,c)=F(F(F(k,a),b),c).
\end{aligned}
\]

Application associates left. The semicolon merely groups parameters. All abbreviations expand into literal native syntax. The eleven rules are

\[
\begin{aligned}
K_rL&\to r,&K_r(Sx)&\to K_rx,&K_r(F(x,y))&\to K_{K_rx}y,\\
B(f,g)z&\to f(gz),&C(f,g)z&\to(fz)g,\\
Q_4(k,a,b,c)L&\to(K_{K_ac}b)k,\\
Q_4(k,a,b,c)(Sx)&\to(K_{K_{bx}c}a)k,\\
Q_4(k,a,b,c)(F(x,y))&\to(K_{K_{(cx)y}b}a)k,\\
G(a;b,d)L&\to G(a;bL,dL),\\
G(a;b,d)(Sx)&\to(G(a;S(Sb),S(Sd))L)x,\\
G(a;b,d)(F(x,y))&\to(G(a;S(Sb),S(Sd))(Sx))y.
\end{aligned}
\]

Every rule parameter has exactly one position on each side. The left patterns are nonoverlapping. This gives a labelled residual diamond: independent contractions commute without duplicating or erasing another enabled contraction. On normalizing inputs, complete reduction length and rule multiset are invariant.

Let \(\delta_r\) be allocated literal positions minus reclaimed literal positions in rule r. The values are:

| Rule | \(\delta_r\) |
|---|---:|
| K.0 | -6 |
| K.1 | -2 |
| K.2 | +2 |
| B | -4 |
| C | -6 |
| Q.0, Q.1, Q.2 | 0 |
| G.0 | +2 |
| G.1, G.2 | +8 |

Each value is substitution-independent because every parameter is transferred exactly once. No additional charge is assigned to an unbounded operation.

## 2. Eager non-growing reduction is exact

**Theorem 1.** If t normalizes and an enabled contraction e has \(\delta_e\le0\), some peak-minimal normalization starts with e.

**Proof.** Choose a peak-minimal normalization. The enabled e has exactly one residual through every preceding contraction and cannot disappear. It must eventually be executed: otherwise it would survive in the normal form. Commute it left, one contraction at a time, to the start. The residual diamond preserves all other rule labels and event sizes. Every intermediate size before e's original position decreases by \(-\delta_e\), while every later size is unchanged. Thus peak size does not increase. This includes \(\delta_e=0\). ∎

The subrelation using only \(\delta\le0\) rules is confluent: every residual square of such rules uses the same two labels. It terminates on normalizing inputs because the full reduction terminates there. Therefore it has a unique normal result, denoted \(c(t)\).

Consequently,

\[
S_{\min}(t)=\max\bigl(|t|,S_{\min}(c(t))\bigr).
\]

This is a proof for the current calculi and their boundary-size model. It is not a statement about arbitrary overlapping systems or arbitrary transient allocation policies.

The implementation `space_experiments.py` uses this theorem to normalize all non-growing choices before branching on positive growth. Its independent raw-term optimizer is used as an oracle for finite checks.

## 3. Least positive growth is not optimal in this calculus

Put

\[
A=G(L;L,L)L,\qquad t=G(A;L,L)(SL).
\]

The native term t has 27 literal records. Initially there are two contractions: G.0 in A with change +2, and the outer G.1 with change +8. The outer contraction transfers the A parameter once, so the two events commute.

Every complete normalization has six steps and a 33-record normal form. The exact schedules are:

| Policy | Live-record sequence | Peak |
|---|---|---:|
| Minimum positive growth first | 27, 29, 37, 39, 41, 37, 33 | 41 |
| Optimal | 27, 35, 37, 39, 35, 31, 33 | 39 |

The first greedy choice is unique. Subsequent ties cannot fix it: every greedy schedule has peak 41. Exhaustive independent rewriting finds 14 reduct trees and 12 complete schedules.

The lower bound 39 has a short proof. Before the first shrinking step, the outer calculation must execute a prefix of changes +8,+2,+2. The A step is an additional positive change if scheduled before that prefix ends. Thus every complete reduction reaches at least \(27+12=39\), and the displayed schedule attains that bound.

There is also a disjoint-subtree version \(F(A,G(L;L,L)(SL))\): initial 31, optimal 43, all-greedy 45.

### Unbounded additive loss

Let

\[
B=G(L;K_L,K_L)(SL),\qquad T_0=L,\qquad T_{n+1}=F(A,F(B,T_n)).
\]

The surrounding F constructors never acquire a third argument. Each B has a forced +8,+2,+2 prefix, followed by two independent reclamation chains (-4,-2,-6). Its net change is -12. Each A has one +2 event.

For \(n\ge1\),

\[
|T_n|=42n+1,\quad W(T_n)=10n,\quad |\operatorname{nf}(T_n)|=32n+1,
\]

\[
\boxed{S_{\min}(T_n)=42n+13},\qquad
\boxed{S_{\rm greedy}(T_n)=44n+13}.
\]

Before any shrinking event, some B must complete its +12 prefix, proving the lower bound. Completing all B calculations before all A calculations attains it. Every least-growth strategy first performs all n A events because +2 is less than +8. It then incurs the first B's +12 prefix on top of that +2n increase. Later B tasks start lower and cannot exceed that peak.

The additive gap 2n is unbounded. This is not an unbounded-ratio theorem or a scheduling-hardness reduction.

## 4. Exact reduction dependencies

The relevant graph is a graph of **contractions**, not the syntax tree. Each event is one primitive contraction with a fixed signed size change. For a normalizing initial term t there is a finite partial order \(E_t\) such that complete reductions of t are exactly its linear extensions.

### Construction and the collapse issue

Give each initial literal record a distinct diagnostic index. Give each newly allocated record the pair (creator-event, right-side position). A contraction is identified by the root record that it consumes. These indices belong to the proof and replay tool; they do not augment calculus syntax or the cost model.

Record creators alone do not determine dependencies. For a collapse such as \(K_rL\to r\), the context parent and root of r may both survive, while their new connecting edge depends on the collapse. Recording only an edge's last writer also fails: two commuting collapses may both be required to obtain an adjacency later inspected by a third rule.

The correct diagnostic annotation assigns each live parent-child edge a **set of preceding contractions needed to obtain that adjacency**. Sets accumulate by union through collapses.

For a contraction e:

1. Its prerequisites are the creators of all matched literal records and the histories of all matched edges joining two literal pattern positions. An edge to a parameter root is not inspected by the pattern and is not a prerequisite merely because its endpoint changed.
2. For each parameter x, collect the union \(H_x\) of edge histories along the old matched-root-to-x path, including its final boundary edge.
3. Newly allocated literal-to-literal edges have history {e}. A new literal-to-x edge has history \(\{e\}\cup H_x\).
4. The edge from the untouched context to a new literal root retains its old history and adds e. If the right side is x, that incoming edge also adds \(H_x\).
5. Edges strictly within each transferred parameter subtree retain their histories.

Only records and literal edges matched by a future rule create prerequisites for that rule. Moving a redex as a parameter does not make the moving event its prerequisite.

### Exactness theorem

All normalizing traces are connected by swaps of coinitial residual contractions: the first event of one trace persists in the other until it is executed and can be commuted left; repeat inductively. In each residual square, record identities and edge-history sets agree. Union is essential for the case of two collapses along the same path.

Every recorded prerequisite is necessary. Conversely, after an event's prerequisites are executed, its matched records exist, no other event has consumed them, and its matched internal edges have been established. An established edge between two matched records cannot be changed by another event without consuming one endpoint; orthogonality excludes such competing consumption. Hence the event is enabled.

It follows that ready graph events and enabled redexes coincide. Every topological order executes, and every execution is a topological order. `space_event_dag.py` implements this construction and replays arbitrary emitted schedules. `space_theory.md` supplies the detailed residual argument.

For any completed event set I,

\[
m(I)=|t|+\sum_{e\in I}\delta_e.
\]

Peak optimization is therefore exactly signed-node-sum scheduling on this graph.

## 5. General exact algorithms

### Ideal dynamic programming

For a downward-closed set I of completed events, let V(I) be the least possible future peak including the current state. Then

\[
V(E_t)=m(E_t),
\qquad
V(I)=\max\left(m(I),\min_{e\in\mathrm{ready}(I)}V(I\cup\{e\})\right).
\]

This visits at most \(2^T\) event ideals, where T is the invariant number of contractions. It computes an explicit optimal schedule, not just a lower bound.

### Branch only on growth events

Let \(E^+=\{e:\delta_e>0\}\), with \(|E^+|=g\). For any event e, write \(A_e\) for its strict positive-event ancestors.

For an ideal P of the positive-event order, its fully shrunk extension is exactly

\[
\operatorname{cl}(P)=P\cup\{e:\delta_e\le0,\ A_e\subseteq P\}.
\]

All nonpositive prerequisites of one of these events can be executed in topological order; an excluded event has an unexecuted positive ancestor. Thus this expression is precisely the result of exhausting the non-growing rules.

Put \(m(P)=|t|+\sum_{e\in\operatorname{cl}(P)}\delta_e\). Choosing a ready positive event e reaches \(m(P)+\delta_e\) **before** further shrinking. The exact recurrence is

\[
\begin{aligned}
F(E^+)&=m(E^+),\\
F(P)&=\min_{\substack{e\in E^+\setminus P\\A_e\subseteq P}}
\max\bigl(m(P)+\delta_e,F(P\cup\{e\})\bigr),\\
S_{\min}(t)&=\max\bigl(|t|,F(\varnothing)\bigr).
\end{aligned}
\]

There are at most \(2^g\) states, with polynomial work per state. The implementation compares this optimizer against both the full event-ideal solver and the independent raw-tree solver.

If \(g>0\) and the positive order is partitioned into \(w>0\) chains of lengths \(\ell_1,\ldots,\ell_w\), the number of candidate ideals is at most

\[
\prod_i(\ell_i+1)\le(1+g/w)^w.
\]

This gives polynomial time for each fixed w, after constructing the explicit event order. It is an XP bound, not a claim of fixed-parameter tractability in w. If g is zero, the optimum is simply the initial size.

### A total budget decision without a normalizing trace

For any supplied integer budget B, breadth-first search over all reachable literal terms of size at most B decides whether a normal form is reachable within that boundary-space budget. It also halts when the original term diverges: only finitely many bounded-size terms exist.

Their number is

\[
\sum_{j=0}^{\lfloor(B-1)/2\rfloor}\mathrm{Catalan}(j)<2^{B+1}.
\]

`space_budget.py` implements this complete decision algorithm and verifies that the compact witness is infeasible at budget 38 and feasible at 39. No polynomial bound is claimed. Optimizer workspace is separate from the execution being searched.

## 6. Exact polynomial scheduling on certified orders

### Independent prescribed chains

For a consecutive event block A, retain its net change d(A) and peak above its start p(A), including the empty prefix. Concatenation obeys

\[
d(AB)=d(A)+d(B),\quad p(AB)=\max(p(A),d(A)+p(B)).
\]

Order block summaries by

\[
\kappa(A)=
\begin{cases}
(0,p(A)),&d(A)<0,\\
(1,d(A)-p(A)),&d(A)\ge0.
\end{cases}
\]

Within each chain, pool adjacent blocks whenever their keys are inverted. Then stably sort all resulting blocks by their keys, and execute each block consecutively.

This is exact in \(O(T\log T)\) arithmetic operations. The proof has two ingredients. First, a pooled block has a peak dividing a prefix no lower than its starting level from a suffix no lower than its endpoint level. Its events can be moved together at that peak without increasing any external event's storage. Second, the displayed ordering satisfies \(p(AB)\le p(BA)\) whenever \(\kappa(A)\le\kappa(B)\). Pooling therefore preserves an optimum, and pairwise exchanges sort the resulting blocks optimally. Stable ties preserve each chain's order.

The complete proof, including zero-change cases and the amortized linear pooling bound, is `space_chain_scheduler.md`; the complete implementation is `space_chain_scheduler.py`.

The algorithm compares temporary growth needed to obtain later reclamation. It does not merely compare the next rule's delta.

### Series/parallel event orders

Define the exact class

\[
P::=\varnothing\mid e\mid(P;P)\mid(P\parallel P),
\]

where event IDs in the two children are disjoint. Every event in the left child precedes every event in the right child of a series node. A parallel node adds no cross-child precedence.

Recursively concatenate schedules at series nodes and use the preceding chain-merging algorithm at parallel nodes. Given a reduced O(T)-node decomposition, this constructs an exact schedule in \(O(T^2\log T)\) arithmetic operations. Arbitrary redundant empty subexpressions require their additional input-reading cost.

A peak-minimal schedule in isolation is insufficient for this induction. The proved invariant is stronger: for every independent external chain and every interleaving, the chosen internal order can be substituted without increasing the peak. At a parallel node, first apply this property to each child, then stably merge the resulting two chains with the external chain. Pooling and sorting preserve the same relative internal order whether the external chain is present or absent. The series case treats the intervals before and after the last left-child event separately.

The supplied recognizer decomposes the full event precedence relation by disconnected comparability graphs (parallel) and disconnected incomparability graphs (series), with a straightforward \(O(T^3)\) bound. A separate checker compares every strict reachability pair of the resulting parse with the original DAG in \(O(T(T+M))\) set operations for M supplied edges. The implementation rejects a false parse rather than adding or deleting precedence constraints. These are separate polynomial costs from schedule construction.

For the explicit family \(T_n\), this polynomial scheduler achieves the proved optimum \(42n+13\), including a replayed 160-event instance. Thus there is a concrete subclass where the exact scheduler repairs the greedy failure without exponential ideal enumeration.

## 7. Why that polynomial class does not cover all native computations

Let

\[
f=S(F(SL,L)),\quad g=K_L,\quad t=(B(f,g)L)(K_LL).
\]

This has 29 records and exactly four reduction events:

- b is the initial B routing contraction.
- a is the initial argument's K.0 contraction.
- d is K.0 on gL, enabled by b.
- c is the final G.0 contraction, enabled by both a and b.

Their strict order is exactly

\[
a<c,\qquad b<c,\qquad b<d.
\]

In particular c and d commute because c transfers d's parameter subtree unexamined. The order has five linear extensions, all replayed by the checker.

This is the forbidden N order for the series/parallel class above. Its comparability graph is connected, excluding a parallel top node. Its incomparability graph is also connected, excluding a series top node. That class is hereditary under induced suborders, so an induced N obstructs such a decomposition at any size.

The obstruction survives eager shrinking. Set

\[
g=G(L;L,L),\qquad
t_+=(G(L;L,g)L)(K_L(F(L,L))).
\]

This term has 35 records and seven events. Among its positive events:

- b is the initial G.0 on the left.
- d is the G.0 on gL that b creates.
- a is the argument's K.2; its ensuing K.0 steps reveal L.
- c is the outer G.0 enabled by b and the completed argument.

These four positive events have exactly the same induced N order. All have delta +2. The remaining positive event follows c and d. Thus positive-growth compression does not make every event order series-parallel either.

These facts rule out an automatic application of the polynomial theorem. They do not prove that general native peak optimization is NP-hard. That would require a reduction realizing an appropriate hard family with controlled added events and weights, or another complexity argument. No such reduction is established here.

## 8. Literature model: signed events, not unmodified pebbling

The exact objective above is the signed **node-sum** or cumulative-weight scheduling model: each event has one signed record delta. It is not identical, on the same graph, to one-shot weighted pebbling, whose data allocation and final-use release have different graph semantics.

Jin et al., *New Tools for Peak Memory Scheduling*, explicitly distinguish these models in Sections 1.1 and 2. Their transformation from computation graphs to node-sum may destroy series-parallel structure. Consequently their pebbling hardness theorem on pumpkins and out-trees does not imply hardness for our signed-event problem on those shapes. Their Section 6 segment ordering motivates the independent-chain specialization proved and implemented above. Their Section 1.4 cites the polynomial cumulative-weight result of Kayaaslan et al. [1,2]

The event interpretation is consistent with the rewriting literature's distinction between exactly-once residual events and rules that duplicate or erase other reductions. Van Oostrom and de Vrijer's Remark 1.2 makes that distinction explicitly. The edge-history extraction and its verification here specialize it to the present first-order rules. [3]

## 9. Allocation transients and practical limits

Suppose a contraction allocates its a_e literal records before reclaiming its matched records. Its internal maximum is the pre-step size plus a_e. Therefore, for every schedule,

\[
P_b(\rho)\le P_{\rm alloc}(\rho)\le P_b(\rho)+A_{\max}.
\]

For strict20, \(A_{\max}=20\). A boundary-optimal schedule is therefore within 20 literal records of allocation-before-reclamation optimality. Fixed staging registers require their separately stated constant allowance.

The exact event-ideal DP handles this convention by replacing its transition maximum with

\[
\max\bigl(m(I)+a_e,V_{\rm alloc}(I\cup\{e\})\bigr).
\]

Non-growing priority is not asserted for this transient objective: a net shrinking step may first allocate records. The implementation supplies both exact DPs and checks their emitted schedules separately. For the compact witness, boundary optimum is 39 and allocation-before-reclamation optimum is 49. Even when all schedules have the same boundary peak, their transient peaks can differ.

All event-based running-time bounds are in the length of an explicit normalizing computation, not the length of its source program. Extracting the event DAG can require executing a long computation first. Saving a complete offline schedule also uses additional memory. The results do not give a source-size-polynomial normalizer or a free online optimizer.

## 10. Verification, files, and unresolved boundary

The complete package provides:

- Independent literal-rule matching and raw-term exact scheduling.
- Non-growing closure and all minimum-delta tie policies.
- Exact dependency extraction with cumulative edge histories.
- Full-ideal and positive-ideal optimization.
- Independent-chain and certified series/parallel optimization.
- Total bounded-space feasibility.
- Primitive replay of emitted schedules.

Recorded checks include 160 additional small normalizing terms comparing raw and closure optima; 60 independent dependency audits checking 3,839 ideals and 9,670 primitive edges; 663,411 exhaustive short two-chain comparisons; 3,000 seeded up-to-four-chain comparisons; and 4,000 series/parallel orders plus 4,000 external-chain contexts against independent ideal DPs. Explicit test exclusions and seeds are retained in JSON. Finite checks supplement the proofs; none is a proof-assistant formalization.

Use `python3 verify_space_scheduling.py` for release verification and `--full` to repeat the large chain and series/parallel census. The README documents the standalone optimizer CLIs.

The result is a partial classification with constructive positive theorems. Non-growing priority is safe, least positive growth is not, and exact polynomial scheduling is available on certified complete event orders, or on factors with the stated series/independence interfaces. An arbitrary induced suborder with other cross-dependencies cannot be rescheduled in isolation using these theorems. The complexity of exact optimization for **all** event orders generated by the calculus remains unresolved. The distinction between explicit event input and source program input must be retained in any further claim.

## References

1. Ce Jin, Manish Purohit, Zoya Svitkina, Erik Vee, Joshua R. Wang. *New Tools for Peak Memory Scheduling* (2023), §§1.1, 1.4, 2, 5–6. https://arxiv.org/pdf/2312.13526
2. Enver Kayaaslan, Thomas Lambert, Loris Marchal, Bora Uçar. *Scheduling series-parallel task graphs to minimize peak memory*. Theoretical Computer Science 707 (2018), 1–23. https://doi.org/10.1016/j.tcs.2017.09.037 . Its model/result is cited through [1]; the publisher full text was not available in this session.
3. Vincent van Oostrom, Roel de Vrijer. *Four Equivalent Equivalences of Reductions* (2002), Remark 1.2. https://www.cs.vu.nl/~rdv/wrs.pdf
