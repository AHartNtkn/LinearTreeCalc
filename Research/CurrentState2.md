I have made **strategy-oblivious work a hard acceptance criterion**: for a fixed literal program and input, every complete reduction must have the same total elementary work. An overlapping rule set needs a proof of that property in addition to its confluence proof.

Applying that criterion rejects the nine-rule experiment. It also leads to a useful general acceptance theorem for overlaps, while preserving the latest improvement: an eleven-rule calculus whose largest right-hand side has **20 literal syntax positions**.

The complete rules, proofs, and comparisons are in strategy_oblivious_tree_calculus.md[strategy_oblivious_tree_calculus.md](sandbox:/workspace/scratch/3dd795d18d3c/strategy_oblivious_tree_calculus.md).

## 1. The requirement has a necessary mathematical consequence

Suppose:

1. Reduction is confluent.
2. Every elementary step performs at least \(\epsilon>0\) work.
3. All complete normalizations of a term have the same finite total work.

Then **weak normalization implies strong normalization**.

The proof is short. Suppose \(t\) normalizes with work \(W\). By confluence, every finite reduction prefix from \(t\) has a continuation to that normal form. Every such prefix therefore costs at most \(W\), and has at most \(W/\epsilon\) steps. An infinite reduction would have prefixes exceeding that bound.

This identifies a restriction that is independent of whether rules overlap: a successful computation cannot discard a divergent active argument while allowing arbitrarily many reductions of that argument before disposal. Suspending a computation as a finite normal program remains possible; erasing its program tree need not execute it.

### Why the nine-rule candidate fails

Its raw-syntax eraser admits two normalizations of

\[
K_L(K_LL):
\]

one takes seven steps, with labels \(3K.A+4K.L\); the other takes two steps, both \(K.L\). Equal nonnegative rule costs would require

\[
3w(K.A)+2w(K.L)=0.
\]

Both erasure rules would have to cost zero.

The stronger obstruction is an explicitly checked term \(\Omega\) with a **163-step cycle** back to itself. Since \(K_L\Omega\) also has a 147-step erasing reduction, the same initial term has complete reductions of lengths

\[
147+163k,\qquad k\ge 0.
\]

A telescoping potential cannot repair this: it contributes zero around the cycle while the cycle executes positive work. The traces and their checker are supplied in the archive; the argument is documented in lateral_strategy_oblivious_cost.md[lateral_strategy_oblivious_cost.md](sandbox:/workspace/scratch/3dd795d18d3c/research/lateral_strategy_oblivious_cost.md).

## 2. Overlaps can still be accepted

There is a broader sufficient condition than orthogonality.

For every one-step conflict

\[
t\xrightarrow{a}u,
\qquad
t\xrightarrow{b}v,
\]

require finite joining reductions

\[
u\xrightarrow{c\,*}w,
\qquad
v\xrightarrow{d\,*}w
\]

whose executed work satisfies

\[
a+c=b+d.
\]

Here \(a,b,c,d\) denote work; a zero-step join has work zero.

**Equal-work local joins imply strategy-independent normalization work.** They also imply that a term with a normal form cannot have an infinite reduction.

To prove this, induct on the work \(W\) of an exhibited normalization beginning with \(t\xrightarrow{b}v\). The induction hypothesis for \(v\) says that its join to \(w\) leaves normalization work \(W-b-d\). Thus \(u\) has a normalization costing

\[
c+W-b-d=W-a.
\]

This is smaller than \(W\), so induction applies to every alternative first step.

For a finite first-order rule table in which each parameter is transferred exactly once, this gives a finite certificate approach:

- Disjoint contractions commute with the same labels exchanged.
- A contraction below a matched parameter has exactly one residual.
- Nonvariable critical overlaps receive explicit joining traces and equal-work checks.

There is an important distinction concerning confluence:

| Critical-overlap certificates | Unique normalization work | Global confluence |
|---|---|---|
| Equal-work joins, at most one step on each side | Yes | Yes |
| Arbitrary finite equal-work joins | Yes | Requires a separate proof |

The longer joins already suffice for the normalization-cost theorem. They do not settle confluence in divergent parts of the reduction relation.

For the first automated searches allowing overlaps, I would use **unit-cost, equal-length joins**. If different primitive costs are used, those costs must follow from specified bounded implementations. Merely finding convenient numerical weights would leave the operational requirement unresolved.

One checker detail matters: a critical peak cannot be discarded merely because both reducts are syntactically equal. If the incoming reductions have different costs, that peak still violates the requirement.

## 3. The smaller calculus survives the stronger criterion

The latest accepted construction retains

\[
t::=\Delta\mid tt
\]

and exactly the native normal forms

\[
N::=L\mid SN\mid F(N,N),
\]

where

\[
L=\Delta,\qquad Sx=\Delta x,\qquad F(x,y)=\Delta xy.
\]

All eleven primitive rules transfer each parameter exactly once and have no nontrivial nonvariable overlaps. Consequently, two enabled contractions commute while preserving their labels. This establishes the stronger result:

> Every complete normalization has the same multiset of primitive rule labels.

Thus reduction count and every fixed per-rule structural event vector are invariant—not just one selected scalar cost.

### The useful change in design

The distributor now returns a tree with its own program structure:

\[
G(a;b,d)v\longrightarrow^*G(a;bv,dv).
\]

It postpones decoding that result into an application or pair. With

\[
G(a;b,d)=F(F(Sa,b),d),
\]

its three rules are

\[
\begin{aligned}
G(a;b,d)L
&\to G(a;bL,dL),\\
G(a;b,d)(Sx)
&\to\bigl(G(a;S(Sb),S(Sd))L\bigr)x,\\
G(a;b,d)(F(x,y))
&\to\bigl(G(a;S(Sb),S(Sd))(Sx)\bigr)y.
\end{aligned}
\]

Their right sides have respectively **12, 19, and 20 literal positions**. The complete eleven-rule table has maximum RHS size 20 and total RHS size 106.

Let \(\nu(v)\) count native constructors. The distribution proof gives

\[
P(L)=1,\qquad
P(Sx)=4+P(x),\qquad
P(F(x,y))=7+P(x)+P(y),
\]

hence

\[
P(v)=4\nu(v)-3.
\]

A normal application decoder supplies

\[
U(p,q)v\longrightarrow^{4\nu(v)+6}(pv)(qv),
\]

and the resulting copier satisfies

\[
\mathrm{Copy}\ v
\longrightarrow^{4\nu(v)+8}F(v,v).
\]

The substitution formula describes a directed prefix to a possibly active term. The copying target is normal, so **every complete copying reduction has exactly the displayed cost**. Its output subtrees use distinct stored records.

The normal-form, adapter, confluence, and completeness arguments are given in lateral_arity20_report.md[lateral_arity20_report.md](sandbox:/workspace/scratch/3dd795d18d3c/research/lateral_arity20_report.md). The completeness construction still represents every partial computable function \(N\rightharpoonup N\), using actual native normal programs.

## 4. This improves primitive simplicity, with explicit execution trade-offs

Here \(s\) and \(f\) count native stems and forks, so \(\nu=1+s+2f\).

| Presentation | Largest RHS | Total RHS | Pattern depth | Complete copying cost |
|---|---:|---:|---:|---:|
| Earlier selected37 | 37 | 118 | 7 | \(3\nu+4\) |
| Earlier balanced31 | 31 | 114 | 5 | \(3\nu+6-f\) |
| New strict21 | 21 | 106 | 5 | \(4\nu+10\) |
| New strict22 | 22 | 108 | 5 | \(14+3s+7f\) |
| New common-argument20 | 20 | 106 | 7 | \(4\nu+8\) |

All these presentations retain strategy-independent complete rule multisets.

Strict22 has an additional universal comparison: its stem rule fuses two Strict21 contractions. For every normalizing literal term,

\[
T_{21}(t)=T_{22}(t)+m_{22}(G.1,t).
\]

Thus it uses no more contractions on the same literal program and input. This trades a slightly larger primitive rule for less total reduction work. The literal fusion proof is in lateral_architecture_strict_report.md[lateral_architecture_strict_report.md](sandbox:/workspace/scratch/3dd795d18d3c/research/lateral_architecture_strict_report.md).

Compiler changes produced a separate improvement. On the selected37 basis, routing arguments more selectively and suspending only the necessary source expression changed the tested programs as follows:

| Measurement | Previous compiler | Improved compiler |
|---|---:|---:|
| Size program syntax | 977 | 621 |
| Equality program syntax | 1,439 | 1,263 |
| Size \(F(L,L)\): contractions | 6,124 | 2,042 |
| Equality of two \(F(L,L)\): contractions | 5,613 | 3,898 |

With the improved compiler, common-argument20 takes 3,594 and 7,289 contractions on those same two examples. Therefore its smaller primitive rules do not establish an execution advantage over selected37. The exact compiler construction and measurements are in lateral_compiler_report.md[lateral_compiler_report.md](sandbox:/workspace/scratch/3dd795d18d3c/research/lateral_compiler_report.md).

## 5. The remaining cost-model boundary

The accepted calculi establish strategy independence of:

- Complete contraction count.
- Complete primitive-rule label multiset.
- Cumulative allocation and reclamation under each specified allocation protocol.
- Other fixed per-rule structural event totals.

They do **not** establish strategy-independent peak live memory.

For example, the same selected37 term takes 20 contractions under two schedules, with identical rule counts and allocation totals, but reaches peaks of **107 versus 117 literal records**. With immediate \(\Delta\), the corresponding peaks are **53 versus 58 application records**.

The existing Python schedulers also perform different amounts of bookkeeping. Their bounded local work supports a constant-factor correspondence with primitive count; it does not give exact instruction equality. The report gives an optional construction of fixed-length word-RAM kernels using bounded control flow and actual padding instructions. That construction is not implemented by the current Python executor.

Accordingly, the established result is **strategy-oblivious total elementary work**, together with cumulative storage-event counts. Strategy-oblivious peak memory remains an additional unresolved requirement.

## Deliverables and verification

The release verification passed:

- Independent distribution, substitution, copying, and case-adapter certificates.
- Expanded-rule and native-pattern checks.
- 380 copying executions under FIFO/LIFO.
- Ten strict active-argument erasure executions.
- 360 compiler assertions.
- 68 rerun program examples.
- Fresh extraction and verification of the complete archive.

Files:

- lateral_tree_calculus_research.zip[lateral_tree_calculus_research.zip](sandbox:/workspace/scratch/3dd795d18d3c/lateral_tree_calculus_research.zip) — complete source, proofs, certificates, search records, and earlier dependencies.
- README_lateral_calculus.md[README_lateral_calculus.md](sandbox:/workspace/scratch/3dd795d18d3c/README_lateral_calculus.md) — reproduction instructions and file map.
- verification_lateral_results.json[verification_lateral_results.json](sandbox:/workspace/scratch/3dd795d18d3c/verification_lateral_results.json) — release verification results.

The continuing search now has a precise acceptance rule: **overlaps require equal-work certificates; global confluence requires its own justification; primitive operations must retain bounded implementations.**
