The automated investigation found further improvements. It also showed that **minimizing the largest rewrite rule is insufficient**: a smaller rule can require larger programs and more reductions to perform the same computation.

The useful results are now three alternatives:

- **Selected 41:** the smallest implemented size program and the fewest reductions for the tested size computations.
- **Selected 37:** a copier costing exactly \(3\nu+4\) reductions, independent of tree shape, and the best implemented equality program among the tested candidates.
- **Balanced 31:** smaller primitive rules and shallower pattern matching, while retaining the same syntax, normal forms, confluence, and computational completeness.

The complete definitions, proofs, search programs, implementations, and results are available here:

- :chatgpt-content-reference{index="5"}[automated_tree_calculus_search.md](sandbox:/workspace/scratch/3dd795d18d3c/automated_tree_calculus_search.md)
- automated_tree_calculus_research.zip[automated_tree_calculus_research.zip](sandbox:/workspace/scratch/3dd795d18d3c/automated_tree_calculus_research.zip)
- :chatgpt-content-reference{index="7"}[README_automated_calculus.md](sandbox:/workspace/scratch/3dd795d18d3c/README_automated_calculus.md)
- :chatgpt-content-reference{index="8"}[verification_automated_results.json](sandbox:/workspace/scratch/3dd795d18d3c/verification_automated_results.json)

## 1. What improved

Every calculus in the following table has the same syntax:

\[
t::=\Delta\mid tt
\]

and exactly the same closed normal forms:

\[
N::=L\mid SN\mid F(N,N),
\qquad
L=\Delta,\quad Sx=\Delta x,\quad F(x,y)=\Delta xy.
\]

For a normal tree \(v\), let \(s(v)\) count unary constructors and \(f(v)\) count binary constructors. Its number of native constructors is

\[
\nu(v)=1+s(v)+2f(v).
\]

The following copy costs produce the literal normal tree \(F(v,v)\), with two distinct stored trees for the two copies.

| Calculus | Primitive rules | Largest literal right side | Maximum pattern depth | Copy reductions |
|---|---:|---:|---:|---:|
| Earlier checkpoint | 11 | 55 | 7 | \(4+3s+10f\) |
| Selected 41 | 11 | 41 | 6 | \(4+3s+7f\) |
| Selected 37 | 11 | 37 | 7 | \(7+3s+6f=3\nu+4\) |
| Balanced 37 | 11 | 37 | 5 | \(7+3s+6f=3\nu+4\) |
| Balanced 31 | 11 | 31 | 5 | \(9+3s+5f=3\nu+6-f\) |

“Literal right side” counts the fixed \(\Delta\) and application positions allocated by a rule. It excludes the substituted parameter trees, whose root pointers are transferred.

These are improvements to the actual calculus. No primitive symbols, runtime variables, quotation constructors, ownership annotations, or external cost labels were added.

The balanced 31 calculus is particularly useful for evaluating the aesthetic objective: its native dispatch tree is shallower, its largest rule is smaller, and executable programs remain ordinary inspectable normal trees. The selected 37 calculus has a different attraction: its copying cost depends only on the number of native constructors.

## 2. What the automated search actually explored

I implemented exhaustive enumeration, memoized synthesis, independent proof checking, and explicit heap execution. The search did more than optimize a fixed right side: it varied both **the placement of parameters in native program trees** and **the recursive distribution law being implemented**.

### Native dispatch and parameter placement

The search retained five behavioral roles:

\[
K_1,\quad B_2,\quad C_2,\quad Q_3,\quad G_4,
\]

where the subscripts give their parameter counts.

After inspecting the first field of a native fork, it considered three choices for the next structural test:

1. The first child of that field.
2. Its second child.
3. The outer fork’s second field.

Together with parameter permutations and the assignment of the two routing roles, these give **576 B/C/G encodings**. The six orders of the case operator’s three parameters were retained separately for program compilation and benchmarking.

### Distribution laws

The broader search considered application trees whose four distinguished leaves denote

\[
a,\quad c,\quad bz,\quad dz.
\]

There are \(5\cdot4!=120\) such application trees without additional constants. Allowing one additional \(\Delta\) gives 1,680 laws.

For each encoding and law, the search tried both child-recursion orders and both assignments of the two formal input copies.

| Completed family | Configuration settings | Largest RHS allowed | Assembly reductions allowed |
|---|---:|---:|---:|
| No additional \(\Delta\), all three dispatch partitions | 276,480 | 41 | 12 |
| One additional \(\Delta\), all three dispatch partitions | 3,870,720 | 37 | 12 |

That is **4,147,200 configuration settings**. A setting is not necessarily a distinct calculus: different synthesis descriptions can produce the same expanded rules.

A separate search retaining the earlier distribution law examined **581,960 encoding/right-side pairs**.

The important improvement came from varying the distribution invariant. Optimizing implementations of the old invariant alone missed the 37- and 31-literal constructions.

### What exhaustiveness means here

The synthesis grammar fixes the outer recursive form, constructs helpers through a specified inverse-application procedure, and bounds both literal size and assembly length. Its pruning bound is proved for that grammar.

Consequently, the minimum claims concern those completed finite search spaces. They do **not** exclude:

- Other recursive invariants.
- Other right-side grammars.
- Different behavioral roles or parameter counts.
- Helpers requiring more assembly reductions.
- Calculi with different numbers of rules.

The package states these boundaries explicitly. Positive discoveries have independently replayable proofs; exclusion claims additionally depend on the correctness and completeness of the stated enumerators.

## 3. The new balanced 31 calculus

This candidate is compact enough to specify completely.

Application associates to the left. Besides \(L,S,F\), use the following literal abbreviations:

\[
\begin{aligned}
K_r&=F(L,r),\\
B(f,g)&=F(Sf,g),\\
C(f,g)&=F(F(f,g),L),\\
Q(a,b,c)&=F(F(a,b),Sc),\\
G(a,c;b,d)&=F(F(a,c),F(b,d)).
\end{aligned}
\]

These names add no syntax. Each expands into a finite tree using only \(\Delta\) and application. The semicolon in \(G\) only groups parameters.

The eleven rules are as follows.

### Erasure

\[
\begin{aligned}
K_rL&\longrightarrow r,\\
K_r(Sx)&\longrightarrow K_rx,\\
K_r(F(x,y))&\longrightarrow K_{K_rx}y.
\end{aligned}
\]

Thus erasing a normal tree takes one reduction per native constructor.

### Routing

\[
B(f,g)z\longrightarrow f(gz),
\qquad
C(f,g)z\longrightarrow(fz)g.
\]

### Structural case analysis

\[
\begin{aligned}
Q(a,b,c)L&\longrightarrow K_{K_ac}b,\\
Q(a,b,c)(Sx)&\longrightarrow K_{K_{bx}c}a,\\
Q(a,b,c)(F(x,y))&\longrightarrow K_{K_{(cx)y}b}a.
\end{aligned}
\]

Unselected handlers are erased through explicit computations.

### Distribution

Put

\[
H_e=B(S(Se),L).
\]

Then:

\[
\begin{aligned}
G(a,c;b,d)L
&\longrightarrow a\bigl(F(c(bL),dL)\bigr),\\
G(a,c;b,d)(Sx)
&\longrightarrow G(a,c;B(b,L),B(d,L))x,\\
G(a,c;b,d)(F(x,y))
&\longrightarrow
\bigl(G(S(F(a,c)),S(Sb);L,H_d)x\bigr)y.
\end{aligned}
\]

Every rule parameter appears exactly once on each side. After expansion, the largest left side has 13 literal positions; the largest right side has 31.

### Why this distribution rule works

For every normal tree \(v\),

\[
G(a,c;b,d)v
\longrightarrow^*
a\bigl(F(c(bv),dv)\bigr).
\tag{1}
\]

This is a directed reduction prefix: computations belonging to the coefficients \(a,b,c,d\) can be postponed.

The leaf and stem cases follow directly from the rules. In the fork case, applying the induction hypothesis to \(x\) produces

\[
\Bigl((S(F(a,c)))
       \bigl(F((S(Sb))(Lx),H_dx)\bigr)\Bigr)y.
\]

Now

\[
(S(Sb))(Lx)=B(b,Sx)
\]

is **literal equality of expanded trees**, requiring no reduction, and

\[
H_dx\longrightarrow B(d,Sx)
\]

takes one routing reduction. The resulting expression is exactly

\[
G(a,c;B(b,Sx),B(d,Sx))y.
\]

Apply the induction hypothesis to \(y\), then two routing reductions, to obtain (1).

The reduction-prefix recurrence is therefore

\[
P(L)=1,\qquad
P(Sx)=3+P(x),\qquad
P(F(x,y))=4+P(x)+P(y),
\]

giving

\[
P(v)=1+3s(v)+5f(v).
\]

Define

\[
I=C(SL,L),\qquad E=Q(L,L,I).
\]

Then \(Iz\to^2z\) and \(E(F(u,v))\to^5uv\). Hence

\[
U(p,q)=G(E,I;p,q)
\]

implements exact substitution:

\[
U(p,q)v\longrightarrow^*(pv)(qv)
\]

in

\[
8+3s(v)+5f(v)
\]

reductions.

The normal program

\[
\operatorname{Copy}=G(I,I;I,I)
\]

produces \(F(v,v)\) in exactly

\[
9+3s(v)+5f(v)
\]

reductions.

## 4. Why these remain elementary operations

The storage model assigns one distinct fixed-size record to each \(\Delta\) or application position. An application record has two child addresses. Structurally equal trees at different syntax positions occupy distinct records.

For each primitive contraction, the implementation:

1. Inspects a bounded literal pattern.
2. Allocates the fixed literal right side.
3. Transfers each matched parameter root once.
4. Reconnects the parent edge.
5. Reclaims only the matched literal records.

There is no recursive copying or reclamation hidden in a contraction. Left-linear matching also avoids any implicit comparison of arbitrary parameter trees.

Scheduling is included in the model. A parent pointer and an intrusive ready queue permit updates to newly allocated records and only a bounded number of old ancestors. An ancestor beyond the maximum matching depth cannot distinguish the change except through a parameter.

Under constant-time machine-word address operations and free-list allocation, importing \(N_0\) syntax records and performing \(T\) contractions takes

\[
\Theta(N_0+T)
\]

word operations. Serializing the final tree is a separate traversal. This is not a claim of constant bit cost for unbounded addresses or constant latency from Python’s allocator.

For balanced 31 copying, total allocated records, including initialization of the complete input application, are exactly

\[
28\nu+44-6f.
\]

For selected 37, the corresponding total is

\[
28\nu+30.
\]

Thus balanced 31 improves both copying reductions and total allocations when \(f\ge3\). That does not imply that its other programs are smaller or cheaper.

### Confluence and completeness

The rule patterns are nonoverlapping, and every parameter is transferred exactly once. Two distinct coinitial contractions therefore commute in one step each: either their rewritten subtrees are disjoint, or one redex lies below a parameter transferred by the other.

This establishes a labelled diamond. Consequently:

- Reduction is confluent.
- Every normalizing reduction has the same length and primitive-rule multiset.
- Peak live storage can still depend on scheduling.

Constructor-pattern coverage gives exactly the normal-form grammar stated above.

The substitution operation supports native bracket abstraction. The report then gives complete finite serialization, machine-transition, parsing, and cleanup constructions proving

\[
f:N\rightharpoonup N\text{ is partial computable}
\quad\Longleftrightarrow\quad
f\text{ is represented by some }p\in N.
\]

The theorem covers the entire native normal-form universe, including executable normal programs.

There is a substantive restriction: the calculus cannot successfully erase a divergent subterm under unrestricted contextual reduction. The retained completeness theorem concerns partial functions on normal inputs; it does not preserve ordinary tree calculus’s nonstrict reduction behavior.

## 5. Why the smallest rule is not the sole winner

The search sized **720 calculus/basis choices**. It executed **96 selected choices on 17 examples each**, giving **1,632 heap executions**. The selection and compiler are documented; the execution results do not cover all 720 choices.

Here are representative measurements:

| Measurement | Earlier 55 | Selected 41 | Selected 37 | Balanced 31 |
|---|---:|---:|---:|---:|
| Size-program syntax positions | 1,261 | **681** | 977 | 1,205 |
| Equality-program syntax positions | 1,979 | 1,561 | **1,439** | 2,149 |
| Reductions for \(\mathrm{Size}(F(L,L))\) | 14,308 | **4,575** | 6,124 | 6,929 |
| Reductions for equality of two \(F(L,L)\) trees | 10,525 | 6,692 | **5,613** | 7,748 |
| FIFO peak records for that equality computation | 5,981 | 3,649 | **2,973** | 4,805 |

Selected 41 and selected 37 are mutually nondominating in this suite.

Selected 37 dominates the executed balanced candidates on the measured program-size, reduction-count, and FIFO-peak coordinates. That comparison excludes primitive clause size and matching depth, where balanced 31 improves. It also does not establish a general performance ordering: another compiler or another program family could change the measurements.

There are verified **29-, 27-, and 25-literal** variants too. They expose a specific failure of the maximum-clause objective: along this sequence, every two literals removed from the fork rule reappear in the leaf rule. The sum of the three distribution right-side sizes remains **62**, while the known decoding programs require more reductions.

Those variants establish smaller maximum clauses. They do not establish less total rewriting machinery.

## 6. What automated methods are appropriate

The most useful methodological result is a separation between **candidate generation**, **proof acceptance**, and **performance evaluation**.

### Candidate generation can be aggressive

The implemented generator uses exhaustive enumeration and memoized inverse synthesis. SAT or SMT could extend the search to rule shapes that this grammar cannot express.

Denali provides a relevant model: it constructs alternatives using axioms and matching, then uses SAT for selection, with optimality qualified by that candidate-generation process. That qualification is essential here too. [rjoshi.org](https://rjoshi.org/bio/papers/PLDI2002.pdf?utm_source=chatgpt.com)

Counterexample-guided synthesis could reject candidate rules using small trees before attempting a symbolic proof. SKETCH supplies a concrete synthesize/verify architecture, but its finite-domain checking does not itself establish correctness on arbitrary finite trees. Here, structural induction must remain the acceptance criterion. [people.csail.mit.edu](https://people.csail.mit.edu/asolar/papers/Solar-LezamaTBSS06.pdf?utm_source=chatgpt.com)

Neither SAT/SMT nor an e-graph engine was used in the completed experiments.

### Intensional equality constrains optimization

A global quotient by application behavior would be unsound.

For example,

\[
B(L,I)v\longrightarrow^3Lv,
\]

but \(B(L,I)\) and \(L\) are different native normal trees. Structural case analysis distinguishes the former’s fork from the latter’s leaf.

Therefore, an optimizer must not replace one unapplied program by the other merely because their application functions agree. The current search groups expanded rules only by literal equality modulo rule-metavariable renaming.

Equality saturation could help explore alternatives, but its congruence relation would have to respect this distinction. Extraction would also need to count full tree syntax rather than treating repeated syntax as one stored record. The general e-graph extraction method does not resolve these calculus-specific obligations. [cnandi.com](https://cnandi.com/docs/popl21-cr.pdf?utm_source=chatgpt.com)

### Proof certificates should remain independent

The current checker accepts only:

- Literal primitive reductions at specified tree paths.
- Induction on the exact permitted immediate child.
- Exact final-tree equality.
- Separately checked substitution and copying adapters.

It also checks native-pattern coverage and nonvariable overlaps.

The release verification replayed **120 induction certificates covering 117 distinct literal rule tables**. Separate enumerations examined **235,585 native templates**; the verifier replayed their 92 positive routing certificates. The default verifier checks the saved census metadata rather than regenerating those enumerations.

These are independent Python checkers, not proof-assistant-kernel certificates. IsaFoR’s formal rewriting and confluence infrastructure provides a concrete route for strengthening that assurance. [Archive of Formal Proofs](https://isa-afp.org/entries/First_Order_Rewriting.html?utm_source=chatgpt.com)

### The next searches should change assumptions

Repeating the same grammar at slightly larger bounds is less informative than examining assumptions that remained fixed:

1. **Exchange the parameter counts of distribution and case analysis:** a three-parameter distributor with a four-parameter case operator.
2. **Change the first dispatch field:** the completed search fixes the first inspection to the first field of \(F(\text{control},\text{payload})\).
3. **Search different recursive right-side forms**, including helpers outside the inverse-application grammar.
4. **Optimize a vector of costs:** total rule syntax, maximum matching depth, substitution cost, copying cost, compiled program size, and measured allocation.

A universal semantic-equivalence filter cannot make this search complete: a program that returns its argument exactly when a chosen machine halts has the identity application function exactly when that machine halts. Literal tree equality remains decidable; unrestricted behavioral equality does not.

## 7. Verification and present judgment

The archive passed verification after extraction into a fresh directory, with the original workspace removed from the Python module search path. The recorded release run also reproduces 85 selected program examples.

From the extracted archive:

```sh
python3 verify_automated_calculus.py --examples
```

To regenerate the principal searches separately:

```sh
python3 verify_automated_calculus.py --search \
  --search-directory reproduced_search \
  --output reproduced_search_verification.json
```

**I would retain selected 37 as the principal execution candidate and balanced 31 as the principal compact presentation**, with selected 41 retained for its demonstrated advantages on size traversal. The automated results support those choices and make their trade-offs explicit. They do not support selecting the 25-literal variant merely because its largest clause is smallest.
