# Automated search for an elementary intensional tree calculus

## 1. Findings and judgment

The automated work produced smaller primitive clauses, shorter copying computations, a shallower program partition, and independently replayable proofs. It also established a reason to retain several calculi: minimizing the largest rule does not minimize compiled programs or their execution costs.

The **41-literal calculus and the selected 37-literal calculus remain the practical comparison pair**. The former gives the smaller tested size program; the latter gives the smaller equality program with fewer contractions on the tested inputs. The **balanced 31-literal calculus** gives a new compact presentation with one primitive symbol, eleven rules, maximum pattern depth five, a 31-position maximum literal right side, and completeness over its entire native normal-form universe. Its known compiler output is larger than the selected 37-literal output on the measured programs. The 29-, 27-, and 25-literal variants demonstrate further reductions of the maximum clause, but move syntax and work into other clauses and derived decoders.

These conclusions concern the specified storage model, implementations, compilers, and finite benchmark suite. They do not claim a universally optimal calculus. The positive results are nevertheless mathematical results for all finite native inputs, established by structural induction and exact pattern checks, rather than extrapolations from the benchmark inputs.

Throughout, let `s(v)` and `f(v)` count unary and binary native constructors. Write

\[
\nu(v)=1+s(v)+2f(v)
\]

for the number of native constructors. A closed native tree has `2*nu(v)-1` Delta/application positions. The presentation names below give the maximum number of fixed literal positions in a primitive right side, not the number of operators or rules.

| Presentation | Rules | Maximum literal RHS | Maximum pattern depth | Certified copier contractions |
|---|---:|---:|---:|---:|
| Earlier checkpoint | 11 | 55 | 7 | `4+3s+10f` |
| Selected 41 | 11 | 41 | 6 | `4+3s+7f` |
| Selected 37 | 11 | 37 | 7 | `7+3s+6f = 3nu+4` |
| Balanced 37 | 11 | 37 | 5 | `7+3s+6f = 3nu+4` |
| Balanced 31 | 11 | 31 | 5 | `9+3s+5f = 3nu+6-f` |

All five retain exactly the same literal normal-form domain. Their program meanings differ. Runtime programs use only Delta and application, and their actual native trees can be inspected structurally. Copying and erasure are computations on those trees. The costs come from bounded primitive operations and their number, rather than assigning a unit price to an operation that silently processes an unbounded tree.

The evidence is reproducible through `verify_automated_calculus.py`, the expanded JSON rule tables, the independent certificate checkers, and the source/result files identified below. The final package retains the old checkpoint rather than replacing its claims with those of a new calculus.

## 2. A complete balanced 31-literal calculus

### 2.1 Syntax and native program forms

Runtime terms have the finite signature

\[
t::=\Delta\mid tt.
\]

Application associates to the left. The following are literal tree abbreviations, not additional syntax:

\[
L=\Delta,\qquad Sx=\Delta x,\qquad F(x,y)=\Delta x y.
\]

Define the normal templates

\[
\begin{aligned}
K_r&=F(L,r),\\
B(f,g)&=F(Sf,g),\\
C(f,g)&=F(F(f,g),L),\\
Q(a,b,c)&=F(F(a,b),Sc),\\
G(a,c;b,d)&=F(F(a,c),F(b,d)).
\end{aligned}
\]

The semicolon groups the two parameters changed during stem recursion; it is notation. An active native application has the shape `Delta control payload input`. Inspecting `control` distinguishes K from B from the remaining modes. In its fork case, inspecting `payload` distinguishes C, Q, and G. Thus the four G parameters are placed in a balanced native tree.

Compile-time metavariables specify finite rules and program templates. Closed runtime programs have no variable nodes or binders. A literal position is an application or Delta position; a parameter position denotes the root of the entire substituted tree and contributes no newly allocated literal record.

### 2.2 All eleven primitive rules

The erasure rules are

\[
\begin{aligned}
K_r L&\longrightarrow r,\\
K_r(Sx)&\longrightarrow K_r x,\\
K_r(F(x,y))&\longrightarrow K_{K_r x}y.
\end{aligned}
\]

The two routing rules are

\[
B(f,g)z\longrightarrow f(gz),\qquad
C(f,g)z\longrightarrow(fz)g.
\]

The structural case rules are

\[
\begin{aligned}
Q(a,b,c)L&\longrightarrow K_{K_a c}b,\\
Q(a,b,c)(Sx)&\longrightarrow K_{K_{b x}c}a,\\
Q(a,b,c)(F(x,y))&\longrightarrow K_{K_{(c x)y}b}a.
\end{aligned}
\]

Put `H_e=B(S(S e),L)`. The distribution rules are

\[
\begin{aligned}
G(a,c;b,d)L
&\longrightarrow a\bigl(F(c(bL),dL)\bigr),\\
G(a,c;b,d)(Sx)
&\longrightarrow G(a,c;B(b,L),B(d,L))x,\\
G(a,c;b,d)(F(x,y))
&\longrightarrow\bigl(G(S(F(a,c)),S(Sb);L,H_d)x\bigr)y.
\end{aligned}
\]

An index on K is its actual first parameter: `K_(K_r x)` expands to `F(L,K_r x)`. Every abbreviation in this table expands into a finite Delta/application tree. Each rule parameter has exactly one position on each side. The expanded table has at most thirteen literal positions in any left side, thirty-one in any right side, six parameters, and application-edge pattern depth five. The three G right sides have respectively 9, 22, and 31 literal positions.

The independently instantiated table is `research/payload31_rules_independent.json`; it agrees modulo rule-parameter renaming with the implementation export `balanced31_11_rules.json`. The saved induction certificate binds directly to the latter's digest. The implementation, compiler, and heap executor are `cost_native_balanced31.py`, `cost_native_balanced31_programs.py`, and `cost_native_balanced31_heap.py`.

## 3. Normal forms, confluence, and the distribution proof

### 3.1 The entire normal-form universe

**Theorem.** The closed normal forms are exactly

\[
N::=L\mid SN\mid F(N,N).
\]

Every primitive left side has three Delta arguments, so every tree in this grammar is normal. For the converse, consider a closed normal term outside the grammar. Its proper subterms are normal, hence native by induction. Its left-associated Delta spine therefore has a prefix with three native arguments. The dispatcher covers every such triple, contradicting normality.

Coverage is exact, not a bounded-input test. Each of the three arguments is truncated after its first native constructor, leaving independently named holes. The resulting 27 symbolic classes partition all finite native triples. Exactly one rule matches each class, and no rule examines a hole's substituted tree. The independently checked classes therefore establish exhaustive and disjoint native-root dispatch. Earlier control-descending partitions use 39 classes because their control test reaches one constructor layer deeper.

### 3.2 A labelled diamond

All left sides are linear. Independent first-order unification, with variables standardized apart and an occurs check, finds no overlap at any nonvariable position other than a rule's trivial self-root. There are 1,133 nontrivial pairs per table. Equivalently, the mode patterns and input constructors are disjoint, while proper nonvariable left subterms are inert partial Delta spines.

Two distinct coinitial contractions commute in one step each. At disjoint positions this follows directly from tree replacement. In the remaining case, non-overlap places the inner redex below a parameter of the outer rule. That parameter is transferred exactly once, so the inner redex has exactly one residual, with the same primitive label. The outer rule also remains applicable after contracting that inner redex.

This proves a labelled diamond and hence confluence. Induction on an exhibited normalization length shows that every step decreases the remaining normalization length by one. Thus weak normalization implies strong normalization; all complete reductions have the same length and primitive-label multiset. This does not make peak storage independent of scheduling.

### 3.3 Universal forward distribution

**Theorem.** For every `v in N` and arbitrary coefficient terms,

\[
G(a,c;b,d)v\longrightarrow^*a\bigl(F(c(bv),dv)\bigr).
\tag{D31}
\]

The coefficients need not be normal. This is a directed prefix ending at the displayed expression; subsequent coefficient computations are postponed.

Induct on `v`. The leaf rule proves the first case. For `Sx`, the root rule and the hypothesis on `x` yield the law with `B(b,L)x` and `B(d,L)x`. Two B contractions give `b(Sx)` and `d(Sx)`.

For `F(x,y)`, apply the hypothesis on the exact left child to the fork right side. The result is

\[
\Bigl((S(F(a,c)))\bigl(F((S(Sb))(Lx),H_dx)\bigr)\Bigr)y.
\]

The expression `(S(Sb))(Lx)` is literally `B(b,Sx)`; this equality performs no contraction. One B step changes `H_d x` to `B(d,Sx)`. Expanding the balanced G template now gives exactly

\[
G(a,c;B(b,Sx),B(d,Sx))y.
\]

Apply the hypothesis on the exact right child, then two B contractions. The endpoint is (D31) for `F(x,y)`. The leaf/stem/fork primitive overheads are consequently `1,3,4`.

If `P(v)` counts this prefix, then

\[
P(L)=1,\quad P(Sx)=3+P(x),\quad
P(F(x,y))=4+P(x)+P(y),
\]

so `P(v)=1+3s(v)+5f(v)`. The independent checker permits induction only on the exact symbolic immediate children X and Y, verifies every primitive rule match and path, and compares the final literal tree. It rejects induction on the parent, a different expression, or an unproved global law. Structural induction expands these finite certificates into primitive reductions for every finite native input.

## 4. Native substitution, copying, and elementary storage

Define

\[
I=C(SL,L),\quad E=Q(L,L,I),\quad
U(p,q)=G(E,I;p,q),\quad \mathrm{Copy}=G(I,I;I,I).
\]

Identity has the unconditional two-step prefix `Iz -> (SL z)L -> z`. Case selection, two leaf erasures, and identity give

\[
E(F(u,v))\longrightarrow^5uv.
\]

Distribution on `U(p,q)v` gives `E(F(I(pv),qv))`. The decoder's five steps and two identity steps establish

\[
U(p,q)v\longrightarrow^*(pv)(qv),\qquad
\text{length }8+3s(v)+5f(v).
\tag{U}
\]

The U template has 41 fixed literal positions and one position for each of p and q. The exact endpoint is a literal application, not merely a function behaving similarly after another argument.

The copier's distribution endpoint is `I(F(I(Iv),Iv))`. Four two-step identities give exactly `F(v,v)`, with

\[
\operatorname{CopyCost}(v)=9+3s(v)+5f(v)=3\nu(v)+6-f(v).
\]

The endpoint is normal. The labelled diamond therefore makes this the cost of every complete reduction, not only the exhibited copying schedule.

### 4.1 Storage model and local scheduling

The store uses one distinct fixed-size record for each Delta or application position. An application record has two child addresses; each non-root record has one calculus parent. A parent address, parent-side flag, cached rule index, and intrusive ready-list links support execution. Structurally equal subtrees at different positions occupy distinct records. Temporary references used during a contraction do not create a second calculus parent at rewrite-state boundaries.

A primitive match examines only its bounded literal pattern. Left-linearity means no parameter match asks for equality of arbitrarily large trees. Contraction allocates its fixed right-side records, transfers each matched parameter root once, reconnects the parent edge, and releases only the matched literal records. It neither clones nor recursively deallocates a parameter subtree.

The root-location cost also matters. Initial import and ready-list construction traverse the input once. After a contraction, only newly allocated literal records and a bounded number of old ancestors can change redex status: an ancestor beyond the maximum pattern depth can see the changed subtree only through a parameter. The intrusive queue removes deleted records in constant time and retains at most one entry per live record. Each refresh tries a fixed finite table. A ready contraction therefore requires a uniform bounded number of fixed-field operations, including scheduling maintenance.

The model assumes constant-time machine-word address operations and free-list allocation/reclamation. It does not claim constant bit cost for unbounded addresses or constant latency from Python's allocator. The generic implementation `elementary_tree_heap.py` and the specialized executors test the distinct-record, parent, and exact-ready-list invariants. Tests reporting peak records at rewrite boundaries omit at most one rule's temporary new literal records: at most 31 here.

With fresh import of `N_0` syntax positions followed by T contractions, execution takes `Theta(N_0+T)` word operations under this model. Serializing an output with `N_f` positions adds `Theta(N_f)` work separately. A normal input already stored with the maintained invariants can instead be supplied by its root address; constructing the application does not intrinsically require copying or traversing that input. The allocation totals below deliberately use the fresh-import convention for the complete initial term.

### 4.2 Exact record allocation

For balanced 31 copying, the primitive-label counts are

\[
G.0=f+1,\ G.1=s,\ G.2=f,\ B=2s+3f,\ C=4,\ K.0=4.
\]

The relevant literal RHS weights are 9, 22, 31, 2, 2, and 0. Thus reductions allocate `17+26s+46f` records. The closed copier has 53 records; initializing its application to `v` allocates another `2nu(v)` records, including the application root. Total allocated records are

\[
72+28s+50f=28\nu+44-6f.
\]

The final pair has `4nu+1` records; exact allocation minus reclamation plus initialization gives that value. For the selected and balanced 37 presentations, the analogous checked totals are `3nu+4` contractions and `28nu+30` allocated records. Hence balanced 31 improves both copying quantities when `f>=3`; its substitution prefix improves over balanced 37 when `f>=4`, tying at `f=3`. Its larger fixed programs still matter on other computations.

`research/derive_allocation_costs.py` first checks the induction certificate, derives per-rule recurrences from its actual labels, and only then weights them by literal sizes. Allocation is not peak live storage, and neither quantity is a machine-instruction count.

## 5. Abstraction and completeness over every native normal form

### 5.1 Value abstraction and linear suspension

For finite expressions with compile-time parameters, define

\[
A_x(x)=I,\quad A_x(a)=K_a\ (a\ne x\text{ an atom or parameter}),\quad
A_x(tu)=U(A_x(t),A_x(u)).
\]

The output is a normal native template. Under normal assignments of its remaining parameters,

\[
(A_xt)v\longrightarrow^*t[x:=v]\qquad(v\in N).
\tag{Value beta}
\]

Structural induction proves this using identity, explicit erasure, and (U). The target expression may diverge. Repeated abstraction gives curried native constructors and delayed computations; no runtime binding syntax is added.

For an expression with exactly one position labelled x, direct linear routing is

\[
\mathcal L_x(x)=I,\qquad
\mathcal L_x(tu)=
\begin{cases}
C(\mathcal L_x(t),u),&x\text{ is a parameter of }t,\\
B(t,\mathcal L_x(u)),&x\text{ is a parameter of }u.
\end{cases}
\]

Its routing length depends on the finite expression, not the supplied value's size. An active saved factor could make its code nonnormal. To ensure a normal result, choose fresh d, define `Thunk(t)=A_d(t)`, `Force=C(I,I)`, and

\[
\Lambda_x^1t=B(\operatorname{Force},\mathcal L_x(\operatorname{Thunk}(t))),
\qquad \Lambda_x^0t=A_x(t).
\]

The thunk is normal and preserves the parameter-position counts of t. The first stage constructs `(A_d(t))[x:=v]`; `Force u ->^3 u I` then applies it to a fixed normal dummy. Distribution during forcing copies only that fixed dummy. The complete linear-template prefix has a bound depending on the source template alone, even for arbitrarily large linear arguments. Compilation may choose `M` directly for `[x](M x)` when x is absent from M and M is a native normal template; this selects code and does not impose an eta equality on native values.

### 5.2 Full-native computational completeness

Define partial computability on N independently, by its effective finite-tree presentation. Then

\[
\boxed{f:N\rightharpoonup N\text{ is partial computable}
\iff \exists p\in N\ \forall v,w\in N:\quad
f(v)=w\iff pv\longrightarrow^*w.}
\]

This is about all native normal forms, including executable normal programs, not just a chosen numerical encoding.

For the forward direction, serialize the actual input tree to its preorder word over leaf/stem/fork symbols, run a finite tape machine for f, and parse its output back to the exact native tree. Appendix A gives the complete serialization, reverse, collection, parsing, selection, cleanup, and recursive closure definitions. It uses only the common K/B/C/Q laws and the proved normal U adapter, so it applies to the presented calculus without importing the old checkpoint's G meaning.

For clarity, the finite machine controller itself is explicit. Encode states and tape symbols by fixed unary native trees. A configuration is

\[
\operatorname{State}(q,a,l,r)=F(q,F(a,F(l,r))).
\]

The lists l and r use L and `F(head,tail)` and list cells nearest the head first. After selecting a transition, its next state q' and write symbol w are fixed normal constants. With s the self-code parameter, the valid clauses are

\[
\begin{aligned}
\mathrm{Stay}(l,r)&=ss\operatorname{State}(q',w,l,r),\\
\mathrm{Right}(l,L)&=ss\operatorname{State}(q',\square,F(w,l),L),\\
\mathrm{Right}(l,F(b,t))&=ss\operatorname{State}(q',b,F(w,l),t),\\
\mathrm{Left}(L,r)&=ss\operatorname{State}(q',\square,L,F(w,r)),\\
\mathrm{Left}(F(b,t),r)&=ss\operatorname{State}(q',b,t,F(w,r)).
\end{aligned}
\]

Here `square=S^4 L`, as in the appendix. Malformed list and configuration branches erase every exposed unused subtree and return L. The finite state/symbol table is total outside declared halt states; a missing source transition is redirected to a fixed nonhalting state. Selection occurs before supplying the potentially large tape lists. Appendix A.8 defines the finite compilation of all these pattern decisions, including active leaf branches, so no undefined handler mechanism is being assumed.

If the resulting finite body is H, define

\[
A_M=\Lambda_s^0\Lambda_{state}^1H(s,state),\qquad
\operatorname{Run}_M=\Lambda_{state}^1(A_MA_Mstate).
\]

This is finite code: H refers to the formal s, not to an already expanded copy of itself. Every recursive macro ends at the literal next invocation `A_M A_M state'`. Copies of self-code have machine-dependent fixed size; each large tape list is transferred once. The appendix constructs mutually referenced parser helpers by finite inlining before closing recursion.

A halting machine supplies a finite native reduction to its exact output. A nonhalting machine supplies an infinite sequence of nonempty transition prefixes. The labelled diamond excludes any alternative normal form. The proper-list, finite-code, and output-word invariants make malformed fallbacks unreachable from valid native inputs. Conversely, finite effective rewriting plus an effective redex strategy computes the unique normal result whenever it exists. This proves both directions and exact partiality.

For a fixed machine M, native input size n, T transitions, and at most S stored tape cells including output, the specified macro schedule uses `O_M(1+n+T)` contractions and `O_M(1+n+S)` peak records. Serialization, parsing, and cleanup are explicit linear traversals; each transition performs bounded work on the lists' roots and fixed code. These are schedule-specific space bounds. Arbitrary normalizing schedules share the contraction count but need only the weaker allocation-based space bound. The package implements the calculi, compilers, and selected recursive programs; the general tape-controller compilation is the complete mathematical construction here, not a claim that a general machine compiler was implemented and tested.

## 6. Intrinsic reflection and its limits

Q transfers the actual children of a native value to the selected handler. Construction uses `Lx=Sx` and `(Lx)y=F(x,y)`. Executable normal programs and inspected trees are literally members of the same N; no quotation or decoding convention separates them.

Normal programs for structural equality, size, and repeated initial-stem removal are implemented. Size returns `S^nu(v)L`. Equality compares literal structure, not equality of partial application functions or address identity. Arbitrary computable structural transformations follow from the full-native theorem, with all copying and disposal paid for by primitive sequences.

The evaluator `E(F(p,x)) ->^5 p x` uses the actual executable program p. In particular, `E(F(E,x)) ->^5 E x`. The diagonal `D=U(I,I)` satisfies `Dv ->* vv` for native v. Applying a structural program to its own normal tree gives self-inspection. Producing an additional equal tree allocates distinct records; no cyclic pointer back to the program root is introduced.

The reflection theorem is for executable normal programs. It does not provide free quotation of arbitrary active expressions or a cost-free snapshot of an executing continuation.

Strictness is a substantive limit. Put `Omega=D D`; D is normal, so (U) and identity give a nonempty reduction from Omega back to itself. The diamond theorem implies that Omega has no normal form. Reducing that subterm forever gives an infinite reduction of `K_L Omega`, which therefore cannot normalize to L. Unrestricted beta erasure of a divergent argument fails.

The obstruction is precise: a strict residual diamond, unrestricted contextual reduction, and successful disposal of a divergent subterm cannot all hold. It does not establish that elementary computational work alone forces strictness. The calculi retain full partial-function expressiveness on N, but do not preserve ordinary non-strict tree-calculus reduction or its old program meanings.

## 7. What was searched and what was proved

### 7.1 Actual automated methods

The implemented methods are exhaustive Python enumeration, memoized inverse-application synthesis, exact AST comparison, independent first-order matching/unification, scoped induction certificates, and explicit tree-heap execution. No SAT/SMT solver or e-graph engine is claimed to have been installed or used.

The separation of a generator from a small checker is more important than the generator's technique. Denali uses axiom-based matching to build candidate expressions and SAT to select within that space; its optimality qualification depends on the axioms and matching heuristics [1]. SKETCH's finite-domain verification illustrates why bounded examples do not establish arbitrary-input correctness [2]. The current work instead uses symbolic structural induction for that obligation. IsaFoR provides a relevant proof-assistant target for formalizing rewriting and confluence, but these Python checks are not IsaFoR kernel certificates [4,5].

The first fixed-law search tested 347,672 literal encoding/RHS pairs in the two control-descending partitions and 234,288 in the payload partition: **581,960 pairs**. These use the fixed old distribution law and the literal-subtree-cut compiler grammar. They are not an enumeration of every balanced RHS under a size bound.

The broader law search fixes mode parameter counts `K1/B2/C2/Q3/G4`. After the first control test, the fork branch tests either control child or the outer payload. The three partitions provide `576=3*2*2!*2!*4!` B/C/G embeddings. Six independent Q field orders do not affect B/C/G assembly; exported tables and later benchmarks retain explicit Q choices.

For a distribution law, the four leaves A,C,P,Q mean `a,c,bz,dz`. The zero-constant family includes all 120 planar binary application laws. One additional literal Delta gives 1,680 laws. Both child recursion orders and both assignments of two separately named formal input copies are tested.

| Completed family | Embeddings | Laws each | Settings | RHS / assembly bounds | Retained distinct frontier tables |
|---|---:|---:|---:|---:|---:|
| Four roles, all three partitions | 576 | 120 | 276,480 | 41 / 12 | 72 |
| Four roles plus one Delta, all three partitions | 576 | 1,680 | 3,870,720 | 37 / 12 | 40 |
| Two Delta leaves, first control-only embedding | 1 | 15,120 | 60,480 | 31 / 12 | 20 |
| Three Delta leaves, first control-only embedding | 1 | 110,880 | 443,520 | 29 / 12 | 20 |
| Four Delta leaves, outer-F laws only, first embedding | 1 | 110,880 | 443,520 | 27 / 12 | 8 |

The last row is a restricted outer-fork family, not all four-Delta laws. Settings are not distinct calculi: consistent renaming of rule metavariables can identify several descriptions. No behavioral quotient identifies different native program values.

### 7.2 Exact inverse grammar

The fork RHS has the outer form `(G(A,C;B,D) child) other`. To realize a law application, the inverse compiler chooses a literal target subtree with exactly the formal input-copy variables needed by the right law subtree. It replaces that subtree by one fresh variable and uses a fixed linear abstraction algorithm for the left target, then recurses on both sides. A dummy L and leaf-erasure prefix are allowed when the right side needs no input copy. Stationary atomic roles require normal target trees; input-dependent roles are abstracted over their corresponding formal copy.

Only B, C, and K.0 occur in those helper prefixes. They create no Delta positions. A target needing D Delta leaves, k captured parameters, and a law subpattern with r role leaves and c literal Delta leaves therefore requires at least `2 max(0,D-c)+k-r` helper literals. This follows from the binary-tree identity `literal positions=2*Delta leaves+parameter leaves-1`, summed over the r native helpers. The implementation uses this proved grammar-relative lower bound to prune.

The bounds restrict both the expanded RHS and assembly length. A rectangle excluding a candidate does not exclude another helper compiler, invariant, RHS shape, longer assembly, or larger RHS with lower execution cost. The source files record all these scopes. The minimum 37 or 31 claims refer only to their respective completed grammar rectangles.

### 7.3 Independent acceptance

The checker reads fully expanded JSON rules and verifies parameter profiles. It replays exact primitive contractions from supplied rule names and application-edge paths. An induction step must apply the same literal distributor to the exact permitted child variable, with the four coefficient substitutions checked; the checker constructs each case endpoint itself. It derives recurrences from accepted steps and separately verifies normal U and copier programs.

Finite prefix-class coverage checks the entire native domain. Independent unification checks all nonvariable overlaps. Negative mutations exercise incorrect endpoints, rules, paths, induction scopes, counts, and adapter targets. The saved-check path does not invoke the synthesis compiler, and acceptance checks do not depend on Python assertions. The trusted executable basis is the Python runtime and the small checking modules, accompanied by the proofs in this report; no proof-assistant certification is claimed.

The final release run replays **120 induction certificates for 117 distinct literal rule systems**. It also checks five implementations with **1,095 kernel assertions, 360 compiler assertions, and 1,190 heap runs**. Separate routing-census runs enumerated **235,585 native templates**, with 92 positive endpoint certificates and no indeterminate cutoffs in those censuses. The release checker replays those positive certificates and checks the recorded census results; it does not rerun the enumeration by default. The 85 selected program reruns overlap earlier design-space examples; these figures are separate evidence categories, not disjoint totals. Exact results and source digests are in `verification_automated_results.json`.

## 8. Measured programs and the Pareto judgment

The design-space evaluation sized 720 systems on thirteen code-size coordinates: three recursive programs and ten routing helpers. Execution used the following explicitly selected subsets, each on seventeen native examples:

| Family | Systems sized | Systems executed | Heap examples |
|---|---:|---:|---:|
| 41-literal ties, including Q orders | 48 | 48 | 816 |
| 37-literal control-descending ties | 288 | 16 | 272 |
| 37-literal payload ties | 144 | 12 | 204 |
| One-Delta 31-literal ties | 240 | 20 | 340 |
| Total | 720 | 96 | 1,632 |

The latter execution subsets retain the size-frontier representatives and the documented baseline where applicable. The 1,632 runs do not cover all 720 systems. Their 47 comparison coordinates combine thirteen sizes with seventeen contraction counts and seventeen peak-record counts.

The following are closed program sizes in Delta/application positions:

| Program | Checkpoint 55 | Selected 41 | Selected 37 | Balanced 37 | Balanced 31 |
|---|---:|---:|---:|---:|---:|
| Strip | 241 | 177 | 185 | 225 | 245 |
| Size | 1,261 | 681 | 977 | 1,045 | 1,205 |
| Equal | 1,979 | 1,561 | 1,439 | 2,019 | 2,149 |

Representative FIFO executions are shown as **contractions / peak records at rewrite boundaries**:

| Input/program | Checkpoint 55 | Selected 41 | Selected 37 | Balanced 37 | Balanced 31 |
|---|---:|---:|---:|---:|---:|
| `Size F(L,L)` | 14,308 / 4,743 | 4,575 / 1,883 | 6,124 / 2,575 | 6,561 / 2,695 | 6,929 / 2,971 |
| `Equal F(L,L),F(L,L)` | 10,525 / 5,981 | 6,692 / 3,649 | 5,613 / 2,973 | 7,995 / 4,779 | 7,748 / 4,805 |
| `Strip (S^8 L)` | 2,490 / 589 | 1,378 / 405 | 1,318 / 347 | 1,610 / 457 | 1,588 / 445 |

Strip removes initial stems; Size counts native constructors; Equal tests literal structure. The saved benchmark files specify their Boolean convention and every tested input. The selected 41 and 37 rows are mutually nondominating: the size traversal favors 41, equality favors 37. In the audited 47-coordinate suite, selected 37 dominates the executed balanced-37 and one-Delta representatives. That dominance excludes maximum primitive RHS, matching depth, unmeasured inputs/programs, and other schedules. It therefore does not erase balanced 31's smaller-rule and shallower-pattern result.

These program comparisons include compiler choices and cannot isolate the calculus from its compiler. Contraction counts across calculi also count different finite rules, not identical machine instructions. Exact allocation measurements partly expose that difference; wall-clock claims are not made.

The smaller-rule sequence is a useful counterexample to one-dimensional optimization:

| Control-only variant | Distribution law | U constant | Copy constant | Sum of three G RHS literal sizes |
|---|---|---:|---:|---:|
| 31 | `F(c(a(bz)),dz)` | 11 | 9 | 62 |
| 29 | `F(F(a,bz),c(dz))` | 14 | 14 | 62 |
| 27 | `F(F(a,bz),F(c,dz))` | 23 | 19 | 62 |
| 25 | `F(F(a,bz),F(S c,dz))` | 29 | 31 | 62 |

Each constant is added to `3s+5f`. The 25 copier is an unoptimized substitution specialization. In this sequence, every two literals removed from the fork clause reappear in the leaf clause. The total G rewriting syntax stays fixed, while the known decoders grow. The examples prove expressiveness with smaller maximum clauses; they do not prove a reduction in total machinery or an optimal decoder.

## 9. Intensional correctness, limits of automation, and remaining choices

Literal output equality must remain separate from application behavior. L and `B(L,I)` are different normal trees although `B(L,I)v ->^3 Lv`. The structural program

\[
\operatorname{RootTag}=Q(L,K_{SL},K_{K_{F(L,L)}})
\]

returns L on the former and `F(L,L)` on the latter. Thus replacing unapplied native functions by extensionally equivalent values can change a surrounding reflective computation. `research/auto_intensional_guard.py` checks this counterexample. Compile-time hash-consing may identify identical ASTs, but extracted costs count their full tree unfoldings. E-graph congruence and extraction [3] would need this same careful equivalence boundary; no global eta or finite-test-vector quotient was used here.

There cannot be a terminating universal semantic equivalence checker for these programs. Given a machine M and fixed input w, the constructive completeness translation produces a normal program that, on v, simulates M(w), returns v if it halts, and otherwise diverges. Its partial application function equals identity exactly when M(w) halts. An equality decider would decide halting; diagonalizing a program that loops precisely when its own predicted run halts gives the contradiction. This concerns application functions. Comparing two finite native trees literally remains decidable and is itself programmable.

Several design choices remain outside the completed grammars. The first dispatch test was fixed to the first field of `F(control,payload)`. Testing the second field first, for example using `K_r=F(r,L)`, is a different family. Swapping native fork fields is not a homomorphic application translation: fixing Delta and preserving application preserves their order.

A conditional cost argument explains the retained orientation without proving it globally optimal. Keep the same B/C laws, constructor-inspecting K/Q/G input protocol, and assume K.0 is the only bare-parameter RHS. With `K_r=F(r,L)`, a closed normal program applied to an opaque variable X can first contract only at root B or C. Its last step to bare X must be root K.0, requiring predecessor `(F(X,L))L`. A B result `f(gX)` has a nonleaf right argument, while a C result `(fX)g` would require `g=L` and `fX=F(X,L)`, impossible because their right children are X and L. Thus no at-most-two-step opaque identity prefix exists. `C(C(L,L),L)` supplies a three-step prefix. This is a theorem about that protocol, not every mirrored calculus or every value-specific identity.

The assignment of the arity-three mode to Q and arity-four mode to G also remains fixed. No impossibility theorem excludes a three-parameter distributor and four-parameter case combinator. Other open choices include new recursion invariants, different numbers of modes, fused or split rules, unrestricted additional constants, and better native adapters. `research/automated_search_boundaries.md` gives the exact completed boundary and the scoped mirrored-identity proof.

For an aesthetic judgment, the balanced 31 system now supplies a concise positive answer: actual program trees remain inspectable, primitive work is bounded, the normal universe stays simple, and its completeness theorem covers that whole universe. The measured 41/37 pair supplies the current execution comparison. The automated exploration improves the available choices and identifies their costs; it does not establish a unique canonical choice.

## 10. Reproduction and primary methodological references

From the package root, the release check is

```sh
python3 verify_automated_calculus.py --examples
```

The saved induction and allocation calculations can be checked without rerunning synthesis:

```sh
python3 -O research/auto_induction_payload_candidates.py --check
python3 research/auto_induction_law_batch.py --check research/auto_induction_law37_all_certificates.json
python3 research/auto_induction_payload_batch.py --check
python3 research/derive_allocation_costs.py --certificates research/auto_induction_payload37_certificates.json research/auto_induction_payload31_certificates.json --output research/auto_allocation_payload_candidates_results.json
```

The complete search commands, restricted constant-law configurations, and raw outputs are listed in `research/auto_algebra_search_report.md`. `README_automated_calculus.md` indexes the runnable deliverables. `automated_tree_calculus_research.zip` packages the report, implementations, complete rule tables, certificates, and results.

The following primary references motivated methodology; their algorithms were not substituted for the implemented Python enumeration and independent checker.

1. Joshi, Nelson, Randall, **Denali: A Goal-directed Superoptimizer**, PLDI 2002. Axiom-based matching builds candidate expressions; SAT selects within that space. Its optimality claim is qualified by the axioms and matching heuristics, which motivates the explicit search boundaries stated here. [Author-hosted paper](https://rjoshi.org/bio/papers/PLDI2002.pdf).
2. Solar-Lezama et al., **Combinatorial Sketching for Finite Programs**, ASPLOS 2006. Its synthesize/verify loop uses counterexamples; the finite-domain scope distinguishes bounded checking from arbitrary-input correctness. Here scoped structural induction supplies the latter obligation. [Author-hosted paper](https://people.csail.mit.edu/asolar/papers/Solar-LezamaTBSS06.pdf).
3. Willsey et al., **egg: Fast and Extensible Equality Saturation**, POPL 2021. E-graphs maintain congruence and extract a low-cost term among represented alternatives. In an intensional calculus, extensional equality between unapplied normal functions is not an admissible congruence. [Author-hosted paper](https://cnandi.com/docs/popl21-cr.pdf).
4. IsaFoR contributors, **First-Order Rewriting**, Archive of Formal Proofs. Its formal rewriting, critical-pair, and confluence infrastructure is a concrete future target for kernel-checking these project-specific certificates. [Formal development](https://isa-afp.org/entries/First_Order_Rewriting.html).
5. Kirk, **Proof Terms for Term Rewriting**, Archive of Formal Proofs. Directed proof terms and residual infrastructure are relevant to formalizing literal reduction replay and the labelled-diamond argument. [Formal development](https://isa-afp.org/entries/Proof_Terms_Term_Rewriting.html).

---

## Appendix A. Complete finite native input/output controllers

The following complete controller definitions are adapted from the preserved checkpoint appendix. They depend only on the common native constructors, K/B/C/Q laws, and the proved normal abstraction operators of Section 5. They therefore compile in the balanced 31 calculus specified here, as well as the other certified presentations with their own native U definitions. They do not assume the old G encoding or its distribution law. The machine-transition body is specified in Section 5.2; the halting entries below complete it.

The machine has declared halt states and a total transition table outside them. Missing or erroneous source transitions are redirected to a fixed nonhalting loop. Every displayed helper is compiled to a closed normal native program by Appendix A.8. Helper names abbreviate the resulting finite programs and are not extra primitive operators.

### A.1. Machine convention and explicit erasure

Reserve the tape symbols

\[
\ell=S^0L,\quad \sigma=S^1L,\quad \varphi=S^2L,
\quad \#=S^3L,\quad \square=S^4L.
\]

They denote a leaf token, a stem token, a fork token, an output delimiter, and the tape blank. Any additional machine symbols receive distinct codes `S^i L` with `i>=5`. A tape machine for a tree partial function reads the nonempty preorder token word of its input, with blank cells outside that word. On halting, its head is at the first output token and a `#` immediately follows the valid preorder output word. Cells beyond that delimiter and on the left may be arbitrary tape contents.

This convention is enforceable by a finite tape-machine program. A machine computing a tree partial function emits a valid nonempty tree word when it halts; malformed output is not used to define an additional successful case.

Define the active expression

\[
\mathcal E(v,t)=K_t v.
\]

For normal `v`, it has a reduction prefix of exactly `nu(v)` steps to `t`, without reducing `t`. It explicitly reclaims the discarded tree. Nested uses below consume each listed parameter once. They are handled by the normal linear compiler even when `t` is an active expression.

Lists use `L` and `F(head,tail)`. A stem at a list position is malformed. The fixed result `L` is used for malformed helper inputs. It is not a disjoint error tag, and no valid run relies on distinguishing it as an error. The valid input/output invariants below exclude all such branches in the represented computation.

### A.2. Finite symbol selection with a defined fallback

For fixed normal handlers, define

\[
\begin{aligned}
\operatorname{Select}([],h_\bot)&=K_{h_\bot},\\
\operatorname{Select}(h::hs,h_\bot)
&=Q(h,\operatorname{Select}(hs,h_\bot),K_{K_{h_\bot}}).
\end{aligned}
\]

The list of handlers is a compile-time finite list. This is a finite tree definition, not runtime recursion over an unspecified handler list. Applying it to a valid unary index returns the corresponding handler. An out-of-range unary index or a non-unary normal index returns `h_bot` after erasing the unused parts of that index. Every helper below supplies its large parameters only after selection. The handlers may refer to fixed controller code, but do not capture those large parameters.

### A.3. Reverse and final initialization

The complete reverse controller is

\[
\begin{aligned}
\operatorname{Rev}(L,a)&=a,\\
\operatorname{Rev}(Sx,a)&=\mathcal E(x,\mathcal E(a,L)),\\
\operatorname{Rev}(F(x,t),a)&=\operatorname{Rev}(t,F(x,a)).
\end{aligned}
\]

Let `Run_M` be the normal entry program for the completed machine controller, including the halting handlers in Appendix A.7 below. With initial state code `q_0`, define

\[
\begin{aligned}
\operatorname{Init}_M(L)&=L,\\
\operatorname{Init}_M(Sx)&=\mathcal E(x,L),\\
\operatorname{Init}_M(F(a,r))
&=\operatorname{Run}_M\bigl(F(q_0,F(a,F(L,r)))\bigr).
\end{aligned}
\]

The valid initializer input is a nonempty forward token word. Its first token becomes the current tape symbol, its remaining tokens become the right list, and the left list is empty. Consequently the implicit tape outside the input is blank. The other two structural cases are fully defined above.

### A.4. Native serialization

`Ser(work,acc)` stores pending native subtrees in `work`. The head of `work` is visited next. The token accumulator is in reverse traversal order.

\[
\begin{aligned}
\operatorname{Ser}(L,a)
&=\operatorname{Init}_M(\operatorname{Rev}(a,L)),\\
\operatorname{Ser}(Sx,a)
&=\mathcal E(x,\mathcal E(a,L)),\\
\operatorname{Ser}(F(L,w),a)
&=\operatorname{Ser}(w,F(\ell,a)),\\
\operatorname{Ser}(F(Sx,w),a)
&=\operatorname{Ser}(F(x,w),F(\sigma,a)),\\
\operatorname{Ser}(F(F(x,y),w),a)
&=\operatorname{Ser}(F(x,F(y,w)),F(\varphi,a)).
\end{aligned}
\]

These five patterns exhaust normal `work` values. The last clause places the left child before the right child. The normal program representing the complete tree function is

\[
P_f=\Lambda_v^1\,\operatorname{Ser}(F(v,L),L).
\]

The initial value `v` is the actual native tree, whether it is regarded as data or as executable code. It is not first encoded outside the calculus.

#### Serializer invariant

Starting from `F(v,L),L`, `work` remains a proper list of unvisited subtrees. Its subtree records and the already emitted tokens account for exactly the processed and unprocessed vertices of `v`. A leaf, stem, or fork step emits the corresponding root token and schedules its children in preorder. Thus the terminal accumulator is the reversed preorder word of `v`; `Rev(a,L)` is its forward word. Every native input vertex is visited once. Each work-list operation changes a bounded number of records, and reverse traverses the token list once.

### A.5. A complete reverse-preorder parser

The parser takes the reversed output token word and a stack of already constructed subtrees. Stack top is the first field of its first fork.

First define a final-stack check:

\[
\begin{aligned}
\operatorname{Finish}(L)&=L,\\
\operatorname{Finish}(Sx)&=\mathcal E(x,L),\\
\operatorname{Finish}(F(x,L))&=x,\\
\operatorname{Finish}(F(x,Sy))&=\mathcal E(x,\mathcal E(y,L)),\\
\operatorname{Finish}(F(x,F(y,z)))
&=\mathcal E(x,\mathcal E(y,\mathcal E(z,L))).
\end{aligned}
\]

The following stack operations have all malformed cases defined:

\[
\begin{aligned}
\operatorname{PutStem}(w,L)&=\mathcal E(w,L),\\
\operatorname{PutStem}(w,Sx)&=\mathcal E(w,\mathcal E(x,L)),\\
\operatorname{PutStem}(w,F(x,t))&=\operatorname{Parse}(w,F(Sx,t));
\end{aligned}
\]

\[
\begin{aligned}
\operatorname{PutFork}(w,L)&=\mathcal E(w,L),\\
\operatorname{PutFork}(w,Sx)&=\mathcal E(w,\mathcal E(x,L)),\\
\operatorname{PutFork}(w,F(x,L))&=\mathcal E(w,\mathcal E(x,L)),\\
\operatorname{PutFork}(w,F(x,Sy))
&=\mathcal E(w,\mathcal E(x,\mathcal E(y,L))),\\
\operatorname{PutFork}(w,F(x,F(y,t)))
&=\operatorname{Parse}(w,F(F(x,y),t)).
\end{aligned}
\]

Use these fixed normal handlers:

\[
\begin{aligned}
p_0&=\Lambda_w^1\Lambda_t^1\,\operatorname{Parse}(w,F(L,t)),\\
p_1&=\Lambda_w^1\Lambda_t^1\,\operatorname{PutStem}(w,t),\\
p_2&=\Lambda_w^1\Lambda_t^1\,\operatorname{PutFork}(w,t),\\
p_\bot&=\Lambda_w^1\Lambda_t^1\,\mathcal E(w,\mathcal E(t,L)),\\
\mathcal P&=\operatorname{Select}([p_0,p_1,p_2],p_\bot).
\end{aligned}
\]

The complete parser is

\[
\begin{aligned}
\operatorname{Parse}(L,t)&=\operatorname{Finish}(t),\\
\operatorname{Parse}(Sx,t)&=\mathcal E(x,\mathcal E(t,L)),\\
\operatorname{Parse}(F(a,w),t)&=(\mathcal P a)w t.
\end{aligned}
\]

The apparent mutual recursion through `PutStem`, `PutFork`, and the finite handler table is eliminated by inlining these finite, nonrecursive decision trees into one parser controller. Its only remaining recursive call is `Parse` itself. In particular, these definitions do not assume mutually recursive native constants without constructing them.

#### Parser correctness

Let `word(v)` be the preorder word of a tree `v`. For any proper remaining token list `w` and proper stack `t`, processing the prefix `reverse(word(v))` of their concatenation reaches the parser state with remaining word `w` and stack `F(v,t)`. Induction proves the claim: a leaf pushes `L`; a stem's child is processed before its stem token; for a fork, the reversed word processes the right child first, then the left child. Hence, when the fork token is read, the left child is at the top of the stack and the right child is immediately below it. `PutFork` therefore reconstructs `F(left,right)` in the correct order. At end of the full word, `Finish(F(v,L))=v`.

Each token is consumed once. Each reconstructed tree vertex is allocated once and subsequently transferred through one stack entry. No reconstructed subtree is copied by a stack operation.

### A.6. Output collection through the delimiter

`Collect(tape,acc)` reads a proper symbol list through its first `#` and accumulates the preceding tokens in reverse order. Define

\[
\begin{aligned}
c_0&=\Lambda_r^1\Lambda_a^1\,\operatorname{Collect}(r,F(\ell,a)),\\
c_1&=\Lambda_r^1\Lambda_a^1\,\operatorname{Collect}(r,F(\sigma,a)),\\
c_2&=\Lambda_r^1\Lambda_a^1\,\operatorname{Collect}(r,F(\varphi,a)),\\
c_\#&=\Lambda_r^1\Lambda_a^1\,\mathcal E(r,\operatorname{Parse}(a,L)),\\
c_\bot&=\Lambda_r^1\Lambda_a^1\,\mathcal E(r,\mathcal E(a,L)),\\
\mathcal C&=\operatorname{Select}([c_0,c_1,c_2,c_\#],c_\bot).
\end{aligned}
\]

Then

\[
\begin{aligned}
\operatorname{Collect}(L,a)&=\mathcal E(a,L),\\
\operatorname{Collect}(Sx,a)&=\mathcal E(x,\mathcal E(a,L)),\\
\operatorname{Collect}(F(x,r),a)&=(\mathcal C x)r a.
\end{aligned}
\]

The finite table is inlined into a single self-recursive collector controller. The delimiter branch erases every stored symbol to the right of the delimiter before starting the parser; choose the erasure prefix that postpones its continuation. The invalid-symbol and missing-delimiter branches are fully defined. On a valid machine output, the parser receives exactly the reversed preorder word of the output tree.

### A.7. Explicit halting entries

For every halting state and each current symbol code `a_i` in the machine's finite alphabet, put the following fixed normal handler in the state/symbol dispatch table:

\[
h_{\mathrm{halt},i}
=\Lambda_l^1\Lambda_r^1\,
\mathcal E\bigl(l,\operatorname{Collect}(F(a_i,r),L)\bigr).
\]

The symbol lookup has consumed the old bounded symbol code. This handler constructs the same fixed code `a_i` as part of the collector input. It erases the entire left list explicitly, then scans the output from the current symbol. The collector erases the suffix beyond `#`; the parser consumes the token list and stack. The only final value is the required native output tree.

There is no circular definition between I/O and the machine controller. Construct the parser first, then the collector, then the machine controller with these halt entries, then the initializer, reverse, serializer, and final entry program. Each self-recursive helper is closed separately by the recursion construction below. Reverse is independent of the machine and can be constructed at any earlier stage.

### A.8. Eliminating these finite helper equations

For a helper with a fixed finite tuple of arguments, use `Pack_1(x)=x` and `Pack_k(x_1,...,x_k)=F(x_1,Pack_(k-1)(x_2,...,x_k))` for `k>=2`. Replace a recursive call by `s s Pack_k(newArguments)`. Compile its finite pattern decision tree using `Q`; at each case, pass every other live parameter to the selected handler after selection. The branch handlers bind those parameters rather than capturing them in all three alternatives. Their only repeated captures are fixed controller code and fixed symbol/state codes.

To make this compilation total even for an active leaf-branch expression with no other parameters, supply one fixed dummy argument at every generated case. For example, a case on a pending tree `z` with other live values `w,a` has the form

\[
\bigl(Q(h_0,h_1,h_2)z\bigr)w a L,
\]

where the fixed normal handlers have arities three, four, and five respectively: `h0` binds `w,a,u`; `h1` binds the stem child followed by `w,a,u`; `h2` binds the two fork children followed by `w,a,u`. If the desired branch expression is `B_i`, its handler body is \(\mathcal E(u,B_i)\). The dummy `L` is therefore erased in one step before executing the branch, and a leaf branch is a normal function even when `B_0` is active. Nested pattern tests use this same construction. Explicit \(\mathcal E\) expressions consume a parameter in every malformed branch. Thus every runtime argument binder can use `Lambda^1`; only the fixed self-code binder needs `Lambda^0`.

For a helper named `h` with resulting finite expression `H_h(s,state)`, define

\[
A_h=\Lambda_s^0\Lambda_{state}^1 H_h(s,state),\qquad
\operatorname{Run}_h=\Lambda_{state}^1(A_h A_h state).
\]

The curried helper named in the equations is the normal program

\[
\widehat h=\Lambda_{x_1}^1\cdots\Lambda_{x_k}^1
\bigl(A_h A_h\operatorname{Pack}_k(x_1,\ldots,x_k)\bigr).
\]

Thus both argument packing and the executable entry are defined. The compiler removes the displayed binders; no runtime variable binding is added to the native calculus.

All references to already constructed helper programs are fixed normal trees. A helper's finite nonrecursive pattern macros and finite handler tables are expanded before forming `A_h`. This is an effective finite construction using only the supplied abstraction compilers, not an additional operational primitive. It explicitly resolves the parser/stack-operation references and the collector/table references.

At a recursive macro boundary, all administrative frames are gone and the term is again `A_h A_h state'`. Calls to a different already constructed helper are tail calls except for the single fixed initializer context around reverse. That context has constant size and does not accumulate across reverse steps.

### A.9. Cost, cleanup, and full-domain preservation

Let `n=nu(v)`, let the machine halt after `T` transitions, and let `S` be its maximum stored tape size, including the initial input and the output delimiter. Constants may depend on the selected finite machine.

Serialization visits `n` native vertices, builds `n` fixed-size token codes, and reverses an `n`-entry list. It uses `O_M(n)` steps and records. Each machine step uses the constant-work finite-controller schedule of Section 5.2. A finite alphabet makes all symbol selection and symbol-code erasure costs bounded by a constant depending only on `M`.

On halting, left-list erasure, output collection, suffix erasure, and parsing each traverse at most `O(S)` records. The valid output has one token per native output vertex, so the output tree also has `O(S)` records. Its subtrees are moved, never copied, by parser stack operations. Since a fixed-tape machine can add only a bounded number of cells per transition, `S=O_M(n+T)`. The complete schedule therefore uses

\[
O_M(n+T)\text{ contractions and }O_M(n+S)\text{ peak records}.
\]

The space claim follows from the explicit macro schedule: work lists, accumulators, tape lists, and parser stacks are transferred linearly, and each completed macro removes its own finite administrative frame. It does not assume that every reduction schedule has this space bound.

For each `v in N`, serialization produces its correct valid input word. If the selected machine halts with `word(w)#`, the controller returns exactly `w in N`. If it does not halt, none of the malformed or halt branches is reachable. Every transition gives a nonempty finite native reduction prefix from `A_M A_M state` to the corresponding next root invocation. Concatenating these prefixes gives an infinite native reduction. The uniform diamond theorem, which makes weak normalization imply strong normalization, therefore rules out any native normal form. No additional big-step simulation theorem is needed for this implication. Thus the initial and final function domain is the entire native `N`, while the tape word is only an internal intermediate value.
