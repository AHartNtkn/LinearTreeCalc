# Varying compilation while retaining the literal calculus

## 1. Result and scope

The preceding comparison used one compiler architecture in every calculus. That made its comparison reproducible but did not isolate an intrinsic ordering of the calculi. `lateral_compiler.py` implements four complete compiler variants, with no change to any primitive rule: the original compiler, a leaf-dummy variant, a local-suspension variant, and a syntax-size choice between local and leaf compilation.

The completed run uses the four current concrete bases, all four compiler variants, and seventeen native program examples for each choice: 272 checked executions. Each choice also passes the existing 72 compiler assertions and 39 value-beta examples. The additional forcing operators are checked against exact symbolic endpoints on opaque parameters.

The local variant improves the measured size and equality programs in all four bases. Strip is unchanged. The hybrid chooses the same emitted programs as the local variant on this suite. This is a finite benchmark statement, not a general program-minimality theorem or a claim about elapsed time.

The companion `lateral_compiler_new_bases_results.json` adds the arity-34 and exploratory nine-rule bases, another 136 executions. The nine-rule basis is not accepted under the later strategy-oblivious-work requirement; its measurements are retained as a comparison. `lateral_compiler_strict_results.json` records strict21 and strict22 with the same four compiler choices, another 136 executions. `lateral_compiler_twenty_results.json` records both strict20 variants with the original and local compilers, another 68 executions. Each result file lists its exact basis and compiler scope. The current CLI defaults to the nine accepted bases; the rejected nine-rule basis requires explicit selection.

## 2. Replace an unused identity argument by a leaf

Let `A_d(t)` be the existing normal bracket abstraction, with fresh d absent from t. For any normal value v, its exact value-beta prefix is

\[
(A_dt)v\longrightarrow^*t.
\]

The previous forcing program was `C(I,I)`, so it supplied I to the suspended program. Use instead

\[
J=C(I,L),\qquad Ju\longrightarrow^3uL.
\]

This changes neither the endpoint nor the requirement that the emitted program be normal. The suspended program's source body does not refer to the dummy parameter. Applying it to L rather than I avoids copying and erasing the larger fixed identity tree when its bracket implementation uses the dummy repeatedly.

This change alone reduces each tested equality program by ten syntax positions. It does not change the tested size or strip programs. In selected 37, the specified equality example decreases from 5,613 to 5,548 reductions.

## 3. Route according to which application arguments use the binder

Suppose p and q are normal templates. For normal v,

\[
U(K_p,q)v\longrightarrow^*(K_pv)(qv)\longrightarrow^*p(qv),
\]

whereas `B(p,q)v` reaches the same literal endpoint in one primitive reduction. The corresponding right-constant choice is `C(p,q)v -> (pv)q`.

The previous compiler used direct B/C routing when the binder had exactly one source position. The new compiler also routes when the binder has several positions, provided all of them lie in one argument of the current source application. Duplication is then introduced only at a source application where both arguments actually require the binder.

More precisely, for an abstraction of x from `t u`, with one side independent of x:

\[
\begin{aligned}
[x](t\,u)&=B(t,[x]u)&&\text{if x is absent from t and t is normal},\\
[x](t\,u)&=C([x]t,u)&&\text{if x is absent from u and u is normal}.
\end{aligned}
\]

The number of x positions on the other side may exceed one. When both sides use x, use `U([x]t,[x]u)`. When x is absent from a normal body, use its explicit eraser closure. The existing basic normal abstraction handles an entirely x-independent active body.

This B/C optimization is an established bracket-abstraction technique, not a new general method. A direct primary account is Wouter Swierstra, *A correct-by-construction conversion from lambda calculus to combinatory logic*, Section 4, which distinguishes the branches that require an argument [1]. The new obligation here is retaining literal native normal program trees and exact application endpoints in an intensional calculus.

## 4. Suspend only the active sibling

An x-independent source argument can itself be active. Directly storing it in a B/C template would make the compiled program nonnormal. The preceding compiler suspended the entire source expression when direct linear routing failed. The new compiler suspends only that independent active argument.

Let `Thunk(t)=A_d(t)` for fresh d absent from t, with the existing basic normal abstraction. Thus `Thunk(t)L ->* t` even when t is active. Let `lin_x(t)` be direct B/C abstraction when x has exactly one position and the resulting code is native. Define two fixed normal programs

\[
T_R=\operatorname{lin}_u(B(u,J)),\qquad
T_L=\operatorname{lin}_u(C(J,u)).
\]

Their exact opaque-parameter prefixes are

\[
T_R\,a\,b\longrightarrow^*a(bL),\qquad
T_L\,b\,a\longrightarrow^*(aL)b.
\]

For an active right sibling u independent of x, compile

\[
[x](t\,u)=C(B(T_R,[x]t),\operatorname{Thunk}(u)).
\]

Applied to v, this routes in sequence to

\[
T_R(([x]t)v)\operatorname{Thunk}(u)
\longrightarrow^*
(([x]t)v)(\operatorname{Thunk}(u)L)
\longrightarrow^*t[x:=v]u.
\]

For an active left sibling t independent of x, compile

\[
[x](t\,u)=C(B(T_L,[x]u),\operatorname{Thunk}(t)).
\]

The corresponding endpoint is `t(u[x:=v])`. Each routing template transfers the supplied v once at this source application. If the dependent argument itself requires multiple copies, its recursively compiled program performs those copies explicitly.

## 5. Correctness and the intensional boundary

Induction on the source expression proves three properties simultaneously:

1. The emitted expression is a native normal template under normal assignments of its free parameters.
2. Every remaining free parameter has exactly the same number of literal positions as in the source expression.
3. For every normal v, applying the compiled abstraction to v has a directed prefix to the exact source expression with x replaced by v.

Identity and unused-normal-body cases use I and K. Both-dependent applications use the existing proved U law. The one-dependent normal-sibling cases use B or C and the induction hypothesis. The active-sibling cases use the two forcing prefixes, the thunk beta law, and the same induction hypothesis. Every recursion is on a proper source argument, and thunk creation uses the separate terminating basic abstraction. The optional hybrid compares two already-correct outputs and selects one by literal syntax size.

These are compiler choices. They are not global equalities between different normal program trees. In particular, the emitted B template and the larger U template can be distinguished by structural inspection before application. No rule is added to identify them. The theorem concerns their specified abstraction/application endpoints; it does not assert that changing a program's own syntax is unobservable to a self-inspecting program.

## 6. Measurements

The source definitions of Size, Equal, and Strip are unchanged. All counts below are from the existing literal-record FIFO heaps, without the separate storage-reuse changes. The example Size input is `F(L,L)`; the Equal example compares two such trees.

| Basis | Compiler | Size syntax | Equal syntax | Size reductions | Equal reductions | Size FIFO peak | Equal FIFO peak |
|---|---|---:|---:|---:|---:|---:|---:|
| Selected 41 | Original | 681 | 1,561 | 4,575 | 6,692 | 1,883 | 3,649 |
| Selected 41 | Local | 585 | 1,465 | 2,055 | 5,012 | 1,651 | 3,563 |
| Selected 37 | Original | 977 | 1,439 | 6,124 | 5,613 | 2,575 | 2,973 |
| Selected 37 | Local | 621 | 1,263 | 2,042 | 3,898 | 1,571 | 2,655 |
| Balanced 37 | Original | 1,045 | 2,019 | 6,561 | 7,995 | 2,695 | 4,779 |
| Balanced 37 | Local | 765 | 1,863 | 2,531 | 5,869 | 2,043 | 4,571 |
| Balanced 31 | Original | 1,205 | 2,149 | 6,929 | 7,748 | 2,971 | 4,805 |
| Balanced 31 | Local | 845 | 1,953 | 2,583 | 5,654 | 2,141 | 4,547 |

Selected 41 retains smaller Size code, but its earlier reduction-count advantage for the specified Size example reverses: local selected 37 takes 2,042 reductions versus 2,055. This is evidence that native encoding and compiler design should be optimized jointly, rather than treating a single compiler's ranking as intrinsic to the calculus.

The results do not compare wall-clock execution or prove a better asymptotic compiler bound. The implementation uses compile-time memoization of identical ASTs, but the executor allocates distinct records for every literal position of the emitted tree.

## 7. Reproduction and sources

```sh
python3 research/lateral_compiler.py --basis selected41 --basis selected37 --basis balanced37 --basis balanced31 --output reproduced_compiler_baselines.json
python3 research/lateral_compiler.py --basis strict20 --basis strict20env --variant original --variant local --output reproduced_compiler_twenty.json
```

The file exposes `compiler(base_name, variant)`, returning a complete compiler namespace, as well as the benchmark CLI. No edits to the previously saved kernel or compiler files are required.

1. Wouter Swierstra. *A correct-by-construction conversion from lambda calculus to combinatory logic*. Journal of Functional Programming, 2023, Section 4. https://www.cambridge.org/core/journals/journal-of-functional-programming/article/correctbyconstruction-conversion-from-lambda-calculus-to-combinatory-logic/B2A7BCF12A7A5D52B294C78A6F04191F
2. D. A. Turner. *Another algorithm for bracket abstraction*. Journal of Symbolic Logic 44(2), 1979, pp. 267–270. https://doi.org/10.2307/2273733
3. Lukasz Czajka. *On the equivalence of different presentations of Turner's bracket abstraction algorithm*, 2015. This paper distinguishes several formulations rather than assuming their equivalence. https://arxiv.org/abs/1510.03794
