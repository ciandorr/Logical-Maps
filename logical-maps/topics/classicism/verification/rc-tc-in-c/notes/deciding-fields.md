# A dichotomy for the truth algebra

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

This continues [generic-shifts](generic-shifts.md) and [master-test](master-test.md). Lowercase $p,r$ in the earlier algebra $A$ denote old propositions below $v$, ordered by necessary implication. We require the unboxed choice assumptions in the original separation as in those notes.

## 1. A form of the McKinsey axiom

Use the following formulas in C for arbitrary guards $g$.
$$
\begin{aligned}
       \operatorname{fix}_g(b)&=\Box_g b\lor \Box_g\neg b,\\
       \operatorname{split}_g(b)&=d_g b\land d_g\neg b,\\
       M(g)&=\Box_g\forall b\,\neg\operatorname{split}_g(b).
\end{aligned}
$$
Here $d_g=\Box_g\Diamond_g$. Then
$$
       M(g)\ \longleftrightarrow\
                \Box_g\forall b\,\Diamond_g\operatorname{fix}_g(b). \tag{1}
$$
Indeed a split persists and rules out either decision. Failure to reach a decision is exactly a split at an active point. This is the relativized McKinsey condition.

There is also an exact version of the uniformity test of [master-test](master-test.md). Write $T_g(b)$ **in this section only** for $\operatorname{fix}_g(b)\lor\operatorname{split}_g(b)$. Then
$$
 L_g(D)\quad\longleftrightarrow\quad
     \Box_g\forall P\, F_g(\forall x\in D\,T_g(P(x))).              \tag{2}
$$
For every proposition individually, $F_g T_g(b)$ holds, since from any active point either a decision can be reached or the split holds, and both alternatives persist. Thus $L_g(D)$ implies the right side. Conversely given $\Box_g\forall x\in D\,F_g P(x)$, at any active point and member $x$, the alternative $T_g(P(x))$ must give $\Box_g P(x)$ if it holds. Apply the right side and monotonicity of $F_g$.

In particular, under $M(g)$ the $T_g$ on the right in (2) can be replaced by $\operatorname{fix}_g$. This is simultaneous future settlement of all the tests on that field, including tests using arbitrary parameters at the point where $P$ is given. Neither the decisions nor their signs are required to hold at the point of origin. [DecideFields.lean](../lean/DecideFields.lean) verifies the 18 lemmas in this section.

## 2. Atoms and the master

For every nonzero old $p$ one has
$$
     p\text{ is an atom of }A\quad\longleftrightarrow\quad M(p).     \tag{3}
$$
A strict nonzero old part and its complement in $p$ both recur densely on $v$, giving a split on $p$. Conversely a split attainable at a $p$-point gives a witness to $\exists b\,\operatorname{split}_p(b)$. The matrix is persistent at all active points, being the conjunction of boxes. Old settlement and the witness rule therefore give an old $b$. Both $p\land b$ and $p\land\neg b$ are nonzero because $p$ is possible and both signs recur on $p$.

The condition $M(g)$ passes to a dense restriction $s$. In fact each split on $s$ gives a split on $g$ whenever attained at an $s$-point. From any further $g$-point first reach an $s$-point and then one witnessing the desired sign. This proves the inheritance by (1).

Take the truth ultrafilter $U$ and marked master $c=c_0$ of [generic-shifts](generic-shifts.md). Then $M(c)$ holds exactly when $U$ is principal. One direction follows from (3) by density of $c$ below every $p\in U$. For the other, $M(c_0)$ gives $M(c_i)$ at a negative index by indiscernibility, hence also at $0$ by persistence. This gives an old atom in $U$. If $c$ is old, it decides all old propositions by (1) of [generic-shifts](generic-shifts.md) and is an atom. In the principal case one can always **take the old atom as master** in (2) of [master-test](master-test.md). The issue of the particular last mark is immaterial.

When $U$ is nonprincipal, it contains an old $q$ with no atom below it. Indeed the set of atoms together with the nonzero conditions having no atom below them is trace dense. Even on the master there is a splitting proposition, possibly at a later $c$-point. None of the old propositions can be such a splitter, since $c$ decides each one.

A stronger consequence on $q$ is that $M$ has no $s$ with $s\le q$, $d_v s$ and $M(s)$. These requirements persist on witnesses, so any such witness would give an old one, contrary to (3). This obstruction holds throughout $v$ by old settlement of the existential. In particular on any further active cone with a subcondition dense on $q$, some point of that subcondition has a split. Density on $q$ suffices because $q$ itself is dense on $v$. This does not give a single family of coherent choices of splitters at all points.

## 3. Choice for earlier fields in the atomic case

Take any old atom $p$, and let $N=M_U$ where $U$ is its principal ultrafilter. Every trace dense subset of $A$ contains $p$, so the generic results apply. This part does not require that the actual evaluation in $M$ choose this atom. All assertions in $N$ on name arguments are evaluated by their old Boolean values, through $p$.

For a trace field $D$ of old elements call the guarded singletons of $D$ joinable if they have an old join on $p$ in the order of necessary inclusion. As in [generic-ranks](generic-ranks.md) this is equivalent to exact admission in $N$. Write $S$ for the old join on $p$.

**Every such $D$ has a well-order in the trace structure.** In particular an admitted field in $N$ whose members are all old has a well-order in $N$. The proof uses choice at the type of the field in the original model and unboxed evaluation in $N$.

For a trace subset of $D$ use its unique regular code $R$ in the trace. The predicate $S\land R$ in $N$ has exactly the specified extension. For a nonempty such subset, apply the fixed membership selector to this predicate. The unique current output is an old element by exactness of $S$. The graph assigning this output to $R$ is a trace graph. For old $a$ its test is precisely
$$
                        \Box_p K(S\land R,a).
$$
Indeed the Boolean value on these old inputs is either disjoint from the atom or above it, and the ultrafilter contains exactly the values above it. Thus there is a choice function in the trace structure on the nonempty trace subsets of $D$. This is extensional on the subsets by uniqueness of regular representatives.

For clarity the ordinary well-ordering deduction needs only the comprehension of the trace. Use its Boolean algebra of admitted subsets of $D$, with the operation adjoining the choice from the remaining part and fixing $D$ when full. Form the intersection tower closed under this operation and suprema of admitted subfamilies, computed by union using extensional trace membership. The ordinary pivot argument for progressive operations gives a well-ordered tower. Its union is a stage and must be fixed, hence equals $D$. Order the chosen elements by their stages of addition. Every member occurs by induction through the tower, and distinct additions are disjoint. Equivalently this is the ordinary Zermelo argument in the extensional trace interpretation. All the sets of sets used here are available by coding subsets with the unique regular representatives. Transfer the resulting order to $N$ by [generic-ranks](generic-ranks.md) §6.

For the assertion starting with an arbitrary admitted field $Y$ in $N$ whose members are old, flatten a name for $Y$ to an old predicate $D'$ as in [master-test](master-test.md). Its old members in $N$ have the trace test $\Box_p D'(x)$, so they are a trace field. Their exact admission is given, so the preceding argument applies. This use of the atom to make the extension a trace set would need justification for a nonprincipal evaluation.

There are two consequences.

1. The old join ideal on $p$ consists only of trace well-orderable sets of cardinality less than $\kappa_p$. For the ideal obtained by first passing to regular singleton codes the converse also holds on arbitrary trace sets. Apply the result just proved to the codes, pull the well-order back by the trace injection, and use [generic-ranks](generic-ranks.md) §3 for the size test.
2. Every current subset of an exact old field in $N$ is a trace subset, and conversely. One direction uses the same flattening and atom test. For the other restrict a trace regular code to the exact field. Thus any current equivalence restricted to an admitted field of this kind has a transversal there. A failure of TC in $N$ still need not be confined to such a field.

## 4. What is still missing

Even for the principal evaluation the old algebra need not contain the current output of every name. The witness to $a\land\neg d_v a$ remains a counterexample. On a field with no old join there need not be any old predicate with exactly those members in the evaluation, so the argument producing a choice graph on all trace subsets is unavailable. In the nonprincipal case a variable selection from an exactly admitted field of old objects gives old outputs at the chosen phase, but its graph need not be a trace set.
