# Uniformity on dense sets of points and an order in the earlier structure

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

The arguments in §§1–4 are internal to C with the indicated parameters. Sections 5 onward concern the model extracted from a hypothetical separation by the earlier diagram arguments. The unboxed RC schema and failure of TC at one type are the starting premises for that extraction.

## 1. An internal test

Fix a true $g$, write $\Box_g p=\Box(g\to p)$ and $\Diamond_g p=\neg\Box_g\neg p$, and abbreviate
$$
 d p=\Box_g\Diamond_g p,\qquad Fp=\Box_g\Diamond_g\Box_g p.
$$
Thus from every active point, $Fp$ guarantees a further point from which $p$ holds throughout the active cone. For a field $D$ of any type consider the uniformity test
$$
 L_g(D)=\Box_g\forall P\left[
   \Box_g\forall x(Dx\to F P(x))\to F(\forall x(Dx\to P(x)))\right].
 \tag{1}
$$
Its name in Lean is pack. This is a single formula.

* Both $d$ and $F$ persist at active points. $F$ preserves conjunction. First reach a point with one boxed conclusion and then a further point with the other. $F$ also respects necessary implication at active points.
* $L_g$ passes to any necessarily included subfield on $g$. Given a test $P$ on the smaller field $B$, use $B(x)\to P(x)$ on the larger one. At any active point and for any $x$, either no later active point has $B(x)$, or at some such point $F P(x)$ holds. Either way there is a further point with the boxed implication.
* If $A,D$ both pass (1) and $A$ persists at active points, then
$$
 \Box_g\forall x\in A,y\in D\ F R(x,y)
   \quad\Longrightarrow\quad F(\forall x\in A,y\in D\ R(x,y)).
 \tag{2}
$$
At any active point each $x$ in $A$ stays in $A$, so apply (1) on $D$ to its row. Now apply (1) on $A$.
* The strongly finite predicates of [finite-covers](finite-covers.md) pass (1) for every guard. For the empty set the conclusion is necessary. In adjoining $x$, at each active point the antecedent applies on the old field and gives $FP(x)$, so combine these two conclusions. This verifies the necessary induction steps.
* Failure of (1) is equivalent to the possibility at an active point of a predicate $P$ satisfying
$$
    \Box_g\forall x\in D\ F P(x),\qquad
    d\,\exists x\in D\ \neg P(x).
 \tag{3}
$$
A failed test has the pointwise premise and fails $F$ for the universal conclusion. Pass to an active point where the conclusion can never become permanently true. The premise persists, and the second clause of (3) holds. Conversely these clauses persist and contradict (1) at any active occurrence.

## 2. The two induction rules

Use $D_r(x)$ for dense accessibility from [dense-induction](dense-induction.md), and $A_s(x)$ for modal accessibility with $s(b,a)=g\land r(b,a)$. Assume edges of $r$ persist at active points and
$$
                   \Box_g\forall x\,L_g(\lambda y.r(y,x)).
$$
Then at the starting point
$$
                      D_r(x)\quad\longleftrightarrow\quad F A_s(x).
 \tag{4}
$$
The right hand side also equals $d A_s(x)$ since $A_s$ persists.

For the forward implication set $P(x)=F A_s(x)$. Suppose at some active point
$$
         \Box_g\forall y\,(r(y,x)\to\Diamond_g P(y)).
$$
Whenever $r(y,x)$ holds at a later active point it persists there, so $dP(y)$ holds there. Idempotence $d d q\to d q$ with $q=\Box_g A_s(y)$ gives $P(y)$. Thus (1) on the predecessor field yields $F(\forall y(r(y,x)\to A_s(y)))$. On reaching the boxed assertion at any further active point, modal progressivity gives $A_s(x)$. This gives $P(x)$, as required for the dense induction step. Conversely $A_s\to D_r$ and $d D_r\to D_r$ by [dense-induction](dense-induction.md) §1.

In particular the varying-block example of §5 of that note has a predecessor field failing (1) somewhere in its cone. It has $D_r$ at the top but lacks $A_s$ there everywhere. No unrestricted converse from dense to modal accessibility has been used.


## 3. A new field of the forest

Use the forest, cuts and endpoint term of [universal-forest](universal-forest.md), writing $C_x(y)$ for $y<x$. Put
$$
          G_g(x)=g\land U_g(x)\land L_g(C_x).
$$
This is initial and persistent on $g$. Indeed $C_y$ is included in $C_x$ necessarily on $g$ if $y<x$ here, so §1 applies. Write $x\asymp y$ to mean equality or strict comparison in one direction.

**Dense comparison.** At every active point, for $x,y\in G_g$ we have
$$
                          F(x\asymp y).
 \tag{5}
$$
We use modal induction on $x$, with $y$ universally quantified, then modal induction on $y$ holding the first predecessor hypothesis fixed. The outer predecessor hypothesis persists since it is boxed. By the two induction hypotheses, at all active successors $F(b\asymp y)$ holds for all $b<x$ and $F(c\asymp x)$ for all $c<y$. Here $x,y$ remain in the field and initiality applies at each successor. Use (1) on both cuts and combine the two conclusions by §1.

Thus after an arbitrary active arrow one can continue to a point where both sets of comparisons hold necessarily on $g$. From there the two nodes have to be comparable somewhere. Otherwise at every further active point each predecessor of $x$ lies below $y$, since it is comparable with $y$ and the other alternatives would compare $x,y$. The converse follows the same way. As both cuts are empty off $g$, the cuts would be identical, so $x=y$ by forest extensionality. Once comparison holds, it persists. This proves (5).

**Failure of the test on the whole field.** Assume at the original type $\sigma$
$$
       \Box_g(\mathrm{Selector}(K)\land\mathrm{Equiv}(E)\land\neg\mathrm{TCFor}(E))
$$
and take the base of the forest to be $\sigma t$. Then
$$
                           \Box_g\neg L_g(G_g).
 \tag{6}
$$
Otherwise at an active point with $L_g(G_g)$ apply (2) to (5) on the entire field. At some active successor all pairs in the field are comparable necessarily on $g$. Now $G_g$ is a branch there, so $C_a=G_g$ at its representing endpoint $a=s(G_g)$. But (1) on $G_g$ persists to that point, so $a\in G_g$, impossible.

Thus from any active point there is an active successor admitting (3) on $G_g$. This statement even allows the successor to be the same point. It only uses the indicated guard and Existence at the failed type. We have not shown that $G_g$ is everywhere an actual chain.

## 4. The first omission on a stable order

Let $D$ be a branch of the forest. Assume at every active point $D$ has weak inextensibility as in [current-height](current-height.md) and $D\subseteq G_g$. Suppose $P$ satisfies (3) on $D$. Define
$$
       S(x)=\Box_g(P(x)\land\forall y<x\,P(y)).
$$
Each $x\in D$ has $d S(x)$. For the universal conjunct inside the box use $L_g(C_x)$ on the pointwise premise of (3), since $D$ is initial everywhere and retains $x$. For $P(x)$ use that same pointwise premise. Combine by §1. The cut $D\land S$ is persistent and initial as in [current-height](current-height.md) §8.

At every active point some member of $D$ fails $S$. Otherwise weak inextensibility there gives $\Box_g\forall x\in D\,P(x)$, contrary to (3). Thus the first omission $m$ of $S$ in $D$ exists at every active point. It cannot move backwards since each strict predecessor already has $S$, and weak inextensibility at that predecessor set ensures the same for all its future members. For this last assertion we assume weak inextensibility of the proper cuts as well, as in the stable case. In fact when $x\in D$,
$$
                 d\,\exists y\,(y\text{ is the first omission and }x<y).
 \tag{7}
$$
Indeed at a further point with $S(x)$ the first omission has to be later than $x$. This applies to the transported value of the earlier first omission itself. The assertion uses the graph of first omission and does not identify its new output with the transport of its old output.


## 5. A characterization using the earlier elements

Work in the countable homogeneous model $M$ of [earlier-elements](earlier-elements.md) with $g=v$. Use $B$ for its earlier subalgebra. Its essential properties here are closure under typed terms, the dichotomy $\Box_v\neg p\lor d p$ for every old proposition, and the rule that an old predicate persistent on $v$ which has any instance now has an old instance now. In particular persistent old propositions are settled. Old arguments and predicates are actual entities of $M$.

For an arbitrary old field $D$ the following are equivalent.

1. $M\models L_v(D)$.
2. For every old $P$, if $\Box_v(D b\to P b)$ holds for every old $b$, then $\Box_v\forall x(Dx\to Px)$.
3. Every old test $Y$ for which $\Diamond_v\exists x(Dx\land Yx)$ has some old $b$ with $\Diamond_v(D b\land Y b)$.

The last two are contrapositives after complementation. Suppose 1 and take a proposed violation $P$ of 2. The old proposition $\neg\forall x(Dx\to Px)$ is possible, so the second clause of (3) holds. For the first, define the old predicate
$$
 Z(x)=d(Dx\land\neg Px).
$$
It is persistent and no old object satisfies it, so by the old-witness rule it has no instance now. Its existential closure is persistent too, so by settlement it has no instance at any active point. This alone gives $F(Dx\to Px)$ for all inputs there. To use the pointwise premise for $P$ itself one may replace $P$ by $P'(x)=(Dx\to Px)$. Indeed, at each active point absence of $d(Dx\land\neg Px)$ gives $\Diamond_v\Box_v P'(x)$, and this holds throughout the active cone, giving $FP'(x)$. The second clause is unchanged under this replacement. Thus (3) for $P'$ contradicts 1.

Conversely if 1 fails, by §1 the old proposition that some $P$ satisfies (3) is possible. That proposition is persistent, so is true now. The predicate of being such a $P$ is also persistent. By the old-witness rule there is an old $P$ satisfying (3). No old $b$ can have $\Diamond_v(D b\land\neg P b)$. Otherwise $d(D b\land\neg P b)$ holds by the old dichotomy. At any occurrence of $D b\land\neg P b$ the first clause of (3) gives a further active point with $\Box_v P b$, contradicting that recurrence. The second clause of (3) now refutes 2.

**Consequently (1) recovers the precise join test in the earlier structure.** If $D$ is old, supported on $v$ and persistent on $v$, then $L_v(D)$ is equivalent to $D$ being the join among old predicates of the guarded singleton predicates of its old members. Here membership of any given old input is settled, so 2 tests exactly the old upper bounds. In particular the old nodes satisfying $G_v$ are exactly the old forest members whose cuts are joins of the guarded singletons of their old predecessors. Equality and strict comparisons on old members are settled, so (5) yields an actual linear order on this trace. Its internal well-order follows from [dense-induction](dense-induction.md) applied to the forest relation, or directly by restriction of the trace induction of that note. All these descriptions are definable in the trace language since the relevant old tests are settled.

By (6) the entire field $G_v$ fails the old join test. More strongly its old labels' guarded singletons have no join among old predicates. For clarity, suppose an old predicate $J$ is that join. The elementary calculations of [current-height](current-height.md) §§2–3 use only old upper bounds and old parameters and give the following.

* $J$ is necessarily supported on $v$, and its members persist on $v$. Use $v$ and $\lambda x.\Box_v J(x)$ as upper bounds. Necessarily it is included in $U_v$, and also in $G_v$ by persistence of the latter.
* Any two old $G_v$-members are comparable necessarily on $v$. Apply leastness first to the comparison with each such member and then to the test of comparing with all $J$-members. Thus $J$ is necessarily a chain, including on new inputs.
* For each old $a\in G_v$, the old join for $C_a$ gives $C_a\le J$ since every old predecessor belongs to $G_v$. Apply leastness for $J$ to the test $\forall y(y<x\to J y)$. This proves necessary initiality.

Hence $J$ is a branch. Its endpoint $z=s(J)$ is old. The old extension of $J$ is exactly the old extension of $G_v$ by the join assumption and the inclusion above. The join characterization gives $L_v(J)$ and hence $G_v(z)$, the desired contradiction. Thus we obtain an old well-order with a first missing join, now on the same canonical forest as the corresponding current-point construction. Its order type need not equal the actual height in $M$.

## 6. A generic phase

Use $A$ for the Boolean algebra of old truth entities below $v$ in [truth-tests](truth-tests.md). The name quotient $M_U$ exists for every ultrafilter $U$ on $A$, with an injective constant embedding of the old subalgebra. Its operations and quantifiers are those verified in that note. It satisfies C, all RC instances and fails the fixed TC instance, conditionally on the original separation. Call an element old in $M_U$ if it is the image of an old constant.

For a name $N$ and an old $D$, let $p=[D(N)]$ be its Boolean value, and for old $a$ put $p_a=[D(N)\land N=a]$. If $L_v(D)$ holds then
$$
                              p=\bigvee_{a\in B}p_a
 \tag{8}
$$
in $A$. Indeed for every nonzero $q\le p$ apply §5 part 3 to $Y(x)=q\land N(x)$. Some $p_a$ meets $q$. This proves (8), since all $p_a\le p$.

There are only countably many such pairs $D,N$. We can take an ultrafilter meeting, for each pair, the dense set of nonzero conditions below $\neg p$ or below some $p_a$. Start at any prescribed nonzero condition, successively refine for these countably many requirements and extend the resulting filter. In every such quotient
$$
    L_v(D)\text{ in }M,\quad D\text{ old}
       \quad\Longrightarrow\quad
              \text{every member of } D\text{ in }M_U\text{ is old}.
 \tag{9}
$$
The statement is simultaneous across the types. No complete Boolean algebra is required. Old $D$-membership itself may depend on $U$ if $D$ is not persistent. Conversely, if (1) fails, the old $P$ of §5 has a nonzero Boolean condition $[\exists x(Dx\land\neg Px)]$ on which there must be a non-old member of $D$, since every old input is excluded as a witness. Such a condition can be prescribed before selecting the generic ultrafilter.

If $D$ is old and persistent, with $\Box_v\mathrm{WI}_v(D)$, failure gives a non-old member at **every** phase. In fact the same $P$ has $\Box_v\exists x(Dx\land\neg\Box_v P(x))$. At any active point, weak inextensibility and (3) exclude the absence of such an $x$. For each old $b$ we have $\Box_v(D b\to P b)$ and hence $\Box_v(D b\to\Box_v P b)$ by persistence. These are assertions on old parameters, so transfer to all the quotients. This proves the claim without relying on the original set of arrows as a frame for the quotients.


## 7. Overlap with the stable order

Stay in the universal forest. Within C at a point define
$$
 W(x)=g\land U_g(x)\land\Box_g H_g(x),\qquad J(x)=W(x)\land G_g(x)
$$
where $H_g$ checks current weak inextensibility of the cut. The field $W$ is a branch by the interior construction in [universal-forest](universal-forest.md). At all active points every $W$-member has a weakly inextensible predecessor set. Thus $J$ is also a branch, now with both tests on each proper segment.

The two fields satisfy
$$
                          L_g(J)\quad\leftrightarrow\quad L_g(W).
 \tag{10}
$$
The reverse implication follows from the subset rule. For the forward implication suppose at some active point $D$ is a branch with weakly inextensible cuts, and $L_g(D\land G_g)$ holds. If there is a first $a\in D$ outside $G_g$, then each present predecessor belongs to $D\land G_g$ and this persists. By weak inextensibility of $C_a$, all its later members belong to $D\land G_g$. The subset rule gives $L_g(C_a)$, contradicting the choice of $a$. Thus $D\subseteq G_g$ there. With $D=W$ repeat at all active successors and use the subset rule again to obtain (10).

If $L_g(W)$ holds, then $W$ lies in $G_g$ at all active points. Its endpoint lies in $G_g$ as well, and is outside $W$. If $L_g(W)$ fails, (10) ensures a possible instance of (3) on $J$. No stability of the whole field $J$ has been presumed.

Now use the earlier model with $g=v$. Suppose some old $w\in W$ fails $L_v(C_w)$, and take the first such old $w$ in the trace well-order. By §5 we have an old $P$ satisfying (3) on $C_w$. Every old predecessor of $w$ belongs to $G_v$, so it satisfies $P$ necessarily on $v$. Every old predecessor also satisfies $S$ of §4. Indeed $P$ holds necessarily on the old predecessors of each, so apply §5 on that smaller cut. Consequently the first omission in $C_w$ at every active point lies above **all** its old members and below $w$.

Although the old inclusion $C_w\subseteq G_v$ need not hold literally on all new inputs, we have
$$
                      \Box_v\forall x\in C_w\ d G_v(x).
$$
Use the [earlier-elements](earlier-elements.md) comparison of regular predicates, regularizing both $C_w$ and $G_v$. These regularizations on old arguments agree with the original fields by settlement. Every member of $C_w$ belongs to its regularization by persistence. This proves the display.

In consequence (7) also holds for $D=C_w$. Starting at any active point with $x\in C_w$, first pass to a further point with $G_v(x)$. There use the proof in §4 just on the segment $C_x$. It needs $L_v(C_x)$, not the test at other members. Thus $S(x)$ can always be achieved further on. All later points retain $x$ in $C_w$, proving (7).

At the generic phases of §6, every old member of $W$ below $w$ has exactly its old predecessors. All new members of $C_w$ are therefore above all the old ones by comparability. There is at least one such new member at every phase. The assertion that the entire new part lies above the entire old part is made for the generic phases.

## 8. Regularity when one branch covers the earlier positions

Use the trace structure again and let $I$ be the ordered set of old $G_v$-members. No last member is possible by §5. An empty family has the empty join and a last member would give the join by adjoining its singleton to its cut.

Suppose there is an **old** branch $D$ containing every member of $I$ at the point. This holds for example if all members of $I$ belong to $W$. We claim the order type of $I$ is a regular initial ordinal **internally in the trace structure**, allowing the possibility that it is countable there.

More generally take a field of old indices $A$ whose guarded singletons have an old join $S$. If a trace graph $f$ on $A$ takes values in $I$, those values are bounded in $I$. To prove this, represent the graph on the old sorts by its regular old predicate $R$. For each old $a\in A$, with $y=f(a)$, the row $R(a,-)$ is precisely the predicate
$$
                         z\mapsto v\land d(z=y)
$$
as an entity. Both are old regular predicates with the same trace by settlement, so the trace theorem applies. Define a term
$$
                  T(a,z)=\exists b\,(D b\land R(a,b)\land z<b).
$$
For this old $a$, at every active point $y$ remains in $D$. The only $b\in D$ that can have $d(b=y)$ is $y$ itself, since any distinct members are strictly comparable and stay distinct on $v$. Therefore $T(a,-)=C_y$ as entities. This last readout is verified in [BranchLabel.lean](../lean/BranchLabel.lean). The trace graph was only given as a graph and the argument does not disquote its variable outputs indiscriminately.

If the map were strictly cofinal, take
$$
                   Z(z)=\exists a\,(S(a)\land T(a,z)).
$$
The old cuts $C_{f(a)}$ have $Z$ as their join among old predicates by the mapping calculation in [current-height](current-height.md) §2 applied to $S$. Each such cut is itself the join of the guarded singletons of its old members. The old predecessors are in $I$, and cofinality ensures their union covers $I$ on old inputs. This gives the forbidden old join of §5. In particular the domain cannot be a proper segment of $I$, since all of those have joins. Ordinary comparison of internal well-orders gives the assertion on the order type.

Even without a covering branch this boundedness proof still works for actual term maps into $I$ on the old indices, using their cuts directly. The step lacking for arbitrary trace graphs is the identification of a code $v\land d(z=y)$ with the rigidly selected $y$ for the purpose of taking its actual cut. On different branches the strict-comparison argument no longer applies.

## 9. Checks and boundary

The modules Uniform, UniformForest, UniformEnd, Escape, MovingCut, PackedAcc, Overlap and BranchLabel prove the internal calculations for (1)–(7), (10) and the branch readout, under the explicit hypotheses of the corresponding theorems. The instance for finite fields is an induction argument in the text. The old-model characterization, the choice of a generic ultrafilter, the moving-cut application to the first old failure and the regularity comparison use external arguments and the cited earlier constructions. These results are conditions on a possible separation. They give neither a model of the separation nor a proof of its impossibility.


## 10. Two ideals on sets in the trace structure

The following distinction may be useful in attempting the uncovered case of §8. All set and graph quantifiers here belong to the trace interpretation. For each type $\tau$ write $\mathcal I_\tau$ for the sets of old $\tau$-objects whose guarded singleton predicates have a join among old predicates. As usual the guard is $v$.

* Any join for $A$ is supported on $v$, persistent at active points, and has exactly $A$ as its old members. Indeed an extra old $b$ can be omitted by the upper bound $x\ne b$, by settlement of inequality. By §5 the join passes (1).
* The empty set and singletons belong to $\mathcal I_\tau$, and finite unions are handled by union of witnesses. For a trace subset $T$ of $A$ take the intersection of the witness for $A$ with the regular representative of $T$. Its old trace is $T$, it persists on $v$, and the subset rule in §1 gives (1). Thus it is the desired join.
* A term image of $A$ is in the corresponding ideal by the mapping calculation of [current-height](current-height.md), using the guarded singleton of the term value for each input. This does not assume the graph of an arbitrary trace map is a term returning its outputs.

Write $\mathcal I^*_\tau$ for those $A$ with
$$
              \{e(y):y\in A\}\in\mathcal I_{(\tau t)},
       \qquad e(y)=\lambda z.(v\land d(z=y)).
$$
These are the regularized singleton predicates. By settlement $e$ is injective on the old elements. We have $\mathcal I\subseteq\mathcal I^*$ by the term-image rule, and $\mathcal I^*$ is an ideal by the subset and union properties above.

If $T\in\mathcal I$ and $f$ is any trace graph on $T$ then $f[T]\in\mathcal I^*$. For each old $a\in T$ the term returning the row of the regular representative of $f$ returns exactly $e(f(a))$ by the row argument in §8. Apply the term-image rule. This proves that $\mathcal I^*$ is closed under all trace images, by first replacing a domain $A\in\mathcal I^*$ with its isomorphic copy $e[A]\in\mathcal I$. It follows that an alternative criterion for $A\in\mathcal I^*$ is a trace injection into some $T\in\mathcal I$ at an admitted type. The image is a subset of $T$ so the inverse on that image applies. This last formulation is a statement across types in the metalanguage.

On subsets of the old members of a fixed old branch the two ideals agree. Given the join for $e[A]$, use the term on code $P$ returning $\lambda z.(D z\land P z)$ with $D$ that branch. On each old $e(y)$ under consideration this returns exactly the guarded singleton of $y$, as proved by the uniqueness calculation in §8. The mapping property gives the required join. Outside a common branch, two distinct arguments may come to agree densely, and this proof of equality of ideals does not go through.
