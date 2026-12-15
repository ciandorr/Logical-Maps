# A fixed guard for all heights and descent on false regions

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

All references to boundedness of a field in this note refer to the comparison $\Omega$ in [no-long-order](no-long-order.md). Use only actual RC over all types. Suppose $E$ on $\sigma$ fails TC. Assume there is no wide well-orderable family of truths, i.e. every such family has a common true refinement. Then by [false-regions](false-regions.md) §§2–3 every actual well-order embeds into $\sigma$ and the positions $\Omega$ of the comparison of well-order codes on $\sigma$ include every actual well-order length. In particular there is no greatest position.

For a selector $K$ at $\sigma$ take an active guard $d$, i.e. a true proposition with
$$
 \Box_d(\mathrm{Selector}(K)\land\mathrm{Equiv}(E)\land\neg\mathrm{TCFor}(E)).
$$
Write $\Box_d p=\Box(d\to p)$ and $a\le b$ for $\Box_a b$. Use the universal forest $U_g$ of [universal-forest](universal-forest.md) on the same type
$$
 \delta=\sigma t,\quad \nu=((\delta\delta t)\delta t)t
$$
for each true $g\le d$. Denote its predecessor relation by $<_g$. Each node has a height, meaning the order type of its strict predecessors in current extension. This terminology refers to positions, with no assumption of assigned representatives. Comparison of heights is admitted by quantifying over initial isomorphisms between those well-orders.

## 1. Equality of lengths via a guard

Let $r$ be transitive, with lower cones linearly ordered and each label modally accessible for $r$. The closed lower cones $D_x=\{a:a=x\lor r(a,x)\}$ are currently well-ordered by the ordinary induction argument of [universal-forest](universal-forest.md). The strict predecessor orders of $x,y$ have equal length exactly when, for some true $p\le d$,
$$
               n_{r_p}(x)=n_{r_p}(y),\qquad
               r_p(a,b)=p\land r(a,b).
$$
The node codes $n$ here are the modal bisimulation rows of [Bisim.lean](../lean/Bisim.lean), not ranks in the universal forest.

Given an isomorphism between the strict predecessor orders, adjoin the pair $(x,y)$ and use its graph $F$ on the closed cones. Each pair in $F$ permits matching all its predecessors in both directions by $F$. Call this property $M(F)$. The graph $F$ is functional with well-ordered domain. Thus the truths $F(a,b)$ for pairs now in the graph form a well-orderable family, by least preimages. Choose true $q\le d$ fixing these positive entries. Put
$$
 p=q\land M(F)\land\forall a b(F(a,b)\to\Box_q F(a,b)).
$$
This holds now. The relation $Z(a,b)=(p\to F(a,b))$ now has $\Box Z(x,y)$. At every point with $\Box Z(a,b)$, if there is a current $r_p$-predecessor on either side then $p$ holds, so $F(a,b)$ holds. The match by $M(F)$ gives another $F$-pair which satisfies boxed $Z$ by the last conjunct of $p$. Thus $Z$ passes the necessary bisimulation test, as required.

Conversely equality of the rows matches predecessors both ways at the current point since $p$ is true. Restrict this equality relation to pairs from the two closed cones. No two comparable labels can have equal rows, since $r_p$ retains modal accessibility and a strict comparison would give a loop on node codes. Hence each label has at most one match on the other cone. Matching at the tops gives a bijection on strict predecessors. Matching at every lower pair preserves strict order by uniqueness of matches. This proves the converse. No validity of the comparison away from the point has been assumed.

## 2. Each order has a presentation

Given any actual well-order $r$ on $A$, first delete off-field edges. We can choose $p\le d$ true for which all of the following hold now.

* Each member of $A$ is modally accessible for $r_p$.
* Each current membership in $A$ holds throughout $p$.
* Each current comparison in the order holds throughout $p$.

Use [false-regions](false-regions.md) §2 for the first assertion and take common refinements for the truths in the last two assertions. The comparison truths can be indexed by ordered pairs from $A$ or collected one row at a time by RC on propositions. The first assertion is preserved by narrowing.

Let $g$ be the conjunction of $p$, the well-order condition and these three assertions with parameter $p$. It is true. The predicate $g\land A$ and the edges $g\land A(a)\land A(b)\land r(a,b)$ now give a persistent legal linear order throughout this guard. Indeed the assertions are reapplied wherever $g$ holds, hence cover new members at those points too. The edges are necessarily a subrelation of $r_p$ so accessibility on edge sources follows there. Modal progressivity gives accessibility on the whole ambient type. All these inferences use closed valid implications or the guarded hypotheses, with no necessitation of local premises.

By [universal-forest](universal-forest.md) §4, the predecessors of a node in $U_g$ represent the entire current order via a term on $A$. In more detail the guarded modal recursion with $K,E$ compresses the members into distinct rows at type $\delta$ with a spare top. The induced relation is legal and the rank of this top has as predecessors exactly the ranks of the rows. Strict increase and irreflexivity give injectivity. The base type of this presentation is independent of $A$ and $r$.

## 3. Choosing a guard once

Assume now that the field $\{h:h\land h\le d\}$ of guards is bounded for $\Omega$. There is **one** true $g\le d$ such that nodes of $U_g$ have every actual well-order length as height.

For if each $U_h$ had bounded heights, choose a strictly bounding code for each guard by RC on the code type. Boundedness would give a strict upper bound on all those codes. This is impossible by §2 applied to that bound. So some $U_g$ has cofinal heights. The strict predecessors of a node in $U_g$ are well-ordered, and their predecessor orders are exactly the corresponding initial segments by transitivity and linearity of that cut. Thus cofinal heights imply all heights. This argument only ranges over the fixed types of guards, the forest and the codes, even though §2 works for each type separately.

The conclusion persists under passage to any true $p\le g$ in the sense that $U_p$ also has every height **at the starting point**. Use §2's compression directly on each $p$-restricted predecessor chain of $U_g$, already legal over $p$ by restriction of accessibility and persistence. No assertion about the heights at other points follows just by narrowing.

The boundedness hypothesis in this section follows, for example, from $\mathrm{TC}[I_d(t)]$. The map $h\mapsto(\lambda b^t.d\land\neg h)$ gives an injection of this field into $I_d(t)$ since $h\le d$ and the domain of the constant predicate is inhabited. In particular the hypothesis is local to this interval of guards.

## 4. Forced descent

Take $g$ as in §3 and suppose in addition $I_g(\nu)$ is bounded. This follows if $I_d(\nu)$ is bounded by inclusion. Let $A=U_g$, $r=<_g$ and $q(x,y)$ mean that both nodes belong to $A$ and the current height of $x$ is strictly less than that of $y$. Then $q$ is transitive on the type. For every partial single-valued graph from $I_g(\nu)$ to $A$ a node strictly higher than its entire image exists. Indeed RC supplies codes on its active domain of the lengths of the corresponding predecessor orders, boundedness supplies one strict bound, and §3 realizes that bound at a node.

For $H\in I_g(\nu)$ put
$$
            D_H=\{x\in A:\Box\forall y(Hy\to x=y)\}.
$$
For those $H$ such that $D_H$ has a strict height bound in $A$, choose one such bound by RC on nodes. The preceding paragraph gives one $b\in A$ strictly bounding all the chosen nodes. Hence $b$ strictly bounds **every** $D_H$ which has any bound.

Let $x\in A$ have height at least that of $b$. Let $c\le g$ be any proposition false at the point. Then $H=\lambda y.(c\land x=y)$ lies in $I_g(\nu)$ and $x\in D_H$. Thus $D_H$ is unbounded. Take a member $y$ higher than $x$, using the absence of a greatest height. In particular $\Box_c(y=x)$. There is a predecessor $z<_g y$ whose height is the current height of $x$. Since the comparison persists on $g$,
$$
               \Box_c(z<_g x).
$$
This works again at every node having the current height of $x$. Consequently, on the admitted field of all nodes having that current height, the relation $(z,u)\mapsto\Box_c(z<_g u)$ has a predecessor at every member, all within that field. For possible $c$ the relation is strict. The same $b$ works for every such $c$.

## 5. Semantic consequence and limitation

In any ordinary set-sized action model in the external metatheory with dependent choice, take any arrow out of the designated point at whose target $c$ holds under transport. From $x$ choose an external sequence $x=x_0,x_1,\ldots$ by §4. At that target all successive transported labels are strictly descending in $<_g$ with the transported parameters. By transitivity the tail lies in the predecessors of the transported $x$. They have no least member among themselves, while that predecessor order satisfies the internal well-order test. Thus even the subset consisting of that tail cannot be admitted in current extension at the target.

For each true $p\le g$ some possible false $c\le p$ exists by failure of Vicinity. The above ill-founded orders therefore occur inside every such refinement. In particular under the given size assumptions a separating action model cannot have all these well-orders externally well-founded, or admit all external countable subsets at those targets.

One formulation reducing the size assumptions to two fixed tests is as follows. In the absence of a wide well-orderable family, for every active $d$ either $\mathrm{TC}[I_d(t)]$ or $\mathrm{TC}[I_d(\nu)]$ fails, or some $g\le d$ has the entire conclusion of §§3–5. In fact boundedness of just those two fields suffices for the last outcome.

This is **not an internal contradiction**. The sequence uses a false $c$ in the initial calculation. The choice of a predecessor on the current equal-height cell need not be preserved at a $c$-point. Internal well-foundedness is tested on admitted subsets at that point. External iteration alone does not produce one there.

## 6. Verification

[OrderGerms.lean](../lean/OrderGerms.lean) checks 12 lemmas including both directions in §1 with the functional matching condition. [PersistentOrder.lean](../lean/PersistentOrder.lean) checks 12 including the guard, persistent legal presentation, strict increase and exact coverage of a cut. [Latent.lean](../lean/Latent.lean) checks 9, including the simultaneous bound, projection, predecessor on the same level and the absence of induction on that level for the guarded comparison. Both repository checks pass on these 33 theorems. The ordinal comparisons, uniformity argument of §3, application of boundedness, and interpretation in action models are mathematical arguments.


## 7. A restriction using only internal induction

Keep the hypotheses of §4 with the same $b$. Write $L$ for the tail of nodes of height at least that of $b$, and $C_y$ for the predicate of strict predecessors of $y$ in $U_g$. Then

$$
 \forall c\le g\ \forall y\ \left(
   \mathrm{WI}_c(C_y)\to
       \forall x\in L\,\Box_c(x\ne y)\right),
 \qquad
 \mathrm{WI}_c(S)\ \equiv\
 \forall P\,[(\forall z\in S\,\Box_c Pz)\to\Box_c\forall z\,(Sz\to Pz)].
 \tag{1}
$$

In particular, for every $x\in L$, the test $\mathrm{WI}_c(C_x)$ fails for **every possible** $c\le g$, even those false at the point. Height bounds in this assertion concern the current heights in $U_g$. There is no re-evaluation of the lower bound at another point in this formulation.

First take $c$ false. By §4 each $x\in L$ has some $z\in L$ with $\Box_c(z<_g x)$. Let $B(y)$ be $\mathrm{WI}_c(C_y)$. This field is initial in the forest. In fact, for $a<_g y$, test $C_y$ with $v\mapsto(v<_g a\to P v)$ when testing $C_a$ with $P$. For each current predecessor $v$ of $y$ outside $C_a$, either $v=a$ or $a<_g v$, alternatives that persist on $c$. The guarded implication therefore holds also at these $v$. Transitivity and persistence of $a<_g y$ finish the inheritance argument.

Use ordinary induction on $B$ to prove $\forall x\in L\,\Box_c(x\ne y)$. At $y$ assume this assertion at each current predecessor of $y$. For each fixed $z\in L$, use $v\mapsto(z\ne v)$ as the test of $B(y)$. The induction hypothesis supplies exactly its premise. The conclusion implies $\Box_c\neg(z<_g y)$. For $x\in L$ choose $z\in L$ as above. Since $\Box_c(z<_g x)$, this gives $\Box_c(x\ne y)$, completing the induction.

For general $c$, a failure of the conclusion would make $c\land x=y$ possible. It has a possible false subevent $d$, taking the event itself when false and applying failure of Vicinity to it when true. Since $d\le c$, $\mathrm{WI}_c(C_y)$ implies $\mathrm{WI}_d(C_y)$ by testing $d\to P$. The false case applied to $d$ is a contradiction.

[NoLanding.lean](../lean/NoLanding.lean) checks 12 theorems, including the induction, inheritance, simultaneous exclusion in (1) and the consequence for $x=y$. Both repository checks pass. The proof does not rely on an externally chosen sequence.

## 8. The threshold when the supporting condition must be true

Assume the hypotheses of §§1–4. The following comparison uses the current orders $H_p$ of [current-height](current-height.md). Their lengths $h_0(p)$ are bounded by an actual length as $p$ ranges over the true refinements of $g$. Indeed, use RC to assign a code to each length on the bounded field of such $p$. The comparison (4) of that note makes these heights nondecreasing on strengthening a guard.

There is a true $r\le g$ attaining the maximum. For each point of a single bounding order at which one of these lengths occurs, use RC to choose a guard realizing the length. No wide well-orderable family exists, so there is a common true refinement of the chosen image, which can be intersected with $g$. It works as $r$. Write $\kappa=h_0(r)$. Then for **any** node $x\in U_g$,
$$
        \exists p\,(p\land p\le g\land \mathrm{WI}_p(C_x))
           \quad\Longleftrightarrow\quad
        \operatorname{height}_g(x)<\kappa .
 \tag{2}
$$
Here $\kappa$ is a position. The assertion uses a true refinement depending on the node, in contrast with the simultaneous bound in (1).

For the forward implication restrict the order on $C_x$ to $p$ and use the representation in [current-height](current-height.md) §5. Transfer the test by the exact image identity for the cut. This yields an element of $H_p$ of the given height. For the reverse implication choose $y\in H_r$ of that height. The two cuts, one in $U_g$ and one in $U_r$, are currently isomorphic. Take an isomorphism $F$ and choose a true $p\le r$ ensuring that all its current pairs persist on $p$, as in §1. Strengthen $p$ by the assertion that $F$ is an isomorphism of these cuts, which is true. Now $\mathrm{WI}_p(C_y^r)$ follows by restriction. For a test $P$ with $\Box_p Pz$ on each current $z<_g x$, use on the $y$ side the test
$$
 v\longmapsto\forall z\,((z<_g x\land F(z,v))\to Pz).
$$
Each original $v<_r y$ has an original preimage, and that pair persists. Uniqueness on $p$ gives the required premise on the $y$ side. Totality there gives the conclusion on the $x$ side. This proves (2).

In particular the height of the bound $b$ in (1) is at least $\kappa$. At every smaller height a true guard is available by (2) and thus a possible false subevent as well. It remains open whether the two thresholds coincide, and (1) by itself provides no contradiction to (2).
