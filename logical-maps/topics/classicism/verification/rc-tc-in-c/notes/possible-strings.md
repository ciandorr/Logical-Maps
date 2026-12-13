# Strings on a bounded interval of possible positions

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

This is a conditional reduction and a compactness theorem in C. The conclusion of the reduction concerns **coextension on a field**, including the field of natural positions as a special case. A failed TC at an arbitrary type has not been reduced to this special failure.

## 1. Assumptions and application

Write $\Box_g p=\Box(g\to p)$ and $\Diamond_g p=\neg\Box_g\neg p$, with $g$ true here. Throughout the active cone assume modal directedness $\Diamond_g\Box_g p\to\Box_g\Diamond_g p$ for each proposition, and relative Barcan on the raw label sort $\nu$ and its predicate sort. Use a branch $S$ in the universal forest on $\nu$ with the endpoint operation of [universal-forest](universal-forest.md). Membership on $S$, strict comparison and distinction persist at active points. Assume also throughout $g$ that every member of $S$ has a strict cut with $\mathrm{WI}_g$. For any field $A$ on the labels this last test means
$$
 \mathrm{WI}_g(A)=\forall P\left[(\forall i\in A\ \Box_g P(i))
                                      \to\Box_g\forall i\in A\ P(i)\right].
$$
The branch $W_g$ of permanent WI nodes and its natural-number part satisfy the strict-cut requirement.

At the current evaluation only, require the following condition:
$$
 \forall X\,\exists Y\left[
    (\forall i\in S\ (X(i)\leftrightarrow Y(i)))\land
             \forall i\in S\ (\Box_g Y(i)\lor\Box_g\neg Y(i))\right].       \tag{1}
$$
Use the single unboxed membership selector at $\nu t$, which follows from the RC schema. Write $\operatorname{Reps}(S)$ for existence of a field of predicates containing exactly one representative for every current subset of $S$, with agreement tested only on $S$. This is TC for $\equiv_S$ on predicates, where
$$
                    X\equiv_S Y\quad\text{iff}\quad
                \forall i\in S\ (X(i)\leftrightarrow Y(i)).
$$
For example in an old atomic phase with $\mu_g<\kappa_g$ take $S=C_y$ for the old position of rank $\mu_g$. The strict cuts pass WI since $S\subseteq W_g$. Every subset has a settled presentation by [settled-parts](settled-parts.md) §3. Indeed its current members are all old, and every admitted subset has an old representative by flattening its name. That predicate decides membership on old arguments by atomicity. This verifies (1) there without Barcan or directedness. With $\mu_g=\omega$ it is exactly the natural branch, by [variable-omission](variable-omission.md). The additional modal conditions, when used, are still extra hypotheses. In the other direction, merely representing every subset by *some* predicate says nothing about (1).

## 2. The enlarged order and the cost of a new label

Use possible positions on $S$ from [terminal-positions](terminal-positions.md) §5. For $x$ satisfying $V(x)=\Diamond_g S(x)$, the canonical representative is
$$
 R(z,x)=\Diamond_g(S(z)\land S(x)\land z<x),\qquad
 b_x=s\big(\lambda z.\,S(z)\land R(z,x)\big).
$$
Recall why this works. At a point of $S(x)$ the cut displayed is precisely the cut of $x$ as an entity, by persistence and the rigid order. So $b_x=x$ there. The relations on possible positions defined by $R$ and by possible equality in $S$ are settled in both signs and compare positions linearly by directedness. Two raw arguments in the same position give identical cuts, hence identical $b_x$. Use the admitted field
$$
                   D=\{b_x:V(x)\}.
$$
It contains $S$, pointwise, and its order is $R$. The elements are rigid. Each $d\in D$ can enter $S$, and membership in $D$ persists. The present part $S$ is initial. Indeed for an original $a\in S$, if $R(d,a)$, at some active point $d<a$. By WI on $C_a$ some original $i<a$ is possibly identical to $d$. Otherwise apply WI to the inequality with $d$. Equality of positions gives $i=d$ already. All this holds at every active point. In particular if $m\in D\setminus S$ the field
$$
                   A_m=\{d\in D:R(d,m)\}
$$
contains $S$ now. At any active occurrence of $S(m)$ it agrees with the strict predecessor field of $m$. Always $A_m\cap S$ is initial in $A_m$.

Both $D$ and $A_m$ have WI throughout $g$. For instance, if a test holds necessarily on each present member of $A_m$, for each raw $x$ it holds necessarily on $b_x$ conditional on $V(x)\land R(x,m)$. That condition is settled in both signs now, so the claim follows either by instantiation or by impossibility. Relative Barcan on $\nu$ yields the conclusion. For $D$ omit the comparison. This use of Barcan does not impose actual surjectivity of every arrow.

A separate exact criterion for **any** $p\le g$ (necessary implication) is
$$
        \mathrm{WI}_p(S)\quad\longleftrightarrow\quad
        \text{for every current }m\in D\setminus S,\quad
                                      \Box_p\neg S(m).                  \tag{2}
$$
The forward direction applies WI to inequality with $m$ by rigidity in $D$. Conversely, for every raw $x$ possibly in $S$ at $p$ we have $b_x=x$ wherever $S(x)$ holds and $g$ is active. Thus $b_x$ belongs to $S$ currently by the right side. Any test required throughout $p$ on each current member therefore holds there on $x$ conditional on $S(x)$. For the other raw arguments this is vacuous. Apply relative Barcan on $\nu$ at $p$, which follows from the instance at $g$ by testing $p\to P$. [EntryGuards.lean](../lean/EntryGuards.lean) checks this argument equivalently using the raw condition that $x$ have no possible identity with an original member. Possible equality to an original $S$-member, even if tested without $S(x)$, makes the positions agree by persistence of that member.

If $p$ is true, (1) and $\mathrm{WI}_p(S)$ imply $\operatorname{Reps}(S)$. Take all predicates necessarily supported by $p\land S$ which decide each original $S$-bit under $p$. Agreement here implies identity throughout $p$ by WI, and off $p$ both are empty. Masking the witnesses of (1) with $p\land S$ gives coverage.

Consequently, under failure of $\operatorname{Reps}(S)$ the following is a single linearly ordered family of current truths with no common true refinement:
$$
                    q_m=g\land\neg S(m),\qquad m\in D\setminus S .
$$
For $R(d,m)$ we have $q_d\le q_m$ by initiality at all active points. For every true $p\le g$ there is an absent position $d$ with $\Diamond_p S(d)$. In particular for any already absent $m$ one can require $\Diamond_{p\land q_m} S(d)$, by applying this to $p\land q_m$. Then $R(d,m)$ and $q_d<q_m$. This rules out a smallest entry condition even modulo equality of these propositions. It does not assert that some $q_d$ refines each $p$.

## 3. An exact equivalence with selection on strings

Fix **any** currently absent $m$ and abbreviate $A=A_m$. Form
$$
 T=\left\{X:\Box\forall i\,(X(i)\to g\land A(i)),\
                   \forall i\in A\ (\Box_g X(i)\lor\Box_g\neg X(i))\right\}.
$$
Think of the arguments in $A$ as the bit positions of a string. By [settled-parts](settled-parts.md) §§1–2, applied to $A$, the strings persist as members of $T$, different members remain distinct, and agreement on the present $A$ implies identity. The field $T$ itself has WI throughout $g$. This last claim uses Barcan at $\nu t$ and directedness via the proxy term of that note.

**Every admitted subset of $S$ is the restriction of some member of $T$.** For $Y$ as in (1) take
$$
                 X(i)=g\land A(i)\land\Diamond_g\Box_g Y(i).
$$
The last conjunct is settled on every input by directedness and 4. On the present $S$ it recovers $Y$ by its decisions and $S\subseteq A$ here. This proves the claim without a choice of a uniform $Y$.

We obtain the equivalence
$$
    \operatorname{Reps}(S)\quad\longleftrightarrow\quad
              \text{there is a transversal in }T
                          \text{ for }\equiv_S\text{ restricted to }T.    \tag{3}
$$
A transversal on the right already represents all subsets. For the other direction take the unique representative $Y$ from a field on the left, and use the membership selector at $\nu t$ on the request for $X\in T$ with $X\equiv_S Y$. The request is a fixed term on the representative, so identical $Y$ give identical requests. The image gives the desired transversal. No assumption of extensionality for the selector or for arbitrary predicates is used. [EntryGuards.lean](../lean/EntryGuards.lean) and [StringLift.lean](../lean/StringLift.lean) check the internal representation and equivalence steps, using an arbitrary larger current field $A$ with persistent membership in place of this particular interval.

In the natural case $S=\operatorname{Nat}_g$, $A$ is actually infinite now as it includes $S$. It has a possible active occurrence where it is internally finite, because $m$ can enter $S$. At such an occurrence $T$ also has finite extension. Each string is determined by its current subset of the finite field, and the finite power calculation of [finite-covers](finite-covers.md) applies to any finite coextension of that field. This does not supply a finite enumeration at the source.

## 4. First differences and convex classes

For distinct $X,Y\in T$ there is a least bit $i$ of disagreement in $A$ in the order $R$, **even at the original point**. To prove this, some original bit differs by WI on $A$ and support. Carry this disagreement to an occurrence of $S(m)$ by its decisions. At that point $A$ is well-ordered, giving a first difference. By WI on $A$, an original member $i$ can possibly be the first difference. Indeed for any $P$, if $\Diamond_g\exists i\in A\,P(i)$ then some current $i\in A$ satisfies $\Diamond_g P(i)$ by applying WI to the negative test. Now $i$ already differs by settlement, and any earlier differing bit here would still be earlier and different there. Conversely, once $i$ is the first difference it remains so. Use WI on $A$ to carry the implications $R(j,i)\to (X(j)\leftrightarrow Y(j))$ from each current $j$ to all subsequent arguments. Every such implication is settled on its present input.

Writing $i(X,Y)$ for this position via its graph, we have the exact calculation on each such original pair
$$
          \Box_g\left[(X\equiv_S Y)\leftrightarrow\neg S(i(X,Y))\right].   \tag{4}
$$
Here $i(X,Y)$ denotes **the original value** inside the box. If that bit is in $S$ there, it witnesses disagreement. Otherwise every member of $S$ in $A$ is earlier than the bit and all outside $A$ have both strings false. This proves (4). In particular the guarded agreement event of any distinct pair in one class is precisely the corresponding $q_i$. Conversely each $q_i$ with $i\in A\setminus S$ occurs by taking the empty string and the guarded singleton of $i$. That singleton belongs to $T$ by the rigidity of $A$.

First differences give the lexicographic linear order on $T$ by putting $0$ before $1$ at the first difference. This comparison persists. For transitivity compare the first differences of successive pairs. They cannot be equal, since the middle string would have to take both signs there. The earlier of the two decides the outside comparison. The $\equiv_S$-classes are convex. If the outer two strings in an increasing triple agree on $S$, the earlier difference of the adjacent pairs lies outside $S$ and so does the later one, by initiality. Both adjacent pairs agree on $S$. [FirstBit.lean](../lean/FirstBit.lean) checks the first difference, its persistence and (4). The ordinary linear-order argument here is mathematical.

## 5. A compactness consequence for the natural branch

For this section let $S$ be the natural branch. Call a test on the strings decided if for each **present** member of $T$ its current sign holds throughout $g$ on that argument. For a relation use the analogous requirement on each tuple. New arguments are not included in this definition.

Any decided unary test on $A$ with some instance there has a **greatest** instance now. Carry one positive bit to a finite occurrence, use finite maximality for $R$, and pull a possible greatest argument back by WI. This argument is positive already and there can be no later positive bit in the original order by the settled comparisons and signs. This draws no conclusion about arbitrary admitted subsets of $A$.

For a decided binary test $U$ on $T$ use
$$
  P(i)=\exists X,Y\in T\left(U(X,Y)\land
                                  i\text{ is the first difference of }X,Y\right).
$$
This test is decided on $A$. In fact the first difference test with three current inputs is decided by §4, including reflection from possible occurrence. Conjunction preserves decision. Existential quantification over a persistent WI field preserves decision on a matrix decided on each original input. A witness persists for the positive case, and WI on the negative matrix gives the negative case. Apply this twice using WI on **the strings**. Thus the previous paragraph applies to $P$. These steps are checked by [PrefixBound.lean](../lean/PrefixBound.lean).

In particular suppose $U(X,Y)$ implies $X\not\equiv_S Y$ on $T$ at this point. Then **one current finite prefix separates all pairs in $U$**. For nonempty $U$ the first differences have a greatest position $j$. This position is in $S$ by (4), so the prefix through $j$ has the required property. For the empty relation take the empty prefix. Finiteness throughout this assertion is internal.

Here are consequences in terms of current subsets of the natural branch, thought of as binary sequences. An image of $Z\subseteq T$ means the family of current subsets represented by its members. All assertions can be expressed on predicate names modulo current agreement.

* Two decided families with disjoint images are separated by a finite prefix, by taking the product as $U$. Each decided family's image is closed in the prefix topology. For a missing sequence use §3 to take a string representing it and compare its singleton to the family. The singleton is decided by rigidity. Thus a finite prefix of the missing sequence is already excluded.
* A decided test constant on each class depends on a single finite prefix. Apply separation to its two signs. Conversely any given finite-prefix test has a decided presentation. Take a finite coextension of the finite list of patterns accepted, using the finite power of the present initial segment. The finite original bits are settled, their positions persist with exactly the same predecessor lists, and the finite list of accepted patterns can use rigid bit positions, so evaluation of this finite test persists in both signs. For nonstandard internal finiteness, compare the pattern predicates on the fixed finite field by WI and use WI on the finite list to preserve a negative answer.
* Every decided partial transversal is finite in current extension. Use $U$ testing two distinct members in it. The bounded prefixes distinguish all its members and there are internally only finitely many such prefixes. Consequently no decided transversal of the required equivalence exists, whether or not $\operatorname{Reps}(S)$ itself holds. A finite list of patterns cannot exhaust the admitted subsets of $S$, since singleton subsets already give infinitely many.

The last exclusion is deliberately about decided tests. The field giving a transversal in (3) can use changing truth values on strings. The argument does not settle membership in such a field from current uniqueness or necessity of identity. Thus it yields neither a refutation of $\operatorname{Reps}(S)$ nor a construction of its witness.

## 6. Scope

The tests in §§2–4 work on transfinite branches under the indicated hypotheses. The finite-prefix conclusions of §5 require a possible finite occurrence of the interval. In particular we have proved the reduction from failure on the **subsets of $S$** to a failure for a convex equivalence on an admitted, rigid, linearly ordered field which becomes finite in the natural case. We have not obtained such a failure at the natural branch from TC failure in general. The formal checks cited here verify specific internal lemmas. The attachment of the abstract hypotheses to the forest and the atomic construction, and the topological consequences, are mathematical arguments.
