# A missing join seen from two transports

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

This is an external first-order compactness argument with action models of C. The use of two transports here is different from the one transport on two hulls of [elementary-splits](elementary-splits.md).

## 1. A general test for an ambient join

Let $N$ be a countable source fibre with a countable action presentation, and $Z$ an admitted family of predicates on $Y$ there. We may work in elementary extensions of the entire action diagram. An old submodel $B\preceq N$ in the first-order language of the terms may also be given. It need not contain $Z$. Write $\le$ for necessary inclusion on predicates. For a predicate $P$ put
$$
 \mathrm{Null}(P)\ \longleftrightarrow\
          \forall V\in Z\quad P\land V\le\bot.
$$
This condition quantifies first in the source. Write $I$ for the ideal of predicates lying below a finite disjunction of members of $Z$, and $J$ for the ideal of null predicates. The finiteness used to construct $I$ is external. For a proposition $p$, write $\widehat p$ for the predicate constantly $p$.

Suppose the following holds for every true $p$ of $B$,
$$
               \{\,\widehat p\land V:V\in Z\,\}
                  \quad\text{has no ambient join in }N.             \tag{1}
$$
One may omit $B$ altogether, requiring (1) just with $\top$ and discarding all claims about elementarity on $B$ below. The result is a common countable elementary extension $N'$ of the source, with two transports into isomorphic target fibres. Use an isomorphism to put both targets in the same first-order structure. The maps $k_+,k_-$ then agree on all of $N$, are elementary on $B$, and for a single argument $z$ in the common target one has
$$
    \exists V\in Z^{N'}\quad (k_+V)(z),\qquad
    \exists P\quad N'\models\mathrm{Null}(P)\ \land\ (k_-P)(z).      \tag{2}
$$
On the right of (2) truth of the last conjunct is evaluated at the target. Consequently **no** member of $Z^{N'}$ has an image containing $z$ via $k_-$. The target isomorphism concerns only the language of the fibres. The transports are genuine arrows before this identification and preserve term operations after it.

### Proof

In the Boolean algebra of predicate entities of $N$ use meet, join, complement and bottom pointwise. All the Boolean laws as identities follow by Intensionality. The ideal $J^\perp$ consists of elements disjoint from every element of $J$. It contains $I$. If $\widehat p$ is below a disjunction $U\lor V$ with $U\in J^\perp,V\in J$, then $\widehat p\land U$ is the missing join in (1). It bounds the restricted family since the family avoids $V$. Given any other bound $H$, $\widehat p\land\neg H$ is null, hence disjoint from $U$. This proves leastness.

Choose a Boolean ultrafilter $\mathcal U$ containing all $\widehat p$ for true $p$ in $B$ and avoiding both $J^\perp$ and $J$. Indeed a finite conjunction of these requirements is possible by the preceding argument at the conjunction of the finitely many truths. Conversely, for any such ultrafilter, (1) must hold, since a join at $p$ belongs to $J^\perp$ after restriction to $p$ and its complement inside $\widehat p$ is null. In detail, given a join $L$, the predicate $L\land\neg W$ is still a bound for every null $W$, so $L$ is disjoint from all such $W$. The complement $\widehat p\land\neg L$ is null. This also proves the unrelativized Boolean equivalence.

For any $A\in\mathcal U$, it meets some $V\in Z$ nontrivially since it is outside $J$, and meets some null predicate $P$ nontrivially since it is outside $J^\perp$. A nonzero predicate is possible with an instance, by Intensionality or the action-profile separation clause. Take two arrows witnessing these facts with target arguments $z_+,z_-$. This proves simultaneous finite satisfiability of (2) with membership of $z_\pm$ in the transported extension of every $A\in\mathcal U$, since finite conjunctions stay in $\mathcal U$. The elementary diagram of the whole action presentation is used for compactness. The witnesses $P,V$ can vary at the finite stages. In the resulting structure the definition of $\mathrm{Null}(P)$ at the enlarged source still concerns **all** members of the enlarged family.

Every formula at either target with parameters transported from $N$ and the distinguished argument is tested by a predicate entity of $N$ applied to this argument after transport. Use the ordinary term translation and abstraction on the argument. The ultrafilter decides the predicate or its complement, so all these formulas agree. In particular equality of two transported parameters agrees, without any assumption of injectivity on $N$. All old truths of $B$ hold at both targets. Matching the transported parameters and $z_\pm$ thus gives a partial elementary bijection of the target fibres, and each transport is elementary on $B$.

Extend this matching to an isomorphism by countable back and forth, in further elementary extensions of the whole diagram. For each new element the type transported along the current matching is finitely satisfiable in the other fibre by elementarity. Compactness and countable reduction extend the diagram, with reverse requirements treated the same way. Dovetail the added elements at each stage. Original witnesses to (2) keep their properties by elementary extension. Agreement of the maps is still asserted only on the original $N$. If $B$ was used, the partial elementary identification of either target with the source over $B$ extends in the same manner, dovetailing both isomorphisms. Consequently we can take **two endomorphisms of a common extension** fixing $B$ pointwise, each carrying necessary truths to truths there, with (2) and common restriction to $N$. These endomorphisms need not preserve the source valuation.

In the other direction, the existence of (2) with $k_+=k_-$ on $N$ and both elementary on $B$ implies (1). A join in $N$ remains one at the larger source. In particular it is disjoint from all null predicates there by the same leastness argument. For a true $p$ of $B$ its image holds at both targets, so an old join at $p$ would contain the specified argument by $k_+$ and omit it by $k_-$. This contradicts agreement on $N$.

## 2. Application to an invariant class

Use [tight-shifts](tight-shifts.md), with $N$ the Skolem hull and $B=M_*$ the fixed submodel for all increasing reindexings of the rationals. The class $C$ is invariant as a set and disjoint from $B$. Every orbit member of any predicate with current extension $C$ has that same extension, but there is no such fixed predicate since the fixed selector would give a fixed member. One can work with an action presentation of this source. Equivalently use an elementary extension of its first-order term structure as the source of a diagram, with $N$ named. In the latter formulation all finite nonzero conditions over $N$ remain possible by elementarity and the box clause, which suffices throughout §1.

Assume now $E$ has protecting guards. Fix any such $G$ over $B$ with a unique true output $p_y$ for each $y$, using RC if necessary. For $g$ take any true proposition in $B$ implying the equivalence law necessarily. Fix $a\in C$. At the source use
$$
                 Z=\{\,g\land p_y\land E(y,-):E(a,y)\,\}.
$$
The predicate denoting $Z$ may move, but its current members as entities form an invariant set. For every true $p$ of $B$ a join of its restriction to $p$ would be fixed by all reindexings by uniqueness. This join would agree with $C$ here by the argument of [patching-classes](patching-classes.md) §2 applied with $p\land g$. The selector contradiction proves (1) for this **one class simultaneously for every such $p$**.

Use the common-source endomorphism conclusion of §1. There is $y$ in the enlarged class of $a$ whose $p_y$ holds after applying $k_+$ and whose image is $E$-equivalent to $z$. But for every $w$ in that enlarged class, if the image of $p_w$ under $k_-$ holds, its image of $w$ is inequivalent to $z$. The $E$ parameter is common since it is fixed over $B$. In particular no $p_w$ for any **old** $w\in C$ can survive either map. If it survived, protection on the positive side gives agreement with $y$ and hence equivalence to $z$, and both maps agree on those old arguments and their guards. More generally for each old $U\in Z$ the predicate $U$ belongs to $J^\perp$, so the chosen type of $z$ already omits it. The argument using protection rules out even the old guards, independently of membership in the corresponding old predicates.

Additional prescribed finite unary tests over $B$ can be conjoined with the protecting guards, taking one of each formula and its negation according to the actual evaluation at the input. The resulting graph is still over $B$, total in true outputs and protecting. Thus this result can require the new $y$ on the positive side to retain any specified finite list of decisions while excluding **every** member retaining those tests and the original guard on the negative side from the class of $z$. Enlarging the finite list also changes the exclusion requirement. Passing to a limit on the positive side does not automatically retain exclusion for the original guard alone.

## 3. The interpolation case

For a compatible family $d_i\land P_i$, suppose that there is no predicate $U$ with $\Box(d_i\to\forall z(Uz\leftrightarrow P_i z))$ at every current $i$. Form the two ideals generated by the positive and the negative masks $d_i\land P_i$ and $d_i\land\neg P_i$. They are orthogonal by compatibility. A separator in the Boolean algebra, containing every positive member and disjoint from every negative member, is exactly the missing interpolant. In the absence of one there is an ultrafilter meeting both families in the sense that each of its elements has nonzero intersection with some member of each. Indeed the two ideals of elements avoiding respectively all positives and all negatives cannot together generate the unit. A covering pair would give a separator by taking the member avoiding all negatives. Use the same proof as §1 to give two transports agreeing on $N$, now with an actual positive mask and an actual negative mask at the same target argument. To insist on elementarity on $B$ require failure of interpolation on every true restriction from $B$. In the case of the class predicates, the transported selected class on one side then differs from the one on the other side, since the common argument belongs to only one. This applies to the second obstruction of [patching-classes](patching-classes.md) §4.

The paired transports here need not be restrictions of one transport on an elementary amalgam of their sources. Indeed the source quantifier in (2) is a concrete difference between the two marked-arrow structures. Agreement on all old parameters separately at the source and the target does not decide this quantifier. Excluding such a configuration, or turning it into a countermodel satisfying all selectors, remains open.
