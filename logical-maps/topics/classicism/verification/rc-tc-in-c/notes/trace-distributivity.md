# Distributivity in the trace and choice for fields with joins

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

This is a mathematical argument using the old subalgebra, the extensional Henkin trace and the generic phase of [generic-ranks](generic-ranks.md), with no atomicity, directedness or Barcan premises for the main conclusions. Work in the trace except when the model $N=M_U$ or the shift is specified. A condition is a nonzero old proposition below $v$, in the Boolean algebra $A$. Smaller means stronger for necessary implication. A dense open family below $p$ is a family of conditions below $p$, closed under strengthening and having a member below every condition there.

## 1. A common threshold

There is $q\in U$ with one of the following properties.

* Below every $p\le q$, the intersection of every trace well-ordered list of trace dense open families is dense, with the list itself a trace object. Write $\theta=\infty$ for this case.
* There is an infinite regular initial ordinal $\theta$ in the trace. There is a trace sequence of dense open families of length $\theta$ below $q$ with empty intersection there. Below **every** $p\le q$, all trace sequences of dense open families of any shorter length have dense intersection there.

The assertion about lengths covers all represented well-orders at any of the fixed finite types. We can take $q$ in the region where the two suprema $\eta,\lambda$ of [restricting-common](restricting-common.md) are constant. The statements after restriction can be made simultaneously below any previously chosen member of $U$.

Here are details for the single comparison of lengths. Use the trace set $X$ of subsets of $A$, presented by unique regular representatives, and take the order types of well-orders of subsets of $X$, including the empty one. There is a trace well-order $H$ of those types. Take order codes with marked fields and compare by isomorphism to initial segments. Use as positions the unique representatives of equivalence classes of codes. If a nonempty set of positions is given, start at one member and take the first earlier one in its indicated order if there is any. This proves the minimum property, since the strict segment before a code is isomorphic to its field by taking the cuts. Comparison and uniqueness of the segment isomorphisms are by ordinary induction and comprehension in the extensional trace. Thus $H$ cannot inject into $X$ there, since this would realize its order by a subset and identify it with a strict initial segment. This is the usual Hartogs construction and uses no well-order of $X$. It supplies a bound in one type for the lengths needed below. From a list one may remove repeats by first occurrence. The remaining family is well-ordered directly on a subset of $X$ and its length is no greater than the original one.

Given a condition $s$, if there is no failure of dense intersection on any subcondition, keep $s$. Otherwise take the least length with a failure on some subcondition using $H$. Only sets of families on $A$ and their orderings need be quantified over in this test. Strengthen to a condition $q$ where the intersection is empty, restricting the witness list there. No shorter list can have a failure below it. This specifies a trace dense set of usable regions, so one such $q$ belongs to $U$.

Finite intersections are dense, including for internally finite lists by induction. A surjection onto the least failing length from a shorter ordinal would pull back the list, contradicting minimality. If a shorter ordinal maps cofinally into that length, intersect each initial portion of the given list through a value on the cofinal map. These are dense open families by minimality, and their intersection is empty. This proves regularity. Everything persists on restriction of $q$, by restricting the dense open families and using the same shorter-length assertion.

If $\theta=\infty$ and below some $p\le q$ the algebra has a trace well-orderable dense set, the atoms are dense below $p$. Otherwise on an atomless subcondition take a well-ordered dense set there and, for each member $a$, the dense open family of conditions *not* above $a$. To refine a condition above $a$, take a strictly smaller nonzero part of $a$. The families have empty intersection by density of the set. When $\theta\ne\infty$, the region $q$ is atomless and every well-orderable dense set below a nonzero part has cardinality at least $\theta$.

## 2. Which outputs are old?

Let $(Z_i)_{i\in I}$ be a trace list of old names, all of one output type, with $I$ trace well-ordered of length less than $\theta$. There is a single $r\in U$, $r\le q$, such that for every $i$ one of the following holds.

1. $r$ forces one specified old output $a$, i.e. $r\le Z_i(a)$.
2. $r$ excludes every old output, i.e. $r\land Z_i(a)=0$ for every old $a$.

Indeed the alternatives specify a trace dense open family for each $i$. Below any condition either some old value is possible, in which case intersect with its event, or all are excluded. Use §1 and genericity. In the first case the old output is unique by the name laws and settled inequality of distinct old objects. Thus **the graph restricted to old outputs is a trace graph**, with domain a trace subset of $I$. This applies to partial functions using the name of a default and the analogous dense open test deciding the Boolean value of definedness. No graph in $N$ on the whole of $I$ was required.

Conversely any current admitted partial function in $N$ restricted to the old $I$ gives data of this kind, even when $I$ itself is not admitted. Use the name of the graph in the old algebra. For the definedness event use existence and uniqueness of its current output at the specified old input, with the quantifiers applied in the original language. For the output use the selector construction of [truth-tests](truth-tests.md) §3 applied to this row with default. These are uniform term operations on the old parameters, hence trace lists. In particular when $I$ is itself admitted, the old part of the graph is also admitted in $N$ simply by restriction of the original graph to the trace subset of inputs, using its regular predicate. When the outputs are all old the entire current function on $I$ is a trace function.

The same argument on binary values alone shows **every subset of $I$ cut out by a current predicate in $N$ is a trace subset**. In fact for any trace assignment of old Boolean values on $I$, a single $r\in U$ decides the signs of all the values. Neither the oldness of a given output nor its simultaneous determination has been proved for a list of unrestricted length.

## 3. Choice for a trace set with an old join

Let $D$ be any trace set of old objects at one type whose guarded singletons have a join on $p\le q$. Denote the join by $S$, old and supported on $p$. Take the old membership selector $K$ of that type. Write $H(D)$ for the trace Hartogs order of $D$, obtained by the construction of §1 on $D$ in place of $X$.

**Claim.** If the length of $H(D)$ is strictly below $\theta$, then $D$ is trace well-orderable. No genericity on $p$ is needed. In particular the conclusion holds for every such $D$ if $\kappa_p<\theta$, since each position of $H(D)$ is less than $\kappa_p$ by the trace-cardinal bound applied to trace subsets of $D$.

For every nonempty trace subset $T$ of $D$, let $Q_T$ be its unique regular representative. For $a\in T$ put
$$
              b(T,a)=p\land K(S\land Q_T,a).
$$
These are trace operations, with the application of $K$ **an operation returning a proposition**, without any current truth test. For fixed $T$ the values are disjoint and have supremum $p$ in $A$. Indeed on $p$ the request has an instance throughout by any one old member of $T$ and the join and regular predicate laws. If some nonzero $c\le p$ misses all the displayed values, the predicate
$$
           \lambda y.\ \neg(c\land K(S\land Q_T,y))
$$
bounds all the guarded singletons of $D$. For an old member outside $T$ use permanent refusal by $Q_T$, and for the others use disjointness from $c$. By leastness it bounds $S$. This contradicts selection of a member of $S$ at any occurrence of $c$. Uniqueness of selection and persistent distinction on the old elements give disjointness. No global choice among the old members has been invoked.

For a condition $u\le p$ use the partial extensional rule on nonempty trace subsets which chooses $a$ if $u\le b(T,a)$. If the rule has no value on one such $T$, some stronger condition makes it defined by the supremum calculation. It retains each value already defined. Consider the partial enumeration removing one element at a time by this rule from the remaining part of $D$. We give details because a choice of an enumeration of $D$ is the desired conclusion.

An attempted enumeration through a position $\xi$ of $H(D)$ is an injective function on the strict segment before $\xi$, with values in $D$, following the partial rule of $u$ on what remains at each step. It may end when the remaining field is empty, and allows stopping early. Any two agree up to the shorter length by the first possible disagreement. Put $E_\xi$ equal to the set of $u$ allowing a full enumeration of $D$ on some such segment, or an attempt of length at least $\xi$. All $E_\xi$ are open. If $D$ has no trace well-order, the full enumeration alternative never occurs.

Assume $D$ has no trace well-order. The families $E_\xi$ are dense below $p$ by induction. The empty segment needs nothing. At successor first take a refinement with the preceding attempt, then one making the rule defined on the remaining nonempty field. At limit, the earlier $E_\zeta$ have dense intersection by §1. At a common condition take the union of all the shorter attempts by comprehension. Agreement and restriction to initial segments give an attempt at the limit. This uses no choice of attempts. Now §1 also gives the dense intersection over $H(D)$. At one condition in it the union over all attempts gives an injection of $H(D)$ into $D$, which is impossible. Here $H(D)$ has no last member in the non-well-orderable case, since each ordered subfield can be increased by a further element. This proves the claim.

In fact the same argument gives, if $D$ is not trace well-orderable, a trace injection into $D$ of every ordinal of length less than $\theta$. If a shorter length does not inject, $H(D)$ has at most that length. In particular $\theta\le\kappa_p$, and equality is possible from this reasoning alone. If $H(D)$ has length exactly $\theta$ and $D$ has no trace well-order, the $E_\xi$ themselves give a sequence of length $\theta$ of dense open families with empty intersection.

## 4. Consequences on the homogeneous cone

Suppose $\theta>\lambda$, including $\theta=\infty$. We obtain the following generalization of several properties of atomic phases to an algebra possibly having no atoms.

* For any trace set of old regular predicates, exact admission in $N$ is equivalent to trace well-orderability with size less than $\lambda$. For other types apply the assertion to regular singleton codes. Indeed exact admission gives an old singleton join on some $p\in U$ by [generic-ranks](generic-ranks.md), and shrinking within $U$ we may take $p\le q$. Now apply §3 and [trace-cardinal](trace-cardinal.md). Conversely use [generic-ranks](generic-ranks.md) §5.
* For every trace set $D$ at any type exactly admitted in $N$, its well-order from §3 transfers to $N$, and all current subsets of $D$ are trace subsets by §2. The same applies to the old part of the outputs of any current graph on $D$. Conversely trace subsets are current restrictions by regular representatives. We do not require $D$ to consist of predicates for this direction.
* For every $\beta<\eta$ the trace power set of $\beta$ is well-orderable in the trace and $2^\beta<\lambda$. Indeed choose $p\in U$ below $q$ with $\beta<\mu_p$ by the homogeneous cone argument of [restricting-common](restricting-common.md) §5. On the corresponding old strict segment $S$ the current subsets all have trace extension by §2. The supported settled parts in $\mathcal P_p(S)$ are thus **exactly** their old representatives by uniqueness from WI, as in [settled-parts](settled-parts.md) §6. These representatives form a trace set and the representation map is an injection in the trace. Apply the preceding bullet to this exact power field.

For the last conclusion at one $\beta$ a sufficient local requirement is $\beta<\theta$ and $\kappa_r<\theta$ for a condition $r\in U$ below $q$ supporting the join of the power field. For $\beta<\theta$ even without this latter requirement there is no trace surjection from its power set onto $\lambda$, by the exact power field and [generic-ranks](generic-ranks.md).

## 5. A forced shift bound at the threshold

Suppose $\theta\ne\infty$ and work in the generic shift diagram of [generic-shifts](generic-shifts.md), with the actual truth ultrafilter $U$. Let $(O_i)_{i\in I}$ be a trace list of dense open families below $q$ with empty intersection, ordered in type $\theta$. Take a positive shift $j$ on the earlier structure. Then
$$
                     j[I]\text{ is strictly bounded in }j(I).        \tag{1}
$$
The statement is about internal trace ordinals presented on actual fields in the trace. A repeat of the argument works for lists longer than $\theta$ if all their proper initial intersections are dense.

For each $i$, genericity gives some $u_i\in U$ in every $O_k$ through $i$, using §1 for the shorter list. We reason one $i$ at a time, without forming a trace function of these choices. Write $-s$ for the positive shift parameter. The master $c_s$ is old and below every $j(u_i)$ by [generic-shifts](generic-shifts.md) §1. By elementarity on the trace the shifted $j(u_i)$ lies in every family of the shifted list through $j(i)$, **including at indices not in the image**. Thus $c_s$ lies in all these families by openness. The intersection of the whole shifted list is empty by elementarity. A position of failure for $c_s$ strictly bounds all $j(i)$, proving (1).

For precision, the trace interpretation of $j(I)$ uses the transported regular representative. Thus the shifted list is interpreted on the whole new trace field. Quantification in the elementarity step really is over that field, by [earlier-elements](earlier-elements.md) §3. The master $c_s$ belongs to $B$ since $s<0$. No internal definition of the function $j$ was used.

One may choose the region with $\theta$ invariant under every positive shift. In fact if $q$ has a threshold ordinal of §1 then $j(q)$ has that property at $j(\theta)$ by trace elementarity. Both are in $U$. Comparing on their common restriction gives equality of the lengths. The same argument gives invariance of the infinite case. This does not assert $j(q)=q$.

## 6. When the height suprema are attained

If $\eta$ has a trace cofinal map from an ordinal of length less than $\theta$, then $\mu_p=\eta$ on a trace dense open set below $q$. In particular in this case $\eta$ itself is regular. For each value $\gamma$ of the map, the conditions $p$ below $q$ with $\mu_p>\gamma$ are trace dense by the choice of region. They are open by monotonicity on restriction. Use §1 to intersect the families, obtaining the claim. The very same proof gives $\kappa_p=\lambda$ densely if $\lambda$ has cofinality less than $\theta$ in the trace. The latter assertion gives no automatic regularity of $\lambda$, since $\kappa_p$ itself has not been proved regular.

In particular when $\theta>\lambda$ we may take $q\in U$ with **both heights attained**, constant under every further nonzero restriction. This uses the identity maps for cofinality and $\eta\le\lambda$. In this case if the two heights coincide they are a regular strong limit in the trace by §4, including well-orderability of all the smaller power sets.

## 7. The case of a dense set with a well-order

There is an independent reason the choice argument of §3 sometimes applies even for a small threshold. If some nonzero part of $p$ has a trace well-orderable dense set, every $D$ as in §3 is trace well-orderable. For each nonempty trace subset $T$ take the first member of this dense set below any $b(T,a)$. There is one since the $b(T,a)$ have supremum $p$, and this determines $a$ uniquely by disjointness. This is an extensional choice function in the trace. The ordinary enumeration proof of §3 with this total rule gives a well-order. The same reasoning works with a trace rule picking a member of each inhabited antichain by applying it to the nonzero restrictions of the $b(T,a)$.

Consequently if this density hypothesis holds on every nonzero part of $q$, the first bullet of §4 holds without a bound on $\theta$. In the last bullet the power conclusion holds for $\beta<\eta$ with $\beta<\theta$, by §2 and the same calculation.

## 8. Verification boundary

The arguments in this note are mathematical applications of the interpreted trace comprehension and the generic construction. The elementary shifts, the old join criterion and the density of the indicated requirements are external assertions about a model constructed from a hypothetical separation. The ordinal parameters concern the trace universe. No well-foundedness of its ordinals from outside is needed. The value of $\theta$ has not been bounded relative to the two height suprema in general. In particular the possibility of distributivity failure at an internally countable length has not been eliminated.


## 9. Uniform enumeration when the field itself varies

There is a stronger result when $\lambda<\theta$. **Every admitted field in $N$ consisting entirely of old elements is a trace set.** No earlier presentation of this particular set as a trace set is assumed. Consequently it has a well-order in both structures, of trace size less than $\lambda$.

We prove the following uniform assertion. Let $P$ be an old predicate with $L_p(P)$ on some $p\le q$. The predicate $P$ itself need have neither persistence nor support. Densely below $p$ one can find a condition $r$ and a trace enumeration without repetition of old elements $(a_i)_{i<\delta}$, $\delta<\lambda$, such that
$$
                r\le P(a_i)\quad(i<\delta),\qquad
        r\land P=\bigvee_{i<\delta}\lambda x.(r\land x=a_i)
                  \quad\text{among old predicates}.                \tag{2}
$$
The second assertion is a least upper bound under necessary inclusion. The first inequalities are included to emphasize that the same list works throughout the condition.

For any $u\le p$ let $D_u$ consist of the old $a$ with $u\le P(a)$. This is a trace set. The old predicate
$$
                   J_u(x)=u\land\Box_u P(x)
$$
is supported on $u$, persistent between $u$-points, and has exactly this old trace there. Indeed a test starting with a box on old parameters is settled, so its truth at an active occurrence of $u$ gives the old inequality. By the dense restriction and subset rules $L_u(J_u)$ holds. Hence the guarded singletons of $D_u$ have old join $J_u$. In particular **no** trace injection of $\lambda$ into $D_u$ exists, by [trace-cardinal](trace-cardinal.md) and $\kappa_u\le\lambda$.

For a trace set $T$ let $Q_T$ be its unique regular representative on $v$. At condition $u$ use the following partial rule on earlier ranges $T$ of attempts. Require $T\subseteq D_u$, and choose $a\notin T$ when
$$
       u\le P(a),\qquad u\le K(P\land\neg Q_T,a).
$$
Here again the argument of the selector is a predicate term, and its dependence in the trace is through the unique regular code. The output is unique and persists under strengthening. Call an attempt finished at $u$ if its range $T$ satisfies
$$
                    \Box_u\forall x\,(P(x)\to Q_T(x)).
$$
Then $D_u=T$, using settlement of the regular predicates on old inputs. Moreover $u\land P=J_u$ as entities. Indeed $J_u$ is necessarily included in $u\land P$. Conversely for each old $a$ one has $\Box_u(P(a)\to J_u(a))$. For $a\in T$ use $u\le P(a)$ and 4, and for $a\notin T$ use the finished test. The old test characterization of $L_u(P)$, valid for arbitrary $P$ by [master-test](master-test.md) §2, gives the inclusion on all arguments by taking the old test $\neg J_u$. This proves (2) from any finished attempt.

Suppose no strengthening of $s\le p$ permits a finished attempt of length less than $\lambda$. Define attempts of length $\delta\le\lambda$ by the displayed partial rule on each earlier range, requiring all chosen values to lie in $D_u$ for the condition $u$ of the attempt. For any attempt of length less than $\lambda$ at $u\le s$, one can extend by one element after strengthening. Failure of the finished test makes $P\land\neg Q_T$ possibly instantiated on $u$. Choose a nonzero old $w\le u$ requiring this existential. Throughout $w$ the selector supplies an element of the remainder. Since $L_w(P)$ holds, the old test of being selected has an old possible instance in $P$ there. For that old $a$ strengthen again by conjoining $P(a)$ and its selection with $w$. This is a nonzero old condition. By regular membership on old inputs $a\notin T$, as required.

As in §3 the conditions admitting an attempt of each length are open, and attempts at one condition agree up to the shorter length. Induction up to and **including** $\lambda$ gives density below $s$ at each length. At limit use distributivity on the earlier requirements, available even at $\lambda$ by hypothesis, then take the union at the single common condition. Thus some $u$ would admit an injection of $\lambda$ into $D_u$, which is impossible. This proves density of (2). More locally, when the height $\kappa_u$ is bounded above throughout a subregion by a fixed ordinal $\gamma<\theta$, the proof there works with $\gamma$ replacing $\lambda$.

Finally flatten a name for any admitted field of $N$ with only old members to get $P$. The criterion of [master-test](master-test.md) §2 gives $p\in U$ with $L_p(P)$, which can be restricted below $q$. By genericity choose $r\in U$ as in (2). Every listed old element satisfies $P$ there. Every other old element is outside it by the finished test. Since there are only old elements in the given field, this identifies its extension exactly with $T$. This proves the assertion, including the well-ordering by §4. It does not establish that the collection of old elements at a sort is itself an admitted field.
