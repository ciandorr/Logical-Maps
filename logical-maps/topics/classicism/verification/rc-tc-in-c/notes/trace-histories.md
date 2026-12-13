# The simultaneous construction in the earlier structure

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

Assume the separation and work with $M,B,v$ as in [trace-cardinal](trace-cardinal.md). This is the trace analogue of §§2–5 of [simultaneous-histories](simultaneous-histories.md), using a different membership criterion for the order at the endpoint of the calculation. It identifies a term-recursive path of choices at the failed type, all of whose proper prefixes are realized exactly in the generic phases of [generic-ranks](generic-ranks.md).

## 1. Setting and statement

Use the working equivalence $R$ and outside-class selector $K$ on $\sigma$ throughout $v$, together with a fixed membership selector on $\sigma$. The earlier membership selector supplies $K$ just as at the original point. All this data belongs to $B$.

On old stages take the simultaneous candidate domain, step $f$ and order by necessary inclusion from [simultaneous](simultaneous.md), with $g=v$. Thus the domain test is boxed, ranging over **all** pairs in $M$ and its future points. The operation $f$ uses the original terms of $M$. The tower $T^B$ is formed by the ordinary intersection in the **trace structure**, closing under $f$ and all existing suprema there of admitted subfamilies in the candidate domain. Neither the stage quantifier at a supremum nor the family quantifier in this definition is the local quantifier of $M$. All operations and comparisons required for this construction are available in the trace, by [earlier-elements](earlier-elements.md) §3. In particular the graph of $f$ is a term graph, even when some data adjoined by $f$ comes from variable choices inside the term.

Let $I$ denote the trace order of old $G_v$ nodes on the raw base $\sigma t$. A node belongs just when it is an old forest member with predecessor predicate a join of the guarded singletons of its old predecessors. Then
$$
                         T^B\ \cong\ I.
$$
One map, $F:I\to T^B$, is given by a single term, equation (4) below. On a fixed working slice the predicates $X_u=(F(u))_{R,K}$ form an initial part of the ordinary trace tower for just this one pair. In that single-pair tower a further stage is possible exactly when the predicates $X_u$ have a join among old predicates. In contrast, their guarded **singletons**, as elements of the type one level higher, never have such a join.

## 2. Bounding the simultaneous order

The order is internally well-ordered by the ordinary pivot calculation. The candidate tests are downward closed and preserved under the inflationary step by the simultaneous identities of $M$. The step is strictly progressive by the working slice. Write $X(a)=a_{R,K}$ for an old stage. For $c<a$ in $T^B$ we have $f(c)\le a$ and $\Box_v(X(c)<X(a))$, since the fresh point inserted by the step in the working slice is outside $X(c)$ at each active point. The ordinary intersection argument of [simultaneous-histories](simultaneous-histories.md) §2, in the trace, gives
$$
                   a=\bigvee_{c<a} f(c)
\tag{1}
$$
in the ambient old predicate order. Namely for any old $U$, the implication that if $U$ bounds the indicated steps then $a\le U$ is preserved at successors and suprema of tower families. Downward closure permits intersecting with the candidate when using leastness in the domain. This is trace induction by tower closure.

For $a\in T^B$ use the old term
$$
 \begin{split}
 K_P(B,x)&=(P(B)\land K(B,x))\lor(\neg P(B)\land K(X(a),x)),\\
 Y_d(P)&=d_{R,K_P},\qquad E(P)=(Y_a(P)=X(a)),\\
 S_a(B)&=v\land\forall P\,(E(P)\to P(B)).
 \end{split}
\tag{2}
$$
In the last line the quantifier is the **original** one, with no restriction to $B$ as a subalgebra. The argument of $S_a$ in (2) is a predicate variable.

We claim that $S_a$ is the old join of the guarded singletons of the earlier $X(c)$, $c<a$. Here is the change of quantifiers in the marker argument.

* For fixed $a$ use trace induction on $d\le a$ in $T^B$ to show
$$
              \Box_v\forall P\,(E(P)\to Y_d(P)=X(d)).
\tag{3}
$$
  The assertion on each old $d$ is boxed and is therefore available for trace induction. At $d<a$ include also $\Box_v S_a(X(d))$ and (3) at $f(d)$. For the limit calculation restrict $d$ on each argument $z$ by requiring for every $P$ satisfying $E(P)$ and all $x$ that $z=[R,K_P,x]$ imply $X(d)(x)$ and $z=[R,K,x]$ imply $Y_d(P)(x)$. This restricted predicate is old, as a term of the displayed old data. The induction conclusion on $f(c)$, $c<d$, ensures $f(c)$ lies below the restriction at all points, including for later $P$ without old preimages. Thus (1) gives the restriction on $d$. Agreement in extension continues under $E(P)$ by persistence of identity and inactivity off $v$, giving (3) by Intensionality.
* At $d<a$, if $E(P)$ holds at any active point and $P(X(d))$ fails, the second selector inserts a point outside the classes of $X(a)$ in the slice of $f(d)$, since its input agrees with $X(d)$ by (3). This contradicts $f(d)\le a$ and $E(P)$. This gives $\Box_v S_a(X(d))$ and equality at the step by the same calculation with agreement. Hence $S_a$ bounds all the prescribed singletons.
* Against an old upper bound $P$ for the same singletons, use trace induction on $d\le a$ for $Y_d(P)=X(d)$. Slice inclusion at (1) is tested by restricting the old candidate at that slice. The step preserves equality since $P(X(d))$ now holds throughout $v$ when $d<a$. Thus $E(P)$, and $S_a\le P$ by persistence of $E(P)$.

This proves the claim. Its old trace consists of exactly the listed values by settlement of inequality on old arguments. Therefore the projected order strictly below $a$ has its field in $\mathcal I_v$. It is order-isomorphic to the strict initial part of $T^B$ by the strict comparisons. By [trace-cardinal](trace-cardinal.md) every such part has order type strictly less than $I$. In particular $T^B$ has length at most that of $I$.

## 3. The other direction by modal recursion

Use the fixed point term on the whole forest for
$$
        F(u)(z)= v\land\exists b\,(b<u\land f(F(b))(z)).
\tag{4}
$$
The term exists by the modal recursion argument of [simultaneous-histories](simultaneous-histories.md) §5, using the necessity of the induction law on the forest. It is old. For each $u\in I$ the old join for $C_u$ implies that (4) gives the join among old predicates of the $f(F(b))$ for old $b<u$, whenever those rows are supported on $v$. This is the image calculation on $C_u$.

By trace induction $F(u)$ belongs to $T^B$ and $b<u$ in $I$ implies $f(F(b))\le F(u)$. Indeed, suppose the conclusions hold for each earlier $b$. The old steps on the predecessors are then comparable candidates by the tower laws. The join provided by (4) is itself a candidate. To check this, the rows on old $b$ satisfy the domain test and any two of them are comparable throughout $v$, since necessary inclusion persists. Apply the old join rule once and twice on $C_u$ to transfer both assertions to all the contributing rows at every active point. There any two points in a common slice of the union come from comparable partial transversals for that slice, so satisfy partiality. Support is explicit. The join is now a candidate supremum of an admitted family of tower members and so belongs to the tower. The induction predicates here are trace tests on old elements. Strict progress gives a strictly increasing map.

In fact $F$ is onto and initial. If some tower member were missed, take the first such $a$. If there is some $u$ with $F(u)>a$, take the first. All earlier images lie strictly below $a$, so their steps are bounded by $a$, contrary to (4). Otherwise $F$ embeds all of $I$ in the proper segment before $a$, contrary to §2. Thus the map is an isomorphism.

## 4. Projecting to a single working pair

The projection $X_u=X(F(u))$ is again a term on $u$. In (4) evaluate at $[R,K,x]$. At every active point the result is the union over the current predecessors of $u$ of the single-pair steps on the corresponding $X_b$. This follows from injectivity of triple coding in the simultaneous update. Off $v$ the projection is empty. As in §3 the result is the ambient old join of the single-pair steps on the earlier old $X_b$.

The $X_u$ therefore form an initial part of the single-pair trace tower $T_{R,K}^B$. Membership follows by induction using the join equation and partiality of the projected candidates. For initiality, if a tower member $a<X_u$ is not in the image, take the first index with $X_u>a$. The steps at earlier indices all lie below $a$, contradicting the projected join equation.

If this initial part is proper, the first further stage is the ambient old join of all $X_u$ by (1) for that tower. The family and its successors have the same upper bounds since $I$ has no last element. Conversely if the join exists then it is a candidate. For clarity, the standard partiality argument is to fix one earlier $X_u$, restrict the proposed join to elements compatible with every simultaneous member of $X_u$ under the equivalence, and use leastness since the earlier projections are comparable. Reverse the roles to impose compatibility with all members of the join by a second use of leastness. These tests are old terms. Support follows from the bound $v$. Thus the join belongs to the tower and is beyond all the projections.

The guarded singletons of the $X_u$, however, cannot have an old join by [trace-cardinal](trace-cardinal.md). The trace field of these predicates has order type $I$ under necessary inclusion.

## 5. What a generic phase sees

Let $N_u$ be the old singleton-valued name $x\mapsto v\land K(X_u,x)$. Every earlier name selects outside its own projection and is in the next one, with the step a fresh-class addition throughout $v$. For every $u\in I$ we have
$$
                           X_u=\bigvee_{b<u} N_b
\tag{5}
$$
among old predicates. Indeed all the earlier names are included by strict progression. If an old predicate bounds those names, induct over $b\le u$ using the projected step join in §4. Each contributing step is a union of its projection and the name at its index, so the proposed predicate bounds the whole step whenever required. This proves (5).

Use now any generic phase $M_U$ as in [generic-ranks](generic-ranks.md), writing $x_b$ for the current output of $N_b$. Then for all $u\in I$ simultaneously the actual extension of $X_u$ consists precisely of the $x_b$ with $b<u$, by (5) and the generic union criterion. All the $x_b$ occupy different classes. Every admitted test meeting the family has a least index meeting it, by the last section on well-orders in that note. The **full** family $\{x_b:b\in I\}$ is admitted in extension iff on some guard $p\in U$ the predicates $p\land X_u$ have an old join. This is because their current union is the whole family, using the absence of a last member. The full field of the intensions $X_u$ themselves is admitted iff on some such $p$ their guarded singletons have a join, a strictly different test. In particular if $\kappa_p=\kappa_v$ at all $p\in U$ the field of intensions is not admitted, by the cardinal bound for each $p$.

We do not know that the order on all the labels $x_b$ has an admitted graph, nor that the whole label set must be admitted. The proof of the marker test in §2 uses access to all selector slices of a simultaneous stage. Its trace application is mathematical. The separate Lean verifications of the local marker and tower lemmas concern the original quantifiers at a point.
