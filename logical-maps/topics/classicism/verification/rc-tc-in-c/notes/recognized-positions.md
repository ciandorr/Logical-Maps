# A well-order of positions recognized on a false condition

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

All statements through §4 are internal to C and use the forest of [forced-order](forced-order.md). Assume $g$ true with the selector and failed equivalence on $\sigma$ throughout, and existence at $\sigma$. Write $\nu$ for the node type. Take $c\le g$ possible, presently false and persistent between active points. Fix $x\in U_g$. Put
$$
 \mathcal Q=\{q:q\land c\le q\le g\},\qquad R(i,j)=\Box_c(i<_g j).
$$
At a $c$ point every $q\in\mathcal Q$ equals $g$ as a proposition by persistence of $c$. Thus $R$ is unchanged if calculated with any such $q$ in place of $g$. Heights in each forest use its own current predecessor order.

## 1. Narrowing

For $q\in\mathcal Q$ let $L^q_c(x)$ be the heights of the nodes $y\in U_q$ with $\Box_c(y=x)$. These form an initial set by the switch with $c$ itself. They increase on narrowing the guard.

Indeed let $p\le q$ with both in $\mathcal Q$. For $y\in U_q$ compress the relation $p\land {<_q}$ on the field $p\land C_y^q$ to a node $y'$ of $U_p$. Here $C_y^q(i)$ means $i<_q y$. The relation is legal by restriction and the field is a persistent chain throughout $p$. The height is preserved by the actual order isomorphism. At $c$ we have $p=q$ and the original comparisons already imply $q$. Thus the relation and field as entities reduce to the original comparison and $C_y^q$. The endpoint theorem gives $\Box_c(y'=y)$. In addition,
$$
      \mathrm{DWI}_c(C_y^q)\quad\Longrightarrow\quad
                     \mathrm{DWI}_c(C_{y'}^p).
$$
Compression gives a term $F$ mapping $C_y^q$ onto $C_{y'}^p$ here and throughout $c$. Test the first DWI with $i\mapsto P(F(i))$. Membership preservation now gives the premise. Surjectivity throughout $c$ gives the conclusion.

Assume now RC at propositions and that every well-orderable family of truths has a common true refinement. Given requirements indexed by a well-orderable field that are preserved on narrowing in $\mathcal Q$, one $p$ works for all the requirements satisfiable individually in $\mathcal Q$. Use RC to choose witness guards on all instantiated requests. Take a common true refinement $t$ of these and use $p=(g\land t)\lor c$.

If the spectrum of well-ordered $R$-chains below $x$ has a bound among actual lengths, take a well-order strictly longer than the bound. At each position request a node matching $x$ whose predecessor length is that position. This test uses quantification over admitted order isomorphisms. By [forced-order](forced-order.md) §3 and the preceding arguments there is one $p$ with $L^p_c(x)$ equal to the entire spectrum. If the spectrum is unbounded and the field of guards is bounded for $\Omega$ as in [guarded-orders](guarded-orders.md) §3, the same conclusion follows. Otherwise RC assigns a missing length code to every $q$. By initiality each such length bounds $L^q_c(x)$ and the common bound contradicts unboundedness. This second argument uses the [no-long-order](no-long-order.md) coding of lengths under the hypotheses of [guarded-orders](guarded-orders.md). Neither attainment argument needs bounds on all empty predicates on $\nu$.

## 2. Positions recognized by the density test

For $a\in U_q$ say that $a$ represents a position below $x$ at $q$ if
$$
               R(a,x)\land\mathrm{DWI}_c(C_a^q).
$$
Give it the code $M_a(z)=c\land a=z$. Then $M_a=M_b$ iff $\Box_c(a=b)$, by Intensionality in one direction and necessary identity evaluated at $b$ in the other. Write $D_q(x)$ for the field of these codes and $D(x)$ for their union over $\mathcal Q$. These are admitted fields, with each code in $I_g(\nu)$. Put
$$
       M\prec N\ \longleftrightarrow\
          \Box_c\forall i,j\,(M(i)\land N(j)\to i<_g j).
$$
On codes this means exactly $R(a,b)$.

**Theorem.** $D(x)$ is actually well-ordered by $\prec$. Each $D_q(x)$ is an initial segment, possibly the whole. The length before any $M_a$ represented at $q$ equals the height of $a$ in $U_q$. These statements need no common-refinement or size assumption. Under the common-refinement hypothesis and RC on propositions, one $q$ gives $D_q(x)=D(x)$.

Within one $U_q$, strict height comparison of representing nodes forces the corresponding comparison on $c$. Indeed if $a$ has smaller height than $b$, neither $a=b$ nor $b<_q a$ is possible on $c$ by the rank bounds at $a$ of [forced-order](forced-order.md) §1. Both labels are below $x$ throughout $c$, so $R(a,b)$ by linearity. Equal heights force equality by the strict bound in both directions. The converse implications follow from possibility of $c$ and the same bounds.

For any $i<_q a$ now, $i$ represents a position by inheritance of DWI and transitivity on $c$. Every smaller code in $D_q(x)$ is the code of some actual $i<_q a$. Take the position of the smaller height on this cut and use forced equality at equal heights. Thus $i\mapsto M_i$ is an order isomorphism from $C_a^q$ onto the strict predecessors of $M_a$ in $D_q(x)$. Induction transfers on these segments and gives the well-order.

By §1 the fields $D_q(x)$ increase on narrowing. Two codes from the union appear together at the conjunction of their two guards. This gives linearity on the union. To see initiality take $M_a\in D_q(x)$ represented by $a$ there and $M_b\in D(x)$ with $M_b\prec M_a$. By the hitting step of [forced-order](forced-order.md) §1 applied to $R(b,a)$, there is some current $i<_q a$ with $\Diamond_c(i=b)$. Both codes are in the union, whose strict comparison forces inequality. Thus $M_b=M_i$ and belongs to $D_q(x)$. By initiality any progressive predicate on the union remains progressive on each $D_q(x)$, giving induction on the union. Now the simultaneous refinement of §1 applies with the union itself indexing requests for membership in $D_q(x)$, proving the final claim.

If $R(b,x)$ and $b$ fails induction for $R$, then $R(a,b)$ for every $M_a\in D(x)$. Take a representative at some $q$. If equality with $b$ were possible on $c$, induction transfer in [forced-order](forced-order.md) §1 would give induction at $b$. If $b<_q a$ were possible, the hitting step would give possible equality to a predecessor of $a$, which also passes DWI. This excludes both alternatives. Linearity below $x$ gives the claim for the chosen representative, hence for every label having its code.


## 3. The first unrepresented position

Write $J(i)$ for $M_i\in D(x)$, allowing all labels with each code. In particular $R(i,x)$ holds for each such $i$. Consider the following statements.

1. There are $q\in\mathcal Q$ and $y\in U_q$ with $\Box_c(y=x)$ and $\mathrm{DWI}_c(C_y^q)$.
2. Every test $P$ with $\Box_c P(i)$ at each current $J(i)$ satisfies
$$
                   \Box_c\forall z<_g x\ d_c P(z).
$$
3. There is no current $a\in U_g$ with
$$
       \Diamond_c(a<_g x),\qquad
       \forall i\,[J(i)\to R(i,a)].
       \tag{*}
$$

We have $1\Rightarrow2\Leftrightarrow3$. With RC at $\nu$ and $t$ and the common-refinement hypothesis, all three are equivalent.

For 1 implying 2, each actual predecessor of $y$ represents a position by inheritance. Apply DWI at $y$ and substitute $q=g$ and $y=x$ throughout $c$. For 2 implying 3 take $P(i)$ to mean $a\ne i$. At a $c$ point with $a<_g x$ the conclusion of 2 would give $d_c(a\ne a)$.

For 3 implying 2 take a test as in 2. Use the branch and endpoint of [forced-order](forced-order.md) §1
$$
       B(w)=(w<_g x)\land \Box_c[d_cP(w)\land\forall i<_g w\,d_cP(i)],
                     \qquad a=s(B).
$$
If $J(i)$, take a representing $z$ at some $q$ with $\Box_c(z=i)$. Every current predecessor of $z$ in $U_q$ likewise has its code in $D(x)$. The premise on $P$ and DWI at $z$ show that the boxed clause of $B$ holds at $i$, by substituting under $c$. It persists there, and $R(i,x)$ holds, so $R(i,a)$. Thus 3 rules out $\Diamond_c(a<_g x)$. The modal induction in [forced-order](forced-order.md) §1, formalized as DenseTrim.entire, now gives the conclusion of 2. That induction only needs the boxed cut equation and exclusion of the endpoint as a possible predecessor. It does not require that $B$ and $C_x^g$ agree here.

For 2 implying 1, choose one label $i$ of each code in $D(x)$ using RC at $\nu$ on the actual set of codes. This is a graph on a well-ordered domain, and different codes have disjoint sets of labels. The range $A$ inherits a well-order from $D(x)$ via the inverse, so $A$ is a well-ordered $R$-chain below $x$. The premise of 2 can now be weakened to requiring $\Box_c P(i)$ only for $i\in A$, since every other $J$ label is equal to one of those throughout $c$.

Use the construction of [forced-order](forced-order.md) §3 for $A$. Its endpoint $y$ at the new guard $q$ matches $x$ throughout $c$ and its actual cut receives every $i\in A$ by a term $F$ preserving strict comparisons. We need a fact about the particular term
$$
                        \forall i\in A\,\Box_c(F(i)=i).
$$
At $c$ the combined relation, field and guard are respectively the original forest order, $C_x^g$ and $g$ as entities. There the compression labels are the rank terms for that very branch. The isomorphism lemma BranchEnd.iso holds at it and at every successor. The forest fixed-point argument Forest.fixAll therefore says that each such label is identical to its input on the branch. Every old $i\in A$ belongs to the branch throughout $c$ by $R(i,x)$. This verifies the displayed fact.

For any $P$ holding throughout $c$ at all original predecessors of $y$, we thus have $\Box_c P(i)$ for every $i\in A$, using the old predecessor $F(i)$. By 2 the conclusion holds on $C_x^g$, hence on $C_y^q$ throughout $c$ by the guarded identities. This proves 1.

## 4. Scope and checks

In particular if $x$ fails induction for $R$ it has no matching representative as in 1. Such a representative would give induction at $x$ by the simulation in [forced-order](forced-order.md) §1 for $U_q$, since the forced relation on the **whole** type agrees with the one for $U_g$. There is then an ill $R$ predecessor above every code as in the end of §2. This gives a stronger witness than (*) in this special case. In general (*) yields a possible persistent subcondition $e=c\land a<_g x$ throughout which $a$ lies below $x$. When $c$ is narrowed to $e$, further positions can be represented. Neither retention of the entire original gap nor descent on a single unchanged condition follows from (*) alone.

NarrowChain checks preservation of heights and simultaneous refinement for monotone requirements. DenseSpine and MoveSpine check the code identities, rank comparisons, ordinary well-order, initiality, separation and maximum in §2. DenseFill and AboveSpine check the chosen range, the fixed labels, the density calculation and all implications of §3, culminating in AboveSpine.criteria. All 52 new declarations passed both repository checks. The ordinal applications of the simultaneous refinement argument use ordinary order comparison and the stated earlier results. These are necessary structural consequences and do not settle the unboxed implication.


## 5. Induction and unsettled comparisons

Keep RC on propositions and nodes and the common-refinement hypothesis of §3. Say $c$ settles persistent events if
$$
 \forall d\,[\Box(d\to\Box_g d)\to(\Diamond_c d\to\Box_c d)].
$$
This is equivalent to saying $c$ is an atom among the persistent conditions under $g$. Indeed intersect a proposed event with $c$ and use possibility of $c$.

**Theorem.** The following are equivalent.

* $c$ settles persistent events.
* At every node $x\in U_g$, ordinary induction for $R$ at $x$ implies condition 1 of §3.

Recall that 1 always implies induction at $x$. More precisely if induction holds and 1 fails, there exist $y,a\in U_g$ with $y=x$ or $R(y,x)$, such that
$$
   \Diamond_c(a<_g y),\qquad \neg R(a,y),\qquad
                \forall z\,[R(z,y)\to R(z,a)].
$$

Indeed by induction for $R$ starting at $x$, there is a first failure $y$ of 1 among the members of the forest at or below $x$ for this relation. To see this take as the induction predicate that if the argument is a member failing 1 then some such first failure is at it or strictly below it. If a member below fails, use its induction hypothesis and transitivity. Otherwise the argument itself is a first failure. For every label $z$ with $R(z,y)$, its code belongs to $D(y)$. For a member of $U_g$ this follows from 1 at that member, by substituting in the forced comparison on $c$. For an arbitrary label use $s(C_z^g)$, a member with the same code by the forced membership of $z$ throughout $c$. Now failure of 1 at $y$ supplies $a$ by (*). All $R$ predecessors of $y$ are therefore $R$ predecessors of $a$. In particular $R(a,y)$ is impossible by irreflexivity of $R$. This gives the display. The comparison $a<_g y$ itself is a persistent event. This proves one direction.

Conversely suppose $d$ is persistent, possible on $c$ and not forced on $c$. Take the endpoint $i$ of the empty branch and then the endpoint $y$ of the field
$$
                        B(z)=g\land d\land z=i .
$$
This is necessarily a branch by persistence, since $i$ necessarily has no predecessors. The node $y$ has **no** $R$ predecessor, since such a predecessor would imply $\Box_c d$. Thus it satisfies induction for $R$. Nevertheless $\Diamond_c(i<_g y)$ and $D(y)$ is empty. This gives (*) at $y$, so 1 fails there. This direction only uses the endpoint hypotheses and 1 implying 3.

MixedEdge and ConditionalCut have 12 lemmas covering both directions, the example and the sharper comparison statement. Both audits passed. Even when $c$ settles all old persistent events, this does not show that the whole relation $R$ is well-founded. Settlement quantifies over the propositions of the starting point. Applying it to new parameters that first occur at a later point would require an additional argument.
