# A symmetry obstruction using normalizers and actual truth

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

This extends [stabilizers](stabilizers.md) to a different class of permutation presentations. The argument is external, using choice in the parent mathematics. Its hypotheses require genuine symmetries of the evaluation point. No assertion is made about forcing symmetries that move that point.

## 1. Statement

Let $G$ act by automorphisms on the entities of a model of C at its designated point, including current truth and the term operations. Let a system of open subgroups be closed under conjugation, finite intersection and passage to larger subgroups. Assume stabilizers of entities are open. Assume every external table of the types used below with open stabilizer has a name, meaning an entity with that **current extension**. There is no requirement that the name be fixed by the stabilizer of its table.

Suppose some fixed type $Z$ has the following property. For every open subgroup $U$ there are an open $V\le U$ and a $z\in Z$ such that
$$
                            G_z\le N_G(V).                           \tag{1}
$$
The right side is the normalizer of $V$. The type must be fixed before $U$ is given. The condition holds for an open normal subgroup basis, using any inhabited type. It also holds if one can code supports themselves by elements of one type as in [stabilizers](stabilizers.md) §1. Other examples are given in §4 below.

**Theorem.** Under (1), unboxed RC at all types implies that for every type $Y$ there is an open subgroup fixing $Y$ pointwise. In particular every external well-order of $Y$ is admitted, and TC holds.

The point of (1) is that a type coding the normalizers can be available even if one cannot code the supports. There is no need for closedness of the subgroups in their action on the individuals. For one output sort $Y$ we use only membership selectors on $Y$ and on binary relations on $Y$.

## 2. Two tables on one input sort

Fix $Y$. Put $L=Y\to Y\to t$ and take actual membership selectors $K_Y,K_L$ by RC. Work in the open subgroup $G_0$ fixing these two entities. Only their truth at the evaluation point is needed. Take input tuples $x=(z,R)$ of the fixed types
$$
                              Z,\quad t\to t\to t .
$$
Here $R$ will later code an ordinary order on some propositions. Let $H_x$ be the subgroup of $G_0$ fixing $x$. Use a tuple of separate arguments in the tables, so no equivariant selection of tuple codes is needed.

At every $x$ such that $H_x$ acts nontrivially on $Y$, choose one nonsingleton orbit $O_x$ of that action. Make this assignment $G_0$-equivariant by choosing once per $G_0$-orbit of inputs and transporting. This is well-defined since $H_x$ preserves each of its own orbits setwise. Where the action is trivial use the empty field.

The first table has row $O_x$ at input $x$. The second has as row all entities of type $L$ whose current tables are external well-orders with field exactly $O_x$, using a reflexive order on the field with no extra pairs. This table too is $G_0$-invariant. Its row may for now be empty, and external well-foundedness does not have to be definable internally. By the hypothesis on tables choose names $P$ and $Q$ for the two tables.

Choose $V,z$ by (1) for
$$
                        U=G_0\cap G_P\cap G_Q.
$$
Take the field of propositions fixed by $V$ and give it an external well-order with that field on the diagonal. Its table is fixed by $V$ and therefore has a name $R$. Fix $x=(z,R)$ and put $H=H_x$. Because $H$ preserves that actual well-order, it fixes every $V$-fixed proposition individually. Also $H\le N_G(V)$, and $H\cap V$ is normal in $H$.

## 3. Why these two rows suffice

Suppose $O=O_x$ is nonempty. The actual selector at $Y$ applied to the entity $P(x,-)$ picks an element $a\in O$. Every member of $H\cap V$ fixes $P,x,K_Y$, hence fixes $a$ by uniqueness. Since this subgroup is normal in $H$ and $O$ is a transitive $H$-set, it fixes **all of $O$**. It is open. Consequently any external well-order of $O$ is an admitted table, since this subgroup fixes that table. In particular the actual row $Q(x,-)$ is now known to be nonempty.

Take any $h\in H$. The proposition
$$
              q_h=\forall z'\,\forall R'\,\forall l\,
                   (Q(z',R',l)\leftrightarrow(hQ)(z',R',l))
$$
is true since the second table was $G_0$-invariant. Each member of $V$ fixes $Q$ and $hQ$, the latter because $h$ normalizes $V$. Thus $q_h$ is one of the propositions fixed by $V$. In particular $h q_h=q_h$ by the choice of $R$.

Now put $A(l)=q_h\land Q(x,l)$ by abstraction. This entity is fixed by $h$. Indeed $h$ fixes $x$ and $q_h$, and the defining formula of $q_h$ gives necessary agreement of these two masked predicates on **all** inputs, by the logical rule applied to the universally valid conditional. Intensionality yields $A=hA$. This calculation does not necessitate the contingent truth of $q_h$. Since that proposition is true here, $A$ has the same current extension as the nonempty row just considered. Hence $K_L$ applied to $A$ selects an actual external well-order of $O$ fixed by $h$. The permutation $h$ on $O$ is an automorphism of that well-order, so fixes every member. This works for each $h\in H$, even though the selected order may depend on $h$.

This contradicts $O$ being a nonsingleton orbit. Therefore $H$ fixes all of $Y$, and is open. This proves the theorem.

## 4. Examples and limits

Suppose the open subgroups have a basis of subgroups $V$ each normal in some subgroup $W$ which is open and closed for pointwise convergence on a single fixed sort $B$ of the action. The construction on lists in [stabilizers](stabilizers.md) §2 yields a fixed type $Z$ with an element whose stabilizer lies in $W$. For clarity, use the type of binary relations on names for finite linearly ordered lists in $B$, giving the lists an external comparison by a well-order of their $W$-orbits. Ignore non-list names by omitting them from the diagonal. This table is $W$-invariant. Any automorphism fixing its name preserves each $W$-orbit of lists. By the closedness assumption it belongs to $W$. Lists of distinct members suffice, since repetitions can be reinserted. Thus (1) holds. This case includes a basis of intersections of open normal subgroups with open closed subgroups on one sort. One may use any fixed finite list of sorts when the lists and their comparisons are uniformly coded.

In particular a construction using independent abelian translations and arbitrary open supports cannot work if all open tables are represented and the translations are genuine automorphisms. The test uses the current action on propositions essentially. It does not assume the name of an invariant table is invariant. If membership selectors exist in a restricted model with such a symmetry group and no open subgroup fixing $Y$, the proof instead indicates specific tables which cannot all be present. These include the equivariant orbit and order tests, the well-order of the fixed propositions, and external orders on orbits fixed pointwise by an open subgroup. Without the assumption on available tables none is supplied merely by the ordinary abstraction rule.


## 5. Improvement to commensurators

In fact the theorem holds under the weaker condition
$$
       \text{for every open }U\text{ there are an open }V\le U
                  \text{ and }z\in Z\text{ with }G_z\le
                  \operatorname{Comm}_G(V).                        \tag{2}
$$
Here $h$ commensurates $V$ when $V\cap hVh^{-1}$ has finite index in both groups. In particular the theorem excludes a group with an open basis of commensurated subgroups, using any inhabited type $Z$. The indices are finite in the parent universe.

Use the additional membership selector $K_t$ at the proposition type. Require $G_0$ to fix it too. For any $g\in G_0$ and $a$ of either type $Y$ or $t$, a finite orbit of $a$ under the cyclic subgroup generated by $g$ must be a singleton. Indeed form the actual predicate term given by the finite disjunction of the equality tests for the individual members of the orbit. Every permutation of this disjunction gives the same entity by necessary logical equivalence and Intensionality. Thus $g$ fixes the entity and the selector picks a $g$-fixed point from the orbit. In a cyclic orbit containing a fixed point every point is that fixed point. In particular any finite orbit under any subgroup of $G_0$ is a singleton.

Use the very same two tables and the same input construction with (2). Put $B=H\cap V$. For each $h\in H$, $B\cap hBh^{-1}=H\cap V\cap hVh^{-1}$ has finite index in $B$, by the injection of the cosets into the cosets of $V\cap hVh^{-1}$ in $V$. The selected $a\in O$ is fixed by $B$. Hence $ha$ is fixed by $B\cap hBh^{-1}$ and has finite $B$-orbit. This forces $ha$ to be fixed by $B$ by the preceding paragraph. As $h$ ranges over $H$ we get all of $O$, proving the open pointwise stabilizer needed for the second table.

The truth $q_h$ in §3 is fixed by $V\cap hVh^{-1}$ since this subgroup fixes both names. Its orbit under $V$ is finite, hence it too is fixed by $V$, using $K_t$. As before the input order of the $V$-fixed propositions ensures $h q_h=q_h$, and the masked selection gives a well-order of $O$ fixed by $h$. This proves the theorem under (2).

More generally the calculation only needs that each element of $V$ has a positive power in $hVh^{-1}$ for each $h\in G_z$. For $u\in B$ this gives a positive power in $B\cap hBh^{-1}$ since $B\le H$ and $h\in H$. Thus each $u$ has a finite cyclic orbit on $ha$, and the analogous assertion for $u\in V$ holds on $q_h$. These are exactly the two places where finite index was used. For example an open subgroup $V$ with the property that some positive power of each group element belongs to $V$ satisfies the requirement without any normality, although if such subgroups form a basis then fixing each sort is already immediate from the cyclic argument on that sort.
