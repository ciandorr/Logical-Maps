# A regular cardinal in the earlier structure

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

Start with the homogeneous diagram of a hypothetical separation, as in [homogeneous-diagram](homogeneous-diagram.md) and [earlier-elements](earlier-elements.md). Use its countable model $M$, earlier subalgebra $B$ with extensional trace structure, true guard $v$, old selectors and old failed equivalence on $\sigma$ working throughout $v$. Call members of $B$ old. The conclusions here hold without an assumption on well-ordered families of truths, bounds on empty fields, or a branch covering the old positions. They concern the **trace** structure, with its own admitted relations, and use external mathematics in passing between that structure and $M$.

## 1. Statement

In $M$ use the forest on $\sigma t$ with guard $v$, predecessor predicate $C_x$ and comparison $<$. Let
$$
\begin{aligned}
 W(x)&=v\land U_v(x)\land\Box_v\mathrm{WI}_v(C_x),\\
 G(x)&=v\land U_v(x)\land L_v(C_x),\\
 J(x)&=W(x)\land G(x).
\end{aligned}
$$
Here $\Box_v a=\Box(v\to a)$, $\Diamond_v a=\neg\Box_v\neg a$ and
$$
 \begin{aligned}
 \mathrm{WI}_v(A)&=\forall P\big((\forall a\in A\,\Box_v P(a))\to
                                   \Box_v\forall a\in A\,P(a)\big),\\
 d p &=\Box_v\Diamond_v p,\qquad Fp=d\Box_v p,\\
 L_v(A)&=\Box_v\forall P\big((\Box_v\forall a\in A\,F P(a))\to
                                          F(\forall a\in A\,P(a))\big).
 \end{aligned}
$$
These are the fields of [dense-uniformity](dense-uniformity.md) §7. Write $I,V,J_0$ for the old members of $G,W,J$, respectively. They are trace well-orders under the original comparison and $J_0$ is initial in both others. Put $\kappa=\mathrm{otp}(I)$ as in [trace-cardinal](trace-cardinal.md), and put $\mu=\mathrm{otp}(J_0)$.

**Theorem.** $\mu$ is an infinite regular initial ordinal in the trace. This holds even if the old $G$-members do not lie on any old branch. In particular if $J_0=I$ then $\kappa$ is regular. If $\mu<\kappa$ we obtain the description of the first divergence in §6.

More generally call an old predicate $S$ suitable here if it is supported on $v$ and
$$
  L_v(S)\quad\land\quad
  \Box_v\big(\mathrm{WI}_v(S)\land
                \forall a(Sa\to\Box_v Sa)\big).                     \tag{1}
$$
No trace function on the old members of such an $S$ can be cofinal in $J_0$. For any trace well-orderable field of old regular predicates, it is the old part of a suitable predicate exactly if its trace cardinality is less than $\mu$. On arbitrary old objects replace the objects by their regular singleton codes for this criterion. It measures a stronger requirement than having an old join alone.

## 2. Facts used about the earlier structure

The old algebra is closed under terms interpreted with the quantifiers of $M$. Old propositions satisfy the dichotomy $\Box_v\neg p\lor d p$. Hence every old persistent test is settled in value throughout $v$. This includes identity and also inequality on old arguments by persistence of identity. In particular the tests $G,W,J$ on old inputs and the old strict comparisons are settled on $v$. The fields $W,J$ are necessarily branches. The old part of $G$ is linearly ordered by dense comparison and settlement, and all three orders have trace induction by [dense-induction](dense-induction.md) §2 or the argument of [dense-uniformity](dense-uniformity.md) §5. Initiality follows from the inheritance laws for WI and $L$ along predecessor edges.

Two additional facts from [earlier-elements](earlier-elements.md) and [dense-uniformity](dense-uniformity.md) §5 are essential.

1. Every trace predicate has a unique old regular representative, where regularity means being identical to $x\mapsto v\land d(Px)$. This works for relations and their sections. In particular the row of the regular representative of a trace function at an old input $a$ in its domain is exactly the old predicate
$$
                      e(f(a))(z)=v\land d(z=f(a)).
$$
2. If an old predicate $S$ is supported on $v$ and persistent between active points, then $L_v(S)$ holds exactly when $S$ is the join, among old predicates under necessary inclusion, of the guarded singletons of its old members. In particular if an old formula $\phi(a)$ holds throughout $v$ for each old member $a$ then $\Box_v\forall a(Sa\to\phi(a))$. Apply the join property to the old predicate $\phi$.

The second assertion is an old-parameter test. It differs from the WI test in (1), which at every active point quantifies over its own predicates.

## 3. A union lemma internal to C

For this lemma use the conjunction (1) alone, without the support clause, and write $B_v(S)$ for that conjunction. Let $S$ be an index field and $T_i$ a term family of fields. Then
$$
 B_v(S)\land\Box_v\forall i\in S\,B_v(T_i)
   \quad\Longrightarrow\quad B_v(\lambda z.\exists i\in S\, T_i z).   \tag{2}
$$
Call the union $Z$. At any active point its membership persists by persistence on the index field and then on the chosen row. If $P$ holds necessarily on $v$ at each current member of $Z$, then at each current $i\in S$ the test $\mathrm{WI}_v(T_i)$ gives $\Box_v R(i)$, where $R(i)=\forall z\in T_i\,P(z)$. Apply $\mathrm{WI}_v(S)$ to $R$ to obtain the WI conclusion for $Z$. Finally suppose $\Box_v\forall z\in Z\,F P(z)$. At each active point, for each $i\in S$, its persisting membership gives $\Box_v\forall z\in T_i\,F P(z)$. Apply $L_v(T_i)$ to get $F R(i)$. Thus $\Box_v\forall i\in S\,F R(i)$. Apply $L_v(S)$ to $R$ and use monotonicity of $F$ to get $F(\forall z\in Z\,P(z))$. This works at all active points.

Three other closure facts are useful.

* The empty predicate satisfies (1), and adjoining a guarded singleton preserves (1). For the $L$ assertion use preservation of conjunction by $F$.
* Term images preserve (1), by testing on the composite with the term.
* Restriction of $S$ to $S\land T$ preserves (1) if each $S$-member's $T$-status persists, positively and negatively, between active points. For WI use $T\to P$ on $S$. For $L$ use the unrestricted subset result of [dense-uniformity](dense-uniformity.md) §1. For an old suitable $S$ and the regular representative of a trace subset this persistence requirement holds. It is true throughout $v$ for each old $S$-member by settlement, then extends to all members by the join in §2.

## 4. The cofinality argument

For each $y$ write $C^+_y(z)=(z<y)\lor(v\land z=y)$. At active points, $J(y)$ says exactly that $y$ is a forest member with $B_v(C_y)$. This uses automatic persistence of strict edges. Consequently $B_v(C^+_y)$ holds there as well. The endpoint of the necessarily empty branch is an old member of $J$, and for old $y\in J$ the endpoint of the branch $C^+_y$ is an old strictly greater member. Thus $J_0$ is nonempty without a last element.

Now let $S$ be suitable and let $f$ be a trace map from its old part to $J_0$. Write $R$ for the old regular representative of the graph. Define the term
$$
                   T_a(z)=\exists y\,(W(y)\land R(a,y)\land C_y^+(z)).
$$
For each old member $a$ of $S$ there is the **entity identity**
$$
                               T_a=C^+_{f(a)}.                      \tag{3}
$$
Indeed the row is $e(f(a))$, while $f(a)$ stays in $W$ throughout $v$. No different member of $W$ can satisfy this row. The strict comparison of two distinct members of a branch persists and prevents them from becoming equal. At inactive points both predicates in (3) are empty.

The statement $\exists y(J(y)\land T_a=C^+_y)$ holds throughout $v$ at each old member. By §2 it holds at **every** member of $S$ throughout $v$. This is the crucial quantifier change for new inputs. In particular the row premise of (2) holds. The term
$$
                 Z(z)=v\land\exists a\,(S(a)\land T_a(z))
$$
now satisfies (1). The support conjunct is redundant given support of $S$. It is necessarily a branch, since each contributing row is initial and contained in the single branch $J$, and membership in $Z$ persists. Its old endpoint $b=s_v(Z)$ has $C_b=Z$ as entities and hence belongs to $J_0$. For each old $a\in S$ equation (3) gives $f(a)<b$. Thus every such map has a strict bound in $J_0$.

This applies to any proper initial segment of $J_0$. Use $S=C_y$ for its first omitted label $y$, which lies in $J_0$. By comparison of trace well-orders this proves regularity, including the initial ordinal assertion. This argument bounds maps by an endpoint **in the intersection**. Merely producing an old join of the singletons of $J_0$ would not suffice, since such a join is possible when $\mu<\kappa$.

## 5. The size test

Suppose $A$ is a trace field of old regular predicates with trace cardinality strictly below $\mu$ and trace well-orderable. For nonempty $A$ choose a trace surjection $f$ from a proper segment of $J_0$ onto $A$. Its input field has a suitable representative. For every old input $a$ the row $e(f(a))$ of its regular graph representative determines $f(a)$ by an actual term. Use [generic-ranks](generic-ranks.md) §3, which decodes $e(Y)$ to the regularization of $Y$. Thus on old inputs the term image is exactly $A$. Take the ordinary term image of the suitable input predicate in $M$. It remains suitable by §3. There are no extra old outputs, since for an old $b\notin A$ the inequality of the output with $b$ is settled on each old input, so the join rule transfers it to all inputs. Empty fields are immediate.

Conversely if $A$ is trace well-orderable of cardinality at least $\mu$, and is the old part of a suitable field, an initial segment of its order maps onto $J_0$. Extend the trace map by a default value on the remainder. This contradicts §4. The argument for regular singleton codes follows from the trace injection $a\mapsto e(a)$ by settlement of identities. No arbitrary trace choice of a representative for each code is needed.

## 6. The first possible divergence

Suppose $\mu<\kappa$, and let $y$ be the first old $G$-member outside $W$. Then $C_y$ is the old singleton join of $J_0$, since it has just these old members and passes $L_v$. In particular
$$
 C_y\sqsubseteq J,\qquad \Box_v\neg W(y),\qquad
 \Box_v\forall x\,(J(x)\to F(x<y)).                               \tag{4}
$$
Here $\sqsubseteq$ is necessary inclusion. The first assertion follows by testing with $J$ and the second by settlement. For the third, use dense comparison on $G$ at every active point. At a comparison $y=x$ or $y<x$, the persisting membership of $x$ in $W$ would put $y$ in $W$ by initiality. This leaves $x<y$.

There are two possibilities.

* $C_y=J$. Then $L_v(J)$ holds. By Overlap.equivalent in [dense-uniformity](dense-uniformity.md) §7, $L_v(W)$ holds and $W=J$ as entities. Thus $y$ is the endpoint of $W$.
* $C_y\ne J$. This inequality holds throughout $v$ by settlement. By (4), $L_v(J)$ would give $F(J\subseteq C_y)$ and hence an active point with necessary inclusion, contradicting the inequality there. Thus $L_v(J)$ fails. After any active point there is a further active point with some member of $W$ outside $C_y$, since otherwise $J\sqsubseteq C_y$ there. If $V$ has a member outside $J_0$ then such a member of $W$ exists at every active point already, by settlement of $W$ and of the comparison with $y$ on that old argument.

At any such point let $x$ be the first $W$-member outside $C_y$. Its current predecessors are all in $C_y$. As $x\in W$, WI at $C_x$ and persistence of $C_y$ give $C_x\sqsubseteq C_y$. By inheritance of $L$ this puts $x$ in $J$. Conversely every current predecessor of $y$ lies in $J$ by (4) and precedes $x$ by comparability and transitivity. Thus $C_x,C_y$ have identical current extensions and $\mathrm{WI}_v(C_y)$ fails there. If it passed, the two predicates would be the same join of their current singletons, yielding $x=y$ by forest extensionality, impossible. At this point $F(x<y)$ holds by (4), so at further points the boundary can move. Once $x<y$ holds, any new first omission in $W$ must lie strictly above that transported $x$. In particular one cannot replace necessary agreement of the cuts by current coextension here.

## 7. Checks and limits

BothTests, SharedCut, SharedDomain and SharedGap contain 47 verified theorems with both audits passed. They check the two-test union, term images, settled restrictions, decoding in $W$, strict bound and elementary properties of the overlap, and the moving boundary and uniformity obstruction in §6. The use of the earlier structure, old substitution through the join rule, and the ordinal and trace cardinal conclusions are mathematical arguments with the interpretation cited above.

The regularity conclusion is for $\mu$ in the earlier structure. It imposes no external well-foundedness. No strict inequality between $\mu$ and $\kappa$ is asserted. An earlier structure with just the stated order properties has not been shown impossible.


## 8. Bounded elementary embeddings at the regular cardinal

One can choose the homogeneous diagram so that the positive rational maps on the trace are elementary with **bounded image on $J_0$**, and there is a single external sequence of old labels of $J_0$ arranged as below. This strengthens the bounded-image conclusion on $V$ alone. It is an external argument using the homogeneous diagram reduction.

First require bounded jumps for $W$ in choosing the path before applying indiscernibles. At any active point take the endpoint $z=s_v(W)$. It is impossible that $\Box_v\mathrm{WI}_v(W)$ there, since otherwise the cut identity would give $W(z)$ and $z<z$. Pass to an active successor where WI fails and then use a failed test to obtain a further active point with a member $b$ of $W$ failing that test. Every transported original $W$-member satisfies it, and by WI of its cut every member below it satisfies it there too. Thus $b$ is strictly above all the transported original members. Such jumps persist under further active steps, so the construction in [homogeneous-diagram](homogeneous-diagram.md) §§2–7 works with this order. In particular $M$ has $b_0\in W$ strictly above $j_d[W(M)]$ for every positive rational $d$.

For any of the persistent old fields here, in particular $W$ and $J$, every old member comes by a positive shift from a member of the same field in $M$. Indeed write the old argument as the transport of an element at index $s<0$, represented using indices at most $s$. A membership statement at index $0$ for its transport holds also at an intermediate index $s<t<0$ by order indiscernibility. Translate that representative at $t$ back to index $0$ and apply $j_{-t}$. The same argument works for any term-defined persistent field with the fixed parameters. In particular every old member of $W$ lies below $b_0$.

There is $x\in W(M)$ with
$$
        \forall a\in J_0\ (a<x),\qquad
        \forall d\in\mathbb Q_{>0}\ (j_d(x)\in J_0).                \tag{5}
$$
If $V=J_0$, take $b_0$. Otherwise let $w$ be the first old $W$-member outside $G$. The trace defines $w$ with the fixed parameters, so every $j_d$ fixes $w$. The old predecessors of $w$ are exactly $J_0$. The old predicate $C_w$ fails $L_v$. By the old join characterization, there is an old predicate $P$ containing each old predecessor throughout $v$ but failing necessary inclusion of $C_w$. The latter failure is the negation of an old boxed assertion and hence holds throughout $v$. At the point of $M$, some $x<w$ fails $\Box_v P(x)$, by WI of $C_w$. Take the first such $x$ in that cut. For every old $a<w$, $\Box_v P(a)$ and also $\Box_v\forall b<a\,P(b)$ by the old join at $a\in J_0$. Thus $a<x$. Every $j_d(x)$ belongs to $V$ and precedes $j_d(w)=w$, proving (5).

Put $u_d=j_d(x)$. For every $d>0$, $j_d$ carries $J_0$ strictly below $u_d$ because these edge comparisons persist. In particular $u_e<u_d$ when $e>d>0$, by composition. This external increasing order of labels is cofinal toward $d=0$. For any $a\in J_0$ write $a=j_e(t)$ with $t\in J(M)$ by the intermediate-index argument. Then $j_{e/2}(t)\in J_0$ by persistence and $a<u_{e/2}$ by the bound.

The bounded images are nested elementary substructures of the trace with union the trace. For the union on each sort, represent $a\in B$ as $j_e(t)$ and factor the shift through $j_{e/2}(t)\in B$. Thus, for example, for any trace function $h:J_0\to J_0$ one has $h(u_e)<u_d$ for all sufficiently small positive $e$ and $0<d<e$. Indeed $h$ is in the image of $j_d$ on the trace for all sufficiently small $d$, as is $u_e$ whenever $d<e$. The unique value in that substructure is the actual trace value by elementarity. This boundedness does not make the substructures, their cuts or the sequence into trace sets. In particular the external order of the $u_d$ itself has no least member, so its range cannot be an admitted subset of this internal regular ordinal.
