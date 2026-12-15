# A cardinal bound for all well-orders on sets with joins

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

Use the homogeneous diagram, its earlier subalgebra and the trace interpretation from [earlier-elements](earlier-elements.md). This continues [dense-uniformity](dense-uniformity.md) §§5,8,10. Assume throughout the reduction from unboxed RC at all types together with one failed TC instance. The construction has supplied a fixed true guard $v$, old selectors, and the failed equivalence with its selector holding throughout $v$.

## 1. Result

Let $I$ be the trace well-order of the old nodes $y$ of $G_v$, with its forest order $<$. A set $A$ in the trace is in $\mathcal I$ when the guarded singletons of its members have a least upper bound among old predicates under necessary inclusion in $M$. Write $A\in\mathcal I^*$ when the regular singleton codes
$$
         e(a)=\lambda x.\,v\land\Box_v\Diamond_v(x=a)
$$
of its members form a set in $\mathcal I$. Both definitions are at each fixed type. In the trace, $e$ is injective. The two ideals, the closure of the first under term images, and that of the second under all trace graph images are proved in [dense-uniformity](dense-uniformity.md) §10.

**Theorem.** Every trace well-order on any $A\in\mathcal I^*$ is order-isomorphic in the trace structure to a proper initial segment of $I$. Conversely every such proper segment belongs to $\mathcal I$. In particular

* $I\notin\mathcal I^*$. Even the guarded singletons of its regular singleton codes have no join among old predicates.
* $I$ has initial ordinal length internally, with no covering-branch hypothesis. No trace set admitting an injection of $I$ can belong to $\mathcal I^*$. There is also no trace surjection from any set in $\mathcal I^*$ onto $I$.
* For trace well-orderable sets, membership in $\mathcal I^*$ is equivalent to having cardinality strictly below that of $I$. All assertions about injections, well-orderability and comparisons use admitted graphs in the trace interpretation.

No regularity conclusion is included here. The argument allows an unbounded trace image of smaller size which misses intervals.

## 2. Transferring an arbitrary well-founded relation

Suppose $A\in\mathcal I$, with old witness $S$. By [dense-uniformity](dense-uniformity.md) §5 it is supported on $v$, persists on $v$, has trace $A$ and passes $L_v$. For a trace relation $R$ on $A$ use the old regular representative $R^*$ of its graph and set
$$
             r(b,a)=S(b)\land S(a)\land R^*(b,a).
$$
This old relation has persistent edges supported on $v$. Its row $r(-,a)$ for old $a\in A$ is a join of the guarded singletons of the old $R$-predecessors of $a$. Indeed it is necessarily a subset of $S$, so passes $L_v$, and has precisely that old trace.

Suppose $R$ is well-founded in the trace, in the sense of induction. Then $r$ is modally accessible on the entire type at all points accessible from $M$. First prove accessibility for each old $a\in A$ in $M$, by **trace** induction. The induction predicate $A_r(a)$ is a boxed formula on old parameters, so gives an admitted trace predicate. Assume $A_r(b)$ holds for all old $b$ with $R(b,a)$. Since this persists, the old predicate $A_r$ bounds the guarded singleton of each such $b$. By the row join just proved,
$$
                     \Box\forall b\,(r(b,a)\to A_r(b)).
$$
Modal progressivity of $A_r$ gives the induction step. Now use the join for $S$ to obtain $\Box\forall a(S(a)\to A_r(a))$. Every lower endpoint is in $S$ so progressivity applies at every point to every argument.

If $R$ is a strict linear order, then $r$ is a strict linear order on $S$ necessarily. Any old tuple from $A$ has its identities and $R^*$ comparisons settled, so each of the order laws holds for that tuple throughout $v$. For an old formula $\phi$ with this property, use leastness for $S$ to replace the last coordinate by a universal quantifier over $S$, then repeat. More explicitly, fix the preceding old coordinates, and use $\phi$ in its last coordinate as an upper bound of their guarded singletons for the remaining coordinate. For the next step use $\forall x(Sx\to\phi)$ in the same way. The field is empty off $v$. This argument also transfers graphs of functions between sets with joins. For totality of such a graph, first use the specific old output on each old input to witness existence throughout the active region, then use leastness on the inputs. It does not assert totality of an arbitrary lifted graph into a set lacking a join with its exact old trace.

## 3. Exact ranks and the endpoint

Let $R$ be any trace well-order on $A\in\mathcal I$. The field $S$ and order $r$ of §2 are a persistent, actively supported legal linear order as in [universal-forest](universal-forest.md) §1, item 3. Write $\sigma$ for the type at which the separation occurs. Use the forest with raw base $\sigma t$ throughout. That construction gives old terms $h$ and $u$ for the rank map and its endpoint. At each active point
$$
 \begin{split}
       &h:S\longrightarrow C_u \text{ is an order isomorphism},\\
       &C_{h(a)}=\{h(b):r(b,a)\}\qquad(a\in S).
 \end{split}
$$
Here $C_u(x)$ abbreviates $x<u$. In particular the equation
$$
               C_u=\lambda y.\,\exists a(Sa\land h(a)=y)
$$
is an identity by Intensionality, since both sides vanish off $v$.

The term-image join rule makes $C_u$ the join of the guarded singletons of the old $h(a)$ for $a\in A$. For completeness, given an old upper bound $P$ for that family, use $a\mapsto P(h(a))$ as upper bound in the leastness clause for $S$ and apply the displayed identity. There are no extra old members of $C_u$. If an old $y$ is distinct from each such $h(a)$ then those inequalities persist on $v$ by settlement, and the predicate $\lambda z.z\ne y$ is another upper bound. Since $C_u$ is supported on $v$ and persistent, it passes $L_v$ by the join characterization. Thus $u$ belongs to $I$, and $h$ on $A$ realizes the isomorphism to its entire proper initial segment. The graph is admitted by the trace translation for terms. This proves the assertion including the case $A=\varnothing$.

For $A\in\mathcal I^*$ transport its trace order to $e[A]$ by the injection $e$ and use the result for $\mathcal I$. Conversely $C_y$ gives the required join for the segment at each $y\in I$, by definition of $G_v$. Each trace proper initial segment is of this form by the least point of the complement. A trace well-order cannot embed strictly increasingly in a proper initial segment of itself, by induction. In particular the theorem rules out $I\in\mathcal I^*$. The remaining consequences in §1 follow by closure under subsets and trace graph images. For the cardinality formulation, two admitted well-orders can be compared by the union of the isomorphisms of initial segments. Agreement follows by induction, and unmatched elements on both sides would allow an extension at the first missing pair. No choice of a well-order on an arbitrary set was required.

## 4. Further closure

The ideal $\mathcal I$ is closed under products represented by the terms $[a,b]=\lambda x\,y.(a=x\land b=y)$. If $S,T$ give the joins for $A,B$ then take the ordinary image of $S,T$ under pairing. For each old $a\in A$, use leastness for $T$ to check an upper bound $P$ on $P([a,-])$, then use leastness for $S$ with $\forall b(Tb\to P([-,b]))$. This proves the join property, including both empty cases. Consequently $\mathcal I^*$ is closed under trace products by using the injection into the product of the two code sets.

More generally, suppose $A\in\mathcal I$ with join $S$, $B$ is a trace relation on $A\times X$, and the old row joins $J_a$ of its sections exist and are given by a **single term** $J(a,-)$. Then the union of the sections belongs to $\mathcal I$. Apply the mapping property to $\lambda x.\exists a(Sa\land J(a,x))$, obtaining the join of the old rows. An upper bound for the guarded singletons of their combined trace bounds each old row by leastness, hence their join. If $X=I$ and the sections are segments cofinal in $I$, this is impossible. The gap in deducing regularity from it is that the operation giving the code of a section on old inputs by a single term gives its regularization. There is no proof that this regularization passes $L_v$.


## 5. Verification boundary

[CutBound.lean](../lean/CutBound.lean) proves the transfer of the uniformity test to term images, the induction law for legal orders, legality of the compression and the rank bound of §3 in its internal form. The latter gives the endpoint in $G_v$ whenever the source field passes $L_v$. It also proves exact coverage of the target cut, strict increase and injectivity. Its 12 theorems passed both repository checks. The representation of the trace structure, use of induction on old elements and cardinal conclusions are mathematical arguments.
