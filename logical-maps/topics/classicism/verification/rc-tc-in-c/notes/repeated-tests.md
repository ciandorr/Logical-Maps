# Reproducing a test at every stage

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

Work at the evaluation point of C with unboxed RC. Write $p\le u$ for $\Box(p\to u)$ and $\Box_p b$ for $\Box(p\to b)$. At a true $g$ define
$$
 I_g(\tau)=\{M^{\tau t}:\Box\forall z(Mz\to g),\ \forall z\,\neg Mz\}.
$$
The second clause is current. $\mathrm{TC}[I]$ means every equivalence with singleton classes off $I$ has a transversal. For an equivalence $E$ on $\sigma$, say a field is covered if a single partial $E$-transversal meets every class touching the field. Its representatives may be outside the field. Other fields are positive.

## 1. Statement

Let $T$ be positive. Let $A$ with strict part $q$ be a prewellorder of codes. Call two codes equal in position when they have the same strict predecessors in $A$. Assume all the following.

1. For each position, the strictly earlier positions admit a well-orderable family of representatives in $A$.
2. The image of every admitted partial single-valued graph from $I_g(\sigma)$ to $A$ has a strict upper bound in $A$.
3. $\mathrm{TC}[I_g(t\sigma t)]$ holds, using $t\sigma t$ for the type $t\to\sigma\to t$.

Let $P(M,x)$ be *any* admitted relation on $I_g(\sigma)$ and $T$. Then there are fields $U_i\subseteq T$ indexed by $i\in A$ and a positive field $D\subseteq T$ such that

* The $U_i$ agree in current extension at equal positions. No $E$-class touches two different positions.
* Each $U_i$ is covered, and so is the union of all earlier fields at each position.
* For every $x\in D$, every $M\in I_g(\sigma)$ with $P(M,x)$ and **every** $i\in A$, there is $y\in U_i$ with $P(M,y)$.

In fact $D$ consists of the points of $T$ whose classes did not occur strictly before a single threshold $b\in A$. Thus $U_i\subseteq D$ from $b$ on, and the **exact same** tests $M$ are attained at all these positions. The same tests are also attained in every earlier field, which may realize additional ones.

**Application to the length order.** Suppose there is a failed equivalence on $\sigma$, no well-orderable family of truths without a common true refinement, and $\mathrm{TC}[I_g(t\sigma t)]$. Then one may take $A$ to have the positions $\Omega$ of **all** internal well-order lengths. For condition 1 use restrictions of a single code. For condition 2, $I_g(\sigma)$ embeds in the paired field of condition 3 by EmptyPairs.join with a blank second component. A cofinal graph on it would admit representatives for equal image length by pulling back to this paired field. The resulting well-ordered set of representatives with cofinal image contradicts [no-long-order](no-long-order.md) §§1–2 and [false-regions](false-regions.md) §§2–3. This use of a well-ordered image requires only the indicated transversal. In this application each $U_i$ is moreover bounded for $\Omega$, by the coding in §2 and boundedness of the paired field. The same holds for the union through any fixed position by the union rule for boundedness.

## 2. Construction at a general $P$

Fix the selector $K$ at $\sigma$. For a trial table $H_j$ put
$$
 X_i(x)=T(x)\land g\land
   \neg\exists j\in A\,\exists y\,(q(j,i)\land H_j(y)\land E(y,x)).
$$
Take as new row the following field of $x$.

* $X_i(x)$ holds.
* There are $M\in I_g(\sigma)$ and $Y$ necessarily supported on $g$, with $Y$ coextensive now with $X_i$, such that $x$ is an instance of $\lambda y.(Yy\land P(M,y))$ selected on that request by $K$.

This rule respects current agreement of all earlier rows. Such agreement implies coextension of $X_i$, and the *same* $M,Y$ qualify in the two calculations. Thus CurrentRec.solve supplies $U$. Codes in the same position give the same field by the same argument, using exactly the same earlier rows. The first clause gives separation of $E$-classes across positions. For any test passed by a member of $X_i$ the request with $Y=X_i$ is instantiated, so the row contains a member passing that test.

Fix a code $i$. For a witness $Y,M$ in the second clause, $Z=X_i\mathbin{\Delta}Y$ lies in $I_g(\sigma)$. Here $\Delta$ is pointwise exclusive or. The identity $X_i\mathbin{\Delta}Z=Y$ holds as entities by Intensionality. Encode $Z,M$ in one predicate on labels of type $t\sigma t$ using the two tags in [ranked-blocks](ranked-blocks.md) §4. This gives a member of $I_g(t\sigma t)$, from which both original entities are recovered by terms. Given the pair code, use $X_i$ to reconstruct $Y$ and apply $K$ to the indicated request, retaining only instances. This is a partial single-valued graph covering all of $U_i$ in its image. Pulling $E$ back along the graph gives coverage of $U_i$ by condition 3. On earlier rows take representatives of the positions by condition 1, choose partial transversals by RC, then use the first one hitting each class. Thus the earlier classes together are covered. Removing all those classes from $T$ leaves $X_i$ positive for every $i$.

For each $M$, the set of positions $i$ at which some member of $X_i$ passes $P(M,-)$ is initial, since $X_i$ decreases. For each $M$ where some position is missing choose any missing code by RC. Condition 2 gives a single $b\in A$ strictly above all these codes. Any $M$ occurring at $X_b$ must occur at every $X_i$ by initiality. By the use of $K$ with $Y=X_i$ it also occurs in every $U_i$. Set $D=X_b$. This proves the assertion. Nothing here requires all classes to be reached by some row.

## 3. Matching individual labels with prescribed truths

Let $G(x,p)$ be any admitted relation assigning at least one true proposition to each $x\in T$. Write $d$ for the proposition that there are two distinct elements of $\sigma$, true by positivity. There are $D,U_i$ as above with the following property. For each $x\in D$, true $p$ with $G(x,p)$, and each $i\in A$ put
$$
 V_i(p)=\{y\in U_i:\exists r\,(G(y,r)\land r\land\Box_g(p\leftrightarrow r))\},
 \qquad h=g\land p\land d .
$$
Then
$$
 \forall c\;[(\neg c\land c\le h)\to
           \exists y\in V_i(p)\ \Box_c(y=x)].
 \tag{1}
$$
The matching proposition is identical to the original one after masking both with $g$. The value of $p$ can still be chosen after $D,U$ are obtained among all the original true outputs. If $G$ always supplies $\top$, simply using the test $\Box\forall z(Mz\to x=z)$ yields (1) with $h=g$ and $V_i=U_i$.

To prove the general form, use the test
$$
 P(M,x)=\exists p\,[G(x,p)\land p\land
  \Box_g(p\leftrightarrow\neg\forall z\,Mz)\land
  \Box_p\forall z(Mz\to x=z)].
$$
Given $c$ in (1), use $M(z)=(g\land\neg p)\lor(c\land x=z)$. This predicate is empty now and supported on $g$. Under $g$ it is universal exactly when $p$ fails. Indeed, if $p$ holds and $M$ is universal, $M(x)$ implies $c$, where $d$ holds and universality of a singleton is impossible. Thus $P(M,x)$. From $P(M,y)$ with witness $r$, the two universal tests give $\Box_g(p\leftrightarrow r)$. At $c$, $r$ and $M(x)$ hold, whence $y=x$. This proves (1).

## 4. Consequences

Fix $x\in D$. Its $E$-class meets at most one position. At every position $i$ missing this class and every allowed $p$ as above, the propositions
$$
                    h\land y\ne x,\qquad y\in V_i(p),
 \tag{2}
$$
are a basis for **all** truths. Take $c=h\land\neg u$ for any truth $u$ and use (1). Even if $x$ meets one position, the assertion holds at all strictly higher ones. Conversely, for a fixed position the $x$ in $D$ whose classes miss it form a positive field by coverage of the one row.

The basis remains a basis upon restricting $V_i(p)$ by $\Box_{c_0}(y=x)$ for any one false $c_0\le h$. In (1) replace $c$ by $c\lor c_0$. Moreover, no single true guard can preserve membership of all these restricted $y$ in $U_i$. Otherwise intersect that guard with $\neg U_i(x)$ and $h$. This is true, so by failure of Vicinity has a possible false subevent. Use (1) on that subevent together with $c_0$. At the subevent $x=y$ would both belong and fail to belong to $U_i$. In particular a family of membership truths here has no common refinement.

In the application to $\Omega$, given any well-order $J$ and any false $c_0\le h$, we may choose $y_j$ for all $j\in J$ in distinct $E$-classes all different from that of $x$, with $\Box_{c_0}(y_j=x)$ and the prescribed agreement of truths. Use a block of positions above the possible exceptional position, with a code for the sum of a sufficiently long initial part and $J$. RC on $\sigma$ supplies the witnesses from (1). They all lie in a single bounded union of rows through one position. One can equally require a separate false $c_j\le h$ at each $j$ by taking that request at its position. This conclusion concerns arbitrarily long lists and does not give one list through the whole position order.

## 5. Verification

[Sweep.lean](../lean/Sweep.lean) checks the recursion, occurrence, disjointness, coding, coverage and the positive remainder. [Plateau.lean](../lean/Plateau.lean) checks stabilization and the combined result for an arbitrary test. [SharedMasks.lean](../lean/SharedMasks.lean) checks (1), the matching output, the basis (2), the exceptional-position bound and positivity after one row is omitted. The 27 lemmas passed both audits. The applications of ordinal comparison, the extra restriction by $c_0$ and the well-ordered lists in §4 are mathematical arguments.

This shows why a fixed initial part of the construction can have a rich supply of labels yet fail to support induction after transport. The truth assigned in advance by $G$ is protected. Membership in the **newly constructed** $U_i$ is not so protected, as the last argument shows. The assumption on the empty predicates is extra. If it fails, the smaller problem of that failure remains.
