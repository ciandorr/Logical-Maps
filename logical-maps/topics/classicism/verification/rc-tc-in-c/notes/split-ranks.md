# Separation ranks on the array

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

Here a distance is used to mean a rank with the maximum form of the triangle inequality. No assertion of distinctness at rank zero is intended.

## 1. Increasing approximations

Let $E$ be the actual equivalence on $Y$, $Q(x,y)$ the proposition that their $E$-rows agree in extension, and $F_b(x,y)$ the proposition $\Box(b\to Q(x,y))$. Use an admitted well-ordered basis $(B,<)$ of truths under refinement, with the following additional property,
$$
  \forall i\in B\ \exists q\,
   (q\land\forall b\in B\ (b\le i\to\Box(q\to b))).              \tag{1}
$$
Here $\le$ denotes the given order with equality. One example is a decreasing coinitial chain. Another is any basis listed in type $\omega$ in the internal sense. To check the second example, existence of a true common refinement holds for the first finite part by taking the first truth, and extends by taking conjunction with the next truth. This is a single admitted induction predicate and makes no claims of preservation of the enumeration. More generally use (1) as stated, with no monotonicity requirement on individual basis members.

For $i\in B$ form the union of the $F_b$ for $b\le i$ in $B$. Write $L_i(x,y)$ if every admitted predicate containing $x$ and closed under this union contains $y$. These are increasing equivalences refining $E$. Indeed the union is symmetric, and for a closed $P$ the predicate $P(z)\to P(x)$ is closed too, giving symmetry of $L_i$. Transitivity follows by applying the same closed predicate twice. The current $E$-class of $x$ is closed since $F_b$ refines $E$ for true $b$. Also,
$$
       L_i\ \subseteq\ F_q
$$
for **every** witness $q$ of (1) at $i$. This follows by using the predicate $F_q(x,-)$, closed by transitivity and necessary implications. No lists of paths are required. Each $F_q$ is an equivalence even when $q$ is false, since $Q$ is necessarily an equivalence.

Define $\rho(x,y)$ for each pair of equivalent elements as the least $i$ with $L_i(x,y)$. The truth $Q(x,y)$ admits a refining basis member, so the rank exists. It is symmetric, and
$$
         \rho(x,z)\ \le\ \max(\rho(x,y),\rho(y,z))
$$
for points in one class. Use monotonicity and transitivity at the larger index. The construction is an ordinary definable graph. In the decreasing case $L_i=F_i$ in extension. In the general case the bound gives transversals for the coarser relation $F_q$ by RC, using identity of requests. It does not by itself give transversals for $L_i$.

## 2. Consequence for a split

Assume RC and suppose $D$ fails protection as in [elementary-splits](elementary-splits.md), and $M$ contains the data of §1. Take the array with Skolem hull $N$ over $M$ and class $C$. At each split with left and right hulls $N_L,N_R$, take arbitrary $x\in N_L\cap C$, $y\in N_R\cap C$. For each true $p\in N_L$ and true $q\in N_R$,
$$
            \Diamond(p\land q\land\neg Q(x,y)).
$$
Indeed conjoin on each side the comparison to a leaf there and the equivalence law. A split of the two leaves still separates these points. For any $i\in B$ in either hull there is a witness of (1) in the same hull, by elementarity. Thus $L_i(x,y)$ fails by the inclusion in §1. This proves
$$
             i<\rho(x,y)\qquad(i\in B\cap(N_L\cup N_R)).           \tag{2}
$$

Take any other such pair $u,v$. The two ranks $\rho(x,u)$ and $\rho(y,v)$ belong to the respective hulls, so are below **both** crossing ranks. By applying the triangle inequality in both directions,
$$
                     \rho(x,y)=\rho(u,v).                         \tag{3}
$$
In particular the split defines one index of $B$ intrinsically, even allowing the full range of definable operations on each side. This value need not be definable from either side by itself. With a decreasing basis the rank itself is false at any split arrow preserving the two internal comparisons and equivalence law. For (1) alone, each current witness $q$ bounding the segment at the crossing rank is false there. This follows from necessary implication, even though the parameter for the rank generally belongs to neither hull.

## 3. Many cofinal ranks

Write $b(P,k,d)$ for the rank of the split at level $k$, higher digits $P$ and digit $d$ on the right. The value increases strictly in $d$. Both endpoints for the earlier split are in the left hull of the later one, so use (2). A split strictly inside a single child at level $k$ with digit $\le d$ likewise has rank less than $b(P,k,d)$ by (2).

In particular,
$$
                  b_k=b(0,k,1)\qquad (k\in\mathbb Z)
$$
is strictly increasing and cofinal in $B^N$. For any element of $B^N$, a finite tuple of indices suffices to generate it over $M$. For all sufficiently large $k$ all digits on this tuple at and above $k$ are zero, so it is in the left hull. This applies to entire definable calculations on the original tuple, with the **same** bound. In the other direction, for every $k$ the index $b_k$ strictly exceeds the entire $B$-part of the hull of the zero leaf. Variations of the digits below $k$ and variations of the left endpoints at $k$ do not affect $b_k$.

For a more precise comparison set $N_k$ to be the hull over $M$ of all leaves having digits zero above $k$. Then $b_k\in N_k$ and
$$
       B\cap N_{k-1}\ <\ b_k\ <\ b_{k+1}.
$$
The order shift of all levels with no change in digits fixes the zero leaf and sends $N_k$ to $N_{k+1}$ and $b_k$ to $b_{k+1}$. The sequence of $b_k$ is order indiscernible over the whole hull of the zero leaf. Represent each $b_k$ using the zero leaf and the leaf supported at $k$ with digit one. The lists of weak orders from [elementary-splits](elementary-splits.md) §4 now agree on every two increasing tuples, with the zero leaf also present. This argument works with every parameter from the indicated hull by definability.

One can replace the integers by any external linear order $J$ in the construction of the array by the same finite satisfiability proof. For an order with no last point the ranks are again cofinal and give $B^N$ the external cofinality of $J$. This needs no assumption that the languages be countable beyond the hypotheses of the earlier result. Use a hull of size at most $|J|+\aleph_0$ for countable $M$. In particular this construction prescribes external cofinality while retaining the splitting phenomena. External descending sequences in $B^N$ do not contradict internal well-ordering.

## 4. Verification

[GuardDistance.lean](../lean/GuardDistance.lean) checks the equivalence calculus, bounding, existence and uniqueness of the rank, the triangle inequality, strict comparison at a split, and the equality used in (3). The grid and hull deductions are external. Without (1) the increasing equivalences and the ranks still exist, but this proof of (2) does not work.
