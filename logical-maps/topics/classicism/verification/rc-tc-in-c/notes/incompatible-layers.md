# Decomposing an admitted field of old elements by incompatible truth values

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

Continue [natural-cuts](natural-cuts.md) in the pair $(N,B)$ of a hypothetical separation. All antichains here lie in the earlier truth algebra $A$ of propositions below $v$ and consist of pairwise disjoint **nonzero** elements. Disjointness means that their meet is necessarily false. A field of old elements means a predicate of $N$ whose current extension in $N$ lies inside $B$. It need not be given as a trace set.

## 1. Decomposition

Let $S$ be any such field on type $\alpha$. There are

* a trace field $T$ containing $S(N)$,
* a trace well-order $I$ of old regular predicates and a trace map $i:T\to I$,
* a trace function $b:T\to A\setminus\{0\}$, mapping every fibre of $i$ injectively onto an antichain,

such that **both functions restricted to $S(N)$ have admitted graphs in $N$**. In particular the well-ordered set of indices actually used on $S(N)$ is admitted there. This statement uses no well-order on $A$.

Flatten a name for $S$ to an old predicate $D$ with the same current extension in $N$. By [master-test](master-test.md) §2 take $p\in U$ such that $L_p(D)$ holds. Use for $T$ the trace field of old $x$ such that $p\land D(x)$ is nonzero. The test is a trace test by settlement of old boxed formulas. It includes every member of $S(N)$ because $p$ is true. Use the fixed total membership selector $K$ at $\alpha$.

For every nonempty trace subset $R$ of $T$ write $R^*$ for its unique regular representative, $Y_R=\lambda z.\,D(z)\land R^*(z)$, and put
$$
              b_R(x)=p\land Y_R(x)\land K(Y_R,x).
$$
This term is uniform in $R^*$ and $x$. Let $F(R)$ consist of the old $x$ for which $b_R(x)$ is nonzero. We have
$$
                    \varnothing\ne F(R)\subseteq R.                 \tag{1}
$$
Indeed choose $a\in R$. Some $p$-point satisfies $D(a)$, and $R^*(a)$ holds throughout $v$ by settlement. Thus some such point has a member of $Y_R$ selected by $K$. Apply the old test characterization of $L_p(D)$ to the old predicate $z\mapsto R^*(z)\land K(Y_R,z)$ to get an **old** $x$ with $b_R(x)$ nonzero. This implies $x\in T$ and $x\in R$ by settlement of the regular representative on old arguments. For different $x,y$ in $F(R)$ the values $b_R(x)$ and $b_R(y)$ are disjoint by uniqueness of selection and persistence of old inequalities throughout $v$. The graph of $F$ on trace sets is available by trace comprehension, since the nonzero test is trace definable.

Apply the ordinary Zermelo tower in the trace structure to the map on trace subsets $X\subseteq T$ adjoining $F(T\setminus X)$, fixing $T$ itself. For clarity the tower is the intersection of the families containing the empty set and closed under this operation and suprema of admitted subfamilies by union. For any tower point $X$ call it a pivot if $Y<X$ in the tower implies that the successor of $Y$ is at most $X$, using inclusion. At a pivot, every tower member is at most $X$ or at least its successor. To see this check closure of that dichotomy under successors and unions. Thus the successor of a pivot is a pivot, and the union of a family of pivots is a pivot, since any strictly smaller tower member fails to contain some pivot of the family and therefore is strictly below it. The empty point is a pivot, so all are. This gives linearity. For a nonempty admitted subfamily take the supremum of the strict lower bounds. If it were another strict lower bound its successor would still be one, impossible by (1). Hence it is the least member. The total union is fixed, so is $T$. Every element first enters at a successor, since at a first occurrence the union of all strictly earlier points still lacks the element and must have that first occurrence as successor.

Take for $I$ the regular representatives of the nonempty residuals $T\setminus X$ in tower order, and let $i(x)$ be the residual code at which $x$ first enters. Use $b(x)=b_R(x)$ at that residual. This gives the trace data. For admission of the index map on $S$, use [generic-ranks](generic-ranks.md) §3 on the regular representative of its trace graph. On each actual old input the row is the code $e(i(x))$, from which the regular predicate $i(x)$ is recovered by a term. This needs no trace assumption on the domain $S(N)$ of the restriction. The map $b$ is now calculated by the displayed term on the input and its recovered index. Thus it too has an admitted graph on $S$. Merely being a trace function into propositions would not have justified this last step. Read the ordering on the image of $i$ by its regular representative. It is an actual well-order there with the minimum property for all pair-definable tests, by [natural-cuts](natural-cuts.md) §4.

## 2. Consequences for choice

If a trace well-ordered subset of the nonzero conditions is dense below $p$, arrange that the indices separate all members of $T$. Indeed in (1) take the first condition below some $b_R(x)$ and choose the unique such $x$. This gives a trace choice function on all trace subsets of $T$ using the same $p$, hence a trace well-order on $T$. Its restriction to $S(N)$ is an admitted well-order by the regular graph and pair minimum argument.

More generally if **every admitted field of old propositions contained in a trace antichain has an admitted well-order in $N$**, then every admitted field of old elements at any type has one. For each actual index, the image of its fibre under $b$ is an admitted field of this kind, so pull that order back by the injection. To choose orders simultaneously use the membership selector at the type of binary relations on the input type on the formula requesting a well-order of that fibre, with the fixed graphs and the index as parameters. The index is one actual object per fibre. Take the ordered sum in the index order. Every admitted nonempty subset has a first occupied fibre and a first element there. This proves the claim, which in particular yields all transversals on such fields.

A sufficient hypothesis is a trace assignment of well-ordered indices to the positive elements of $A$ below $p$ with every antichain in any one index class trace finite. Indeed use regular predicate codes for those indices and partition an admitted antichain field by the assignment. The graph on old inputs is again admitted by regular decoding. Each fibre is included in a trace finite set, with its absolute finite representation from [natural-cuts](natural-cuts.md) §2, so is internally finite by restriction. The same ordered-sum argument works. For example a strictly positive finitely additive probability measure on $A$ in the trace suffices by grouping elements according to the least positive integer $n$ with measure at least $1/n$. At most $n$ disjoint conditions lie in one such group. No existence of such a measure is inferred.

## 3. New naturals

Suppose $\lambda=\omega$, in the notation of [natural-cuts](natural-cuts.md). Then the indices actually used by $S$ form a trace finite set by §5 there. If $S$ has no old finite coextension, there must be an admitted field $H$ in $N$ of old propositions contained in a single trace antichain with **no old finite coextension**.

In detail, suppose every one of the finitely indexed images had an old finite coextension. Each then has length in $D^0$ by [natural-cuts](natural-cuts.md) §2. In $N$ their lengths have a maximum, since the index field itself has old finite length and these lengths form an admitted function of the indices. That maximum is old, being attained at one index. The product of the index length and this bound is old by ordinary finite arithmetic on $D^0$, or by the old finite product and its absolute length. Using RC on each fibre to select a listing of that bounded length gives the bound on $S$ in $N$. Hence its length lies in $D^0$, contradicting §2 of that note. This argument needs no external induction through a possibly nonstandard finite set.

In particular some trace antichain must then fail to have a trace injection into the power set of **any** trace well-ordered field, by [natural-cuts](natural-cuts.md) §5. Under any of the sufficient hypotheses of §2 giving well-ordered indices with finite antichain parts, all admitted old fields have old finite coextensions in the case of new naturals.

These are restrictions on a possible countermodel. The failed equivalence is on an entire type of $N$. Its classes are allowed to contain new elements, and a field of old inputs covering the classes is not provided by the decomposition.
