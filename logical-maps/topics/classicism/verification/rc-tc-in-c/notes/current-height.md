# Current initial segments with a first missing join

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

This note combines two reductions. The first narrows the case in which the truths have no well-ordered basis. The second applies to any failure of TC under RC, including cases with a basis. All quantification in the constructions is internal. The order lengths and cardinal comparisons mentioned here are those of admitted well-orders and admitted graphs.

## 1. The residual requests suffice

Use $p\le q$ for $\Box(p\to q)$ and BWO for the basis condition of [protected-classes](protected-classes.md). Take a well-ordered list $A$ of true propositions without repetitions in which no earlier member refines a later one. Put
$$
 M_A(q)=q\land\forall p\,(A(p)\to\neg\Box(p\to q)).
$$
Let $\mathcal D$ consist of the inhabited predicates which are **identical** to some such $M_A$. The field of $A$ and its order can vary over all admitted presentations on $t$ with the indicated actual properties.

With RC at $t$, if BWO fails then no partial transversal for coextension at $tt$ meets all the classes represented in $\mathcal D$. This narrows the earlier obstruction involving arbitrary downsets.

Suppose $T$ is such a partial transversal. Use $F(X,p)$ to say $Xp$ and for some $Y$ in $T$ coextensive with $X$, the fixed membership selector at $t$ applied to $Y$ selects $p$. The relation is functional even across all coextensive inputs and is unchanged in extension by replacing the input by any coextensive one. It supplies a value on every member of $\mathcal D$. Its value may be undefined elsewhere.

Run the comparison of attempts from §2 of [protected-classes](protected-classes.md) with this $F$. For matching predecessors, both outputs already exist by the attempt conditions, so comparison uses only the uniqueness property. For the union and appending steps, the old choices still qualify by invariance. The only totality needed is on the request for appending a new point after the entire union. The union is itself a well-ordered list of truths with no earlier member refining a later one. Its missed predicate, if inhabited, belongs to $\mathcal D$ as an entity. Therefore the same argument gives BWO. In particular this restriction does not presuppose a representative for an arbitrary downset.

## 2. Joins of singleton predicates

Fix any guard $g$, not necessarily true here. Write $\Box_g P=\Box(g\to P)$, and $Y\le Z$ for $\Box\forall x(Yx\to Zx)$. For a current field $A$ on a type $\iota$, let $J_g(A,S)$ say
$$
 \forall a\in A\,\Box_g S(a),\qquad
 \forall P\,[(\forall a\in A\,\Box_g P(a))\to S\le P].
 \tag{1}
$$
This makes $S$ exactly the join under necessary inclusion of the singletons $\lambda x.(g\land a=x)$ for **currently** listed $a$. Write $I_A(g)$ for existence. The witness is unique by Intensionality, supported on $g$, and its members persist at active points. Indeed $P(x)=\Box_g S(x)$ is another upper bound by 4, so $S\le P$. If $g$ is true, $S$ also satisfies weak inextensibility
$$
  \mathrm{WI}_g(S):\quad
  \forall P[(\forall a\in S\,\Box_g P(a))\to\Box_g\forall a(S(a)\to P(a))].
$$
Use $A\subseteq S$ here. Conversely, if $A$ is necessarily supported on $g$, its members persist at active points, and it has $\mathrm{WI}_g(A)$ now, then $J_g(A,A)$.

In general $S$ could have additional members here. Every such $x$ satisfies
$$
     \forall r\,(r\to\exists a\in A\,\Diamond(g\land r\land a=x)).
$$
Otherwise $\lambda z.\neg(r\land z=x)$ would be an upper bound omitting $x$.

**Mapping property.** Let $F(i,y)$ be a relation whose rows on all current $A$-members are necessarily supported on $g$. Given $J_g(A,S)$, the predicate
$$
                   Y(y)=\exists i\,(S(i)\land F(i,y))
$$
is the join of the $F(a,-)$ for $a\in A$. Each such row is below $Y$. Given any upper bound $P$ of the rows, apply (1) to $i\mapsto\forall y(F(i,y)\to P(y))$. This establishes $Y\le P$. The rows are terms, and there is no assumption here that a row of a functional relation stays functional. Applying this result to the identity family on the ordinary partial-transversal tower recovers a missing singleton join from the earlier missing ambient join of that tower.

A second consequence is that if $\Box_g L(a,b)$ for all current $a,b\in A$, then $\Box\forall a,b\,(S(a)\land S(b)\to L(a,b))$. Use (1) first on the rows $L(a,-)$ and then on $a\mapsto\forall b(S(b)\to L(a,b))$.

**Conditions where the join exists.** For fixed $A$, the propositions satisfying $I_A$ form a Boolean ideal under necessary implication. The empty predicate works on $\bot$. If $p\le g$ trim the witness to $p\land S(-)$. To check leastness on $p$, use $p\to P(-)$ as the test for the join on $g$. The union of two witnesses works on the disjunction of their guards, because any upper bound for that disjunction is an upper bound for both. These statements even hold for presently false guards. They need no assumption on moving from the part of one guard to the part of the other.


## 3. A canonical well-order at the original point

Return to a true $g$, a type $\sigma$, a relation $E$ and a membership selector $K$ such that
$$
   \Box_g(\mathrm{Selector}(K)\land\mathrm{Equiv}(E)\land\neg\mathrm{TCFor}(E)).
 \tag{2}
$$
In the hypothesized separation, we can take the conjunction inside the parentheses for $g$, and can use any stronger true guard. Only the indicated RC instance is needed here.

Use the forest $U_g$ of [universal-forest](universal-forest.md), with base type $\alpha=\sigma t$ for the raw orders. The construction of the forest and its laws also work on arbitrary base types $\alpha$ before the use of (2) for endpoints. Write $x<y$ for the forest relation and $C_a(x)$ for $x<a$. The forest order is transitive, irreflexive and has linearly ordered predecessor sets. All its edges imply $g$, persist at active points, and satisfy modal induction. Members persist. Two members with identical predecessor predicates as entities are equal. Every necessarily initial chain with members supported on $g$ and persistent between active points has a representing endpoint at the indicated type under (2).

Consider the predicate
$$
                    H_g(a)= U_g(a)\land\mathrm{WI}_g(C_a).
$$
In contrast with the stable height of [universal-height](universal-height.md), the weak inextensibility test is performed **only now**. This does not assert its continued validity after transport. No persistence of $H_g$ is required in what follows.

**Theorem.** $H_g$ is an actual initial chain, internally well-ordered. At the indicated type, it satisfies
$$
    \forall a\in H_g\ J_g(C_a,C_a),\qquad
                    \neg I_{H_g}(g).
 \tag{3}
$$
Thus each proper initial segment has a singleton join, and the whole list lacks one at this very point. The guarded singletons of distinct members are necessarily disjoint since strict comparisons persist at active points.

Here are the details.

1. The predecessor sets are persistent between active points, so $J_g(C_a,C_a)$ for $a\in H_g$ by §2. For $b<a$, weak inextensibility of $C_a$ implies that of $C_b$. Apply the former to $y\mapsto(y<b\to P(y))$. For each predecessor of $a$ that is not below $b$, equality or the opposite strict comparison persists at active points, so the implication is automatic there. Thus $H_g$ is initial.
2. Members with the same **current** predecessors are equal. Their predecessor predicates both represent the same singleton join. Use uniqueness and the forest extensionality theorem.
3. By ordinary induction on the forest, nested for the two arguments, any $a,b\in H_g$ are comparable or equal. If they were incomparable, each $x<a$ would be comparable with $b$ by induction. Equality with $b$ or being above $b$ would contradict incomparability, so $x<b$. Reverse the two roles and use step 2. The ordinary induction follows from modal induction as in §1 of [universal-forest](universal-forest.md). Thus the initial chain is well-ordered.
4. Suppose $J_g(H_g,S)$. Necessarily the members of $S$ are forest members, by (1) and persistence of forest membership. They are comparable by the two-variable calculation in §2 applied to equality-or-comparison, since any current comparison persists at active points. Necessarily $S$ is initial too. For each $a\in H_g$, every current predecessor is in $H_g$ and necessarily in $S$ on $g$. Apply $\mathrm{WI}_g(C_a)$ to $S$, then (1) to the test $a\mapsto\forall b\,(b<a\to S(b))$.
5. In this case no extra members appear in $S$ here. If $S(x)$ and $x\notin H_g$, every $y\in H_g$ lies strictly below $x$, by comparability in $S$ and initiality of $H_g$. Thus $C_x$ is a necessary upper bound on $g$ and $S\le C_x$, contradicting $S(x)$.
6. By the endpoint result there is $z\in U_g$ with $C_z=S$ as entities. But $S$ has weak inextensibility now by §2. Thus $H_g(z)$, forcing $S(z)$, contradicting irreflexivity. This proves (3).

The order has no last member. Otherwise the predecessor join at its last member together with the guarded singleton of that member would give the whole join. The empty list also has a join. The current order is therefore a nonempty limit order. A current initial chain of the forest supports ordinary dependent choice under local RC using the original forest relation as the accessible ambient relation, by the earlier modal recursion arguments. This supplies a choice sequence through the length of $H_g$ and does not give a join of its terms.

## 4. What can be bounded

If $I_D(g)$, a term-defined map $f$ on the current members of $D$ with values in $H_g$ has bounded image in $H_g$. Indeed, if for every $x\in H_g$ there were $i\in D$ with $x<f(i)$, take $S$ with $J_g(D,S)$ and form
$$
                 Y(x)=\exists i\,(S(i)\land x<f(i)).
$$
This gives the missing singleton join for $H_g$. For any upper bound $P$ of its singletons, the predecessor joins for each $f(i)$ give $C_{f(i)}\le P$ by initiality. Apply the mapping property of §2. The other half of (1) follows by persistence of each strict comparison. This applies in particular to maps on any proper segment of $H_g$. As the order has no last member, the bound can be made strict.

The word “term” includes arbitrary admitted functions of the appropriate type. A graph selecting one node at the current point can have a row that changes its output later. The displayed construction would then recompute the output inside the new row, so its use for such graphs needs a further argument.


## 5. Comparison under stronger conditions

Write $h_0(g)$ for the order type of $H_g$ at base type $\sigma t$ under (2). Take $p$ true with $p\le g$. We have
$$
       h_0(g)\le h_0(p),\qquad
       I_{H_g}(p)\ \Longrightarrow\ h_0(g)<h_0(p).
 \tag{4}
$$
The target order in either statement can be built using another type supporting the analogue of (2) on $p$. In particular taking $p=g$ and comparing in both directions gives independence of the admissible base type.

Here is the construction. Keep the old forest as the source and replace its relation by $r(x,y)=p\land x<y$. This relation is necessarily transitive with linear cuts, and persists between $p$-points. It has modal induction since it is a subrelation of a necessarily accessible relation. If $S$ is necessarily a chain for $r$ with each member supported on $p$ and persistent between $p$-points, and $\mathrm{WI}_p(S)$ holds now, there is a node $z\in H_p$ with predecessor order isomorphic here to $S$.

Indeed use the compression of [universal-forest](universal-forest.md) §4 with $r,S$ for the input order and field. It uses modal recursion to assign mutually distinct nonempty selected rows to the members of $S$ at every $p$-point, by failure of TC at the target type. Mask each row by $S$ and use the universal predicate of the target type for an additional top. This produces a legal order $s$ at the target base type with edges from each represented element to the top and all strict comparisons between represented elements. Its rank in the target forest gives $z$ at the top and a term $f(x)$ for the other nodes. Necessarily
$$
       y<_{p}z\quad\leftrightarrow\quad \exists x\,(S(x)\land f(x)=y).
$$
At the current point the map preserves strict comparisons and is therefore injective on $S$. The necessary equation transfers $\mathrm{WI}_p(S)$ to the predecessors of $z$, by testing a predicate $P$ there with the predicate $x\mapsto P(f(x))$ on $S$. This gives $z\in H_p$. Persistence of $H_p$ itself has not been used.

For each old $a\in H_g$ apply this construction to $S(x)=p\land x<a$. This has $\mathrm{WI}_p$ now by narrowing the test at $a$, using $x\mapsto(p\to P(x))$. Thus every proper initial segment of $H_g$ occurs as a proper initial segment of $H_p$. Ordinary internal comparison of well-orders gives the weak inequality in (4).

If $J_p(H_g,S)$ holds, apply the same construction to this $S$. At $p$-points membership persists, and $S$ is necessarily a chain for $r$ by the two-variable calculation with comparisons that persist from $g$ to $p$. It has $\mathrm{WI}_p$ now. Here $S$ has exactly the current members of $H_g$ by the argument of step 5 in §3 with $\Box_p$ in place of $\Box_g$. The old comparisons continue to hold at $p$-points, which is all that argument needs. Hence the entire $H_g$ is represented at a node in $H_p$, proving the strict inequality. No reverse implication from strict growth to restoration of the original singleton join is claimed.


## 6. An obstruction for increasing cofinal graphs

Consider an index order $(D,r)$ with $I_D(g)$ and with current membership and comparisons persisting at $g$-points. A proper segment of $H_g$ with its actual predecessor relation has all these properties. Let $J(i,y)$ be a graph assigning each $i\in D$ one $y_i\in H_g$ here. Suppose it is increasing, and cofinal in the strict sense that each $x\in H_g$ is below some $y_i$. Let
$$
   F_i(x)=\exists y\,(J(i,y)\land x<y),\qquad
   M=\forall i,j\in D\,(r(i,j)\to F_i\subseteq F_j).
$$
The assertion $M$ is true. For a true $p\le g$ say $p$ preserves output $i$ if
$$
                \Box_p\forall z\,(J(i,z)\leftrightarrow z=y_i).
$$
This uses the **original** output as the parameter inside the box.

Suppose $\Box_p M$ and that, above every $i\in D$, some $j\in D$ has its output preserved by $p$. Then $I_{H_g}(p)$ holds. To see this, let $J_p(D,S)$ be given by narrowing its witness on $g$. Define
$$
              Z(x)=p\land\exists i\,(S(i)\land F_i(x)).
$$
The following argument works for any terms $F_i$ with these two bounds.

* For each $x\in H_g$ some current $j\in D$ satisfies $\Box_p F_j(x)$. Choose $i$ with $x<y_i$ and then a higher $j$ with preserved output. The comparison $x<y_j$ holds now and persists on $p$, so this works.
* For each current $i\in D$ there is some original $y\in H_g$ with $\Box_p(F_i\subseteq C_y)$. Again choose a higher $j$ with preserved output. Membership and comparisons persist on $p$, so $\Box_p M$ gives this bound with $y=y_j$.

The first bound gives $\Box_p Z(x)$ for every current $x\in H_g$. For leastness let $P$ be any upper bound on $p$. For each $i$ use the second bound and $\mathrm{WI}_p(C_y)$, inherited from its original $\mathrm{WI}_g$, to get $\Box_p(F_i\subseteq P)$. Apply (1) on $D$ to $i\mapsto(F_i\subseteq P)$. This proves $Z\le P$ and hence (4) forces strict growth. If all the outputs are preserved, monotonicity is unnecessary, since the two bounds can be proved directly with $i$ itself.

**A consequence when the length is constant.** Suppose now that $h_0(p)=h_0(g)$ for every true $p\le g$. Take $(D,r)$ as above, well-ordered without a last element. For every true proposition $b$ there is a first index $d(b)\in D$ such that
$$
  \forall j\in D\,\left(r(d(b),j)\to
     \neg\Box_b\forall z\,(J(j,z)\leftrightarrow z=y_j)\right).
 \tag{5}
$$
Indeed use $p=b\land g\land M$ in the preceding result. Strict increase is impossible, so above some index no output is preserved by $p$, and therefore none is preserved by $b$. Choose the first such index for $b$. This defines a single admitted functional graph.

For $b'\le b$ true, $d(b')\ge d(b)$ because preservation on $b$ implies preservation on $b'$. Moreover every basis of truths, whether well-orderable or not, is sent cofinally into $D$. Given $i$, take $j>i$ and a basis member refining the actual truth $\forall z\,(J(j,z)\leftrightarrow z=y_j)$. This forces $d(b)\ge j$. This proves the cofinality claim about a single graph, with no assertion of joint possible change of all outputs in (5).

For instance, if $h_0(g)$ is singular in the sense of admitting such an increasing cofinal graph on a strictly shorter well-order, one can put that order on a proper segment by ordinary comparison. With the constant length hypothesis, every well-ordered basis must then have length at least the cofinality of that shorter order, and hence at least the cofinality of $h_0(g)$. This last statement uses only composition and comparison of internal well-orders. Nothing here gives regularity for arbitrary graphs.

## 7. Proof checks and remaining gap

[Residual.lean](../lean/Residual.lean) checks the restricted Zermelo argument. [AtomicJoin.lean](../lean/AtomicJoin.lean) and [JoinDomain.lean](../lean/JoinDomain.lean) check (1), persistence and transfer, the test for possible additional members, the ordinary tower obstruction, Boolean restriction and pasting. [CurrentHeight.lean](../lean/CurrentHeight.lean) proves the well-order and failure of the join at the starting point, with the final contradiction in `impossible`. [CurrentRegular.lean](../lean/CurrentRegular.lean), [Contract.lean](../lean/Contract.lean) and [Segments.lean](../lean/Segments.lean) prove boundedness for terms, the representation on smaller conditions, and the exact initial segment statements used in (4). [Eventual.lean](../lean/Eventual.lean) and [TailRank.lean](../lean/TailRank.lean) check the two bounds, the increasing graph implication, the failure past a cutoff, and the monotone cofinal assignment on bases. The order-type formulations use the ordinary comparison argument for well-orders in addition to these checked statements.

The argument provides necessary conditions for a separation. Neither failure of a singleton join nor the alternatives for strengthening a guard have been eliminated. None of these arguments uses a boxed RC premise.


## 8. Branches above the current order

The order on branches is necessary inclusion. At the type and guard of (2) a cover means a branch $B$ containing every current member of $H_g$. It can have extra members. A cover is equivalent in existence to a node of $U_g$ whose current predecessors are exactly $H_g$. Indeed if a cover has any extra members, choose the first extra member $x$ of $B$. Its predecessors form a branch below $B$ with the required current extension. To see the necessary inclusion, $x$ persists in $B$ and the branch is initial at every active point. Every current member of $H_g$ must precede $x$ by initiality and comparability, and all predecessors are in $H_g$ by the minimality of $x$. If there are no extras, take the endpoint of $B$ itself.

**No cover is minimal.** For any upper bound $P$ for the singletons of $H_g$ on $g$, put
$$
 T_{P,B}(x)=B(x)\land\Box_g(P(x)\land\forall y\,(y<x\to P(y))).
$$
This is a branch. Persistence follows by 4, initiality by persistence of edges and transitivity, and comparability by inclusion in $B$. It still covers $H_g$, by the upper bound condition and $\mathrm{WI}_g(C_x)$ at each $x\in H_g$. Also $T_{P,B}\le P$ by support on $g$. If $B$ admitted no strictly smaller cover, it would be below every such $P$, giving the forbidden join. So there is a strictly smaller cover, which may then be reduced to one with exactly the current extension of $H_g$.

In particular if a cover exists there are distinct nodes with precisely the same current predecessors $H_g$. Their predecessor predicates differ at some active point. Intersections of two covers are covers, so below any two there is a third strictly below both with that same current extension. In this case RC at the branch type and dependent choice along the Frege numbers give descending sequences of such coextensive predicates. No simultaneous realization of several strict differences is asserted. In the absence of any cover, the first loss theorem of [universal-forest](universal-forest.md) §5 applies to $T=H_g$, a stem at every point. It gives a first $x\in H_g$ failing $\Box_g H_g(x)$, with the same current predecessors as the endpoint of the persistent interior of $H_g$.

**Exact ordinary tower.** Take the domain of branches and the step
$$
 f(B)(x)=B(x)\lor (g\land x=s(B))
$$
where $s$ is the endpoint term. Take the least family closed under this step and under existing least upper bounds of represented subfamilies in the branch domain, as in [persistent-chain](persistent-chain.md). At the current active point the stages are exactly the predicates $C_x$ for $x\in H_g$, as entities. In fact the stages are exactly the branches satisfying $\mathrm{WI}_g$ now.

The successor preserves branchhood since $C_{s(B)}=B$, and preserves the current test $\mathrm{WI}_g$ by testing $B$ and the one new point separately. Suppose $S$ is a least upper bound among branches of a family of branches $Q$ with $\mathrm{WI}_g$ here. If $P$ satisfies $\Box_g P(x)$ at every current member of $S$, each $Q$ has $Q\le P$ by weak inextensibility and $Q\le S$. Then $Q\le T_{P,S}$ since each $Q$ is initial and its members persist. Leastness gives $S\le T_{P,S}\le P$. Thus the current test passes to the least upper bound, and hence to every stage.

Conversely a branch satisfying the current test is $C_x$ at its endpoint $x\in H_g$. By ordinary induction on $H_g$, $C_x$ belongs to the tower. It is the least upper bound of all $f(C_y)$ with $y<x$. The upper bound follows from transitivity and persistence of the comparison. For leastness, any upper bound contains all those $y$ necessarily on $g$, so the predecessor join at $x$ applies. Thus each such cut is a stage. The correspondence preserves and reflects strict comparison, by the persistence of strict comparisons and the current difference at the earlier endpoint.

[BranchJoin.lean](../lean/BranchJoin.lean) and [BranchTower.lean](../lean/BranchTower.lean) check the cover reduction, strict reduction to an exact cover and the two descriptions of the ordinary tower, including the treatment of limits. The deductions about directedness and choice sequences use the earlier general results.


## 9. Reading the old nodes under a restriction

The guard $p$ is true and $p\le g$. Let the old forest have base $\alpha=\sigma t$. Form a new forest for $p$ with base the **entire type of old nodes** $\operatorname{Tree}(\alpha)$. Define a term $R_p(x)$ taking a node to the rank of $x$ in this new forest for the raw relation $r_p(y,x)=p\land y<_g x$. Legality is exactly the subrelation argument in §5. At every $p$-point,
$$
            z<_p R_p(x)\quad\leftrightarrow\quad
            \exists y\,(y<_g x\land R_p(y)=z).
 \tag{6}
$$
At each such point this map preserves strict comparisons, and it is injective on every chain, including predecessor chains. At the starting point it sends $H_g$ into the current order for $p$, by transferring the narrowed $\mathrm{WI}$ test at each old member through (6). Its image there is initial by (6) and the initiality of $H_g$.

The enlarged base type does not change $h_0(p)$. One inequality follows from the same initial embedding with $g=p$. For the reverse inequality use §5, from the enlarged base back to the original one, on each proper segment with no guard change. This uses (2) only at the original base. In particular there is no need for an independently chosen selector at a new type to work on the same guard.

Consequently $h_0(p)>h_0(g)$ is equivalent to the existence of a $c$ in the new current order for $p$ such that
$$
       \forall z\ (z<_p c\ \leftrightarrow\
                  \exists x\in H_g\ [R_p(x)=z]).
 \tag{7}
$$
Take the first omitted element if the image is proper. The map in (7) is fixed before the comparison.

**Pulling a join back.** Let $A$ be a current field, $F$ a term and $B$ a steady predicate with $\mathrm{WI}_p(B)$, whose current extension is exactly the image of $A$ under $F$. Suppose $D$ satisfies
$$
  \forall x\in A\,\Box_p D(x),\qquad
             \Box_p(F\text{ is injective on }D).
$$
Then $J_p(A,S)$ where $S(x)=p\land D(x)\land B(F(x))$. Each current $x\in A$ has $\Box_p S(x)$ by steadiness. For $P$ an upper bound, apply the weak inextensibility of $B$ to
$$
              z\mapsto\forall y\,(D(y)\land F(y)=z\to P(y)).
$$
For each current $z\in B$ use an original $x\in A$ mapping to $z$. Its $D$-membership and $P$-membership both persist to $p$, so injectivity gives the test at that $z$. This yields $S\le P$. The argument places no persistence requirement on all of $D$.

**A converse to (4) with a cover.** Suppose there is a $D$ containing all current $H_g$-members necessarily on $p$, and a chain in the old forest necessarily on $p$. Then strict growth of height implies $I_{H_g}(p)$. Apply the preceding result to (7) with $F=R_p$ and $B=C_c^p$. The injection requirement is automatic on a chain. In particular if there is a branch cover as in §8, then for every true $p\le g$,
$$
                  I_{H_g}(p)\quad\longleftrightarrow\quad h_0(p)>h_0(g).
 \tag{8}
$$
The reverse direction in (8) uses the branch for $D$. The forward direction is (4). More generally existence of a join already supplies a chain as in this argument by the two-variable test of §2, with comparisons persisting after narrowing. Thus strict growth and the existence of such a chain together exactly characterize the join even when there is no branch cover.

An immediate example is that if there is a branch cover and true $p,q\le g$ have $\Box_g(p\lor q)$, then
$$
                    h_0(g)=\min(h_0(p),h_0(q)).
 \tag{9}
$$
Otherwise the two joins given by (8) would paste to the forbidden join on $g$.


## 10. Two conditions with no return after failure

Here we prove (9) without assuming a branch cover. The replacement hypotheses are
$$
        \Box_g(\neg p\to\Box_g\neg p),\qquad
        \Box_g(\neg q\to\Box_g\neg q).
 \tag{10}
$$
As before, $p,q\le g$ are true and $\Box_g(p\lor q)$. Define $x\sim_p y$ by equality of $R_p$-values, and similarly for $q$. These are identities of entities and hence persist. The next three steps are all valid throughout the active region where their hypotheses hold.

1. At any point with both $p$ and $q$, one cannot have
$$
                  a<_g x,\qquad a\sim_p b,\qquad b\sim_q x .
 \tag{11}
$$
Use ordinary induction on $x$. Match $a$ below $x$ using (6) at $q$, obtaining $z<_g b$ with $z\sim_q a$. Match $z$ below $b$ using (6) at $p$ to get $r<_g a$ with $r\sim_p z$. This gives (11) at $a$, contrary to induction. The same argument interchanges $p,q$. Two consequences will be useful. If $a,b$ are predecessors of the same node, $a\sim_p y$ and $b\sim_q y$, they coincide by comparability and (11). Also if $x\sim_p y$ and $R_q x,R_q y$ precede the same node in the new forest, then $x\sim_q y$. A strict comparison $R_q x<_q R_q y$ would give $b<_g y$ with $b\sim_q x$ and $x\sim_p y$, contradicting the interchanged (11). The reverse comparison is excluded in the same way.
2. Define
$$
           L(x,y)=(p\to x\sim_p y)\land(q\to x\sim_q y).
$$
At an active point $L(x,y)$ persists to all further active points, by (10) and NI. Also $L(x,y)$ allows matching the present predecessors of $x$ to those of $y$ in both directions through $L$. If only one guard holds use (6) for that guard. If both hold, the matches from (6) obtained separately coincide by the first consequence in step 1.
3. At every active point, $L(x,y)$ and $x,y\in U_g$ imply $x=y$. Use modal induction on $x$ with the statement universally quantified over $y$ and conditional on these hypotheses and $g$. At all further active points $L(x,y)$ still holds. Match each predecessor by step 2, then apply the predecessor hypothesis of modal induction to the member on the $x$ side. Thus the two cuts are coextensive everywhere active, and they are both empty off $g$. The extensionality of the forest proves the induction step.

Suppose now both heights strictly increased, and use (7) with endpoints $c_p,c_q$. At a $p$-point, $R_p$ is injective on
$$
             D(x)=U_g(x)\land(q\to R_q x<_q c_q).
$$
Indeed when $q$ holds, equality of $R_p$-values implies equality of $R_q$-values by the second consequence in step 1. This gives $L$ whether or not $q$ holds, so step 3 applies. For each current member of $H_g$, (7) at $q$ and persistence of strict comparisons give $\Box_p D(x)$. Apply §9 to get $I_{H_g}(p)$. The same reasoning gives $I_{H_g}(q)$, contradicting (3) by pasting. This proves (9) under (10).

In particular (9) iterates over nonempty finite covers by true refinements $g\land\Diamond t_i$. Negative persistence follows by S4 and remains true for finite disjunctions and after passing to intermediate guards. If $b\lor c$ is possible, the value $h_0(g\land\Diamond(b\lor c))$ is thus the lesser of the two corresponding values on $b$ and $c$ when both are possible. With just one possible disjunct it is the value for that one. This application uses possibility at the starting point and imposes no current truth requirement on $b,c$.

[ReadRank.lean](../lean/ReadRank.lean) checks (6), transfer and (11). [JointMono.lean](../lean/JointMono.lean) proves the modal recovery in steps 2 and 3. [RankPull.lean](../lean/RankPull.lean) checks the pullback lemma, injectivity on $D$, pasting, and the contradiction under (10). [RankGrowth.lean](../lean/RankGrowth.lean) checks the arbitrary chain criterion in the sufficient direction, its instance with a cover, the first omission equivalence for (7), and the disjunction of surjectivities with a cover. All the height equalities stated as comparisons of order types use ordinary internal well-order comparison in addition to those statements. The interpretation at the enlarged base uses (6) with identical guards in one direction and §5 in the other.

**Open case.** For arbitrary true $p,q\le g$ covering $g$, failure of (9) would imply both the absence of a branch cover and failure of (10). The use of (10) in step 2 is substantive. A guard absent now but present later can distinguish transports of two presently matched predecessors. The arguments here neither establish (9) in this case nor yield the missing join on $g$ without additional hypotheses.
