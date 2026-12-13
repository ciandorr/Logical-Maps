# Regularity and a persistent presentation of the maximum height

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

Write $H_g$ for the current initial chain of nodes $x$ of $U_g$ whose strict predecessor predicate $C_x$ has $\mathrm{WI}_g(C_x)$, as in [current-height](current-height.md) §3. All references to regularity, size and comparison are internal. Assume the unboxed RC schema and a failed equivalence on $\sigma$. Let $d$ be an active true guard for it and a selector, so both work throughout $d$. Work at the raw base $\alpha=\sigma t$ of the universal forest. Assume no well-orderable wide family of truths and boundedness for $\Omega$ of the true guards below $d$. The separate boundedness assumption on $I_d(\nu)$ of [guarded-orders](guarded-orders.md) §4 is unnecessary here.

## 1. The conclusions

The maximum $\kappa$ of the current order types of $H_g$ over true $g\le d$ is attained, by [guarded-orders](guarded-orders.md) §8 or the argument below. This maximum is a regular infinite initial ordinal. Here that means the order has no last member, and no graph on a strictly shorter well-order is cofinal in it. The conclusion includes all admitted functional graphs, regardless of stability and monotonicity.

There is a true $p\le d$ at which the maximum is attained and moreover
$$
       \Box_p\forall a\,(H_p(a)\to\Box_p H_p(a)).
       \tag{1}
$$
Consequently $p\land H_p(-)$ is a branch, with a canonical endpoint $z$ satisfying the entity identity
$$
          (\lambda y.\, y<_p z)=(\lambda y.\,p\land H_p(y)).
          \tag{2}
$$
Every occurrence of $p$ still has the active failure and selector, and the current whole $H_p$ fails its singleton join there. Thus at each such occurrence the strict predecessor predicate in (2) fails $\mathrm{WI}_p$ although every strict segment of that predicate passes the test.

## 2. Maximality and regularity

First, at every true $g\le d$ the order $H_g$ has some code in $H_\sigma$ of [no-long-order](no-long-order.md), by the absence of a long order in [false-regions](false-regions.md). Choose such codes by RC. Boundedness of the field of guards gives one strict upper bound on their lengths. At those positions of the bounding order whose predecessor lengths are attained choose by RC one corresponding guard. Their image is well-orderable by least preimages. A common true refinement, intersected with $d$, is a maximum by monotonicity of height on strengthening a guard. Fix any maximizing $g$.

Suppose a graph on a shorter order is cofinal in $H_g$. Put its domain on a proper segment $D=C_a$ with $a\in H_g$ by order comparison. We may assume the graph $J(i,y)$ assigns one output in $H_g$ to every member, choosing a default if needed. For the original output $y_i$ on each $i\in D$ use the truth
$$
                  \forall y\,(J(i,y)\leftrightarrow y=y_i).
$$
As a graph on the well-order these truths have well-orderable image. Choose a true $q\le g$ forcing all of them. The current singletons of $D$ have a join on $g$ by definition of $H_g$, hence on $q$ by restriction.

For completeness let $S$ denote that restricted join, and let $F_i(x)$ say $\exists y(J(i,y)\land x<_g y)$. Put
$$
              Z(x)=q\land\exists i\,(S(i)\land F_i(x)).
$$
Each current $x\in H_g$ is below some $y_i$. The comparison persists, as does the entire indicated row on $q$, so $\Box_q Z(x)$. If $P$ bounds the singletons of $H_g$ throughout $q$, each $C_{y_i}$ is contained in $P$ throughout $q$ by $\mathrm{WI}_q(C_{y_i})$. Therefore $\Box_q(F_i\subseteq P)$ for every original $i\in D$. The join defining $S$ then gives necessary inclusion of $Z$ in $P$. This produces the singleton join of $H_g$ on $q$. By [current-height](current-height.md) §5, representing that join gives a proper segment of $H_q$ isomorphic to $H_g$, contradicting maximality.

The order is a nonempty limit by the singleton join obstruction since an empty order or the successor of a segment with a join would have a join. The cofinality result also excludes a bijection with any proper segment, giving the initial ordinal assertion.

## 3. Obtaining persistence

For true $s\le g$, use the term $R_s$ of [current-height](current-height.md) §9 from the original forest at base $\alpha$ to the forest at guard $s$ with raw base enlarged to the original node type. Its edges come from $s\land {<_g}$. It sends $H_g$ into $H_s$, strictly increasingly onto an initial part. The length at the larger base is the same as at the smaller one. This follows from restriction into the larger base and the compression of each proper segment back into the smaller one with the active selector. By maximality the image is all of $H_s$. Write $L_g$ for the single true formula asserting this surjectivity for every true $s\le g$.

Choose true $t\le g$ with
$$
          F(g,t)=\forall x\,(H_g(x)\to\Box_t H_g(x)).
$$
This is possible since $H_g$ is well-ordered, by applying the common-refinement hypothesis to the truths $H_g(x)$ at all original members. Now set
$$
                    p=t\land F(g,t)\land L_g.
$$
Then $p$ is true and still maximizes length. At every $p$ point, each member $y$ of the enlarged $H_p$ equals $R_p(x)$ for some member $x$ of the original $H_g$, by the clause $L_g$ applied at that point. The current $F(g,t)$ there makes that $x$ stay in $H_g$ throughout $p$. At all those points the restriction map takes it into $H_p$. Necessity of identity gives persistence of $y$ in the enlarged $H_p$. These inferences reapply the general restriction theorem at the points in question. No necessitation of maximality itself is needed.

For the same guard $p$ the map $R_p$ from the small base for $p$ to the enlarged base for $p$ preserves and reflects $H_p$ membership for nodes at $p$ points. Preservation is the preceding initial embedding fact. For reflection, its value at $x$ has as predecessors exactly the images of the predecessors of $x$. The map is injective on that cone wherever $p$ holds by strict increase. If the image cut has weak inextensibility, test it with
$$
           u\longmapsto\forall y\,((y<_p x\land R_p(y)=u)\to P(y)).
$$
Any original $u$ in the image cut has an original preimage. Strict edge persistence and injectivity ensure the displayed test holds throughout $p$ on each original $u$ whenever $P$ holds throughout $p$ on each original predecessor of $x$. Weak inextensibility yields the desired property for the original cut. This proves reflection. Apply it to the enlarged persistence assertion to get (1) at the original base.

## 4. The resulting branch

At every $p$ point $H_p$ is an initial chain, and (1) supplies the missing persistence requirement. The field $p\land H_p(-)$ is necessarily a branch, so the endpoint construction of [universal-forest](universal-forest.md) gives (2).

If the predicate on the right passed $\mathrm{WI}_p$ at such a point, its persistence and support would make it the join of its current guarded singletons, contradicting the current-height theorem. Equivalently the endpoint would be in $H_p$ and precede itself. In action semantics, at every $p$ point take a test witnessing failure of this weak inextensibility. At some further $p$ point there is a member failing the test. It lies above the transports of **all** current members, since each proper segment passes the test and the test holds on the old members throughout $p$. The regularity statement of §2 is at the starting point. If regularity of this particular $H_p$ is also desired at later occurrences, one can conjoin its regularity formula with $p$ as an extra restriction on the points under consideration. That alone does not force the new witnessing occurrence to satisfy the extra restriction.

## 5. Verification

[MaximumHeight.lean](../lean/MaximumHeight.lean) proves 17 lemmas including pinning arbitrary graph rows, the contradiction for cofinality from a segment, existence of $t$, activation of $L_g$ and $F(g,t)$, transfer of persistence back to the original base and the endpoint equation. Both repository checks pass. The attainment of the maximum by boundedness, comparison by actual well-orders, conversion of maximality to the surjectivity formula $L_g$, and interpretation along arrows are the mathematical arguments above.
