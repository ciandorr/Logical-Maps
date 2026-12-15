# The forced order below a cut

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

These are internal arguments in C. Use the universal forest from [universal-forest](universal-forest.md) with true guard $g$ and nodes $U_g$ on the type $\nu$ of trees over $\sigma t$. In the results involving endpoints assume that a fixed equivalence on $\sigma$ fails TC and a fixed membership selector on $\sigma$ works throughout $g$, with existence at $\sigma$. In a proposed separation we can intersect the actual truths giving the equivalence, the failure and the selector and take any true refinement. The results in §§1–2 do not require the size hypotheses of [all-heights](all-heights.md).

Write $<$ for the relation of this forest and $C_x$ for $\lambda u.(u<x)$. Write $\Box_c p=\Box(c\to p)$, $\Diamond_c p=\neg\Box_c\neg p$ and use $c\le g$ for $\Box_c g$. The condition $c$ need not be true here. Call it persistent if $\Box(c\to\Box_g c)$. We use
$$
       R_c(u,x)=\Box_c(u<x),\qquad
       u\sim_c x\ \longleftrightarrow\ \Box_c(u=x).
$$
Heights refer to the order types of current predecessor sets. Comparisons can be expressed by the existence of a simulation. A relation from the first order to the second is a simulation if for each related pair and every predecessor on the left some predecessor on the right forms another related pair. For two well-ordered cuts this tests the usual weak comparison of heights by induction, and a strict comparison is a weak comparison with the height of some predecessor on the right. No simultaneous set of ordinal representatives is used.

## 1. An exact criterion for height rigidity

Use the following condition on a field $A$ at the starting point, writing $d_c P=\Box_c\Diamond_c P$.
$$
 \mathrm{DWI}_c(A)\quad\longleftrightarrow\quad
    \forall P\left[(\forall v\in A\,\Box_c P(v))\to
          \Box_c\forall v\in A\,d_c P(v)\right].
$$
Ordinary $\mathrm{WI}_c(A)$ implies this, by applying WI to $d_c P$ and using 4. DWI tests the initial members in the premise. It differs from the test $L_g$ of [dense-uniformity](dense-uniformity.md) that quantifies over future members in its premise.

**Theorem.** Suppose $c\le g$ is persistent. For $x\in U_g$ the following conditions are equivalent.

1. $\mathrm{DWI}_c(C_x)$.
2. For every $z=x$ or $z<x$, every current node $u$ with $\Diamond_c(u=z)$ satisfies $\operatorname{ht}(u)\le\operatorname{ht}(z)$.
3. For every such $z$, every current node $a$ with exactly the same current predecessors as $z$ satisfies $\Box_c\neg(a<z)$.

For 1 implying 2, persistence of $c$ is unnecessary. In this direction we get a rank statement. Whenever $\Diamond_c(u=x)$, the relation $R_c$ has ordinary internal induction at $u$, and it simulates into $<$ at $x$. In particular if $c$ is possible then the rank of $x$ under $R_c$ agrees with its ordinary height by mutual simulations. For this statement the left relation may run over the entire label type, even at arguments outside the present forest. Its induction at $u$ means that every predicate closed under the ordinary predecessor rule contains $u$.

**Proof of the forward assertion.** The condition in 1 passes to earlier nodes. For $y<x$ test at $x$ with $v\mapsto(v<y\to P(v))$. Any current $v<x$ outside $C_y$ either equals $y$ or lies strictly above it, alternatives preserved on $c$. At a later $c$ point where $v<y$ this comparison remains in force on $c$, so density of the implication gives density of $P(v)$.

If $\mathrm{DWI}_c(C_z)$ and $\Diamond_c(b<z)$, there is a current $w<z$ with $\Diamond_c(b=w)$. Otherwise each current predecessor necessarily differs from $b$ on $c$. DWI applied to that inequality gives $d_c(b\ne b)$ at a $c$ point with $b<z$, which is impossible there. Consequently the relation
$$
              S(u,z)\quad\longleftrightarrow\quad
              \mathrm{DWI}_c(C_z)\land\Diamond_c(u=z)
$$
is a simulation from $R_c$ to $<$. Indeed $R_c(b,u)$ gives $\Diamond_c(b<z)$ under the overlap, so take $w$ as above and use inheritance. Since $<$ is contained in $R_c$, this is also a simulation from $<$ to itself. This proves 2 and also $\operatorname{ht}(b)<\operatorname{ht}(z)$ for any current $b$ with $\Diamond_c(b<z)$. For induction transfer take any $R_c$-progressive predicate $P$ and use ordinary forest induction on $z$ with $\forall u(S(u,z)\to P(u))$. The reverse simulation of $<$ into $R_c$ uses identity. This finishes the rank statement.

**From 2 to 3.** If $a$ has the same current predecessors as $z$, the raising construction of [all-heights](all-heights.md) §3 gives a node $t$ strictly above $a$ now with $\Box(a<z\to t=z)$. Here $a<z$ in the box uses the original forest relation. Thus $\Diamond_c(a<z)$ would give a taller node possibly equal to $z$.

**From 3 to 1.** Induct on $x$ and assume every earlier node passes DWI. Take a test $P$ with $\Box_c P(w)$ for every current $w<x$. Use the branch
$$
   B(w)=(w<x)\land
     \Box_c\left[d_cP(w)\land\forall i<w\,d_cP(i)\right].
$$
Membership persists on $g$ by 4. Initiality at every point follows by transitivity and persistence of comparisons between active points. Comparability holds by restriction. At the start $B$ contains every current $w<x$ by DWI at $w$ and the premise on $P$. The endpoint $a=s(B)$ thus has exactly the same current predecessors as $x$. Its cut **as an entity** is $B$. By 3 we have $\Box_c\neg(a<x)$.

Use modal forest induction to prove
$$
                  y<x\ \longrightarrow\ d_cP(y).
$$
For the step assume the implication at all predecessors of $y$ at every reachable point and suppose $y<x$. If $d_cP(y)$ fails, there is a $c$ point where $\Box_c\neg P(y)$ holds. At this point and every later active point $c$ holds by persistence. Also $y<x$ continues to hold. At each such point $y$ is outside $B$ by the permanent negative test. Every $w<y$ is in $B$ by the boxed induction hypothesis, including at the later points needed for its safety clause. By linearity inside $C_x$ and initiality of $B$ this yields $B=C_y$ in extension there. Both are empty off $g$. Thus at the indicated $c$ point $C_a=C_y$ as entities, and $a=y$ by forest extensionality. This contradicts $\Box_c\neg(a<x)$. All assumptions used for this progressivity argument are boxed or necessarily persistent, including that $a$ is a forest member. The argument applies throughout $c$, giving the desired DWI conclusion. In particular it does not rely on a choice of a first missing predecessor remaining first under transport.

**Consequence.** Suppose $x$ is the endpoint of the persistent presentation $H_g$ of [maximum-height](maximum-height.md). All its proper segments have WI on $g$ and hence on $c$. For persistent $c\le g$, the test at $x$ alone in 2 or 3 then suffices. Whenever DWI fails there, an endpoint having exactly the whole original $H_g$ as its current predecessors can enter $H_g$ at a $c$ occurrence. This treats DWI. A failure of WI alone does not give the permanent negative test in the proof.

## 2. A bounded failure of induction has a limit gap

Keep $c\le g$ possible, allowing transient $c$. Say a label is ill if it fails induction at that label for $R_c$, in the sense of §1. Write
$$
       L_c(z)=\{\operatorname{ht}(w):w\in U_g,\ w\sim_c z\}.
$$
Fix an ill $x$. A descendant here includes any $z$ with $R_c(z,x)$ or $z\sim_c x$. These definitions can run over the full label type. The following facts do not assume any bound on the field of empty predicates.

* Each ill label has an ill $R_c$ predecessor. Indeed, the accessible labels are themselves closed under the predecessor rule. Conversely an accessible label has only accessible predecessors, by applying induction to having all predecessors accessible. Matching throughout $c$ preserves being ill, since the predecessor test is the same.
* Some $R_c$ comparison is false as a present comparison. Otherwise ordinary forest induction gives $R_c$ induction everywhere. Take that comparison as a proposition $d$. It is false, $c\le d\le g$ and $\Box(d\to\Box_g d)$. In particular $c$ itself is false. This supplies the switch in [all-heights](all-heights.md) §2 even in the absence of the bounds used there. All $L_c(z)$ are initial sets of heights. Indeed, for any match $w$ at $z$ and $u<w$, the branch $C_u\lor(d\land C_w)$ has an endpoint of height $\operatorname{ht}(u)$ matching $z$ throughout $c$.
* Every $y$ with $R_c(y,z)$ matches a node. Take $s(C_y)$, using the cut branch available for every label, since $y$ is a member wherever $c$ holds. Moreover, **every height in $L_c(y)$ is strictly exceeded in $L_c(z)$**. If $w\sim_c y$ is a member, apply the raising construction to $\Box_c(w<z)$.

If every ill descendant of $x$ has every height in its $L_c$, the ill labels below $x$ admit descent on any prescribed one level by replacing predecessors by matches. Otherwise choose the least height $\lambda$ missed by any ill descendant. The choice of a least such height uses ordinary comparison of ranks, equivalently CurrentLevels.minimum on the nodes witnessing a missed height.

Let $S$ be the ill descendants missing $\lambda$. This is nonempty. Every ill $R_c$ predecessor of a member is again in $S$, by the last bullet and initiality. Thus each has an $R_c$ predecessor in $S$. By minimality and initiality every $y\in S$ has exactly
$$
                       L_c(y)=\{\beta:\beta<\lambda\}.
$$
Each such $y$ has an ill predecessor which matches a node, so the set of heights is nonempty. Every $\beta$ in this interval is exceeded in the same interval by the last bullet, using a predecessor in $S$. Thus $\lambda$ is a nonzero limit. For any one $\beta<\lambda$, every $y\in S$ has an $R_c$ predecessor in $S$ of height exactly $\beta$, by taking a match of its ill predecessor. All assertions are internal. They do not use an external descending sequence.

## 3. Exact height spectrum after changing the guard

Assume now that $c\le g$ is possible, false and persistent. Fix $x\in U_g$. Assume RC on propositions and that every well-orderable family of truths has a common true refinement. We consider every **true** $q$ with $c\le q\le g$. Write $<_q$ for the actual forest relation built using $q$, reserving $R_c$ for the forced relation of the original forest.

**Theorem.** The following sets of order types coincide.

* The current heights of nodes $y\in U_q$ with $\Box_c(y=x)$ as $q$ ranges over the indicated true guards.
* The lengths of admitted well-ordered chains of labels below $x$ for $R_c$. Explicitly, there is a field $A$ with an actual well-order $r$ such that $R_c(i,x)$ for every $i\in A$ and $R_c(i,j)$ for every pair $i\,r\,j$ from $A$. Labels can range over the whole type $\nu$.

For the first inclusion, at a $c$ point, $q=g$ as propositions. In fact $q\le g$ and thereafter every active occurrence of $g$ has $c$, hence $q$. Use modalized Logical Equivalence. Take the actual predecessor chain of $y$. All comparisons persist on $q$, so the required forced comparisons follow by substitution under $c$. This inclusion needs neither the common-refinement hypothesis nor RC.

For the second inclusion we detail how the well-order is joined to the original forest. Use PersistentOrder.allAtOnce on $A,r$ to get a true $t$ with the following properties here.

1. $r$ well-orders $A$.
2. All present memberships and all present comparisons between members persist throughout $t$.
3. Every present member has modal accessibility for the relation $t\land r$.

These use precisely the extra hypotheses of this section on truth families and RC, as in [guarded-orders](guarded-orders.md) §2. Write $p$ for the conjunction of $t,g,\neg c$, assertions 1–3 with parameter $t$, and the two conditions on forced comparisons from the second bullet. This is true. Take $A_0=p\land A$ and $r_0$ the relation $r$ masked by $p$ and membership of both endpoints in $A$. As in that note, $r_0$ is legal on $p$. In detail, comparisons persist on $p$ by assertion 2 at the point of each comparison. At each such point accessibility of the earlier argument follows from 3 by necessary inclusion in $t\land r$. All labels are then modally accessible for $r_0$ by progressivity. Each $A_0$-membership implies $p$ and persists on $p$. The field is necessarily a chain. By the last conjunct defining $p$, necessarily every $A_0$-member is forced below $x$ on $c$ and every $r_0$ comparison forces the original forest comparison on $c$.

Set $q=p\lor c$ and use
$$
 \begin{aligned}
      B(i)&=A_0(i)\lor(c\land i<x),\\
      T(i,j)&=r_0(i,j)\lor(c\land i<j).
 \end{aligned}
$$
These definitions use the full original relation in the second clause of $T$. At a $c$ point one has the three **entity identities**
$$
                 q=g,\quad B=C_x,\quad T={<}.
$$
Indeed thereafter $p$ is impossible, since $p$ implies $g\land\neg c$ and $c$ persists between active points. Off $g$ the original comparisons are empty. This proves the identities by Intensionality.

Necessarily, $B$ is a chain for $T$ with membership implying $q$ and persistent on $q$, and the comparisons of $T$ are transitive, have linearly ordered predecessor sets and persist on $q$. At $c$ use the identities just proved. At other points the present structure agrees in extension with $A_0,r_0$, and the persistence into $c$ follows from the forced comparisons.

For modal induction, the predicate of being modally accessible for $T$ is progressive for $r_0$ at all reachable points. Indeed assume it at every possible $r_0$ predecessor of a label. At any possible additional $T$ predecessor $c$ holds, so $T$ is then the original forest relation and that predecessor is modally accessible for it. Progressivity of accessibility for $T$ gives the step. Use induction on $r_0$ to conclude. Thus $T$ is legal on $q$.

Now compress the field $B$ with relation $T$ to a node $y\in U_q$ by the same term as for a branch endpoint, replacing the branch field by $B$ and the input relation by $T$. This is allowed since the compression only needs a legal relation and a persistent chain on the field. The active selector and TC failure on $g$ still hold throughout $q$. At present the node cut represents $A,r$ exactly. The term map onto that cut is strictly increasing, hence injective and an order isomorphism. At a $c$ point, all three arguments of the term reduce by the preceding identities to the original guard, field and relation for the endpoint of $C_x$. That endpoint is $x$. This proves the reverse inclusion.

## 4. Verification and boundary

DenseCut, DenseTrim and DenseExact check the simulations, the induction transfer, the endpoint of the trimmed branch and both exact criteria in §1. ForcedRange and ForceSwitch check the minimal gap argument, its nonzero limit property, the switch and exact descent in §2. JoinOrder, ForceFit, GuardChain and ChainReturn check §3, including persistence, modal induction, equality as entities and both directions of representation. The formal criterion uses the graph of a term, onto the target field and strictly increasing on the given well-order. The usual interpretation of simulations and strictly increasing surjections between well-orders as ordinal comparison and isomorphism is mathematical. All 87 theorems in those nine modules pass the two repository audits.

The guard $q$ in §3 can depend on the whole chain. The proof gives no guarantee of a lift in $U_g$ itself. Moreover an order may have descending subsets and still have only bounded well-ordered chains. The limit case of §2 is not excluded. Neither a contradiction from RC and failure of TC nor a separating model follows from these results.
