# A persistent branch from the dense test

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

Use the notation of [regular-measures](regular-measures.md), [forced-order](forced-order.md) and [universal-forest](universal-forest.md). In §§1–2 the argument is internal. The later sections use the earlier algebra and the trace of a hypothetical separation at the unboxed schemas.

## 1. Linearity

Write $C_x(i)$ for $i<x$ in the forest at $p$, and define
$$
 Z(x)=p\land U_p(x)\land\Box_p\mathrm{DWI}_p(C_x),\qquad
 J'(x)=Z(x)\land G_p(x).
$$
Then $Z$ is a branch. In particular two distinct elements are strictly ordered **now**, and their strict order persists on $p$. This includes the elements without an $L_p$ condition. Moreover $W_p\subseteq Z$, and $J_p\subseteq J'$. In the old trace the initial part $J'$ of $I_p$ has order type $\delta_p$ by the definition of that ordinal.

For the branch assertion, support, persistence and inheritance along edges follow from the laws of the forest and inheritance of DWI on predecessors from [forced-order](forced-order.md) §1. For linearity, use modal induction on $x$, then on $y$, with the induction hypotheses available throughout the future. In the inner induction formulate the assertion as an implication from the outer induction hypothesis. Thus at every active point from the current one, if $x,y$ belong to $Z$, every predecessor of either one is comparable with the other. This also covers predecessors appearing later.

Assume $x,y$ are in $Z$ and incomparable here. If $i<x$ then neither $y=i$ nor $y<i$ is possible here by transitivity, so $i<y$. Symmetrically the current predecessor fields agree. In particular each height simulates into the other. By the height lemma of [forced-order](forced-order.md) §1, possibility of $x<y$ on $p$ gives a strict inequality of current heights, by DWI on $C_y$. The reverse is excluded in the same way. Thus at every later active point either they are equal or the same incomparability argument applies, giving equality of the predecessor extensions in both cases. Off $p$ the predecessor predicates are empty. Intensionality gives identity of the predicates and the forest's extensionality gives $x=y$, a contradiction. [DenseBranch.lean](../lean/DenseBranch.lean) checks this double induction, including the handling of new predecessors.

## 2. The endpoint and movement along arrows

The endpoint $s_p(Z)$ exists under the hypotheses supplying the universal forest, and $C_{s_p(Z)}=Z$ as predicate entities. At every active point
$$
                   \neg\Box_p\mathrm{DWI}_p(Z).                  \tag{1}
$$
Otherwise that endpoint would belong to $Z$, violating irreflexivity. In fact one may always move to an active point and then along a further active arrow on which the image of the entire branch at the intermediate point has a strict upper bound in the new branch.

To see this, first reach failure of DWI on $Z$. Let $P$ be the test, necessary on each current member. Reach a member $b$ in $Z$ failing $d_p P(b)$, then reach $\Box_p\neg P(b)$, retaining membership. Every original member $i$ at the failure point stays in $Z$ with $P(i)$. At the final point $b=i$ is excluded. Also $b<i$ is excluded since DWI on $C_i$ at the failure point applied to $P$ would give $d_pP(b)$ there at the final point. By §1 all these $i$ are below $b$. The argument works also using the first-order arrow presentation of the modal semantics, by composing the last two steps.

When $\delta_p=\kappa_p$, there is a simpler alternative to the code argument of [regular-measures](regular-measures.md) §6. Use the trace set $D$ of the old $J'$-members themselves. It has order type $\kappa_p$. The persistent field $J'$ has no old singleton join by the size bound, hence fails $L_p$. As in that note an old test meeting $J'$ somewhere but never on an old member supplies a nonzero old $r\le p$ and an old name giving a new member $a$ at every generic through $r$. Because $J'$ persists, $\Box_p\forall a(J'(a)\to D^*(a))$ holds by the old witness rule applied to a persistent failure after refining. By §1, $a$ cannot even possibly become equal on $p$ to any old member. This supplies the witness for the homomorphism there and (4) of [dense-constant](dense-constant.md) directly.

## 3. The case with a first failing old cut

Suppose $\delta=\delta_p<\kappa_p$. Write $y$ for the old label at position $\delta$ in $I_p$, $S=C_y$ and $D$ for its old members in order. We have $L_p(S)$ and at every active point
$$
                  S\subseteq J'\subseteq Z,\qquad y\notin Z.     \tag{2}
$$
For the inclusion use the old singleton join of $S$ and persistence of membership of every old predecessor in $J'$. For the exclusion use settlement of the old persistent test on $y$ and the definition of $\delta$. The extension of $S$ in each generic through $p$ is precisely $D$.

Suppose some active point has a member of $Z$ outside $S$. Then at some active point there is an $x$ such that
$$
      Z(x),\qquad \forall i\,(i<x\leftrightarrow S(i)),\qquad
                         \Diamond_p S(x).                         \tag{3}
$$

First suppose no member of $Z$ outside $S$ can enter $S$. Then $Z\setminus S$ is persistent. By the old witness rule it has an old member. Take its first old member $w$ in the trace order of old $Z$-members. This is a trace well-order by §1 and [dense-induction](dense-induction.md) §2, exactly as for the old stable branch. Any occurrence of an element below $w$ outside $S$ would give an old one by persistence of the same test with the added comparison. Thus $C_w$ is included in $S$ throughout $p$. It inherits $L_p$ from $S$, giving an old $J'$-member outside $D$. This contradicts the position of $y$. So some member of $Z$ outside $S$ can enter it. At this source take the first $x$ in $Z$ outside $S$. By initiality of $S$ and persistence of strict comparison it too can enter. Its current predecessors are all and only the current $S$-members.

The existential assertion of (3) with $p$ has old parameters, so its truth defines a nonzero old $r\le p$. Use the maximum argument on names to take a single old name $X$ realizing (3) at every trace generic $N=M_U$ through $r$. This need not be the same output along arrows. In the next two sections fix **the entity** $x=X^U$ in one such $N$ and transport that entity. The only special hypotheses used about it are that $C_x$ is persistent, has current extension $D$, passes DWI at $N$, and that $S(x)$ is possible. In particular the next arguments apply also to any other such cut, without requiring $Z(x)$.

## 4. Elementary initial segments from DWI alone

On $D$ take the order and any collection of finite-arity trace relations. On $S$ lift them by the forest order and their old $p$-regular representatives. For each fixed first-order formula $\phi$, lift quantification by restriction to $S$, denoting the result by $\phi^S$. On every old tuple, the two signs of $\phi^S$ agree throughout $p$ with the trace evaluation, by induction as in [moving-boundary](moving-boundary.md) §3. In the negative existential step, use the old singleton join of $S$ applied to the negated matrix. In particular each trace definition agrees with its lift throughout $p$. In addition, both signs of $\phi^S$ on tuples in $S$ **persist on arbitrary inputs** between active points. Indeed on each old tuple the implication from either sign to its persistence holds throughout $p$. Apply the old join to this very implication one argument at a time, quantifying the already transferred arguments over $S$. These facts with old parameters carry over to the model $N$.

At every later active point with $S(x)$ the strict predecessors $C_x$ form a proper elementary initial segment of this structure on $S$. To prove the Tarski–Vaught criterion consider
$$
 \exists b\in S\,\phi^S(\bar a,b)\quad\Longrightarrow\quad
                     \exists b<x\,\phi^S(\bar a,b)               \tag{4}
$$
for $\bar a$ from $C_x$, at points with $S(x)$. A violation at such a tuple persists. Indeed, take a least witness $b$ in $S$ using the admitted well-order on the cut. Then $x\le b$. Being least is first-order definable using the lifted order, so persists, and $x\le b$ persists as well. Also $S(x)$ and $\bar a\in C_x$ persist. Hence no new smaller witness can spoil the violation. This use of the least witness matters because DWI yields only dense truth directly.

Now a possible persistent failure with a tuple of arguments in $C_x$ can be pulled back to a possible failure with a tuple from **the original extension** of $C_x$. For one coordinate use the following consequence of DWI, checked in [DensePress.lean](../lean/DensePress.lean). For persistent membership in $B$ with DWI now, if $H(i)$ persists on $B$ and $\Diamond_p\exists i\in B\,H(i)$, then $\exists i\in B\,\Diamond_p H(i)$. Otherwise apply DWI to $\neg H$ and use persistence at a witness. For a tuple, existentially quantify the remaining coordinates in $C_x$ at each application. Their persistence gives persistence of the existential.

But all the original arguments are in $D$. On that tuple either the antecedent of (4) is permanently false or a specific old witness exists throughout $p$, and that witness remains below $x$ by persistence. For zero arguments the same dichotomy holds directly. This proves (4). At $S(x)$ we have $C_x\subset S$ by the forest laws, so the criterion gives the stated elementarity.

In particular $\delta>\omega$ in the trace under (3). If $\delta=\omega$, then throughout $p$ every nonleast member of $S$ has an immediate predecessor, by the lift, and the order is nonempty with no last member. At an occurrence of $S(x)$, elementarity makes $C_x$ nonempty with no last member. This contradicts the immediate predecessor property at $x$. This proof involves the first-order theory of the trace order only.

## 5. A normal ideal

Use the algebra $\mathcal R_p(N)$ and $\rho b=p\land d_p b$ of [regular-measures](regular-measures.md). Put
$$
          c=\rho(S(x)),\qquad h(T)=c\land T^*(x)
                            \qquad (T\subseteq D\text{ in the trace}).
$$
The event $c$ is nonzero by (3) and persistence. For the whole field $D$, $D^*=\rho S$ by the old traces. By §§2–3 of that note $h$ is a homomorphism to the interval below $c$ preserving joins of trace sequences of length below $\delta$. For restriction to an interval, meeting with $c$ preserves all existing joins by the Boolean laws. The singleton values are zero by strict comparison with $x$.

For a trace relation $F$ such that each $z\in T$ admits $i<z$ with $F(z,i)$ put $T_i=\{z\in T:i<z\land F(z,i)\}$. Then
$$
                            h(T)=\bigvee_{i\in D}h(T_i).           \tag{5}
$$
Indeed, any nonzero regular part $b$ of $h(T)$ reaches an active point with $b,S(x),T^*(x)$ by regularity and persistence. By transfer there is a witness $i<x$ with $F^*(x,i)$. All these tests persist. Apply the one-coordinate reflection of §4 at the original point, retaining the parameter $b$, to get a **present** $i<x$ with that possibility. This is an old $i\in D$, so the lift of the definition of $T_i$ gives a nonzero intersection of $b$ with $h(T_i)$. This proves leastness in the Boolean algebra. The upper bound follows from inclusion.

As in [regular-measures](regular-measures.md) §4 the map with the varying named $x$ gives a trace homomorphism to the corresponding interval in $\mathcal B_{p,r}$. The upper bound and leastness in (5) pass to this algebra by testing any proposed bound in every generic through $r$. Its kernel ideal in the trace is proper, contains all bounded sets, and is normal. Indeed for a trace sequence of null sets indexed by $D$, each member of their diagonal union lies in one of the null sets indexed strictly below it. Apply (5) with this membership relation. The ideal contains all complements of trace clubs. At every occurrence of $S(x)$, the lift of any trace club is cofinal below $x$ by §4 with the club predicate. By lifted closedness $x$ belongs to it. The lifted complement is therefore disjoint from $S(x)$, and has zero value after meeting with $c$. Under directedness use the homomorphism into the old condition algebra. At a directed atom this yields a normal measure on $\delta$ in the trace.

## 6. What remains possible

If $\delta_p<\kappa_p$ and $\delta_p=\omega$, (2)–(4) force $Z=S$ throughout $p$. This is consistent with (1) as far as this argument goes. The twin of $y$ with possible descent supplied by [forced-order](forced-order.md) may itself fail DWI now. In general, if there is any twin with DWI now at any active point and possible descent into $S$, the name argument and §§4–5 still apply by using this request in place of (3). No proof of existence of that stronger twin is given here.

There is an analogous rigidity result lower down. If $\mu_p<\delta_p$, let $y_0$ be the old label at $\mu_p$ and put $S_0=C_{y_0}$. Then $W_p=S_0$ throughout $p$. Indeed, $S_0$ is included in $W_p$ by the old join, $y_0$ stays out, and $S_0$ passes DWI and $L_p$ throughout $p$. At any point of strict extension take the least extra $x\in W_p$. Its current cut has extension $S_0$, and by WI on $C_x$ it stays included in $S_0$. Both predicates belong to the settled power field on $S_0$ there, since every current member stays in both. The strengthened identity argument in [dense-powers](dense-powers.md) §1 gives $d_p(C_x=S_0)$, hence $d_p(x=y_0)$ by forest extensionality. This is impossible by persistence of $W_p(x)$ and exclusion of $y_0$.

The results do not preclude $Z=S$ at the first failing cut, an uncountable first entrance, or $\delta_p=\kappa_p$. The trace cardinals and ideals are internal, possibly in an externally ill-founded structure. No resolution of RC versus TC follows at present.


## 7. After making the cardinal constant

Work below a region as in (6) of [dense-constant](dense-constant.md). Let $\delta_p<\kappa_p$ there. In fact
$$
                    \Box_p\neg\mathrm{DWI}_p(S).                 \tag{6}
$$
Otherwise the old $s=p\land\mathrm{DWI}_p(S)$ is nonzero. By old recurrence it is dense on $p$. Thus on all $s$-points we have $\mathrm{DWI}_s(S)$ by dense restriction. The projection of $y$ into the forest at $s$ is an old $G_s$-node still at position $\delta_p$ by the initial embedding of [restricting-common](restricting-common.md) §4. Its cut is the image of $S$ at all $s$-points, so DWI on it holds throughout $s$, by [dense-constant](dense-constant.md) §1. All shorter positions also retain the permanent DWI test. This would give $\delta_s>\delta_p$. In fact (6) implies the same failure throughout each dense restriction, even for restrictions using new parameters, by the two directions of the dense restriction lemma.

At **every** occurrence of $Z$ strictly extending $S$, the first extra element $x$ can enter $S$. Otherwise every later $S$ is contained in $C_x$ by initiality of $S$ in $Z$. The two fields agree now and $C_x$ passes DWI. Any test of the premise on $S$ then gives the DWI conclusion on $C_x$, hence on $S$, contradicting (6). An occurrence of strict extension anywhere also gives such occurrences densely, by recurrence of the old assertion that there is an extra member. Consequently one can require (3) with the unique first extra position on that entire nonzero condition.

On a homogeneous region one can further confine the height comparison to one of two cases. If $\lambda=\xi$, then $\delta_p=\kappa_p$ on every subcondition. If $\lambda>\xi$, the old conditions with $\delta_p<\kappa_p$ are dense there by definition of $\lambda$ and persist under strengthening by monotonicity of $\kappa$. In the latter case the preceding permanent failure analysis is available.
