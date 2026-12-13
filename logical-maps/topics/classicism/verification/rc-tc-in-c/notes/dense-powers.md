# Dense persistence and the current height at an atom

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

Use the power field $\mathcal P_g(D)$ of [settled-parts](settled-parts.md). Its predicates are necessarily supported on $g\land D$ and decide their membership throughout $g$ on every **current** $D$ argument. The order of the current part $H_g$ of the universal forest can extend its stable part $W_g$ because being weakly inextensible now need not be permanent. This note examines the first extra member under specific trace hypotheses.

## 1. Power fields modulo dense truth

Write $d_g b=\Box_g\Diamond_g b$ and $\rho_g X(i)=g\land d_g X(i)$. Use
$$
 \mathrm{DWI}_g(D)=\forall P\,
    \left((\forall i\in D\ \Box_g P(i))\to
               \Box_g\forall i\in D\ d_g P(i)\right).
$$
Assume $g$ true and membership in $D$ persistent between $g$-points. Then
$$
 \mathrm{DWI}_g(D)\quad\longleftrightarrow\quad
 \text{coextensive members of }\mathcal P_g(D)
                     \text{ have identical }\rho_g\text{ images}. \tag{1}
$$
To see this, take two such members $X,Y$. On each present argument in $D$ they necessarily agree throughout $g$. Apply DWI to the boxed agreement itself using 4. Then throughout $g$, on each member of $D$ there is densely a further point from which agreement holds throughout $g$. If at some active point $d_g X(i)$ and $\Box_g\neg Y(i)$ held, go to an active point of $X(i)$, hence of $D(i)$ by support. Now reach permanent agreement. This is inconsistent with the persistence of $d_g X(i)$ and $\Box_g\neg Y(i)$. If $d_g X(i)$ held without $d_g Y(i)$ we would be able to reach just such a situation. Interchange $X,Y$ for the reverse implication and use Intensionality.

Conversely take $P$ as in the premise of DWI. Both $g\land D$ and $g\land D\land P$ belong to the power field and agree here. Their regularizations agree as entities by the right side of (1). At each active point any member of $D$ is in the first regularization by persistence. Hence $d_g P$ holds on that member, as required.

If also $L_g(D)$ holds, (1) has a sharper form. Under DWI any such two members satisfy
$$
                              d_g(X=Y).
$$
In fact the pointwise boxed agreement obtained in the first proof gives $\Box_g\forall i\in D\ F_g(X(i)\leftrightarrow Y(i))$ with $F_g b=d_g\Box_g b$. Apply $L_g(D)$, and use support and Intensionality at a point of permanent agreement. Conversely $d_g(X=Y)$ implies identity of the regularizations by [Decode.lean](../lean/Decode.lean). This sharpened equality does not assert $X=Y$ now.

## 2. The two ways for a subbranch to become an exact cut

Use a branch $S$ of the universal forest on $g$ such that each strict predecessor predicate at a member passes $\mathrm{WI}_g$ throughout the active region. Use also $L_g(S)$. Let $B$ be a subbranch necessarily contained in $S$, agreeing with it on the current members and satisfying $\mathrm{WI}_g(B)$ now. Then
$$
  \mathrm{DWI}_g(S)
     \quad\longleftrightarrow\quad
       \neg\Diamond_g\exists z\,(S(z)\land B=C_z),                 \tag{2}
$$
where $C_z$ denotes the strict predecessor predicate as an entity. In the positive DWI case one has $d_g(B=S)$.

Indeed under DWI, persistence and current membership give $\Box_g\forall i\in S\ d_g B(i)$. At no $g$-point with $z\in S$ can we have $B=C_z$, since identity would persist while $C_z(z)$ is impossible. Conversely by CutTest.recover, under the indicated assumptions on $S$ there is densely a point where either $B=S$ or $B=C_z$ with $S(z)$. If the latter is impossible, $d_g(B=S)$ follows. Given $P$ in the premise of DWI on $S$, apply $\mathrm{WI}_g(B)$ to obtain the assertion that $B$ is included in $P$ throughout $g$. Any member of $S$ at any active point stays in $S$ and hence on reaching $B=S$ has $P$. This proves DWI.

There is at most one subbranch $B$ supported this way, agreeing now and passing WI now. Each would be necessarily included in the other by using the other's persistence. In particular any current WI representation of the same members, with membership persistent and supported on $g$, coincides with such a $B$ if it exists.

## 3. A power bound even with the weaker property

Take an old atom $p$ with its principal evaluation $N$. Let $S$ be old with $L_p(S)$, supported on $p$ with membership persistent between $p$-points. Write $D=S(N)$, a trace field entirely of old elements by the generic exactness result. Define the following power field in $N$:
$$
       E=\{\rho_p X:X\in\mathcal P_p(S)\}.
$$
Then in $N$,
$$
                  \mathrm{DWI}_p(S)\quad\longleftrightarrow\quad
                       E\text{ consists of old elements}.         \tag{3}
$$
In the forward direction, as in [settled-parts](settled-parts.md) §3 every extension is a trace subset $T$ with the old representative $S_T$ in $\mathcal P_p(S)$. By (1) $E$ consists exactly of the $\rho_p S_T$. The map $T\mapsto\rho_p S_T$ is injective by evaluation on the old arguments in $D$ where both signs are decided. For the converse, if two coextensive power-field predicates have old regularizations then those regularizations have identical old traces. At an old input in $D$ use decision. At any other old input $i$ the old statement $\neg S(i)$ holds throughout $p$ by atomicity. By support this makes both regularizations false there. The two old regularizations agree as entities by the old regular representation theorem at $p$. For this argument the theorem may be used because $\rho_p\rho_p X=\rho_p X$ and the identity on any old output transfers to the original $M$ by the old embedding. The equality characterization in (1) finishes the proof.

Consequently whenever $\mathrm{DWI}_p(S)$ holds the entire trace power set of $D$ is well-orderable in the trace, of cardinality strictly below $\kappa_p$. Indeed the trace image just proved exact in $N$ has an old singleton join on the atom by [generic-ranks](generic-ranks.md). Apply [deciding-fields](deciding-fields.md) §3 and [trace-cardinal](trace-cardinal.md). This conclusion does not require that $S$ itself satisfy WI.


## 4. A first extra member of the current order

Fix the atomic setting of §3. Assume $\mu_p<\kappa_p$. Take $I=J_p^0$, the trace order of old common members, and $y$ the first old $G_p$ member outside $I$. Now use $S=C_y$, the old singleton join of $I$ on $p$. Then $S$ is necessarily a subbranch of $J_p$, has $L_p$, and has exactly $I$ as extension in $N$. In particular it meets the hypotheses on strict cuts of §2. These facts follow from [shared-cardinal](shared-cardinal.md) §6 and [generic-ranks](generic-ranks.md). We have $\neg\mathrm{WI}_p(S)$ in $N$. Otherwise the atom calculation gives WI throughout $p$, which puts the old $y$ in the common part, an impossibility.

The chain $H_p(N)$ has $I$ as an initial part by initiality of the stable and common orders and exactness of the proper segments. If it has any other member there is a least such $x$ since $S$ is admitted. Then $B=C_x$ passes WI now and agrees with $S$ now. Applying WI to $S$ using its persistence gives $B\sqsubseteq S$. Conversely if any supported persistent WI predicate $B$ agrees now with $S$, the same argument gives this inclusion. It is a branch. To verify initiality take any current $i\in B$. Its cut passes WI and every current predecessor of $i$ belongs to $B$ persistently. Hence $\Box_p(C_i\subseteq B)$ by that WI. Apply WI on $B$ now to the test $C_i\subseteq B$. This gives the necessary initiality. Its endpoint is the required first extra member of $H_p(N)$. This argument uses only WI **now** for $B$.

Suppose such an $x$ exists. Its alternatives are exactly the following.

* If $\mathrm{DWI}_p(S)$ holds then $d_p(x=y)$ by §2 and forest extensionality. In particular $x$ cannot be in $W_p$, since $y$ stays outside it by atomic settlement and $W_p$ membership persists. Thus $W_p(N)=J_p(N)=I$. The whole trace power set of $I$ is trace well-orderable and $2^{\mu_p}<\kappa_p$ by §3.
* Otherwise $\Diamond_p S(x)$ holds by §2 and uniqueness of the endpoint. The arguments for a moving boundary in [moving-boundary](moving-boundary.md) §§3–6 apply even if $x$ was outside $W_p$. In particular $\mu_p>\omega$ in the trace. There is a normal ideal on $I$ given by that note's formula (4). Under directedness throughout $p$ the dual is a nonprincipal normal ultrafilter in the trace. In that directed case $d_p S(x)$ holds by persistence of $S(x)$ once it holds.

For details on the second alternative, use $D=S$ and $r=p$ in the arguments of that note. If $X$ is an old name whose actual output is $x$, the assertion on its current output $z$ that it is a forest member, that $\mathrm{WI}_p(C_z)$ holds, that $C_z$ and $S$ agree in current extension, and that $\Diamond_p S(z)$ holds is an old assertion when expressed by quantifying over the outputs of $X$. It holds throughout $p$ by atomicity. In the diagram proof the transfer on $S$ uses its old join. Its order is the strict forest order on this branch. The Tarski–Vaught test from the source uses WI at the source on $C_x$ and persistence of its members. Both are available. At any reached point with $S(x)$ the cut is the proper initial part below $x$. This gives the same exclusion for $\omega$. A target with exactly the original $I$ below the image of $x$ is obtained by the same Boolean argument.

For the ideal, $\Diamond_p S(z)$ on the output suffices for $b(I)=p$. Bounded sets are excluded by persistence of comparisons of $z$ with present predecessors. The regressive lifting uses WI of $C_z$ where $z$ is the current output, which holds by the preceding atomicity argument. The club and directedness arguments also only need persistence of comparisons, current WI at the output and persistence of the trace relations on $S$. The latter follows by the old join rule. Thus neither $\Box_p\mathrm{WI}_p(C_x)$ nor a general law of permanent WI is being used.

In particular if $\mu_p=\omega<\kappa_p$ and the **current** order extends the old common part, $2^\omega<\kappa_p$ and the trace reals are trace well-orderable. The conclusion of [moving-boundary](moving-boundary.md) for the **stable** order alone did not require a test about the current order.

## 5. Verification and scope

[DenseParts.lean](../lean/DenseParts.lean) checks both implications of (1). [CutLanding.lean](../lean/CutLanding.lean) checks (2), the dense equality in its positive case and the sufficient condition using dense equality, with [CutTest.lean](../lean/CutTest.lean) supplying the recovery step. The sharpening using $L$, the passage to the atom, the transfer of the moving-boundary argument and the cardinal deductions are mathematical arguments.

If the current order has no extra member, $H_p,W_p,J_p,S$ are coextensive in $N$ and therefore throughout $p$ by atomicity. The subbranch $B$ of §2 then cannot be obtained this way. Neither (2) nor the power bound of §3 decides whether DWI holds in that case. These results leave both the general atomic and the nonatomic cases open.
