# Restricting the common order

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

This continues [shared-cardinal](shared-cardinal.md). Sections 1–3 concern C, with unboxed activity for the forest argument. Sections 4–6 use the trace obtained from a putative separation and its generic evaluations. All size comparisons use admitted graphs in the trace.

## 1. Restricting the two tests

Write $\Box_g b=\Box(g\to b)$, $\Diamond_g b=\neg\Box_g\neg b$, $d_g b=\Box_g\Diamond_g b$ and $F_g b=d_g\Box_g b$. Say $c$ is a dense restriction of $g$ when
$$
                      \Box_c g\land d_g c .
$$
This does not require $c$ to be true now. Let $A$ be any predicate. Use the two conditions
$$
\begin{aligned}
 L_g(A)&=\Box_g\forall P\left(
   (\Box_g\forall x\in A\,F_g P(x))\to F_g(\forall x\in A\,P(x))\right),\\
 T_g(A)&=\Box_g\left[(\forall x\in A\,\Box_g A(x))\land
   \forall P((\forall x\in A\,\Box_g P(x))\to\Box_g\forall x\in A\,P(x))\right].
\end{aligned}
$$
Write $\mathrm{WI}_g(A)$ for the second conjunct inside the outer box in $T_g(A)$. Neither condition tests $A$ outside the guard. In particular we may use $A$ itself on $c$ and conjoin the support condition $c$ when a supported predicate is needed.

The following statements hold for a dense restriction.
* $T_g(A)$ implies $T_c(A)$.
* Given $\Box_g\forall x\in A\,\Box_g A(x)$, $L_g(A)$ implies $L_c(A)$.
* Given $\Box_g\Diamond_c\mathrm{WI}_g(A)$, $L_c(A)$ implies $L_g(A)$.

In particular, when $T_g(A)$ holds, **the $L$ test is invariant under dense restriction**. The last clause needs the original WI test at sufficiently many of the points.

For the first clause at a $c$-point use $c\to P$ as test on $g$ and restrict the conclusion. The second uses
$$
        F_g b\ \Rightarrow\ F_c\Box_g b\ \Rightarrow F_c b,\qquad
        F_c b\ \Rightarrow\ F_g(c\to b).
$$
For the first implication from any $c$-point go to a $g$-point with $\Box_g b$, then to a $c$-point by density. For the last, from any $g$-point go to a $c$-point and then to one with $\Box_c b$. Now if $\Box_c\forall x\in A\,F_c P(x)$, any member of $A$ at any $g$-point stays in $A$ at every later $c$-point, giving $F_c P(x)$ there and hence $F_g(c\to P(x))$ at the $g$-point. Apply $L_g(A)$ then the first two implications.

For the third clause use the escape criterion of [dense-uniformity](dense-uniformity.md) §1. A failure of $L_g(A)$ gives a $g$-point and a $P$ with
$$
            \Box_g\forall x\in A\,F_g P(x),\qquad
                          d_g\neg\forall x\in A\,P(x).
$$
Let $Q(x)=\Box_g P(x)$. The first formula gives $\Box_c\forall x\in A\,F_c Q(x)$. At every later $g$-point with $\mathrm{WI}_g(A)$ there is an $A$-member outside $Q$, since otherwise WI contradicts the second formula. By the frequency assumption this gives $d_c\neg\forall x\in A\,Q(x)$. The escape persists to a $c$-point, contradicting $L_c(A)$.

## 2. The projection

Use the same universal forest $U_g$ as in [shared-cardinal](shared-cardinal.md), and $U_c$ for the narrower guard. Write $C^g_x$ for a predecessor predicate, $W_g$ for the permanent part of $H_g$, $G_g$ for the members with $L_g(C^g_x)$, and $J_g=W_g\cap G_g$. Membership in these three predicates requires the indicated guard. On forest members at $g$, the $W_g$ test is $T_g(C^g_x)$ since edges persist. Use the selector and failing equivalence throughout $g$, and a fixed nonempty type $\sigma$ of the failure. Nodes use raw base $\sigma t$.

The term $f$ of [remote-towers](remote-towers.md), given by taking the compressed rank of the edges $c\land (x<_g y)$, satisfies at all $c$-points
$$
                      C^c_{f(x)}=f[C^g_x]
$$
in current extension, simultaneously for every input $x$. It preserves strict comparisons at those points and is therefore injective on each cut and on each branch. This gives exact equivalences
$$
\begin{aligned}
 L_c(C^c_{f(x)})&\longleftrightarrow L_c(C^g_x),\\
 \Box_c\mathrm{WI}_c(C^c_{f(x)})&\longleftrightarrow\Box_c\mathrm{WI}_c(C^g_x).
\end{aligned}
$$
For the reverse transfer from an image to the source, use as test $Q(y)=\forall i\,(A(i)\land f(i)=y\to P(i))$ on the image of $A$. For a current member $i$ of $A$, its membership persists at $c$ and $f$ stays injective on $A$, so $P(i)\to Q(f(i))$ holds throughout $c$. For WI this transfers the pointwise boxes, and for $L$ the pointwise $F_c$ tests. In either case the universal conclusion on the image implies the one on $A$. Transfer to the image tests a composite.

Thus at each $c$-point the map carries $W_g,G_g,J_g$ respectively into $W_c,G_c,J_c$. For $W_g$ and $J_g$ this is an initial order embedding. In addition, by §1
$$
               x\in W_g\quad\Longrightarrow\quad
             (f(x)\in J_c\ \longleftrightarrow\ x\in J_g).           \tag{1}
$$
No injection on the whole current field $G_g$ is needed.

## 3. Permanent omissions

Let $t=s_g(W_g)$ be the branch endpoint, so $C^g_t=W_g$ as predicates, and put $b=f(t)$. At a $c$-point write $X(z)$ for $z\in J_c$ outside the current image of $J_g$. Then
$$
\begin{aligned}
 b\in J_c &\longleftrightarrow L_c(W_g)\land T_c(W_g),\\
 b\in J_c &\Longrightarrow \Box_c X(b),\\
 X(z)&\Longrightarrow W_g=J_g\quad\text{in current extension},\\
 \Box_c X(z)&\Longrightarrow
    \Box_g(W_g=J_g\text{ in extension})\ \land\
                   F_c\big(L_c(W_g)\land T_c(W_g)\big).              \tag{2}
\end{aligned}
$$
The first line follows from §2, the second from strictness and persistence. For the third, $X(z)$ puts every image of a member of $J_g$ below $z$, by initiality. For $x\in W_g$ compare $f(x)$ and $z$ in $W_c$. Equality or $f(x)<_c z$ puts $x$ in $J_g$ by (1). If $z<_c f(x)$ lift $z$ to a predecessor in $W_g$ and apply (1) to it, contradicting $X(z)$.

For the last line, equality of the fields throughout $c$ implies equality throughout $g$. Any failure of $L_g$ at a cut in $W_g$ would give a persisting escape on that cut at a later $g$-point, then at a $c$-point by density. Now $C^c_b$ consists of the images of $W_g$ at $c$, so $\Box_c X(z)$ yields $\Box_c(C^c_b\subseteq C^c_z)$. Hence $L_c(C^c_b)$ by the subset rule. Both $b,z$ are then in $G_c$ and densely comparable by [dense-uniformity](dense-uniformity.md). At every such comparison $b\le_c z$ by the inclusion, whence $b\in J_c$. Membership persists, giving the last conclusion. In particular if the conjunction on the right cannot hold at a $c$-point, every $J_c$-position can reach the image at a later $c$-point. This latter conclusion allows the preimage to be newly available.


## 4. Trace growth and constancy

Use $B,v,A$ of [generic-ranks](generic-ranks.md). For $0<p\le v$ old, put $J^0_p=J_p\cap B$, interpreted at an active occurrence of $p$. Define $V_p,I_p$ likewise for $W_p,G_p$. Use $\mu_p,\kappa_p$ for the trace lengths of $J^0_p,I_p$. As in [generic-ranks](generic-ranks.md) §2 all use the very same trace structure. In particular $\mu_p$ is a regular initial ordinal there by [shared-cardinal](shared-cardinal.md). If $0<r\le p$ are old, $r$ is a dense restriction of $p$ by old recurrence.

The initial map of §2 restricts to a **trace** initial embedding on old $J$-members. For initiality let an old $z$ precede $f(x)$ with $x$ old common. The formula asking for a predecessor of $x$ mapping to $z$ is persistent between $r$-points. Use the old witness rule for $r$ to obtain the required old preimage. All these tests on old inputs are expressible in the trace by $\Box_r$. Similarly the old members of $W$ map initially. Even $I_p$ maps initially into $I_r$, since the old $G$-members are linearly ordered by dense comparison and settlement and the same predecessor argument applies.

We obtain the exact rule
$$
 \mu_r\ge\mu_p,\qquad
 \mu_r>\mu_p\quad\longleftrightarrow\quad L_r(W_p)\land T_r(W_p).   \tag{3}
$$
Indeed a strict increase gives an old $z\in J_r$ with no old preimage. The preimage test is persistent with an old witness whenever instantiated. Its failure on this old $z$ is therefore permanent throughout $r$. Apply (2). The two tests in (3) are boxed with old parameters, so their occurrence later already gives their truth. Conversely their truth gives an old omitted position, precisely $f(s_p(W_p))$. The first line of (2) puts this position in $J_r$ and its entire predecessor set at $r$ is the projected $W_p$, which by (2) is the projected $J_p$. Thus this is the first new position even at every $r$-point.

If $V_p$ has an element outside $J^0_p$, **$\mu_r=\mu_p$ for every nonzero old $r\le p$**. The same conclusion holds if $W_p$ has a member outside $J_p$ anywhere on $p$. In fact these two hypotheses are equivalent. From any such occurrence go to an escape on its cut and use the old witness rule on membership in $W_p$ together with existence of an escape, which persist. Old settlement gives an old member outside $G_p$. Conversely use the definition of $V_p$.

## 5. Two bounds on a common region

Choose $0<q\le v$ so that both suprema
$$
         \eta=\sup_{0<r\le q}\mu_r,\qquad
         \lambda=\sup_{0<r\le q}\kappa_r
$$
remain unchanged under every further nonzero old restriction. First minimize the second as in [generic-ranks](generic-ranks.md) §5 and then the first by the same position-code construction. Use this scheme to compare all lengths, also when no single value attains a supremum. Both are infinite initial ordinals and $\eta\le\lambda$. A generic ultrafilter $U$ containing $q$ realizes every shorter position in each case by density. There is no regularity assertion here for an unattained supremum.

For a trace well-orderable set of regular predicates $D$ with $|D|<\eta$, its exact copy in $M_U$ is given by an **old** predicate $S$ persistent on some $r\in U$ with $\Box_r\mathrm{WI}_r(S)$. Indeed choose $r\in U$ with $\mu_r>|D|$ and apply the suitable-field theorem. To apply it to regularity on $v$ even if using $r$ as guard, use the original $v$-regular graph of a trace surjection from a proper segment of $J^0_r$ onto $D$. The term decoder using $v$ still gives the correct old outputs as entities. Take that term image of the suitable input field on $r$. It is suitable there. Its old members are exactly the outputs by the join rule. Genericity gives the exact copy.

Conversely if $D$ has this kind of old representative, then $|D|<\eta$. By [generic-ranks](generic-ranks.md) §4 there is a further condition $s\in U$, which we may take below $r$ and $q$, where $s\land S$ is the old join of the guarded singletons of $D$. It passes $L_s$ and by restriction $T_s$, so the size bound of [shared-cardinal](shared-cardinal.md) applies. For arbitrary trace fields use their regular singleton codes. This criterion concerns a witness that is itself old. The general criterion at $\lambda$ for an exact copy requires no condition on the witness.

## 6. The cut seen at a generic point

Fix $0<p\le q$ in $U$. Regard $J^0_p$ as an external set of constants in $M_U$. This is an initial segment of $J_p(M_U)$ and of $W_p(M_U)$ because the proper segment of each of its members passes $L_p$, so is exact on the old predecessors. The following equivalences hold.
$$
\begin{aligned}
 J^0_p\text{ is an admitted extension in }M_U
       &\quad\longleftrightarrow\quad \mu_p<\lambda,\\
 \mu_p=\lambda
       &\quad\longleftrightarrow\quad
 J_p(M_U)\setminus J^0_p\text{ is nonempty and has no first member}.
\end{aligned}
$$
To check the first assertion in the forward direction take the regular singleton term image and use the exact-copy criterion at $\lambda$. In the reverse direction use a trace surjection from a proper segment of some $I_r$, $r\le p$ in $U$, onto $J^0_p$. The exact input field is admitted. A general output might only be recovered up to regularization, but here the graph row identifies a unique output in $W_p$ at the current point. In detail the $v$-regular graph row for an old input is $e_v(y)=\lambda z.\,v\land d_v(z=y)$ for the corresponding $y\in J^0_p$. Any distinct $W_p$-member stays distinct on $p$ and $p$ occurs densely on $v$, precluding $d_v(z=y)$. Thus the image given by the graph restricted to $W_p$ is exact. The second equivalence follows because a first omission or equality with the entire admitted field gives an admitted extension, and an admitted nonempty difference has a least member.

If $\mu_p<\eta$, then $W_p(M_U)=J_p(M_U)=J^0_p$. Indeed choose $r\in U$ below $p$ with $\mu_r>\mu_p$ and apply (2)–(3). $W_p$ passes $L_r$ so its active extension is exact. If $\mu_p<\kappa_p$, one also has a useful description allowing $\mu_p=\eta$. In this case choose the first $y\in I_p$ outside $J^0_p$. Its current predecessor set is exactly $J^0_p$ in the generic model. If $W_p(M_U)$ extends this set strictly, its first extra member is in $J_p(M_U)$ by [shared-cardinal](shared-cardinal.md) §6. The cut of this member and that of $y$ are coextensive there with distinct intensions.

There is a further description even for $\mu_p=\lambda$. Let $\mathcal B_p$ consist of the old subbranches of $J_p$ containing all old $J^0_p$ throughout $p$. Then in $M_U$ the **external intersection** of their extensions equals $J^0_p$. Given $z\in J_p(M_U)\setminus J^0_p$, take an old name $Z$ for it. For each $a\in J^0_p$ the Boolean value of $a<_p Z$ belongs to $U$. By genericity one $r\in U$ below $p$ forces all these inequalities. Indeed the conditions forcing a counterexample at a specified old $a$, together with those forcing the inequalities at every old $a$, form a trace dense set below $p$. Put
$$
 B(x)=J_p(x)\land\Box_r\big(x<_p Z\land\forall i<_p x\, (i<_p Z)\big),
$$
using the **current** output of the name inside the box. This predicate is old, hereditary by persistence of edges and transitivity, and persists between $p$-points. It contains each old $a$ throughout $p$ by the choice of $r$ and transitivity. At the generic point it includes only predecessors of $z$. This proves the assertion. For $\mu_p=\lambda$ every one of these old covers must contain some new member at the generic point, since otherwise it would realize the exact copy. Their external intersection itself cannot be used as an admitted predicate.

## 7. Verification boundary

DenseFilter, TransferTest, ProjectCut, ProjectGap and ProjectEnd check 60 lemmas for §§1–3, including (1) and (2). The trace and generic arguments in §§4–6 are mathematical. In particular a possible shift of an external order with no first new element is not excluded by the internal minimum principle.
