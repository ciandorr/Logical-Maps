# Detecting the second uniformity test by subbranches

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

The first two sections are internal arguments of C. They need no choice assumption. For a proposition $g$ write $\Box_g p=\Box(g\to p)$, $\Diamond_g p=\neg\Box_g\neg p$, $d p=\Box_g\Diamond_g p$ and $F p=d\Box_g p$. Use the forest and definitions of [shared-cardinal](shared-cardinal.md) with $g$ as guard. In particular $G$ uses the test $L_g$ there. A branch here satisfies all branch conditions necessarily, including support on $g$ and persistence on $g$. Write $C_x$ for the forest predecessor predicate.

## 1. Criterion

Let $S$ be a branch such that, necessarily, every $x\in S$ satisfies $\mathrm{WI}_g(C_x)$. The condition concerns its proper segments. Write $B\sqsubseteq S$ for necessary inclusion. For any subbranch $B\sqsubseteq S$ define
$$
        E(B,S)=(B=S)\lor\exists x\,(Sx\land B=C_x).
$$
The equalities are of entities. Then
$$
 L_g(S)\quad\longleftrightarrow\quad
 \Box_g\forall B\,[\mathrm{Branch}(B)\land B\sqsubseteq S
                                  \to\Diamond_g E(B,S)].          \tag{1}
$$
The subbranch and inclusion tests in the quantifier have their own necessity as above. A successful equality persists on active points. This criterion replaces the arbitrary pointwise tests in $L_g$ by the ability to recover an exact cut.

## 2. Proof

Assume $L_g(S)$. Work at any active point with a given subbranch $B$. Put $P(z)=\Box_g Bz\lor\Box_g\neg Bz$. For each $z$, $F P(z)$ holds. In fact at any further active point either $Bz$ is possible at an active point, in which case from that occurrence $Bz$ stays true throughout $g$, or it is already permanently false there. Thus $L_g(S)$ gives $F(\forall z\in S\,P(z))$.

Reach an active point with this universal decision holding from there on. If $B=S$ as entities we are done. Otherwise there is a further point with some member of $S$ missing from $B$, necessarily an active point by support. Take the first such $x$ there. Then $\Box_g\neg Bx$ by the decision property. All current predecessors of $x$ belong to $B$ and persist in it throughout $g$. Apply $\mathrm{WI}_g(C_x)$ to $B$, giving $C_x\sqsubseteq B$. For the reverse inclusion, at every further active point $x$ stays in $S$ and outside $B$. By linearity in $S$ and initiality of $B$, each member of $B$ is below $x$. Both sides are empty off $g$. Thus $B=C_x$.

Conversely put $D=S\land G$. By Overlap.equivalent from [dense-uniformity](dense-uniformity.md) §7 one has $L_g(D)\leftrightarrow L_g(S)$. Suppose the test fails. At some active point there is a predicate $P$ with
$$
            \Box_g\forall x\in D\, F P(x),\qquad
                       d\,\neg\forall x\in D\,P(x)
$$
by Escape.classified. Take the branch
$$
 B(x)=D(x)\land\Box_g(P(x)\land\forall z<x\,P(z)).
$$
The branch properties follow from persistence, initiality and transitivity as for the trim in [remote-towers](remote-towers.md). At any active point, any $x\in D$ can reach the safety condition in the box from each further active point. Indeed use $L_g(C_x)$ on the pointwise premise for the strict predecessors, then conjunction with $F P(x)$. This uses persistence of $x\in D$ and closure under predecessors.

At no active point can $B=C_x$ with $x\in D$, since the displayed possibility would put $x$ in its own predecessor set there or further on. If $B=C_x$ with $x\in S$, every member of $D$ is therefore below $x$ by initiality and linearity in $S$. It follows that any success $E(B,S)$ implies $D\subseteq B$ there, also for the whole-field case. The success persists and the same reasoning applies at all later active points. This forces $\Box_g\forall x\in D\,P(x)$, contradicting the second clause. Thus even $\Diamond_g E(B,S)$ fails there, proving (1).

[CutTest.lean](../lean/CutTest.lean) and [LooseBranch.lean](../lean/LooseBranch.lean) check the 20 new lemmas including both implications with the actual modal and type rules. They use the earlier Escape, MovingCut and Overlap facts.

## 3. An order on old branches

Return to the earlier structure of [shared-cardinal](shared-cardinal.md) with $g=v$ and notation $I,V,J_0,\kappa,\mu$. Write $\mathcal B$ for the trace field of old branches $B\sqsubseteq J$ containing every old member of $J$ throughout $v$. Use necessary inclusion as order. The field contains $J$ and is closed under finite nonempty intersections. The defining tests are old boxed predicates or trace quantification over such predicates.

**There is a minimal member of $\mathcal B$ iff $\mu<\kappa$. In that case the minimal member is least and is $C_y$ for the first $y\in I\setminus J_0$.** In fact if $B$ is minimal and $P$ any old upper bound of the guarded singletons of $J_0$, trim $B$ by $\Box_v(P(x)\land\forall z<x\,P(z))$. This retains every old member $x\in J_0$ since $C_x$ is the old join of its old predecessors' singletons. Minimality implies $B$ is included in $P$ necessarily. Thus $B$ is itself the old join. By (1) of [remote-towers](remote-towers.md) in its old form, or [dense-uniformity](dense-uniformity.md) §5, the old members of $I$ have no such join on the whole field. Consequently $J_0\ne I$ and the first $y$ as stated exists. Its predecessor predicate gives this least member by [shared-cardinal](shared-cardinal.md) §6. Conversely that argument gives a least member whenever $\mu<\kappa$.

Every $B\in\mathcal B$ satisfies
$$
                 \Box_v\forall x\in J\,d B(x).
$$
Regularize both $J$ and $B$. They agree on old inputs after regularization, by persistence and settlement, so the regularizations are identical by the trace representation result. Membership in $J$ implies membership in its regularization at active points. This proves the display.

If $B\ne J$ it can **never** become an exact cut in $W$. To see this, the success $E(B,W)$ is persistent on $v$, so any possible success would hold at the start by old settlement. Equality with $W$ implies $B=J$. Otherwise use the old witness rule for the persistent predicate $W(x)\land B=C_x$, obtaining an old $x$. If $x\in J_0$ we would have $B(x)$, impossible. If $x\notin J_0$ it remains outside $J$ throughout $v$, so by initiality and linearity in $W$ every member of $J$ is necessarily below $x$. Again $B=J$. In particular when $\mu=\kappa$, below every member of $\mathcal B$ there is a strictly smaller one which can never become an exact cut in $W$. This conclusion does not require that the whole order admit a descending choice sequence.

There is a further lower-bound property. Suppose $A$ is an old field supported on $v$, persistent there and satisfying $L_v(A)$. Suppose $T(i)$ is a **term with old parameters** whose values at old $i\in A$ belong to $\mathcal B$. The family has a lower bound in $\mathcal B$. Use
$$
             B'(x)=J(x)\land\Box_v\forall i\,(A(i)\to T(i)(x)).
$$
The old join test for $A$ gives that each old $x\in J_0$ belongs throughout $v$. It also gives that throughout $v$ every $i\in A$ has a value satisfying the branch conditions, by applying the test to the boxed branch law. Thus $B'$ is initial by persistence of comparison, and a branch by the other displayed conditions and membership in $J$. Each old $i\in A$ retains membership, giving necessary inclusion of $B'$ in $T(i)$. In the case $\mu=\kappa$ one can go strictly below $B'$ as well.

The argument for a lower bound does not cover arbitrary trace graphs. A trace row may return a regularized singleton of a branch predicate, and that need not give its actual predicate by an available term. All assertions of §3 are mathematical uses of the trace interpretation.
