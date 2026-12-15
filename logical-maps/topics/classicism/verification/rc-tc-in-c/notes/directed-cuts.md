# A fixed order with a moving well-founded part

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

This is a restriction in one special case of C plus RC and failure of TC. The assumptions here are genuine additions. This is a mathematical argument with the action semantics, using the canonical forest lemmas described in [universal-forest](universal-forest.md) and [current-height](current-height.md).

## 1. Additional hypotheses

Use the true guard $g$ for a fixed membership selector and failed equivalence as in [current-height](current-height.md). Let the type of forest nodes be $\nu$. At every active point (every reachable occurrence of $g$) impose the following two conditions.

* **Barcan on $\nu$ relative to $g$.** For each predicate $P$ on the whole sort, $\forall x^\nu\,\Box_g P(x)$ implies $\Box_g\forall x^\nu\,P(x)$. This follows from ordinary Barcan there by using $g\to P(x)$. No actual surjectivity of arrows is assumed.
* **Directedness relative to $g$.** For each proposition $b$, $\Diamond_g\Box_g b\to\Box_g\Diamond_g b$, with $\Box_g b=\Box(g\to b)$ and $\Diamond_g b=\neg\Box_g\neg b$. A sufficient frame condition is that any two arrows from that point into active points have continuations into an active point with the same composite arrow. Equality of composites matters for parameters. Only the displayed modal condition is used.

If an event persists at active points whenever it occurs, then its active possibility is settled, meaning necessarily true or necessarily false on $g$. Indeed, if possible it is possibly necessary and hence necessarily possible. If impossible it remains impossible by 4. Any two such individually possible events are jointly possible. First attain one, then attain the other while retaining the first. The same holds for any fixed finite list.

## 2. The order

Write $x<y$ for the forest relation, $C_y=\lambda x.(x<y)$, $H(x)$ for forest membership and current weak inextensibility of $C_x$. Use the stable part
$$
         W(x)=g\land U_g(x)\land\Box_g H(x).
$$
This is an initial chain, supported on $g$ with persistent membership and comparisons between active points. Its predecessor fields are weakly inextensible at every active point. Every admitted nonempty subset of $W$ has a least member by forest induction. For every branch $B$ (a necessarily initial chain supported on $g$ with membership persistent on $g$) the endpoint $s(B)$ satisfies $C_{s(B)}=B$ as entities. If $B$ has weak inextensibility at all active successors, then $s(B)\in W$ here, since it is a forest node with that cut throughout.

Put
$$
 \begin{aligned}
 V(x)&=\Diamond_g W(x),\\
 Q(x,y)&=\Diamond_g(W(x)\land W(y)\land x=y),\\
 R(x,y)&=\Diamond_g(W(x)\land W(y)\land x<y).
 \end{aligned}
$$
All three tests are settled on the current inputs by §1. On $V$, $Q$ is an equivalence and $R$ induces a strict linear order of its classes. To check any law, pass to a point where the finitely many concerned nodes are all in $W$, and any already possible specified comparisons or identities are simultaneously realized. The laws there give the desired possibility and exclude incompatible comparisons.

There is an admitted field of unique labels for these positions. Put
$$
                    c(x)=\lambda y.(g\land Q(y,x)).
$$
For $x,x'\in V$, equality of codes implies $Q(x,x')$ by evaluation at $x$. Conversely $Q(x,x')$ persists, so at every active point the two predicates agree even on new arguments. At other points they are both empty. Intensionality gives equality. Write $D=\{c(x):V(x)\}$ with order induced by $R$. Membership on these codes, distinctness there and each comparison persist. The assertion that each current *nonmember* of the entire code type remains a nonmember is not needed.

## 3. The part already represented

Say a position is present if some member of $W$ represents it, writing
$$
                 P(x)=\exists w\,(W(w)\land Q(x,w))
$$
for this property on raw labels. Present positions are in order-preserving bijection with $W$. Indeed two already present $W$-nodes in the same position agree here because a strict comparison between them would persist. Presence persists.

**Initiality.** If $a\in W$ and $R(y,a)$, then $P(y)$. Otherwise each current $b<a$ would satisfy $\Box_g(b\ne y)$. For if equality became true at an active point, $b$ would be a present representative of $y$ by persistence of $W(b)$. Weak inextensibility of $C_a$ now gives $\Box_g\forall b<a\,(b\ne y)$. This contradicts the possibility of $y<a$ at an active point. Since $R$ respects $Q$, initiality follows.

Here is a useful consequence of Barcan. Suppose $T$ is a predicate on raw nodes with settled membership at every active point, necessarily contained in $V$ there. If its current members are all present, then throughout the active cone they are all present, including new inputs. Indeed each current input satisfies $\Box_g(T(x)\to P(x))$ by settlement and persistence of $P$, and Barcan gives the required universal formula.

Moreover, $W\land T$ has weak inextensibility at **every** active successor. At such a point assume $\Box_g Y(w)$ for all its current members. For any raw $x$ there with $T(x)$, fix a current $w\in W$ in the same position. Require $T$ to be invariant on $Q$-classes, as it is in both uses below. Then $Y(w)$ is permanent at active points, and if $x$ ever enters $W$, it must there be identical to $w$, by persistent agreement of their positions and uniqueness in $W$. Thus
$$
                 \Box_g((W(x)\land T(x))\to Y(x)).
$$
For $x$ currently outside $T$ the same follows by settlement. Use Barcan at the point under consideration. This proves the weak inextensibility assertion. No uniform function choosing $w$ was required.

## 4. A proper cut with no first gap

The present positions never exhaust $D$. Otherwise apply §3 with $T=V$. We get weak inextensibility of $W$ throughout the active cone, so $s(W)\in W$ while $C_{s(W)}=W$, impossible.

There is no first absent position either. Suppose $x\in V$ represents one. Use §3 with $T(y)=R(y,x)$. This predicate is settled at all active occurrences, respects $Q$ and is contained in $V$. The initial chain $B=W\land T$ is a branch, since membership is persistent and earlier members of a member are present in strictly earlier positions. It has weak inextensibility throughout the active cone by §3. Thus $s(B)\in W$. Pass to an active point where $W(x)$ holds. There and at every active successor the $W$-nodes with $R(y,x)$ are precisely the strict predecessors of $x$ in the forest, by trichotomy and persistence on $W$. Both predicates are empty off the guard, so $B=C_x$ there by Intensionality. Hence $s(B)=x$ there by the endpoint law. This shows $Q(s(B),x)$ at the original point and proves $P(x)$, a contradiction.

It follows that $P$ gives exactly the internally well-founded initial part. Every segment ending at a present position is well-ordered by its copy in $W$. For any absent position the nonempty admitted set of absent positions strictly below it has no least element. The latter assertion follows from linearity and the absence of a first gap. Every position can nevertheless become present at a later active point, by the very definition of $V$. For each fixed position this also holds after every further active arrow by settlement. Thus we have an internally ill-founded order at every active point, with persistent comparisons on its actual labels and an initial part that can grow past each of these labels.

## 5. Failure of settled copies on every descending set

For any nonempty subset of $D$ without a least element, no predicate on raw labels settled on the current members of $V$ can agree there with its inverse image under $c$. Indeed suppose $A$ were such a predicate. For each current $x$, if $V(x)\land A(x)$ then choose $y$ with $V(y)\land A(y)\land R(y,x)$. These facts persist on $g$. Otherwise $V(x)\land A(x)$ stays false there. By Barcan the assertion
$$
  \forall x\,\big(V(x)\land A(x)\to
                   \exists y\,(V(y)\land A(y)\land R(y,x))\big)
$$
therefore holds at every active successor. Pass to an active point at which a fixed original member of the set is present. Intersect the image of $V\land A$ there with the present part. This is a nonempty admitted subset of a well-order, yet by initiality and the displayed formula it has no least member. This contradiction does not require settlement of $A$ on new inputs or its continuing invariance on equivalence classes.

The complement of the present part is one such set. If RC holds at the point, one can also take the range of an internally countable descending sequence in that complement, by the countable dependent choice result of [reordering-and-cofinality](reordering-and-cofinality.md). The construction gives no reason for that sequence, or its range, to remain descending on a common cone. Internal well-foundedness tests only admitted predicates. External descent by itself at a later point gives no contradiction. This is the unresolved issue even in this special case.
