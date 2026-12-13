# Every target height in the universal forest

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

This strengthens [dense-heights](dense-heights.md) §1 in the case of the universal forest, using the branch structure. It does not require a narrow list of source nodes.

## 1. Statement

Use the forest with guard $g$, a true proposition throughout which the particular selector and the failure of TC for an equivalence on $\sigma$ are in force as in [universal-forest](universal-forest.md). Write $U$ for its nodes of type $\nu$, $<$ for strict comparison and $C_x$ for the predicate $u<x$. In this note height means the order type of the **current** predecessors. Let $U_\alpha$ denote a single level in this sense. Use $\Box_c v=\Box(c\to v)$ and $c\le g$ for $\Box_c g$. Call $c$ false if it fails at the designated point, even when possible. Assume RC on $\nu$ and that all partial single-valued graphs from $I_g(\nu)$ into $U$ have a strict upper bound in height. The hypotheses in [guarded-orders](guarded-orders.md) §§3–4 suffice to ensure this and to include every admitted well-order length as a height. For the following proof one needs only that there is no greatest height and the usual order comparison and position properties.

There is a height $\delta$ such that
$$
 \forall x\in U_{\ge\delta}\;\forall \beta\;\forall c\;
       [(\neg c\land c\le g)\to\exists y\in U_\beta\ \Box_c(y=x)].
 \tag{1}
$$
Each $\beta$ ranges over all the heights represented in the forest, **including zero**. There is no condition that $\beta$ exceed the height of $x$ or that the matching node be chosen uniformly in $c$. Moreover, at any fixed $c$ in (1) and any such $x$, an arbitrarily long initial interval of target heights can be matched on a single admitted chain of **cuts ordered by necessary inclusion**, strictly increasing in current extension. At every $c$-occurrence these cuts all become the very same predicate. The endpoints chosen at different heights are incomparable as forest nodes when $c$ is possible.

## 2. The switches

By [guarded-orders](guarded-orders.md) §4 there is a $\delta$ above all bounded fibres for
$$
                   D_M=\{z\in U:\Box\forall w(Mw\to z=w)\},
               \qquad M\in I_g(\nu).
$$
That proof uses RC to choose a strict bound on every bounded fibre and bounds their image. For $x$ of height at least $\delta$ and false $c\le g$, the fibre for $\lambda w.(c\land x=w)$ includes $x$, so is unbounded. Thus choose $t$ of height strictly greater than both the height of $x$ and the requested $\beta$, with $\Box_c(t=x)$. Set
$$
                          d=g\land t=x .
$$
Here $d$ is false now, $c\le d$, and $d$ persists between active points. The last fact follows from necessity of identity. It avoids imposing any persistence assumption on $c$.

For every current $u<t$ use the branch
$$
                      B_u(w)=(w<u)\lor(d\land w<t).
$$
At each point where $d$ holds, $u<t$ still holds by persistence of strict comparison on $g$, so this is the entire cut of $t$ there. Elsewhere it is the cut of $u$. Membership persists between active points by the persistence of the two comparisons and of $d$ on $g$. Thus the branch test holds necessarily. The endpoint term $y_u=s(B_u)$ of [universal-forest](universal-forest.md) has $C_{y_u}=B_u$ as entities.

Now $y_u$ has exactly the current predecessors of $u$. At a $c$ occurrence, $d$ holds and still holds at every further active occurrence. Off the active region all the cuts are empty. Thus the cuts of $y_u$ and $t$ agree **necessarily** at the $c$ occurrence. By forest extensionality the nodes are equal there, proving $\Box_c(y_u=x)$. Choose $u<t$ of height $\beta$, which exists by the initial segment property of predecessor heights. This proves (1).

The same $t,d$ work for all $u<t$. If $u<v<t$ then the cuts $C_u,C_v$ are necessarily nested by persistence of comparisons between active points, and so are $B_u,B_v$. The latter are distinct now because $u$ belongs only to the second. This gives the asserted chain by a term on the cut of $t$. If the two endpoints were comparable and $c$ possible, this comparison would persist on $c$, forcing a loop. In particular one must distinguish strict inclusion of these cuts at the initial point from a strict forest comparison of the endpoints.

## 3. The whole initial interval of attainable heights

For fixed false $c\le g$ and **any** $x\in U$, put
$$
     L_c(x)=\{\operatorname{ht}(y):y\in U,\ \Box_c(y=x)\}.
$$
This is an initial set of heights containing the current height of $x$. To obtain a persistent $d$ as in §2 for the given $c$, start with an auxiliary node of height at least $\delta$ and some strictly higher node matching that auxiliary one on $c$. This $d$ works independently of $x$. For any $y$ matching $x$ and any $u<y$ reuse $B_u$ with $y$ in place of $t$, keeping the chosen $d$. The resulting node has the height of $u$ now and equals $y$ throughout $c$. This proves initiality. By the uniform bound on the fibres, each $L_c(x)$ is either the whole height order or confined to heights below $\delta$.

There is a second identity, valid even when $c$ is true and without the boundedness assumption. For all current $u,x\in U$ and $c\le g$,
$$
          \Box_c(u<x)\quad\longleftrightarrow\quad
                    \exists y\,[u<y\land\Box_c(y=x)] .
 \tag{2}
$$
Only the forward direction needs a construction. Use the branch
$$
               B(w)=(w<u)\lor(g\land w=u)\lor(u<x\land w<x).
$$
Whenever $u<x$ it is the cut of $x$. Otherwise it consists of the closed cut of $u$ on $g$, and is empty off $g$. It is necessarily a branch. In particular the first two parts persist between active points and the final disjunct does as well. The endpoint $y$ is above $u$ now. At a $c$ occurrence the comparison $u<x$ holds, and persists to further active points, so $y=x$ by forest extensionality. The reverse implication uses the persistence of $u<y$ on $g$.

Consequently for false $c$ the successor height $\beta+1$ belongs to $L_c(x)$ exactly when some current $u$ of height $\beta$ has $\Box_c(u<x)$. In one direction take the predecessor at $\beta$ of the matching node and apply (2). In the other use (2) and initiality. More generally $L_c(x)$ contains a height strictly above $\beta$ exactly under that same predecessor condition.

With $C_g$ now denoting the **closure operation** of [dense-heights](dense-heights.md) §2, one has
$$
      C_g(U_\alpha)\supseteq C_g(U_\beta)\quad(\alpha<\beta),
      \qquad
      C_g(U_\alpha)=C_g(U_{\ge\delta})\quad(\alpha\ge\delta).
$$
These equalities can be restricted to $U$ or understood on the whole ambient type using monotonicity and idempotence of the closure. The first inclusion follows from $U_\beta\subseteq C_g(U_\alpha)$ by initiality of attainable heights. The second uses (1) and the inclusion of $U_\alpha$ in the tail. In particular the current height-zero nodes alone suffice to approximate all the nodes in this sense. The map $x\mapsto C_x$ injects that zero level into $I_g(\nu)$, by forest extensionality. Any basis of inequality tests against this level for a higher $x$ therefore has a bounded indexing field, regardless of the heights attained.

## 4. Limits and verification

[UniformCuts.lean](../lean/UniformCuts.lean) checks ten lemmas including the persistent signal, equality of current cuts, recovery at $c$, nesting, strict difference and (1). [RaiseCut.lean](../lean/RaiseCut.lean) checks seven lemmas including the branch and (2). Both audits passed. The assumption called respects in UniformCuts expresses invariance of the height comparison under coincidence of current predecessor sets. This follows from the identity order isomorphism on those sets. The initial segment and closure consequences in §3 use the earlier CutSwitch and MaskClosure results and ordinary comparison of well-orders.

For a high $x$ and a possible false $c$, a height-zero match $y$ need not be the canonical node with necessarily empty predecessors. In fact (1) forces that the current height-zero level is not preserved on any true guard when Vicinity fails. For a high $x$ of positive height use MaskClosure.pinFails with $U_0$. Consequently no mismatch with [NoLanding.lean](../lean/NoLanding.lean) follows. The initial weak inextensibility test on $C_y$ fails at this $c$, since it is currently empty and will acquire predecessors. Thus the stronger uniformity in (1) does not itself close the modal induction step.
