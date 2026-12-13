# Large ordered intervals inside a single class of equal current cuts

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

Continue [guarded-orders](guarded-orders.md) §§3–4 with its hypotheses, including the size bounds. All formulas and all orders below are internal to the model at its designated point. Let $g$ be the fixed active guard, $A=U_g$ the forest of nodes of type $\nu$, and $<$ its strict order. Its heights realize all admitted well-order lengths. The field of empty masks $I_g(\nu)$ is bounded in the sense of [no-long-order](no-long-order.md). At the starting point current predecessors of a node $x$ form the well-order $C_x$ of length $|x|$.

## 1. Result

There is one threshold $\beta$ with the following property. Fix any node $x$ with $|x|=\alpha\ge\beta$, and any possible but currently false $c$ with $\Box(c\to g)$. Write
$$
        a<_c b\quad\text{for}\quad \Box(c\to a<b).
$$
This is a strict partial order. There is a **single** node $z$ of current height $\alpha$ with $z<_c x$ such that
$$
       T_z=\{u\in A:\forall v\,(v<u\leftrightarrow v<z)\}
$$
contains, inside the open interval from $z$ to $x$ for $<_c$, a chain of **every** admitted well-order length. All the labels on those chains have precisely the same current predecessors as $z$. The upper bound $x$ need only have the same height as $z$.

Moreover two labels in this interval in $T_z$ enclose a subinterval with an admitted strict partial order refining $<_c$, with no endpoints and with a chain of every well-order length between any two comparable labels. Its edges thus still force strict comparison at every $c$ point. In particular this applies to the order on a single current height. One can dispense with the upper label $x$ when formulating the conclusion about the subinterval.

The threshold and $g$ do not depend on $c$ or $x$. The lower endpoint $z$ may depend on both. Only a single membership selector is used throughout the active region, with other uses of choice only at the designated point.

## 2. Making the lower endpoint uniform

Use $\beta$ from the projection theorem of [guarded-orders](guarded-orders.md) §4. For arbitrarily tall $y$ we have $\Box_c(y=x)$, where $\Box_c P=\Box(c\to P)$. Choose such a $y$ taller than $x$ and let $w<y$ be its predecessor of current height $\alpha$. Write
$$
                    H_w(a)=c\land w=a.
$$
This predicate is in $I_g(\nu)$. For each such mask $H$ let $M_H$ consist of all $y\in A$ for which $\Box_c(y=x)$ and some $w<y$ has $|w|=\alpha$ and $H_w=H$. The union of these fields has unbounded heights. If they were all bounded, RC would choose an upper bound for each and the bound on maps from $I_g(\nu)$ would give a common bound. This also follows by applying Latent.uniform once.

Thus some fixed mask $H$ gives an unbounded $M_H$. Fix a witness $z$ for any one of its members. Then $|z|=\alpha$. Each $y\in M_H$ has a $w$ as above with $\Box_c(z=w)$, by identity of the masks evaluated at $w$. In particular $z<_c x$, since $w<y$ persists through $g$. The comparison $z<x$ is false now, since it would make $|z|<|x|$.

Given any admitted well-order $J$, choose $y\in M_H$ with height strictly past the sum of $\alpha+1$ and the length of $J$. This is possible by forming the tagged ordered sum on the disjoint union of a copy of the closed cut at $x$ and $J$. That sum is an admitted well-order and is represented by a node by the height assumption. Choose the corresponding $w$. By comparison the open interval $(w,y)$ of actual predecessors in $C_y$ contains a copy of $J$. Every $t$ there satisfies
$$
                         z<_c t<_c x.
$$
These labels need not have current height $\alpha$. The next step corrects that.

## 3. Switching the cut by a term

For any $t$ put
$$
 d_t=(z<x)\land(z<t),\qquad
 L_t(a)=(a<z)\lor(d_t\land a<t).
$$
Necessarily $L_t$ is a branch in the sense of [universal-forest](universal-forest.md). It is the predecessor set of $z$ when $d_t$ is false and of $t$ when $d_t$ is true, by transitivity. It is initial, linearly ordered and supported on $g$. Every membership persists between $g$ occurrences since the comparisons do. Use the endpoint term $f(t)=s(L_t)$, so that $C_{f(t)}=L_t$ as entities by the active hypotheses.

Currently $d_t$ is false for every $t$, so $f(t)\in T_z$. For a member of the open interval of §2, $\Box_c d_t$ holds. At any $c$ point, $d_t$ holds and persists to every further $g$ point. There $L_t$ agrees with $C_t$, and at inactive points both are empty. Forest extensionality therefore gives
$$
                              \Box_c(f(t)=t).
$$
This is an equality of nodes at those later points. Pointwise agreement of their current cuts at just one point would not have sufficed.

Now $z<_c f(t)<_c x$ and for $t<u$ in the original interval we have $f(t)<_c f(u)$. Possibility of $c$ implies the copied labels are distinct whenever the original ones are. Strict order is reflected by linearity of the original order and asymmetry of $<_c$. Applying the term to the copy of $J$ gives the conclusion in §1 for the **same** $z$ at every length.

## 4. Making every interval large

The following argument applies more generally. Suppose $P$ is an admitted field with a strict partial order $r$ whose comparisons depend on a label in a bounded field $D$ for each argument. More precisely there is an admitted function $m:P\to D$ such that $m(a)=m(a')$ implies the incoming and outgoing comparisons of $a,a'$ to all elements of $P$ agree. We can also let the endpoints range over a larger field on which this assumption holds. Define $a\ll b$ to mean $r(a,b)$ and that for every actual well-order length there is an admitted chain of that length among the $t\in P$ with $r(a,t)$ and $r(t,b)$. Comparisons use the order $r$ restricted to that chain.

There is one actual length $\delta$ such that **any** interval in which a chain of length $\delta$ occurs is large in this sense, provided its endpoints are $r$-comparable in the indicated direction. Indeed for each pair of labels in $D$ the collection of chain lengths between representative endpoints is independent of the representatives. Code the chains by predicates on $P$ and quantify over isomorphisms to well-orders represented in the comparison of [no-long-order](no-long-order.md). If some length is missing, it strictly bounds all attainable lengths by restriction to initial segments. Choose a missing length code by RC for each pair where one is missing, giving defaults elsewhere. Finite products preserve boundedness, so a strict upper bound on all chosen lengths exists. Take this for $\delta$, increasing it to a positive length if necessary.

The relation $\ll$ is transitive by enlargement of intervals. Whenever $a\ll b$, the open $\ll$-interval itself contains a chain for $\ll$ of every admitted well-order length. For a given $J$ take an $r$-chain between $a,b$ with the order type of the ordered sum over $J$ of blocks of length $\delta+1$, followed by one final block of length $\delta$. This is an ordinary admitted well-order on tagged pairs. Use the last point of each $\delta+1$ block. At least $\delta$ intervening labels precede the first chosen point, between any two chosen points there are at least $\delta$, and a final $\delta$ follow the entire selection. All the required $\ll$ comparisons now follow from the threshold. The same description works without a last point of $J$. Thus in the open $\ll$-interval there are no endpoints and there is a strictly intermediate element between any comparable pair. Taking two chosen points gives a smaller interval with both endpoints in $P$.

Apply this argument with $P=T_z$, $r={ <_c }$ and endpoints from $A$. The labeling $m(a)=H_a$ of §2 maps into the bounded field $I_g(\nu)$. Identity of the masks implies equality throughout $c$, giving exactly the invariance required. Sections 2–3 show $z\ll x$. The same argument applies to any bounded field with a strict partial order hosting all these lengths by taking $m$ to be the identity. In particular it applies to the single event comparison on $D_b$ of [event-order](event-order.md) §3 if that field is bounded. In that application one can start with an arbitrary chain of the block length plus extra initial and final endpoints, so no assumed enclosing interval is necessary.

## 5. What this proves about induction

For example start in the smaller open $\ll$-interval. There is an admitted relation serial downwards there, supplied by $\ll$, and every edge gives the corresponding comparison in $<_c$. Every original choice of another pair of endpoints leaves an interval with the same supply of chains. External countable descending chains therefore exist at each arrow where $c$ is realized. At its target each chain is in the predecessors of the transported $x$ and hence cannot be an admitted subset there. The labels and the formulas defining $T_z$ and $\ll$ are transported, but neither the current membership test in $T_z$ nor the test that all lengths are attained need survive. Indeed at a $c$ point $T_z$ as recomputed there cannot have two members comparable in $<_c$. This is an explicit reason against transporting the seriality assertion by itself.

## 6. Checking

[CutSwitch.lean](../lean/CutSwitch.lean) checks 12 theorems including branchhood, current coextension, recovery of the original label as an entity throughout $c$, preservation of comparisons and distinctness. [WideBand.lean](../lean/WideBand.lean) checks 9 including the uniform mask argument, the two-sided interval property, and the single-copy term for arbitrarily tall upper endpoints. Both repository audits passed. The use of ordinary comparison with the ordered sum in §2, the transfer of well-order types, and the interval argument of §4 are mathematical arguments here.
