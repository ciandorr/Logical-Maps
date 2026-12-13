# One fixed type for all persistent modally accessible well-orders

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

Conditional on a separation, with **unboxed** RC at the designated point. This strengthens the fixed-type result in [modal-compression](modal-compression.md). In the construction here the initial segment of a label is represented canonically as an entity, including its behavior under further arrows. The resulting order is partial. Comparable elements and the predecessors of each element are strictly ordered.

## 1. The result

Suppose $E$ on $\sigma$ is an equivalence with no transversal, and $K$ a membership selector on the same type. Fix a true $g$ with
$$
 \Box_g(\mathrm{Selector}(K)\land\mathrm{Equiv}(E)\land\neg\mathrm{TCFor}(E)),
 \qquad \Box_g p=\Box(g\to p).
$$
One can always take the conjunction inside the box as $g$. The only RC instance used here supplies this one graph $K$. Write $\delta=\sigma t$, $\rho=(\delta\delta t)\delta t$, $\nu=\rho t$.

There is a predicate $U$ on $\nu$ and an order $<$, both defined using $g$ alone, with these properties:

1. Every comparison has both endpoints in $U$, implies $g$ and persists to all later $g$-points. Membership in $U$ persists. The order is transitive and irreflexive, and predecessors of a single element form a chain. On the entire type $\nu$ it supports necessary modal induction. These claims hold necessarily. At each point it follows that each admitted nonempty subset of a chain has a least element. A proof of the latter assertion is given below.
2. Let a **branch** be a predicate $C$ on $\nu$ such that necessarily it is an initial chain in $U$, is empty off $g$, and each member continues to belong to it at all later $g$-points. A branch need not be maximal. There is a single term $s(C)$ in $U$ with
$$
  (\lambda y.\,(y<s(C)))=C.
$$
Here parentheses on the left mean equality of the predicate with $C$. In particular $s(C)$ does not belong to $C$. Every node $x\in U$ gives a branch $C_x(y)=(y<x)$, with $s(C_x)=x$. The two operations are mutually inverse on these domains. The value of $s(C)$ is independent of the witnesses $E,K$ whenever they work with the same guard and type.
3. More generally, a persistent modally accessible strict well-order at any type with field persistent across active points is represented by the predecessors of one node at this fixed type. The representation is a term and agrees with the order throughout the active region. An accessible presentation with no persistence of its field and comparisons does not automatically have this stronger representation.

The word "chain" above has its usual meaning of pairwise comparability. Modal accessibility for $r$ is
$$
 [r]P(a)=\Box\forall b(r(b,a)\to P(b)),\quad
 \mathrm{Prog}_r(P)=\Box\forall a([r]P(a)\to P(a)),\quad
 A_r(a)=\Box\forall P(\mathrm{Prog}_r(P)\to P(a)).
$$
An ordinary well-order in item 3 is understood on the active field, with all edges restricted to $g$ and that field. Require $A_r$ for its members at every active occurrence. Empty fields at other points are harmless.

**Ordinary induction.** For a current initial part $D$ of a modally accessible relation $r$, let $H$ say the ordinary induction step for $P$ holds on $D$ and $D$ is initial. The predicate $Q(x)=(H\to(Dx\to Px))$ is modally progressive. At any point with the boxed predecessor hypothesis and with $H$ and $Dx$, all present predecessors have $Q$ by T and belong to $D$ by initiality. Hence they have $P$, and the ordinary step gives $Px$. Apply accessibility to $Q$ at the evaluation point. This gives ordinary induction on $D$, and each nonempty admitted subpredicate of a chain initial in the order has a least member. Even for a chain which is not initial one can apply induction on the whole order to the assertion that the chain restricted to a node and its predecessors is either empty or has a least member. If some strict predecessor is in the chain, take the least member through it by induction. Comparability with that predecessor makes this the least through the given node. Otherwise the result follows by inspecting the node itself. Restrict to a member of the chain to finish.

## 2. Canonical identification by bisimulation

For any $r$ on a type $\rho$ define $x\approx y$ by
$$
  \exists Z\,\big(\Box\mathrm{Test}(Z)\land\Box Z(x,y)\big).
$$
The test says that whenever $\Box Z(x,y)$, each current $r$-predecessor $a$ of $x$ has a current $r$-predecessor $b$ of $y$ with $\Box Z(a,b)$, and conversely. The test quantifies over all $x,y$.

This equivalence persists without any assumption on $r$. For reflexivity take equality. For symmetry reverse a witnessing relation. For transitivity take the composite defined using a middle label witnessing both boxed comparisons. Each time predecessors have to be matched one can use the middle label and apply the two tests in succession. The composite comparison is boxed by 4 and persistence of the two comparisons on this witness.

Put $n(x)=\lambda y.(x\approx y)$. Then
$$
 n(x)=n(y)\quad\Longleftrightarrow\quad x\approx y.
$$
Left to right use reflexivity, right to left use persistence, the equivalence laws and Intensionality. Put $A<B$ if $A=n(a)$ and $B=n(b)$ for some $r(a,b)$. At every point
$$
 Y<n(x)\quad\Longleftrightarrow\quad
       \exists a\,(r(a,x)\land Y=n(a)).
 \tag{1}
$$
For the nontrivial direction take a witnessing upper label, which is bisimilar to $x$, and apply its matching property. In particular the earlier accessibility transfer lemma in [Compression.lean](../lean/Compression.lean) applies. If every lower endpoint of $r$ has $A_r$, necessarily, then every lower endpoint of $<$ has $A_{<}$ everywhere. Progressivity of accessibility gives $A_{<}$ even on the whole label type, including nodes without representatives. Irreflexivity follows since $a\mapsto\neg r(a,a)$ is modally progressive for any $r$. Transitivity of the raw order and comparability within each set of predecessors pass through (1). Thus $n$ is injective on each such raw chain.

There is a second extensionality assertion at the level of nodes:
$$
 \Box\forall z\,(z<n(x)\leftrightarrow z<n(y)) \quad\Rightarrow\quad n(x)=n(y).
 \tag{2}
$$
Use as $Z(x,y)$ the identity between the two predicates of predecessors. Given this identity, any predecessor $a$ of $x$ supplies the node $n(a)$ below $n(y)$, hence by (1) a predecessor $b$ of $y$ with $n(a)=n(b)$. Their predecessor predicates are therefore identical, necessarily so by NI. Reversing the two sides proves the other matching condition. The test holds necessarily, and the premise of (2) yields $\Box Z(x,y)$ by Intensionality and NI.

## 3. The raw order

Let $s$ range over relations on $\delta$. Require necessarily that $s$ be transitive, with comparable distinct predecessors of each given node, and that
$$
 s(a,b)\ \to\ g\land\Box_g s(a,b)\land A_s(a).
$$
Call this condition legality. Use the code $[s,a]=\lambda t x.(s=t\land a=x)$ of type $\rho$. The raw relation $r$ compares $[s,a]$ to $[s,b]$ just if $s$ is legal and $s(a,b)$, with no other edges. The code has unique coordinates by application. The predecessor lifting in (1) has a simple counterpart for $a\mapsto[s,a]$ from $s$ to $r$. Thus $A_s(a)$ implies $A_r([s,a])$. Legality persists since its definition is boxed. All the required raw order properties follow.

Use §2 on $r$. Let $U$ be the image of $n$ on all raw labels, including isolated ones. Membership persists since the witness may be transported. Write $[s,a]^*=n([s,a])$. For legal $s$, (1) says precisely that the predecessors of $[s,a]^*$ are the $[s,b]^*$ with $s(b,a)$.

## 4. Representing a whole branch

Take a branch $C$. Our goal is to give one legal $s$ representing the order on $C$ with a new top. It matters that the following compression works **throughout** the active region.

Use the modal recursion of [FutureRec.lean](../lean/FutureRec.lean) on the entire relation $<$. At a node $a$, request an element of $\sigma$ outside the $E$-saturation of the values already used at strictly earlier members of $C$. The term $G(a)$ is the row of eligible elements selected by $K$ on that request. The dependence on the preceding rows is via the masked history in the recursion theorem, so the equation holds as an identity. At any active point the nonempty rows on $C$ are singletons and used by distinct labels in different classes. This uses only comparability inside $C$ and the equation. Their pool is a partial transversal, hence misses some class. It follows every request on $C$ is inhabited, so every row there has one instance. This uses no ordinary induction on $C$.

Let $F(a)=\lambda x.(Ca\land G(a,x))$. At every point $F$ is injective on $C$. Moreover $F(a)=F(b)$ and $Ca$ imply $Cb$ by any instance of the row. No $F(a)$ equals $1=\lambda x.\top$. If it did, $Ca$ and $g$ would hold, and the whole type would be a singleton, contradicting the failure of TC. Here one uses Existence at $\sigma$.

Define $s(y,z)$ by
$$
 \exists b\,\big(Cb\land F(b)=y\land
       (z=1\lor\exists a(Ca\land b<a\land F(a)=z))\big).
$$
The edges correspond to the order of $C$ followed by the new top. Transitivity and linearity of cuts follow. All comparisons imply $g$ and persist at active points by the persistence of the field, comparisons, and identities. Every predecessor of $F(a)$ is the image of a predecessor of $a$, for arbitrary $a$, since the top is never in the image and $F$ reflects equality on members. Thus $A_{<}(a)$ implies $A_s(F(a))$ by the same transfer lemma. These verifications hold necessarily, so $s$ is legal.

At every point the term $f(a)=[s,F(a)]^*$ on $C$ carries the predecessors of $a$ exactly onto the predecessors of $f(a)$. Initiality of $C$ is used here. By modal induction $Ca\to f(a)=a$. Indeed suppose the assertion holds on all predecessors at all later points, and $Ca$. At later active points $Ca$ persists, so the predecessor predicates of $a$ and $f(a)$ there agree by the induction hypothesis and exactness. At inactive points both are empty. Now apply (2).

Put $s(C)=[s,1]^*$. Its predecessors are exactly the $f(a)$ for $Ca$, hence exactly the members of $C$, necessarily. This proves the claimed equation of predicates. Conversely a node's predecessor predicate is a branch by the order properties, so (2) gives the inverse identity. It also proves independence of the witnesses in the construction.

For item 3 start with the given order $r_0$ and field $D$, empty off $g$. All labels support modal induction by progressivity since the lower endpoints are accessible at all points. Use the same term construction with $r_0,D$ in place of $<,C$. Forming the new top as above gives an isomorphism of $D$ onto its predecessors at each active point. The source need not be an initial part of the forest and there is no need for the map to be the identity. Its injectivity on $D$ follows from strict comparison of any distinct pair and irreflexivity at the target.

## 5. The first member lost from a current initial chain

Say $T$ is a stem at a point if it is an initial chain in $U$ there. Use any intension with $\Box_g\mathrm{Stem}(T)$. Every actual stem has such a representative by conjoining its own stem condition. Define
$$
 I_T(x)=g\land Ux\land\Box_g Tx,\qquad c_T=s(I_T).
$$
This is an interior operation. $I_T$ is a branch. In fact it is persistent between active points, is a subset of $T$ at each active point by T, and is initial by persistence of $<$, since every earlier label must stay in $T$ too. Whenever a branch $C$ is necessarily included in $T$ at active points, persistence gives $C\subseteq I_T$ at all points. Thus $I_T$ is the largest such branch. Section 4 shows that it is precisely the predecessor predicate of $c_T$ as an entity.

Suppose $T$ is not the current predecessor set of any node. Then there must be an $a\in T$ with $\neg\Box_g Ta$, since otherwise $c_T$ gives exactly that predecessor set. Take the least such $a$. By linearity and initiality the current predecessors of $a$ are exactly the members of $I_T$. Thus $a$ has the same **current** predecessors as $c_T$. If $a,c_T$ differ as entities then by (2) the two predecessor sets differ at some point, which must be active. In particular every maximal current initial chain must have such a first loss, because the predecessor set of any node can be extended by that node.

**Every position can be the first loss.** Choose a true $q$ with $\Box_g(q\to\neg\Box_g q)$. Such a choice exists under the separation hypotheses. Indeed $g$ cannot witness Vicinity, so for some true $p$ there is a possible active point where $p$ is impossible. Then $q=p\land\neg\Box_g p$ is true and has the specified property.

For any current stem $T$ and any $a\in T$, let
$$
 T_a(x)=(x<a)\lor(q\land\mathrm{Stem}(T)\land Ta\land Tx).
$$
Currently this is $T$ in extension. At every point it is either the stem $T$ there or the strict predecessor set of $a$, so is a stem. One has the stronger **identity of entities**
$$
 I_{T_a}=(\lambda x.\,x<a).
$$
Every predecessor persists to active points, hence belongs to the left hand side. At any point where $a\in I_{T_a}$, one has $g$ and $\Box_g T_a(a)$, hence $\Box_g q$ by irreflexivity. This contradicts the property of $q$. By initiality of the interior, no member strictly above $a$ can belong to it either. Any member of $T_a$ which is not a predecessor has to be $a$ or above it by the stem test and comparability. This argument works everywhere, so Intensionality gives the identity. Consequently $c_{T_a}=a$ by §4. The same $q$ works simultaneously for all stems and all their members.

A partial conclusion is that a maximal stem, if present, has no representative whose persistent interior contains the interiors of all its other stem representatives even **in current extension**. The determination of $c_T$ from the intension of $T$ is canonical. Its determination from the extension alone fails in the strongest possible way as witnessed by the formula for $T_a$.

## 6. Verification and scope

All 88 theorems in the following files pass both repository audits with Lean 4.33.1:

* [Bisim.lean](../lean/Bisim.lean) (25) proves the quotient properties and extensionality of predecessor predicates.
* [Forest.lean](../lean/Forest.lean) (21) constructs the tagged order, checks its laws and proves that a term taking predecessors exactly onto predecessors fixes an initial branch.
* [BranchEnd.lean](../lean/BranchEnd.lean) (21) verifies the compression, the endpoint term and both inverse equations, in particular theorems represents, cutId, notIn and roundTrip.
* [BranchCore.lean](../lean/BranchCore.lean) (21) checks ordinary induction on initial domains, the interior, first loss, and variation through every member, including modifyId and capModified.

The extension to arbitrary source orders in item 3 and the interpretation of maximality are mathematical consequences. The Lean results take the displayed assumptions on $g,E,K$ and Existence at $\sigma$ explicitly. The argument obtaining $q$ uses the Logical Maps Vicinity result. Only the algebraic condition on $q$ and the operation producing $q$ from $p$ are needed in the internal check.

An arbitrary actual chain need not have a representative whose members remain on that chain at later points. Merely taking the union of the predecessors visible now and invoking the endpoint theorem would require precisely that additional control. No unrestricted derivation of TC from RC follows here.

## 7. Directions to test

There are two reasons to examine a version with changing guards. If $p$ implies $g$ necessarily, restricting an order to its $p$-edges preserves accessibility, by the monotonicity proof in [ExtendGuard.lean](../lean/ExtendGuard.lean). Persistent comparisons across active points remain persistent relative to $p$. One can try to put the resulting maps from $U_g$ to $U_p$ into a system under further restriction. Equality after restriction to some current truth would be a possible coarser equivalence on these orders. A question is whether it is extensional on the equivalence classes of predecessors. Pointwise agreement below separately chosen restrictions would not give a single common restriction.

Also consider dropping persistence of comparisons from the entire construction, starting with a larger raw forest. The bisimulation quotient still exists, and the compression of a varying chain by a new top still gives a term mapping each current member to a node with the right current predecessors up to the same map. The proof that these images are the original nodes used persistence of membership in §4. While a member has disappeared from the chain at a later point, the formula for its compressed image may lose its predecessors. This issue is present before any argument from maximality. No conclusion about these variants is claimed.
