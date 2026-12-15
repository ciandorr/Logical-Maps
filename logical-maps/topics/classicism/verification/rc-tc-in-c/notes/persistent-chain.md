# Persistent chains and Relational Choice in C

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

The result below is a restriction on countermodels. The unrestricted implication is left open. All uses of RC are at the evaluation point. The proof is semantic in the ordinary action models of C, with Henkin restrictions allowed.

## Result

Consider a one-object action model with an infinite set $A$ of individuals. Assume its arrow monoid consists of maps $A\to A$, contains all finite permutations and has the following property for finite pins. Whenever a property entity is pinned by two finite sets, it is pinned by their intersection. Here $P$ pins $x$ if $h|_P=k|_P$ implies $hx=kx$. Assume all entities are finitely pinned. Then the RC instance from $\sigma t$ to $\sigma$ gives TC at $\sigma$, for any admitted type $\sigma$.

Examples include all self-maps, all surjections (in ordinary ZFC), and the maps differing from the identity at finitely many places. For these examples, any prescribed finite partial map extends to an arrow, so the intersection claim follows by interpolating on two pins. The argument below also covers arbitrary monoids of infinite-image maps containing all finite permutations, without the intersection assumption.

In particular the argument does not require admitting every profile compatible with the pins. Restricting to a family generated in stages, or to a family obtained by forcing, does not evade the theorem as long as the resulting structure is an action model satisfying the hypotheses. A version for parameters fixed by every arrow is given below.

## A persistent tower in arbitrary action models

Everything in this section works with many objects. Each assertion about a variable at a subsequent object uses its transport along the arrow in question. An assertion is *persistent* if its truth implies its truth at every subsequent arrow. Quantification ranges only over the admitted entities at the current object. We use the ordinary S4 box of C. In particular every predicate that begins with a box is persistent.

Let $X$ be a persistent domain of candidates, with a persistent partial order $\leq$ and a term $f$ mapping $X$ into $X$ with $a\leq f(a)$. Assume these conditions hold at every reachable object. We require no monotonicity of $f$. Its being a term ensures that transport commutes with $f$, including the transport of any parameters.

Write $L(Z,s)$ for the **local** assertion that $Z\subseteq X$, $s\in X$ and $s$ is the least upper bound of the current members of $Z$ among the current members of $X$, in the given order. There need not be any such $s$. Use
$$
\begin{aligned}
D(Y) \quad:=\quad & Y\subseteq X \ \land\ \forall a\,(Ya\to Y(f(a)))\\
 &{}\land\ \forall Z,s\,\big(\Box(Z\subseteq Y\land L(Z,s))\to Ys\big),\\
M(a) \quad:=\quad &\Box\forall Y\,(\Box D(Y)\to Ya).
\end{aligned}
$$
In particular there is no closure rule allowing an arbitrary currently computed union. No outside intersection of sets is used in the model. The displayed definitions are formulas of C.

**Lemma 1.** $M$ is persistent, $M\subseteq X$ and $\Box D(M)$. Whenever $\Box D(Y)$, we have $\Box(M\subseteq Y)$.

*Proof.* Persistence follows by 4. $X$ qualifies as a $Y$ by definition of $L$, and the last assertion follows immediately from the definition and 4. For successor closure, transport $Ma$ to each subsequent object and apply the successor clause of any there qualifying $Y$. For the last clause of $D(M)$, assume $\Box(Z\subseteq M\land L(Z,s))$. At any later object and for any qualifying $Y$ there, $\Box(M\subseteq Y)$ gives $\Box(Z\subseteq Y\land L(Z,s))$, hence $Ys$. This is exactly $Ms$. The proofs work at every object. $\square$

**Lemma 2.** At every object, $M$ is a chain. If $a,b\in M$ and $a<b$, then $f(a)\leq b$.

*Proof.* Use the pivot argument of Bourbaki–Witt with the following placement of boxes. Call $c$ a pivot if
$$
P(c):=M(c)\land\Box\forall b\,((M(b)\land b<c)\to f(b)\leq c).
$$
The strict order need not be persistent.

For a pivot $c$, let $Y(b)=M(b)\land(b\leq c\lor f(c)\leq b)$. Then $\Box D(Y)$. Indeed at any later object $c$ is still a pivot. For successor closure use the pivot condition if $b<c$, equality if $b=c$, and progressivity if $f(c)\leq b$. For the limit clause suppose $\Box(Z\subseteq Y\land L(Z,s))$. We get $Ms$ by Lemma 1. Either every current member of $Z$ is below or equal to $c$, giving $s\leq c$ by local leastness, or some current member dominates $f(c)$, giving $f(c)\leq s$. Thus $Ys$. Lemma 1 yields at every object
$$
P(c)\land M(b) \ \Rightarrow\ b\leq c\ \lor\ f(c)\leq b. \tag{1}
$$

Now $\Box D(P)$. For successor closure, given $P(c)$, work at any later object with $M(b)$ and $b<f(c)$. By (1), $b\leq c$. If strict then $f(b)\leq c\leq f(c)$, and equality is immediate. For the limit clause let $\Box(Z\subseteq P\land L(Z,s))$. Again $Ms$. Work at any later object and suppose $M(b)$ and $b<s$. Some current $z\in Z$ satisfies $z\not\leq b$, since otherwise $s\leq b$. By (1) for $z$, $b\leq z$ or $f(z)\leq b$. The latter implies $z\leq b$, so $b<z$ and $f(b)\leq z\leq s$. This proves $P(s)$. Thus all of $M$ consists of pivots by Lemma 1, and (1) proves the claims. $\square$

The essential feature of the induction is that its limit rule asks only for suprema which persist as local suprema, **when such suprema exist**. We now test this on $M$ itself.

**Lemma 3.** At each object $M$ is internally well-ordered. This means that every nonempty admitted subclass has a least member. In addition every $c\in M$ is the local least upper bound in $X$ of
$$
\{ f(b): b\in M,\ b<c\}.
$$

*Proof.* For $c\in M$, let $W(c)$ say that every nonempty admitted subclass of $M$ at or below $c$ has a least member. Use $Y(c):=M(c)\land\Box W(c)$. To see successor closure at any later object, by Lemma 2 every member strictly below $f(c)$ lies at or below $c$. A nonempty subclass up to $f(c)$ either has a nonempty restriction up to $c$, whose least element suffices, or consists entirely of $f(c)$. For the limit rule assume $\Box(Z\subseteq Y\land L(Z,s))$. At any later object take a nonempty subclass up to $s$. If it has an element $b<s$, some current $z\in Z$ satisfies $b<z$ by leastness and linearity. Restrict to the segment through $z$. Its least element is least in the original subclass. Otherwise the only element is $s$. Thus $\Box D(Y)$ and Lemma 1 applies. For any nonempty admitted subclass of $M$, restrict to the segment through one member to obtain its least element.

For the second assertion, let $V(c)$ be the displayed least-upper-bound claim. Again take $Y(c)=M(c)\land\Box V(c)$. Every displayed value is bounded by $c$ by Lemma 2. If $c<f(c)$, the set for $f(c)$ contains $f(c)$ itself. If $c=f(c)$, use $V(c)$. In the limit rule, at any later object an upper bound for the displayed values below $s$ bounds the corresponding values below every $z\in Z$ and hence every $z$ by $V(z)$. It therefore bounds $s$. This proves closure and the assertion. $\square$

Internal well-ordering alone does not justify induction over externally specified subsets of the tower. In particular the image of a transport need not be an admitted subset.

## Application to partial transversals

Fix $R$ actually an equivalence relation on $\sigma$ and replace it by $Q(x,y):=\forall z\,(R(x,z)\leftrightarrow R(y,z))$. Then $Q$ is necessarily an equivalence relation and actually agrees with $R$. Fix a proposition $g$ true at the evaluation point, to be chosen later. Write $B^\ast(x):=\exists y\,(By\land Q(y,x))$. Let $\mathrm{PT}(B)$ mean that at most one instance of $B$ occurs in any $Q$-class, and $\mathrm{Full}(B)$ mean $\forall x\,B^\ast(x)$.

One use of RC gives an actually total, single-valued relation $K(B,a)$ contained in $\mathrm{Full}(B)\lor\neg B^\ast(a)$. This choice is independent of $g$. Set
$$
\begin{aligned}
 X(B)&:=\Box\big(\mathrm{PT}(B)\land\forall x\,(Bx\to g)\big),\\
 B\leq C&:=\Box\forall x\,(Bx\to Cx),\\
 f(B)&:=\lambda x.\,Bx\lor\big(g\land K(B,x)\land
  (\forall y\,(K(B,y)\to y=x))\land\neg B^\ast(x)\big).
\end{aligned}
$$
The uniqueness check inside the term ensures that even where $K$ ceases to be functional the step adds at most one point, and that point is in an unrepresented class. Thus the hypotheses of the two lemmas hold. Antisymmetry uses Intensionality. At the evaluation point any fixed point in $X$ is full, by the actual choice property and $g$. We follow the map's Vicinity proof in the design of this step.

For the tower just constructed put
$$
J=\lambda x.\,\exists B\,(M(B)\land Bx).
$$
At every object $J\in X$, since the local union of a chain of partial transversals is partial, and the same argument applies everywhere. Every current $B\in M$ satisfies $B\leq J$ by persistence of $M$. In particular $M$ has an upper bound. What is missing in general is its **leastness**.

**Sufficient condition.** At every arrow $h$ between reachable objects whose target satisfies $g$, assume the transports of members of the source tower are cofinal in the target tower. That is, for each $C$ in the target tower, there is a source member $B$ with $C\leq hB$.

Then $\Box L(M,J)$. Indeed, if $U\in X$ is an upper bound at any given object, consider any further arrow $h$ from there. Where $g$ is false, $J$ has empty extension. Where $g$ is true, each target member is below some $hB\leq hU$. Thus $J\leq U$ at the given object. By Lemma 1 with $Z=M$ we have $MJ$, so $M(f(J))$ and $f(J)\leq J$. Progressivity gives equality, yielding a transversal at the evaluation point.

This condition is sufficient even if one does not have the Barcan formula or Vicinity. It is enough that the tower in this particular construction has cofinal transport.

## Finite pins

Let $P$ be a common finite pin of $R$ and $K$. Take $g$ to assert pairwise distinctness of the individuals of $P$ (the empty conjunction is true). It is evaluated on their transported values. At every active object, meaning an occurrence where $g$ holds, the transported parameters including $g$ are pinned by the corresponding finite image $P'$ of $P$. Indeed, maps agreeing on $P'$ agree after precomposition on $P$. Once $g$ fails, it remains false.

At such an active occurrence any transposition $u$ fixing $P'$ pointwise leaves the parameters unchanged, and hence sends the current $M$ into itself by persistence. It preserves $\leq$ and is an involution. It fixes every member individually, since a two-element orbit on a chain would have its strict order reversed. Thus every finite permutation fixing $P'$ pointwise fixes each $B\in M$.

For a finite pin $S$ of $B$, enlarged to contain $P'$, take such a permutation $u$ moving $S\setminus P'$ off $S$. Then $uS$ pins $uB=B$. By the intersection hypothesis $P'$ pins $B$.

Given an arrow $h$ to another active occurrence, choose a finite permutation $k$ agreeing with $h$ on $P'$. This is possible because $h$ is injective there. The target parameters coincide with the ones transported by $k$. Since $k$ has an inverse, persistence in both directions shows $k$ carries the source tower **onto** the target tower. For each source member $B$ we have $hB=kB$ by the pin just proved. This verifies the sufficient condition.

**Alternative for infinite-image arrows.** Even without the intersection hypothesis, choose for a given $h,B,S$ a finite permutation $u$ fixing $P'$ which takes $S\setminus P'$ to fresh points with pairwise distinct $h$-images outside $h[P']$. Extend $hu|_S$ to a finite permutation $l$. Then
$$
hB=huB=lB=kB,
$$
where the last equality uses that $k^{-1}l$ fixes $P'$ pointwise. The same conclusion follows.

**Fixed parameters.** If $R,K$ are fixed by all arrows one can take $P=\varnothing$. In this case there is no need for finite pins on all types, only on the members of the tower. Even the individual type need not provide the pin coordinates if the monoid acts on an auxiliary set and the pin hypotheses hold there. In particular a construction with pure parameters over all transformations or all surjections and finite pins cannot separate RC from TC by changing which finitely pinned entities are admitted.


## A shorter construction and the Lean check

For the finite-pin and path arguments the following construction suffices. It can replace the preceding tower throughout those arguments. We do not assume that the two towers coincide.

At each object form the ordinary tower $T$ by intersecting, through an object-language universal quantifier, all properties $Y$ closed under $f$ and under **every existing** local least upper bound of a represented subfamily of $Y$ in $X$. There is no requirement that any given subfamily have such a bound. The domain $X$ is closed. By the usual intersection argument $T$ is closed and contained in $X$.

The ordinary pivot proof gives $T$ linear, with $f(a)\leq b$ whenever $a<b$ in $T$. To see this directly, call $a\in T$ a pivot when every earlier $b\in T$ satisfies $f(b)\leq a$. For a pivot $a$ the members $b$ of $T$ with $b\leq a$ or $f(a)\leq b$ form a closed property. Successors stay in it by the pivot condition or progressivity. For a supremum, either everything lies at or below $a$, or one member lies at or above $f(a)$. Thus all members pass this test. The successor of a pivot is now a pivot, because everything strictly below the successor lies at or below the pivot. A supremum of pivots is a pivot since every member strictly below the supremum fails to bound one of the contributing pivots, and by the test lies strictly below it. Thus all members are pivots. This proves both assertions. The argument of Lemma 3 with all boxes in the induction predicate dropped gives internal well-ordering of $T$.

Take $M(a):=\Box T(a)$. It is persistent by 4, is a subclass of $T$ by axiom T, and inherits the order properties. The successor theorem for $T$ holds at every object and $f$ commutes with transport, so $M$ is closed under $f$. If $\Box L(M,J)$, then at every subsequent object $J$ is the local supremum of a represented subfamily $M\subseteq T$. Hence $J\in T$ there. This proves $J\in M$ here. No persistence of the unboxed tower is assumed.

In the accompanying Lean check the variables of type $\sigma t$ are properties, $X$ is `cand`, $f$ is `nextStep`, and `levels` is this shorter $M$. The formula `collect` says every current upper bound in $X$ of `levels` dominates the union in necessary inclusion. The theorem `rc_with_collection` uses the premise that for each actual selector there is a true guard making `collect` necessary. The unboxed RC premise has the witness form of the ordinary serial-subrelation statement. The local instance of Existence at $\sigma$ is explicit. The argument establishing `collect` for finite pins, and the external argument about arrows below, are mathematical proofs outside the Lean check.

Verification used Lean 4.33.1 with the Logical Maps Classicism modules. The file passes the repository's shallow `#classicism_check` and `#classicism_types` for all of its theorems. This does not amount to a Lean proof of unrestricted RC implying TC.

## A path required in any countermodel

Now suppose the fixed instance fails despite the local choice premise. Take $g$ to be the conjunction of

1. $K$ is a total single-valued choice for the relation specified above, using $Q$.
2. $Q$ has no transversal.

These are formulas with $R,K$ as parameters. Call an occurrence active when $g$ holds. The root is active.

**Claim.** From every active occurrence there is an arrow to a further active occurrence on which transport strictly embeds its internally well-ordered chain into a bounded part of the target chain. The bound is itself a target member strictly above the entire image.

At an active point every candidate strictly progresses, since a fixed point would be a transversal. If $a<b$ in the chain, then $f(a)\leq b$. At any later active point $ha<f(ha)=h(f(a))\leq hb$, proving strictness. Both arguments work independently of what happens at intermediate points.

At the source $v$, $\Box L(M,J)$ would give the forbidden fixed point. Hence there is an arrow $k:v\to u$ at whose target $L(M,J)$ fails. Membership of $J$ in $X$ and its upper-bound property hold everywhere. Thus at $u$ some upper bound $U\in X$ of the local $M$ satisfies $J\not\leq U$. There is an arrow $h:u\to w$ and a point belonging to the local union at $w$ but outside $hU$. This makes $w$ active by the guard in the candidate definition. Take $c$ in the tower there containing this point. For every $a$ in the tower at $v$, persistence gives $ka$ in the tower at $u$, hence $hka\leq hU$. So $c\not\leq hka$, and by linearity $hka<c$. The composite $hk$ proves the claim.

Iteration gives arbitrarily long paths of these strict bounded embeddings, and an infinite path in the ordinary metatheory with dependent choice. If the orders are externally well-founded their ordinal lengths strictly increase at every step. In particular if the parameters are fixed in a one-object model then the chain would admit a strictly order-preserving self-map $d$ with image strictly below one of its members $c$. The sequence $c,d(c),d^2(c),\ldots$ would descend. Internal well-ordering rules out a represented descending sequence, but does not itself imply that this external sequence is represented.


## An obstruction using the arrow monoid alone

For three of the standard monoids we can drop finite pins on the tower members entirely. Assume a one-object model with a finite common pin $P$ for $R$ and the single actual selector $K$. Make **no** pinning assumption on any other entities. In the argument about paths, conjoin distinctness of the elements of $P$ to the guard. It is still true at the root under the hypothesis of a separation.

Suppose the monoid contains all finite permutations. The strict bounded arrow $h$ out of the root is injective on $P$. Correct its target by a finite permutation $k$ agreeing with $h$ on $P$. Then $a=k^{-1}h$ fixes $P$ pointwise and induces a strict bounded self-embedding of the root tower. In fact $k^{-1}$ takes the target parameters back to the root parameters and is an order isomorphism on the two towers by persistence in both directions. All arrows in the pointwise stabilizer $H$ of $P$ preserve the parameters and hence act by strictly increasing injections on that same tower.

This is impossible in the following cases. Composition is written from right to left.

* **All self-maps.** If $P$ is nonempty let $r$ be a retraction onto $P$. Both $r$ and $ra$ are idempotents in $H$, so both act by the identity, since an injective idempotent is the identity. Hence $a$ acts by the identity. For empty $P$ take $r$ constant.
* **All finite modifications of the identity.** Each $a$ satisfies $a^i=a^j$ for some $i<j$, since the finite set of moved points together with their images is invariant and everything else is fixed. Hence the induced injection has finite order, so fixes every member of a linear order.
* **All surjections of a well-orderable infinite set $A$, with the indicated maps available.** Choose $d\in H$ with every fibre of size $|A|$. Each fibre of $da$ has the same size, since $a$ is onto. Both maps fix $P$. There is a permutation $\pi$ fixing $P$ pointwise with $da=d\pi$. For each target point match the two fibres bijectively, fixing their common distinguished point if there is one in $P$. Every permutation fixing $P$ acts identically on the tower. Indeed each permutation is a product of two involutions fixing $P$, by reflecting each cyclic or bi-infinite orbit, and an increasing involution is the identity. Cancellation of the injective action of $d$ shows $a$ acts identically. This argument uses ordinary external choice to arrange the fibres and orbit reflections. The earlier finite-pin argument does not require a constant-size-fibre surjection.

None of these identity actions has bounded image strictly below a member of the same tower. This contradiction proves the stated restriction. For parameters invariant under every arrow, the proof uses $P=\varnothing$, so the maps need not even act on the individual type. The same obstruction holds for any stabilizer in which each element is a product of finite-order elements and idempotents, or admits the cancellation argument above.

## What remains

For arbitrary C the chain and its upper bound are still available. A separation would require a failure of cofinality. More exactly, for every choice of $g$ and every such selector, there must be a reachable object with an upper bound $U$ of its tower and an arrow to an active object with a member $C$ containing a point outside the extension of the transported $U$. Otherwise $\Box L(M,J)$ follows as above. That member lies strictly beyond every transported member by linearity. The argument does not exclude this in general.

## Sources and status

* [Logical Maps, framework](https://github.com/zwlgzwlg/Logical-Maps/blob/main/logical-maps/topics/classicism/background/framework.md) and [action models](https://github.com/zwlgzwlg/Logical-Maps/blob/main/logical-maps/topics/classicism/background/models.md).
* [Bourbaki–Witt and pivots](https://github.com/zwlgzwlg/Logical-Maps/blob/main/logical-maps/topics/classicism/background/relations.md) and [the Vicinity argument](https://github.com/zwlgzwlg/Logical-Maps/blob/main/logical-maps/topics/classicism/writeups/vicinity-and-relational-choice-imply-transversal-choice.md).
* [Question and previously recorded restrictions](https://github.com/zwlgzwlg/Logical-Maps/blob/main/logical-maps/topics/classicism/writeups/relational-choice-r-implies-transversal-choice-r.md).

The persistent version of the tower and the finite-pin argument above are research claims. They have not been independently refereed.
