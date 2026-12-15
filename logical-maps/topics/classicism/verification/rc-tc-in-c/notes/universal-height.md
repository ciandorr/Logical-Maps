# A selector-independent ordinal at each active guard

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

All principles in this note use the relational types of C and the unboxed reading of RC and TC. All the internal results are conditions on a possible separation. The action-model corollary in §7 also uses external mathematics.

## 1. Result

Fix a type $\sigma$, an actual equivalence $R$ without a transversal, and an actual choice for the next unrepresented class. There is a true proposition $g$ relative to which the following holds. We can use any stronger true proposition as well.

* There is an admitted well-order $W$ on stages of type $\sigma t$. Its order type is **independent of the equivalence, selector and stage type** whenever the same guard $g$ works for both constructions.
* The order types with a stable presentation relative to $g$ (defined in §2) are **exactly** the positions of $W$, represented by its strict initial segments. This applies to stable presentations at any admitted type. It does not assume there is a type of all orders.
* The full $W$ has no such stable presentation. It nevertheless supports the modal induction of the recursion note after guarding the edges. Thus its length is strictly below the regular cut in the preceding note.
* From every active occurrence there is a further active occurrence where one new stage lies strictly beyond the transported image of **the whole order**. This conclusion is about the presence of that stage in the action model. It does not assert that the outside set of transported stages is an admitted set.
* The changes of coordinates between different towers for the same guard commute with transport. This last fact allows a symmetry obstruction requiring a pin on the **guard alone**, even where the selector is moved by the arrows.

The proofs below use a restriction of the ordinary tower from the persistent chains note. They do not assume that this restriction coincides with either earlier tower.

## 2. Stability relative to a proposition

Write $\Box_g p:=\Box(g\to p)$. We work at an active point, one satisfying $g$. When we say "later active point" this includes all outgoing arrows with $g$ true at the target, including the identity. A path can pass through points at which $g$ is false. By S4, $\Box_g p$ implies $\Box_g\Box_g p$. The step from $\Box_g p$ to $p$ requires $g$.

For a predicate $Y$ write
$$
 \mathrm{Pers}_g(Y):=\forall b\,(Yb\to\Box_g Yb),\qquad
 \mathrm{WI}_g(Y):=\forall P\,[\,(\forall b\,(Yb\to\Box_g P b))
          \to\Box_g\forall b\,(Yb\to P b)\,].
$$
This is the active version of weak persistence and weak inextensibility. An order $(D,r)$ is **stable relative to $g$** when at every later active point:

1. $r$ is a strict internal well-order on $D$.
2. $D$ has both properties above.
3. For every $a\in D$, its strict predecessor predicate $d_a(b):=g\land D b\land r(b,a)$ also has both properties.

All clauses are expressed as formulas with a leading $\Box_g$. In Lean the well-founded induction hypothesis uses $\forall b(r(b,a)\to P b)$, so the relation must have no unwanted outside predecessors in applications. One can take $r$ restricted to $D$ by definition. The formal theorem needs induction, descent of the cuts under predecessors, and current comparability for the exact isomorphism. These follow for the stable orders just defined.

## 3. The tower and its proper segments

Use $Q(x,y):=\forall z(R(x,z)\leftrightarrow R(y,z))$. This is always an equivalence, and agrees with $R$ at any point where $R$ is an equivalence. Let a choice relation $K(B,x)$ choose one $x$ for each $B:\sigma t$, outside the $Q$-saturation of $B$ when possible. RC at this one pair of types suffices. A suitable $g$ says that $R$ is an equivalence without a transversal and $K$ has this choice property. The only extra hypothesis used in the tower proof is
$$
 \Box_g\forall B\,(X(B)\to f(B)\not\le B)
$$
for the $X,f$ below. This follows by the same reasoning locally at the active points, without applying necessitation to the unboxed RC premise.

Take $X(B)$ to mean necessarily that $B$ is a partial transversal for $Q$ and $B(x)\to g$ for every $x$. Order stages by necessary inclusion $\le$. Define $f(B)$ to adjoin the $K$-chosen element when $g$ holds, it is uniquely chosen and it is outside the saturation. Otherwise add nothing. This is the exact term from the persistent chains note. It maps $X$ to itself progressively, even at inactive points, and strictly progresses on every candidate at active points.

Write $T$ for the ordinary intersection tower closed under $f$ and every existing local least upper bound of a represented subfamily in $X$. The ordinary pivot lemmas give an internal well-order with $a<b$ implying $f(a)\le b$. Put
$$
 M(a):=\Box_g T(a),\quad C_a(b):=M(b)\land b<a,\quad
 W(a):=M(a)\land\Box_g\mathrm{WI}_g(C_a).
$$

At every active point, $M\subseteq T$ and $M$ persists to active points. Strict order of $M$ members persists between active points. Indeed $f(b)\le a$ when $b<a$, this inequality is persistent, and at a later active point $b<f(b)$ again. In particular $C_a$ is weakly persistent for $a\in M$.

The property $W$ is persistent and initial in $M$. To prove the latter, suppose $b<a$ in $M$ and $\mathrm{WI}_g(C_a)$. If every $x\in C_b$ has $\Box_g P(x)$, every $x\in C_a$ has $\Box_g(x<b\to P(x))$. For those not below $b$ this follows by persistence of $b\le x$. Apply $\mathrm{WI}_g(C_a)$ to that conditional and use $b\le a$ at all later active points. This proves $\mathrm{WI}_g(C_b)$. Repeat at the later active points to obtain the claim for $W$. Consequently, at any $a\in W$, $C_a$ is precisely the predecessor predicate of $a$ in $W$, also at every later active point. These proper segments are stable in the sense of §2, by the same argument for their own predecessors.

## 4. Every stable initial part has an endpoint

Suppose $Z$ is at every later active point an initial subset of $M$ with $\mathrm{Pers}_g(Z)$ and $\mathrm{WI}_g(Z)$. Define
$$
  S_Z(x):=g\land\exists a\,(Z a\land f(a)(x)).
$$
Then
$$
  W(S_Z),\qquad \Box_g\forall b\,(Z b\leftrightarrow C_{S_Z}(b)).
$$

First, $S_Z\in X$ because the active union is a union of a chain of partial transversals and the inactive extension is empty. At an active point, for each $a\in Z$ we have $f(a)\le S_Z$ by persistence of $Z$ between active points and emptiness of $f(a)$ elsewhere. If $U$ bounds all current $f(a)$, take $P(a)$ to say $f(a)\le U$. This persists because the comparison is necessary inclusion. $\mathrm{WI}_g(Z)$ gives the same bound on all later active $Z$-members. Therefore $S_Z\le U$, since $S_Z$ is empty at inactive targets. Thus $S_Z$ is the local least upper bound at every active point, so belongs to $M$ by the definition of $T$.

Every $a\in Z$ lies strictly below $S_Z$ by strict progress. If $b\in M$ is outside $Z$, all $a\in Z$ are strictly below $b$ by initiality, hence $f(a)\le b$. By leastness $S_Z\le b$. This proves the asserted segment equality at every active point. $\mathrm{WI}_g$ transfers across this necessary active coextension, yielding $W(S_Z)$.

In particular $\Box_g\mathrm{WI}_g(W)$ is impossible. Otherwise take $Z=W$ to obtain a member of $W$ outside $W$. This conclusion does not say $\mathrm{WI}_g(W)$ itself must fail *at the starting point*.

## 5. Universality by recursion

Let $(D,r)$ be stable at any label type $\alpha$. Define the guarded predecessor relation $e(b,a):=d_a(b)$. It supports boxed modal induction as in the recursion note. Indeed at an active point, ordinary induction over $D$ shows that every member is modally accessible for $e$. If the predecessors of $a$ are accessible, use persistence of accessibility and $\mathrm{WI}_g(d_a)$ to obtain their accessibility at all later active points. Since $e$ has no edges at inactive points, modal progressivity applies. The same argument works at every later active point. It follows that each modally progressive predicate holds on $D$ at every later active point. Consequently all its predecessor requirements hold even at inactive points and for labels outside $D$, proving boxed induction on the entire label type.

Use the checked modal recursion theorem to obtain $F$ with the following equations of **entities** for all $a$:
$$
 F(a)=S_{Z_a},\qquad Z_a(b):=\exists d\,(d_a(d)\land F(d)=b).
$$
The recursion operator is necessarily local. If two histories necessarily agree as stage entities on the relevant predecessors then their image predicates are necessarily coextensive, and hence identical by Intensionality. Applying the term for $S$ gives the same stage.

By ordinary induction on $D$ prove for every $a\in D$
$$
 \Box_g\left(W(F(a))\land\forall b\,(Z_a(b)\leftrightarrow C_{F(a)}(b))\right). \tag{1}
$$
At the step, $\mathrm{WI}_g(d_a)$ applies to the assertion inside (1) about the predecessors. Thus all their matches hold at all later active points, even for new predecessors. At each of those points $Z_a$ is an initial part of $M$: each matched stage has exactly the images of the earlier labels below it. The image under the term $F$ inherits weak persistence and weak inextensibility from $d_a$. For the second assertion test any $P$ on the image by $d\mapsto P(F(d))$ on $d_a$. Now §4 applies, proving (1) by the recursion equation.

Use $\mathrm{WI}_g(D)$ once more to obtain the matches for the whole domain at all later active points. The full image has the same two properties and is initial in $M$. By §4 it is exactly $C_c$ for some $c\in W$, and the equality of the image and $C_c$ holds at all later active points. The map is strictly increasing by (1), and is injective by linearity. It reflects strict comparison by the description in (1) and injectivity. These conclusions apply at each active point. This is the exact isomorphism, using a single term-valued map, without making any choice of a representative of an ordinal code.

Conversely §3 showed each $C_c$ for $c\in W$ is stable. The asserted characterization follows. In particular two towers for the same $g$, even at different types, have the same order type. If one were shorter, the longer would have a stable proper segment isomorphic to the whole shorter one. By universality this segment in turn would be isomorphic to a proper segment of the shorter one, impossible by internal induction. This uses ordinary comparison of admitted well-orders by initial isomorphisms as in the regular cut note.

The set $W$ itself satisfies all the guarded predecessor conditions used for modal accessibility. Therefore $W$ supports the fixed subset-dependent choice principle of the regular cut note. Applying the extension lemma to the original failed $E$ gives a copy on $\sigma$, good in the sense of that note. Its position is strictly below $\Theta$.

## 6. Transport of positions

Work now in an action model of C. As usual, parameters in the target are transported ones. The unique isomorphism between any two such orders for the same guard commutes with transport, in the following precise sense.

Suppose $a$ and $b$ correspond in the two orders now. Their predecessor segments are stable. Use §5 with source $C_a$ and target the second tower. The resulting endpoint must be $b$ since two distinct initial segments of a well-order cannot be isomorphic. At every later active point the *transported* endpoint and the transported $a$ still have isomorphic predecessor segments by the necessary image assertion and (1). Thus the later comparison again matches those transported positions. This reasoning uses the unique isomorphism calculated at the target. It need not presume persistence of the originally chosen graph of an isomorphism.

From any active occurrence there is an active arrow with the entire image strictly bounded. By §4, at some later active point $u$ the local $\mathrm{WI}_g(W)$ fails. Fix a predicate $P$ witnessing this failure. Every current $a\in W$ has $\Box_g P(a)$, but at a further active point $v$ there is a $b\in W$ with $\neg P(b)$. This $b$ cannot be below the transported $a$, since $\mathrm{WI}_g(C_a)$ gives $P$ at every later active member below it. Nor can it equal the transported $a$. Thus the arrow from $u$ to $v$ strictly bounds the image, and persistence gives the same result for the composite from the starting point. There is no appeal to external well-foundedness.

## 7. A pin on a truth instead of a selector

Suppose a one-object model has a true guarded region as above and that a finite set $P$ pins $g$ as a proposition. This means $hg=kg$ whenever arrows $h,k$ agree on $P$. The pins may be on an external base if the required condition on active arrows below holds. If the base consists of individuals, strengthen $g$ by adding pairwise distinctness on $P$. The strengthened guard is still pinned by $P$ and every active arrow is injective on $P$. We assume this last injectivity directly for an external base.

Let $H$ be the submonoid fixing $P$ pointwise. Its arrows preserve the guard, though they can move the parameters of the tower. For each $h\in H$, first transport a stage to the tower for the new parameters, then identify that tower with the original one by the unique order-isomorphism from §5. This gives an increasing injection on **one fixed order**. By §6 the comparison isomorphisms commute with transport, so these injections form a monoid action.

If all finite permutations are present, correct a bounded arrow by postcomposing with a finite permutation taking its images of $P$ back to $P$ pointwise. The resulting member of $H$ still acts with bounded image, since the correction carries the bound to a bound. The cancellation arguments in the persistent-chains note now contradict this for all self-maps, all finite modifications of the identity, and all surjections of an infinite well-orderable set. No support condition on the selector, $R$, or the stages is used.

**Example of the scope.** Suppose a one-object model on one of those monoids satisfies RC at the point, but has some failed equivalence on $\sigma$. Then coextension on properties of $\sigma$ has no transversal, by the ordinary quotient argument with RC. This relation is given by a closed term, so is the same after every arrow. There cannot be a membership selector at type $\sigma t$ that continues to be a selector throughout any true finitely pinned guard. For otherwise use it at the property type to choose outside already met coextension classes, permitting every value if there is no remaining class. The resulting step works throughout that guard, contrary to the theorem. In particular a single selector working necessarily is impossible on those frames, even if its transport varies. This reasoning does not exchange $\Box\exists K$ for $\exists K\Box$.

## 8. Verification and limitation

`Heights.lean` checks the guarded stage argument, including `sumSegment`, `sumHeight`, `bounded`, `heightInitial`, `notRigid`. `UniversalHeight.lean` checks the modal recursion application, including `matchAll`, `universal`, `exactCopy`, `stableSegment`, `heightAccessible`. All 53 theorems in the two files pass both repository audits in Lean 4.33.1. The comparisons between two towers, the regular cut consequence, and the action-model corollary above are mathematical arguments using those results.

The order type is independent of the parameters **for a fixed guard**. An unboxed application of RC gives a guard which can depend on the selector. It gives no immediate reason that the guard should be pinned, or that its transports should lead to comparable positions in one fixed order when the guards differ. That distinction prevents the symmetry argument here from resolving arbitrary C.
