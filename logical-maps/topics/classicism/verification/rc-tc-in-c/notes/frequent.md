# Recurring selector outputs and the least size of a wide family

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

Use the unboxed principles in C at the evaluation point. Suppose there is a well-orderable basis $B$ of truths, so for every true $p$ some $b\in B$ has $b\le p$, where $\le$ denotes necessary implication. Assume $B$ is wide, meaning it lacks a true common refinement. In the separation problem any basis is wide, since a common refinement would witness Vicinity. Assume RC at all types. All assertions about orders, maps, subsets and sizes below are internal to the evaluation point.

## 1. A size threshold

Let $\mu$ be the least length of a well-ordered wide family of truths. It exists. Take one well-ordered wide family and look among its initial segments, including itself, for the shortest length **of which there exists some** well-ordered wide family. This minimum can be taken using the labels of the order and quantifying over presentations and order isomorphisms. It is least among all presentations by ordinary comparison. The length is an infinite initial ordinal, since a bijection from a shorter order would enable reordering. It is regular. Otherwise a cofinal map from a shorter order gives a cover by proper segments, each with a common true refinement. Choose such refinements by RC. They have a common true refinement by minimality, contradicting width. There is no last element since one more truth can be handled by conjunction.

**Theorem.** For every admitted field $T$ on any type $\sigma$, the following are equivalent.

1. No copy of $\mu$ injects into $T$.
2. Every well-orderable subfield of $T$ is narrow. A field is narrow when every partial single-valued graph from it to true propositions has a common true refinement of all outputs.
3. $T$ is narrow.
4. $T$ has a well-order of length less than $\mu$.

In particular a non-well-orderable field contains a well-orderable subfield at least as large as $\mu$. Every class of an equivalence which has no copy of $\mu$ is individually well-orderable. There is no claim of a simultaneous assignment of these well-orders on the quotient by an arbitrary equivalence.

For the easy implications, a well-order on a subfield of $T$ orders the image of any partial function by least preimages. If the image is wide, this orders a wide family, and the first preimages embed a copy of $\mu$ into $T$. Conversely given an injection of a presentation of $\mu$ into $T$, assign the corresponding truths back to the image subfield. This is a wide family on a well-orderable subfield. Thus 1 and 2 are equivalent. Condition 3 implies 2 by restricting to a subfield, and 4 implies 1 by comparison. It remains to show that 2 implies well-orderability of $T$. Once that is proved, 2 implies 3, and the well-order on $T$ must have length below $\mu$ by 1.

## 2. A choice of blocks independent of the current description

Fix a membership selector graph $K$ at $\sigma$. For an inhabited predicate $X$ whose current members lie in $T$, consider, for each $b\in B$, the actual unique output
$$
           f_X(b)=K(\lambda z.(b\land Xz)).
$$
Here function notation only describes a graph at the point. Each output belongs to $X$ because $b$ is true. Say $x$ recurs for $X$ if
$$
 \forall u\big(u\to\exists b\,(B(b)\land b\le u\land f_X(b)=x)\big).
 \tag{1}
$$
This is cofinality for refinement. It has no direct dependence on the order chosen for $B$. Let $C_X$ denote the field defined by (1), using the predicate that the masked request is inhabited by $x$ and selects it as the graph test. In particular $C_X$ is empty for empty $X$.

* The entire range $S_X$ of $f_X$ has a well-order by least preimages in $B$. The field $C_X$ is a subfield, hence well-orderable as well.
* If $X,Y$ are coextensive now, $C_X,C_Y$ have exactly the same current members. Indeed let $e=\forall z(Xz\leftrightarrow Yz)$, a truth. Whenever $b\le e$, the two masked requests are **identical as predicates** by Intensionality. For (1) at $Y$ use (1) at $X$ with $u\land e$. Reverse the roles to get the converse. There is no claim that the two ranges $S_X,S_Y$ are the same.
* Assuming 2, $C_X$ is nonempty whenever $X$ is. If every $x\in S_X$ fails (1), choose by RC at $t$ a truth $u_x$ below which $x$ is never chosen for this request. Since $S_X$ is well-orderable in $T$, it is narrow. Take a common true refinement of the $u_x$ and a basis member $b$ refining that. The output $y=f_X(b)$ belongs to $S_X$, contradicting the condition at $u_y$.

The last conclusion produces a nonempty well-orderable block of instances. There need be no invariant choice of one instance, nor even an invariant choice of an ordering of the block. The order used to prove existence may depend on the description of $X$.

## 3. Removing the blocks

No partial single-valued map from $T$ can cover $B$. For if one did, choose one input for each $b$ by RC at $\sigma$. The image of the chosen inputs is well-orderable by the order of $B$. On this image the original map gives the wide family $B$, contradicting 2.

Use ordinary current-history recursion along the chosen strict well-order of $B$. At label $i$ let
$$
 X_i(z)=Tz\land\neg\exists j\in B\,(j<i\land H_j(z)),
 \qquad
 H_i=C_{X_i}
$$
in current extension. Agreement of earlier rows in extension gives coextension of the requests and hence of the resulting blocks by §2. This is exactly the substitution property of CurrentRec. The checked version uses OutputBlocks with the relation (1) as its rule. That recursion includes outputs on all coextensive descriptions supported on $T$. The displayed request is one such description and the other descriptions give the same block in extension.

The blocks are disjoint and well-orderable. If anything is left over, every request was inhabited and every block is nonempty. Sending a member to its block index is a partial function on $T$ onto $B$, impossible. Hence they cover $T$. Apply RC at the type of comparisons on $\sigma$ to pick a well-order of each block, now indexed by actual labels in $B$. Lexicographic order by index and then block order is a well-order of $T$. This completes the proof. It only uses choice at $\sigma,t,\sigma\sigma t$ once the basis is given.

## 4. Further consequences and checks

The result relates to [fixed-fields](fixed-fields.md). Under the wide basis assumption, the elementary extension there which adds a single common refinement of all old truths keeps fixed precisely the old fields with a well-order of length below $\mu$. In particular it is forced to enlarge **every** old field admitting no well-order. This statement concerns the extension of §5 there, which is not required to preserve all old well-orders in the present case.

There is also a direct closure proof for narrow index fields and covered pieces under the basis assumption. Suppose $(T_i)_{i\in J}$ is a family of fields each covered by a partial transversal of $E$, with $J$ narrow. Choose witnessing partial transversals $V_i$ by RC. Let $D$ be the union of the $V_i$. For fixed $x\in D$, the truths $E(x,y)$ as $y$ ranges over $D$ in its class are indexed by a partial single-valued graph on $J$. Indeed each $V_i$ contributes at most one $y$ there. Thus there is a true $r$ with $\Box(r\to E(x,y))$ for all these $y$. This makes every such $x$ blocked in the sense of [protected-classes](protected-classes.md) §3 with the constant true guard. The blocked field has a transversal by the basis criterion, so $D$ has a partial transversal meeting every required class. This also follows, under the wide basis assumption, from the well-orderability of $J$ and CoverLift.combine.

[Frequent.lean](../lean/Frequent.lean) proves 12 theorems, including every step of §§2–3, with both repository checks. Its hypothesis limited is exactly 2. [NarrowPieces.lean](../lean/NarrowPieces.lean) checks six for the direct closure argument. Comparison at the least length, regularity and the elementary extension application are mathematical arguments.

If $\mu$ is the length of the naturals, 4 concerns only finite fields. The argument does not prove well-orderability of fields containing a copy of $\mu$. On such a field it may be possible for the selected values to keep changing, so that no single value satisfies (1). Without a well-orderable basis, well-orderability of the range in §2 also remains unproved.
