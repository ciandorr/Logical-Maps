# Elementary extensions preserving every old well-ordered field

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

The language is the relational system of Logical Maps. Throughout, $M$ is a **countable** evaluation model of C with the unboxed RC schema, in the first-order typed algebra language with operations for terms and valuation at type $t$. Write $p\le q$ for $\Box(p\to q)$. Truths are proposition entities holding at the evaluation point. An admitted field is specified by a predicate with its current extension. An old field $J$ **stays fixed** in $N\succ M$ if
$$
       \{i\in N:N\models Ji\}=\{i\in M:M\models Ji\}.
$$
Domains in such formulas are always taken at the appropriate type. An extension **preserves the old well-orders** if every old field admitting an actual well-order stays fixed. Of course any old graph on it then has exactly its old extension on old inputs and outputs. A current single-valued total graph on it has no new outputs either.

## 1. Three types of extension

All three are generated over $M$ by one element, using the definable functions of §2. The following are equivalences.

1. For an actual equivalence $E$ on $\sigma$ and field $T$ there is no admitted partial transversal meeting every class intersecting $T$ iff some elementary extension preserving the old well-orders contains $a\in T$ in a class disjoint from every old partial transversal, evaluated in the extension.
2. There is no well-orderable basis of truths iff some such extension contains a truth $a$ with no old true $p\le a$. A basis means a field of truths with a member refining each truth. More generally for a field $A$ of truths, such a new $a$ can be required to belong to $A$ iff no well-orderable field of truths refines every member of $A$.
3. Every well-orderable family of truths has a common true refinement iff some such extension contains a truth $a$ with $a\le p$ for **every** old true $p$. This equivalence allows the trivial extension when the common refinement already exists. In a separating model it cannot exist in $M$ since it would witness Vicinity.

Items 2 and 3 describe different comparisons with the old truths. For 3 one can specify exactly which old fields at all types stay fixed. See §§5–6.

In each converse dispense with the extension construction. A witnessing partial transversal in 1 still works in an elementary extension. In 2 a well-ordered refining family would still supply a refining member there, necessarily old by preservation. In 3 a well-ordered wide family would still lack a common refinement although its members are exactly the old ones. Here wide means having no common true refinement.

## 2. The countable construction

Use the first-order language on the fibre itself. Each formula in it with parameters translates to an expression with the same current truth in the typed language. For instance a truth-predicate atom on a term of type $t$ translates to the term itself. Each equality translates to identity. Quantifiers range over the fibre sorts. Every definable unary set is thus admitted by predicate abstraction, with no assertion of extensionality of the abstraction in its defining parameters.

In $M$ fix one membership selector at each type, using the equivalent formulation of RC. For any first-order witness query with parameters, abstract its predicate in the output variable and use its selector. If no output is available, use the whole sort instead. This defines a total Skolem function **by a graph**. The same definition works in elementary extensions. All compositions have first-order definable graphs. In a larger model, the closure of $M,a$ under them and under terms is elementary by the witness criterion. Write it as $M(a)$. Its elements are exactly the objects uniquely definable over $M,a$.

Work with definable sets of prospective generators over $M$, and a notion of positivity which excludes the empty set, passes to supersets and satisfies the following two properties.

* On partitioning a positive set by a unary test, at least one part is positive.
* If a positive set is covered by a definable family indexed by an old field to be kept fixed, some intersection with a member of the family is positive.

Enumerate all unary tests with old parameters, and every choice of an old field $J$ to be kept fixed and a graph $F(x,i)$ of a definable function over $M$. At a test, shrink to a positive part deciding it. At a graph, first decide if the output is in $J$. If it is, the partition by its value has a positive cell by the second clause. Shrink to such a cell. Allow any countable list of additional requirements each dense under passing to positive definable subsets. This is an external countable construction. It takes no limit intersection in $M$.

The descending sets specify a complete type, finitely satisfiable in $M$. Compactness with the elementary diagram supplies $a$ in an elementary extension. Every formula of its type defines a positive set back in $M$. In $M(a)$ every member of an old $J$ has the form $F(a)$ as above, so is an old constant. This proof concerns first-order elementary extensions, and uses no transfer of a fixed Skolem choice along a modal arrow. When a diagram of actions is needed one may realize the type in an elementary extension of that diagram. The resulting singleton hull in the base fibre has the stated preservation property. The whole enlarged base need not have it.

## 3. A class missed by all old partial transversals

Call a field covered if some single partial transversal meets every class touching it. Its representatives may lie outside the field. Take positive to mean not covered. Covered fields are downward closed and closed under finite unions by taking one partial transversal first and skipping its classes in the second. They are closed under admitted unions indexed by any well-ordered field. By RC on the predicate type choose one partial transversal for each field. On each class take the representative supplied by the first index whose chosen partial transversal meets it. This is an admitted predicate by comprehension. The index depends only on the class. This is precisely CoverLift.combine.

Thus both properties of §2 hold. For each old partial transversal remove every class it meets, a covered subfield. This is dense, by finite union. The class of the resulting $a$ omits all old points, by taking singleton partial transversals. More strongly it still omits all members of the old partial transversals as interpreted in any further elementary extension containing $a$. Taking $T$ to be the full type gives the failure of TC in item 1 directly.

## 4. Escaping all old true refinements

Call a field $A$ of truths thin when there is an admitted well-orderable field $B$ of truths such that each member of $A$ has a refinement in $B$. Take positive to mean nonthin. Thin fields are closed under well-ordered unions. By RC at the predicate type on truths, choose refining fields for the pieces. Their union is well-orderable by the proof of OrderedCovers.union, selecting orders by another RC instance and ordering elements by first appearance and then the chosen order. Each cone $\{q:p\le q\}$ for true $p$ is thin using the singleton $p$. Thus the removal of each old cone is dense. This proves item 2. In particular, if BWO fails one can take $A$ to consist of all truths.

There is a useful open version. Apply this argument to $A=\{\Diamond b:b\text{ true}\}$. The absence of a well-orderable family refining each member of this $A$ gives, in the extension, a true $b$ for which every old true $p$ has $\Diamond(p\land\neg\Diamond b)$. Here use the witness $b$ for the defining test of $a\in A$, so $a=\Diamond b$. The converse follows as in §1. With failure of Vicinity and no wide well-orderable family the condition holds, since a common refinement of a refining family would witness Vicinity.

## 5. A truth refining all old truths

Call an admitted field $J$ narrow if every admitted partial single-valued graph from it to true propositions has a common true refinement of all its values. Thus every well-ordered field is narrow under the assumption in item 3, by taking the image ordered by least preimages. Use as positive sets of truths the fields refining every truth. Intersecting one of these with the truths below a specified true $p$ preserves positivity, by taking intersections with $p$ in the query. If $A\cap B$ fails positivity, some true $p$ has no refinement in it, so $A\setminus B$ is positive when $A$ is.

Suppose a positive $A$ is covered by an admitted family indexed by narrow $J$ and none of its pieces in $A$ is positive. For each index use RC at $t$ to choose a truth lacking a refinement in the corresponding piece. Narrowness gives a common true refinement of the chosen truths. Any refinement of that common truth in $A$ contradicts the cover. Thus §2 applies to **all old narrow fields**, whether well-orderable or not. Demand $a\le p$ separately for each old true $p$. This proves the forward direction of 3 and the stronger preservation assertion.

Conversely **every** such extension must enlarge every old field that is not narrow. Take a witnessing graph in $M$. In the extension there must be an input of this field whose output is not refined by $a$. This input cannot be old since any old input with an output in the extension has the very same old output by elementarity and functionality. Hence the extension constructed here fixes exactly the narrow fields. This characterization does not need the absence of wide well-orderable families. When such a family exists the construction with narrow fields still works, and some old well-order must grow.

In a separating model there is also no true $p$ of $M$ with $p\le\Diamond a$. Otherwise $p\le\Diamond q$ for each old true $q$ by monotonicity and $a\le q$. These individual implications hold in $M$ by elementarity, contradicting failure of Vicinity. Consequently for each true $p$ in $M$ we have $\Diamond(p\land\neg\Diamond a)$ in $M(a)$. By compactness with the action diagram there is in an enlargement a single arrow elementary on $M$ sending $a$ to the bottom proposition. In the other direction **every** arrow where $a$ holds is elementary on $M$, since each formula on old parameters or its negation is an old truth. The two statements concern different arrows.

## 6. Narrow fields and selection

Narrowness passes to subfields and through single-valued partial graph images. An admitted family of narrow fields indexed by a narrow field has narrow union. Given a graph into truths on the union, choose a true bound for its restriction to each piece by RC, then bound these bounds. This also works on indexed pairs. In particular a true assertion on each pair of labels from a narrow field can be pinned throughout a single true condition, omitting pairs where it fails now.

Suppose the classes of $E$ meeting $T$ have names $L(i,-)$ on narrow $J$ in the sense of [class-labels](class-labels.md). That is, for each $x\in T$ some $i\in J$ has $L(i,-)$ currently coextensive with $E(x,-)$. Pin coextension of the names on every pair of labels where it holds. With the resulting true $p$, the terms $\lambda z.(p\land L(i,z))$ are identical for names of the same class by Intensionality. Applying a membership selector gives a partial transversal covering $T$. In particular every narrow field $T$ is covered, by using $T$ itself as labels and $E$ as names. It also has $\mathrm{TC}[T]$, by applying the argument to an equivalence with singleton classes off the field and adding those singleton classes.

With no long order as in [no-long-order](no-long-order.md), each narrow field is therefore bounded for the length comparison $\Omega$. With no wide well-orderable family and the original failed equivalence this gives the inclusions
$$
  \text{well-orderable}\ \Longrightarrow\ \text{narrow}\
  \Longrightarrow\ \mathrm{TC}[T]\ \Longrightarrow\ \Omega\text{-bounded}.
$$
The truth sort fails narrowness in any separation, as seen from the identity on true propositions. No converse inclusion is used.

## 7. Two models of size $\aleph_1$

In the ordinary external metatheory with choice, iterate 1 for $\omega_1$ steps, taking unions at limit stages. Each starting stage is countable. By the elementary chain theorem each stage is elementary in the union, and every old well-order stays fixed at all later stages. Thus in the final model **every admitted well-order is externally countable**. The construction can be scheduled to give $\aleph_1$ distinct $E$-classes touching every positive field. In fact one can use every failed equivalence with every uncovered field at every type. At a stage list the countably many requests present. Assign to each pair of stage and list entry an unbounded set of later stages, disjoint for different pairs. Such a schedule is given by partitioning $\omega_1$ into $\aleph_1$ subsets of size $\aleph_1$ and ignoring entries before their stage. Fill unused steps by the original failure. At each use the class avoids all earlier points. This proves the assertion for the union since every definable request with parameters occurs at a countable stage.

Under the assumption of 3, one may interleave the construction of 3 as well, giving a **single** such model in which every externally countable collection of truths has a common true refinement. Every such collection lies in a countable stage, hence is refined at some later step of kind 3. In fact every externally countable collection of objects is contained in an elementary submodel on which one truth guarantees elementary transport. This works for arbitrarily many formulas of the countable language. Every individual set of parameters in the collection is old at that step. Neither statement assumes that the collection itself is admitted. There is a strictly decreasing externally coinitial sequence of truths of length $\omega_1$ from the steps of kind 3. At each such step take the new common refinement $a$ and choose some true $q$ with $\Diamond(a\land\neg\Diamond q)$ by failure of Vicinity. The next common refinement refines $q$ as well. The possible false events $a\land\neg\Diamond q$ are pairwise incompatible. At each occurrence of one of them the transport is elementary on the corresponding previous stage.

A different iteration, **using only 3**, keeps every narrow field fixed and gives size $\aleph_1$ to every nonnarrow field by §5. The distinction is useful when the field of truths is bounded for $\Omega$ as in [guarded-orders](guarded-orders.md). In that case this second iteration has the additional property that **all positions of $\Omega$ in the union already occur in the first model**. Likewise, if only the truths below some true $d$ are bounded, begin there and require every new common refinement to refine $d$.

Indeed in $M(a)$ any new well-order code is the value at $a$ of a graph over $M$ on truths below $d$, restricting to inputs with a code as output. Its length therefore lies below a single old bound. All positions below that bound have labels on a fixed old well-ordered field, by cutting off initial segments of the bounding code. This representation remains exhaustive by elementarity and its field has not grown. The length is thus old. This is about positions and allows new codes. Iteration proves the assertion for the union. In this model the positions of $\Omega$ form an externally countable order, with no greatest position, and the true propositions still have external coinitiality $\aleph_1$. A countable coinitial family together with a common refinement would imply Vicinity. No assertion is made that the external order of positions is well-founded.

For comparison, when there is no long order, regardless of narrowness, one can iterate a different choice of positivity over $\Omega$. Use as positive fields of codes the ones with cofinal lengths. A cover by bounded fields indexed by an $\Omega$-bounded field is bounded by choosing bounds and bounding their image as in [no-long-order](no-long-order.md). Pass to the part strictly above each old code in turn. Section 2 gives a new length strictly above every old one and preserves all $\Omega$-bounded fields simultaneously. In the union of an $\omega_1$-iteration the length order has external cofinality $\aleph_1$ and all its strict initial segments are countable, by the argument with cuts. If the truths are $\Omega$-bounded, this iteration keeps all of them fixed. It has different preservation properties from the preceding construction.

## 8. A one-sided splitting lemma

Return to item 1 and take its complete type over $M$. Let $D$ be any admitted field over $M$ containing its realization $a$, and $p$ any true proposition in $M$. Then in $M(a)$ there is $y$ with
$$
 D(y)\land E(a,y)\land
 \Diamond\big(p\land D(y)\land\neg(D(a)\land E(a,y))\big).
 \tag{1}
$$
There is no basis hypothesis. The conclusion holds at every realization of the type in any elementary extension.

Here is the underlying internal lemma. Put $Q(x,y)=\forall z(E(x,z)\leftrightarrow E(y,z))$ and $s=p\land\mathrm{Equiv}(E)$. Use the field of labels
$$
 D(x)\land\forall y\big((D(y)\land E(x,y))\to
              \Box_s(D(y)\to D(x)\land Q(x,y))\big).
$$
Use $L(x,z)=D(x)\land E(x,z)$. Two labels naming the same class are equivalent at the current point. The displayed conditions in both directions imply $\Box_s\forall z(L(x,z)\leftrightarrow L(y,z))$. The class-label argument of §6 now gives a partial transversal covering this field without any size assumption on it. Every $x$ in $D$ failing the conclusion of (1) belongs to the field, by the equivalence laws wherever $s$ holds. Thus all such exceptions are covered. Since the partial transversal exists already in $M$ for old $p,D$, none meets the class of $a$. This proves (1).

If every truth in $M(a)$ is refined by a truth from $M$, one may replace the last conjunct of (1) by
$$
            \Diamond\big(u\land D(a)\land D(y)\land\neg E(a,y)\big)
 \tag{2}
$$
for **any** true $u$ in $M(a)$. Take an old $p$ refining $u\land D(a)$ and apply (1). BWO suffices by §1 since the old basis stays fixed. In the absence of this coinitiality some true $s$ in the hull is uniquely definable from $a$ over $M$ and has no old true refinement. No old definable neighbourhood of $a$ on which its defining graph gives truths can have those outputs refined by a well-ordered family of truths in $M$, or an old member would refine $s$ by preservation. More precisely, in the type construction one can insist that for every old well-ordered family and every such graph, some old neighbourhood of $a$ has no output refined by that family whenever no old truth refines $s$. This follows by taking that test in the complete type.

## 9. Splitting a pair of equal types

Suppose the old truths are coinitial in those of $M(a)$. Use the full first-order type $r$ of $a$ over $M$. There is a diagram with an enlarged base containing $a,b$ of type $r$ in a single $E$-class and a transport $k$ splitting them into distinct classes, elementary on the two individual hulls $M(a),M(b)$ separately. Both singleton hulls preserve every old well-ordered field, and they are canonically isomorphic over $M$ by matching the outputs of the same defining formulas. The joint hull need not preserve the fields.

To see this, start with an action diagram realizing $a$, naming the elements of its singleton hull as needed. Require $E(a,b)$, $r(b)$, that $k$ satisfy all true propositions on $M$, and that it separate $a,b$ for $E$. For a finite part of $r(b)$ take the intersection of the corresponding predicates as $D$. Use (2) for the conjunction of the finitely many required old truths as $u$, including equivalence of $E$. This is true in the singleton hull and hence in the base by elementarity. The modal clause supplies a suitable arrow. Compactness supplies the diagram. For each true proposition of either singleton hull, some old true proposition refines it by the hypothesis and the isomorphism. Hence it holds at the target. The formula and negation test gives elementarity on each hull. The intersection of the hulls has no point in the common class, since such a point would remain equivalent to both images. Moreover if $M$ has a well-ordered basis then the joint hull **must** add members to it. Any basis member refining $E(a,b)$ there is absent from either individual hull, by the split. The same argument applies to a basis member refining $Q(a,b)$.

For BWO, the stronger iteration of [protected-classes](protected-classes.md) §6 is available with this same prescribed type $r$. For every old $D$ in the type, apply OpenClass.goodStuck in $M$ to the guard relation $G(y,q)$ given by $q=D(y)$ for $y\in D$, and $q=\top$ otherwise. It covers the stuck anchors by one old partial transversal. Thus $a$ remains unstuck in $D$ in any larger elementary extension, including against guards with new parameters. At a further step we can therefore require that the separating arrow preserve **every true proposition of the entire preceding base**, while asking a new partner to realize $r$. Take the previous $a$ as anchor and use the finite intersection $D$ and the conjunction of the finitely many required truths as the guard. Compactness works again, with elementarity on the new singleton hull as before. Earlier added partners remain in the anchor class at the target. As in the cited note a back-and-forth identification can produce endomorphisms fixing earlier bases. Each new joint comparison now requires a basis member outside the whole preceding base.

## 10. Verification and boundary

[PositiveType.lean](../lean/PositiveType.lean) verifies 12 lemmas on the covering ideal, stabilization and (1). [GuardSize.lean](../lean/GuardSize.lean) verifies 15 on narrowness, refinement, the forced new input, unions and selection on labels. [FreshValue.lean](../lean/FreshValue.lean) verifies seven on thinness, union, partitions and escape. Both repository checks passed. The model-theoretic constructions and consequences are mathematical proofs, using external choice, first-order compactness and elementary chains. They require countability at the steps of §2. In particular the same argument does not give an iteration past $\omega_1$ while preserving an arbitrary earlier well-order.

These results restrict possible countermodels. They do not yet give either a proof of TC or a construction of a model satisfying RC without TC. In particular, the split in §9 enlarges the joint model. Excluding the split by applying the preservation property of a singleton hull to that joint model would be invalid.
