# A regular uncountable cut forced by a failure of Transversal Choice

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

The background is the relational system of Bacon and Dorr's C. RC is the unboxed all-types schema. This is a necessary condition on a countermodel. There is no assumption of a well-ordered quotient of the failed equivalence relation, no Barcan principle and no external correctness assumption on the well-orders.

## 1. Result and exact dichotomy

Fix a type $\sigma$ with a failed equivalence $E$ at the point. There is a single definable prewellordering $\Theta$ of codes of type $\sigma\sigma t$, with the following properties. All ordinal terminology is internal. A position is an equivalence class of codes. Statements about positions are expressed by quantifying over codes.

* There is no last position. Every nonempty admitted family of codes has a least position. Every strict initial segment determined by a position is represented by a well-order on a subset of $\sigma$, and has a transversal on codes.
* **Regularity.** No such smaller segment maps cofinally into the positions of $\Theta$. This includes maps specified by arbitrary admitted relations single-valued only up to order-isomorphism, with no prior choice of a code for each assigned position. In particular no shorter segment has the size of the whole order.
* There is no internally countable cofinal sequence. In fact the same holds for any index order supporting the fixed choice principle defined below. This includes the modally accessible well-ordered labels of the earlier recursion note.
* Every shorter order permits dependent choice of **subsets of a fixed type of finite lists**, for all serial requests respecting current agreement. This principle is unchanged through the iteration, with no increase of output type as one takes sums of shorter lengths.

Consequently there are two cases.

1. The equivalence of having the same position has no transversal on the good codes. This is a failure of TC with a regular internally uncountable ordered quotient, all of whose proper segments admit transversals.
2. There is a transversal on codes. With its induced ordering it gives an actual internal regular uncountable initial ordinal on which the displayed dependent choice principle fails, although it holds at every shorter length. In this case there is an actual request, serial and respecting current agreement on earlier choices, having no solution through the full length. RC still supplies a family of separate solutions through the proper segments.

The alternatives need not exclude other failures elsewhere. Case 2 is a claim about the *particular* quotient constructed here. Neither case has been eliminated.

## 2. One fixed size of output

Write $T$ for an admitted predicate on a type $\tau$. We will need an element of $T$ and an admitted relation $L(x,t,w)$ coding pairs from $\sigma\times T$ by elements of $T$. It suffices to have
$$
 \forall x,t\in T\ \exists w\in T\ L(x,t,w),\qquad
 L(x,t,w)\land L(y,u,w)\ \Longrightarrow\ x=y\land t=u
$$
where $x,y$ range over $\sigma$ and $t,u,w$ over $T$. One pair may have multiple codes.

Here is a construction not requiring an injection of $\sigma^2$ into $\sigma$. Take any admitted nonempty strict order of markers $(M,<)$ at a type $\beta$, transitive, irreflexive and with a higher marker above every marker. The Frege numbers at an infinite type suffice. In the application, $\sigma$ must be infinite, since an internally finite type can be well-ordered and its equivalence classes then have least members. The number presentation and this use of internal infinity are as in the earlier reordering note and the [Logical Maps Frege iteration](https://github.com/zwlgzwlg/Logical-Maps/blob/main/logical-maps/topics/classicism/writeups/relational-choice-r-implies-transversal-choice-r.md).

Use $\tau=\beta\sigma t$. Let $T$ be the least predicate containing the empty graph and closed under
$$
 G \longmapsto G+(i,x) := \lambda j y.\ G(j,y)\lor(j=i\land y=x)
$$
when $i\in M$ is above every occupied marker in $G$. As usual take the intersection by universal quantification over admitted predicates. These are internally finite lists with increasing marker labels. They need not use consecutive labels. Each list is empty or obtained by one last addition to a list: the predicate saying both that it belongs to $T$ and that it has this decomposition is inductive. Every list can be extended because all its occupied markers lie in $M$ by induction, and one can move above its last marker.

**Actual coextension implies identity for these lists.** If two last additions are coextensive then the added markers agree. Otherwise each last pair must have occurred in the other's earlier list, so each marker would be strictly below the other. At the common last marker the letters agree, since neither old list had that marker. On deleting the last pair the old lists are coextensive. Induct on the first list, with the second arbitrary. In the empty case a last addition is impossible on the other side. In the step case equality of the old lists follows by induction, then equality of the new lists by congruence of the exact addition term. This does not use extensionality for arbitrary predicates.

Take $L(x,G,H)$ to say that $H$ is one such last addition of $x$ to $G$. The argument gives the required disjointness, including identity of the old lists. This is checked by `lastMatch`, `wordsUnique`, `canExtend`, `wordPacking`, `wordsAlphabet`.

## 3. Dependent choice of sets

For a label order $(A,q)$ on type $\alpha$, let $\mathsf{S}(A,q)$ mean the following. For every admitted request $U(x,H,Y)$, where $H:\alpha\tau t$ and $Y:\tau t$, assume

* for all $x\in A$ and every $H$, some $Y$ is allowed;
* at such $x$, agreement on $T$ of all predecessor rows of $H,H'$ and agreement on $T$ of $Y,Y'$ imply $U(x,H,Y)\leftrightarrow U(x,H',Y')$.

Then some admitted $H$ satisfies $U(x,H,H_x)$ for every $x\in A$. There is no need to have an object-language type of extensional sets. This is one formula, `setDC`, with $T$ fixed. It asserts actual agreement only, and both extensionality conditions are explicit.

Ordinary current-history dependent choice at output type $\tau t$ implies $\mathsf{S}$. Given an ordinary graph of chosen predicates, read a row by taking the union of the predicates in that row. For a unique output the read row agrees on $T$ with that output. Hence the modal recursion theorem and local RC imply $\mathsf{S}$ on every modally accessible set of labels. This implication is `fromDC` together with `Blocks.fromAccessible`.

Conversely $\mathsf{S}$ implies ordinary current-history dependent choice at output type $\sigma$. Fix $z\in T$ and represent $v$ by $I_v=\lambda w.L(v,z,w)$. The $T$-parts of these predicates are nonempty and disjoint. Read a trial history as a graph by intersection of each row with the $I_v$ on $T$. Ask for a row agreeing on $T$ with some $I_v$ for an allowed $v$ of the ordinary request on that graph. The hypotheses of $\mathsf{S}$ hold by disjoint coding and current agreement of the ordinary request. The extracted graph is single-valued and satisfies that request. See `ordinary`, `taggedOrdinary`.

The principle is invariant under represented order-isomorphisms, including between different types. Translate histories by taking the row at the corresponding label, expressed by an existential over the graph, and translate back. Composing these translations returns the same rows in current extension, which is all the request tests. Restrictions to subsets inherit $\mathsf{S}$ by requiring nothing outside the subset. A final point can always be adjoined: solve on the strict predecessors, choose one allowed set at the new point, and form the conditional graph leaving earlier rows coextensive. See `shrinkSets`, `oneMore`.

## 4. Sums preserve the same principle

Let $(A,q)$ be partitioned into blocks $B_i$ indexed by $(D,r)$, with a single admitted membership relation. Cross-block predecessors come from earlier blocks. Suppose the elements of each block have labels in $\sigma$ separating distinct elements in that block, all in one relation. This is automatic for a lexicographic sum of orders on subsets of $\sigma$: use the second coordinate. By §2 the label of $x$ and $t\in T$ can be coded together in $T$. Write $K_i(x,t,w)$ for the resulting coding relation on block $i$.

Suppose $\mathsf{S}$ holds for the index order and for every block. **Then it holds for the entire order.** Here is why the outer principle can have the same output type as every inner principle.

For $H:\alpha\tau t$ encode the part in block $i$ by
$$
 \mathrm{enc}_i(H)(w):=\exists x\in B_i\,\exists t\in T\,
                             (K_i(x,t,w)\land H(x,t)).
$$
Decode $Y$ at $x$ by $\mathrm{dec}_i(Y)(x,t):=\exists w\in T\,(K_i(x,t,w)\land Y(w))$. This recovers the $T$-part of each row on that block by existence and disjointness of codes, even if an individual pair has multiple codes. Decoding respects current agreement on $T$.

For an outer trial history $F$ put
$$
 W_F(x,t):=\exists j\in D\,(x\in B_j\land \mathrm{dec}_j(F_j)(x,t)).
$$
Request at $i$ a set $Y$ such that the decoded rows on $B_i$ solve the original request there when the history inside the block is the decoding of $Y$ and outside it is $W_F$.

For existence, solve on $B_i$ using arbitrary trial rows inside and the fixed $W_F$ outside. This is a serial request respecting agreement on within-block predecessors. Encode that solution. The decoded version still solves it by current agreement. For locality of the outer request, at $x\in B_i$ every earlier row outside the block which matters to $x$ comes from a strictly earlier block. Hence agreement there suffices, and changing $Y$ without changing its trace on $T$ has no effect. Apply $\mathsf{S}(D,r)$ to obtain $F$. The resulting $W_F$ agrees on each block with the chosen decoding and therefore solves the request. See `closeSum`.

In particular, if the labels in $A$ are themselves of type $\sigma$, the reordering argument applies with $\mathsf{S}$ throughout. If the index order supports $\mathsf{S}$ and admits a partial enumeration of $A$, then every internally well-founded strict partial order on $A$ supports $\mathsf{S}$. Place each element in the first block whose enumerated value is at or above it. Each block is contained in one principal lower cone. Induct on the given partial order to prove the result for each cone, using the blocks on its strict predecessors and the one-point extension. Then use the blocks once on all of $A$. The same $T$ works at each step. This is `reorderSets`.

## 5. Constructing and bounding the positions

Call an order **good** if it is a well-order on a subset of $\sigma$ and satisfies $\mathsf{S}$. Use the reflexive order relation as a single code with field its diagonal. For formal statements one can use the strict relation and the field separately. Compare the good orders by isomorphism to initial parts, tying isomorphic orders. This defines $\Theta$. Its good-order test differs from the one in the previous note: the new test uses $\mathsf{S}$, so the two cuts are not assumed equal.

Comparison is internal. The union of the graphs of all isomorphisms between initial parts is an admitted initial-part isomorphism. The maps agree on common domain by induction since corresponding predecessor sets determine a point. The domains and ranges are each nested initial parts. If both complements were nonempty their least points would extend the map. No strictly increasing self-map of a well-order can send a point down: if one did, take the least moved-down point and apply the map once more. This also rules out a mere strict embedding into a bounded part. Thus any strict embedding gives weak comparison.

Every strict initial segment of a good order is good by restriction. Its positions below are precisely the types of the initial segments cut at its points. This gives a transversal on the earlier codes by taking these particular restrictions. A nonempty family of good codes has a least position by taking one code and, if necessary, looking for the first point of that order representing a position in the family.

The empty order is good. For a good order, the implication to ordinary dependent choice in §3 and the extension lemma `Blocks.extendByDC` give a graph injecting the labels into $\sigma$ in pairwise distinct $E$-classes. To recall the key step, ask for an element outside the classes already hit by predecessor values, permitting a default only if there are no such elements. Keep the entries that avoided their predecessors. They form a partial transversal and hence miss a class. Induction on the labels shows no default was actually needed, since until the first default the retained entries and the whole graph agree. The range omits an element. Copy the order to its range and append an omitted element. This gives a good successor, so $\Theta$ has no last position.

Now let $(D,r)$ be **any** internal well-order satisfying $\mathsf{S}$. Suppose an admitted relation assigns each label of $D$ a position of $\Theta$ and these positions are cofinal. Use RC once to choose a code $R_i$ in each assigned position. This is an ordinary selection indexed by actual entities, with arbitrary outputs allowed off the label set. Form the lexicographic sum on the pairs $(i,x)$ with $x$ in the field of $R_i$, using haecceities of pairs as labels. Its field, its strict order and its partition are formulas using the actual graph of chosen codes. A nonempty subclass has a first occupied block and then a first member there, so this is a well-order. The individual blocks inherit $\mathsf{S}$ by isomorphism.

By §4 the sum satisfies $\mathsf{S}$. Apply the extension lemma to inject it into $\sigma$ and copy it to the image. Thus it gives a good code $S$. Every chosen block embeds into $S$. But the successor of $S$ is good, so cofinality would put $S$ strictly below some chosen block. This would give a bounded strict embedding of $S$ into its own copy, which is impossible. This proves the claimed bound on all such families simultaneously.

A strict segment of $\Theta$ has a good order on $\sigma$ as its presentation. So the argument applies to **every** shorter index length. If a map is specified only on the quotient of such a segment, use the presentation by points of the one good order to pull it back before applying RC. For internal countability use $\mathsf{S}$ on the Frege numbers by §3 and the guarded induction argument of the preceding note. If the full set of positions has an admitted transversal, its induced order cannot satisfy $\mathsf{S}$, since it indexes a cofinal family. Every shorter order does satisfy it. An admitted bijection with a shorter segment or an admitted cofinal map from one would violate the same bound. This establishes §1.

## 6. Verification boundary

* `SetChoices.lean` has 28 theorems covering the subset formulation, the finite-list coding, closure under sums, and reordering.
* `RegularCut.lean` has 9 theorems. The final theorem `regularCut` takes a well-order already split into individually labelled blocks as above, a nonempty $T$ with the pair coding, the failed $E$, and the two $\mathsf{S}$ assumptions. It gives a good order on a partial transversal omitting an $E$-class, with **no bounded strict embedding into any block**. Even the relational version of such a proposed embedding is excluded, with no uniqueness of the chosen images required. The proof copies the order to the range via `reorderSets` and rules out downward motion by internal induction.
* Both files pass the two repository audits under Lean 4.33.1. The earlier files supply the modal recursion and extension lemmas. The construction of the lexicographic sum from a purported cofinal relation, comparison on the quotient, transfer along arbitrary isomorphisms, and the Frege presentation in C are background or mathematical arguments above. This is not a machine verification of the full dichotomy or of the original implication.

The existing obstacle remains substantive. A regular order of isomorphism classes is not automatically a type of labels. If it does have labels, regularity does not on its own prove $\mathsf{S}$ at that length. The node-by-node admission of choices even through every proper segment does not supply a coherent choice through the whole order.
