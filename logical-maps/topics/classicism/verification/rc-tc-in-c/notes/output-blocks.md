# Iterating all possible selector outputs

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

Start with the unboxed schema RC and failure of Vicinity, as in any countermodel to RC implying TC. All cardinal, order and coding claims in this note are internal to the relational system. The proof uses the local Cantor argument of [sample-masks](sample-masks.md). Let $T$ be a predicate on $\sigma$ and $g$ a true proposition. Use the fields
$$
 \mathcal S_T(c)=\{Y:\Box\forall x(Yx\to Tx\land c)\},\qquad
 I_g(T)=\{Y\in\mathcal S_T(g):\neg\exists x\,Yx\}.
$$
In $I_g(T)$ emptiness is at the designated point. Membership in $\mathcal S_T(c)$ is about the whole profile. In particular, when $c$ is currently false all its elements have the same actual extension.

## 1. Results

**A well-order on $I_g(T)$ implies a well-order on $T$.** Only the membership selector at $\sigma$ is needed in this result. In particular if an equivalence on $\sigma$ has no transversal, the empty coextension class of predicates on $\sigma$ supported on $g$ cannot be well-ordered. This applies for every true $g$.

**With a well-ordered basis of truths**, if $T$ has no well-order then for every true $g$ there is a true basis member $b$ such that $\mathcal S_T(g\land\neg b)$ has no well-order. A basis is cofinal under strengthening, using $\Box(b\to p)$ for $b$ stronger than $p$. The order witnessing well-orderability of a basis need have no special relationship to necessary implication.

Here is another result, which does **not** assume a well-ordered basis. Write $W_\sigma$ for a specific field of finite lists described in §5, of a type depending only on $\sigma$. Assume there is an equivalence on $\sigma$ without a transversal. For every true $g$ there is the following alternative.

* For some true $b$ the field $\mathcal S_T(g\land\neg b)$ is not well-orderable, with $T$ either the whole of $\sigma$ or $W_\sigma$.
* On **every** field $B$ of any type that can index a basis of truths by a graph, TC fails for some equivalence with all its nonsingleton classes contained in $B$. In particular TC fails on propositions, and its failure can be restricted to the true propositions stronger than any given true proposition.

In the second assertion about any $B$, the particular failed equivalence can depend on $B$. The alternatives are inclusive. If, across all types, all predicate spaces supported on false propositions are well-orderable, then the second case necessarily holds. In this situation, for every $\sigma$ there is a well-order $J$ too long to be listed even by $\sigma t$, yet every element of $\sigma$ is a single-valued output of an admitted relation indexed by $J\times J\times B$ for any $B$ as above. In particular $B$ can be taken to be the sort of propositions. The coding works in the second case when the first fails for just the two fields at that $\sigma,g$.

## 2. Deterministic recursion on an arbitrary current well-order

Let $J$ be an admitted field well-ordered by $<$. No modal accessibility is required. If a formula $U(i,H,x)$ for $i\in J$, $H$ a table on indices and $x$ a point, depends only on the current extensions of the rows $H(j,-)$ for $j<i$ in $J$, there is a table satisfying
$$
                 H(i,x)\ \longleftrightarrow\ U(i,H,x)
                     \quad (i\in J).
 \tag{1}
$$
The dependence assumption is extensional in the current rows. It does not allow an arbitrary selector to act on an intension for a row without further verification.

For a proof, say a table solves through $i$ if it satisfies (1) up to and including $i$. Two such tables agree on that part by well-founded induction and the dependence assumption. Define $H(i,x)$ by the existence of a table solving through $i$ that contains $x$ at $i$. Prove (1) for $H$ by induction. At $i$ form the table agreeing with $H$ elsewhere and having row $U(i,H,-)$ at $i$. The induction hypothesis and the dependence condition ensure that it solves through $i$. Hence the defining existential yields exactly this row, by agreement. This is [CurrentRec.lean](../lean/CurrentRec.lean).

## 3. Simultaneous outputs give a bound on a field

Say $J$ is too long for $T$ if there is no admitted relation from indices in $T$ listing every $i\in J$ as the unique output of at least one row. Suppose $J$ is well-ordered and too long for $T$. Fix the membership selector $K$ on $\sigma$. There is an admitted relation on
$$
                    J\times I_g(T)\times T
$$
whose rows are partial functions and whose range covers $T$. Allowing extra outputs outside $T$ is harmless, and restriction removes them. The proof needs no choice at the types of tables.

In (1) let
$$
 L(i,H)(x)=Tx\land g\land\neg\exists j\in J\,(j<i\land H(j,x)).
$$
Use as $U(i,H,x)$ the formula
$$
 L(i,H)(x)\land
       \exists X\in\mathcal S_T(g)\,
           (X\sim L(i,H)\land K(X,x)).
 \tag{2}
$$
As usual $\sim$ is actual coextension. This asks for **all** the outputs of $K$ on qualifying descriptions. Using the whole family in (2) makes the step depend only on earlier extensions. The description $L(i,H)$ itself belongs to $\mathcal S_T(g)$. Thus whenever something in $T$ remains unlisted the new block is nonempty, by applying $K$ to that particular description. The blocks are pairwise disjoint. If some element of $T$ were never listed, every block would be nonempty and the inverse relation between points and blocks would list $J$ by $T$. This contradicts the length assumption.

Now keep $H$ fixed and write $L_i=L(i,H)$. Use $\Delta$ for pointwise exclusive or of predicates. If $X$ qualifies then
$$
                 Z=L_i\Delta X\in I_g(T),\qquad L_i\Delta Z=X.
$$
For inclusion use the necessary support condition on both inputs and their actual coextension. The identity is a theorem by Intensionality applied to the propositional tautology. At $(i,Z)$ take the row
$$
                   (L_i\Delta Z)(x)\land K(L_i\Delta Z,x).
 \tag{3}
$$
It is single-valued if instantiated. The representation of each qualifying $X$ shows that every point of the $i$th block occurs. All the operations here are terms or graph tests at the designated point, with no use of necessitation on a local selector.

By Support.noLabels, $I_g(T)$ is itself too long for $T$. This is the local diagonal result, including when $T$ is an arbitrary field. If $I_g(T)$ has a well-order, take $J=I_g(T)$ above. Then (3) lists $T$ by a pair of well-ordered coordinates. Ordering each point by its least lexicographic name well-orders $T$. More explicitly $x$ precedes $y$ if some name for $x$ precedes all names for $y$. This is transitive and irreflexive, and a least point of a nonempty subfamily is obtained by first minimizing the first occupied coordinate and then the second. Two different points cannot have the same name by the functionality at each occupied pair.

[OutputBlocks.lean](../lean/OutputBlocks.lean) checks (2), exhaustion and (3). [LexOrder.lean](../lean/LexOrder.lean) checks the order on the resulting image, the consequence for $I_g(T)$ and the implication to TC on the full type by taking the least member in each equivalence class.

## 4. Well-ordered covers

In the presence of RC a field covered by a well-ordered family of well-orderable subfields is well-orderable. For each subfield take the property of its well-orders, and use membership choice for the type of binary relations on the underlying type. This gives one graph of orders on the subfields. It only has to be an actual graph. To order the union by first index and then its internal order at that index, one may say some index for $x$ precedes every index for $y$, allowing a tie when the internal comparison at the common index places $x$ before $y$. Transitivity uses transitivity of the orders, and minimizing twice gives the minimum principle. This also works on any field covered by the union.

If $B$ is a well-ordered basis and each $\mathcal S_T(g\land\neg b)$ for true $b\in B$ is well-orderable, then $I_g(T)$ is well-orderable by this argument. Indeed, for $Y\in I_g(T)$ take $b$ refining $\forall x\neg Yx$. Necessarily $Yx$ implies $\neg b$, giving the claimed cover. Apply §3. [OrderedCovers.lean](../lean/OrderedCovers.lean) checks this implication and its contrapositive with the existential witness of §1.

## 5. Obtaining a sufficiently long well-order

Fix $\sigma$ and let $\delta=\sigma t$. Use the symbol type $\epsilon=\delta\to t\to t$, into which pairs $(X,p)$ from $\delta\times t$ inject by $(Y,q)\mapsto(Y=X\land q=p)$. Let $W_\sigma$ be the word field on the type $\tau=t\to\epsilon\to t$ with letters in $\epsilon$. As in [sample-masks](sample-masks.md) §7 the markers are true propositions ordered by strict strengthening. They have no maximal element by failure of Vicinity. A word is built from the empty graph by repeatedly adjoining a letter at a marker above all previously used ones, using induction in the ordinary current sense.

Two uses of the last-letter calculation from [SetChoices.lean](../lean/SetChoices.lean) are important. Appending a letter coding $(0,p)$ gives disjoint codes in the field for pairs of a word with a proposition $p$. Appending a letter coding $(X,\top)$ to the empty word gives disjoint codes for elements $X$ of $\delta$. Neither coding has to give a unique code. Any single code so produced determines its input. The earlier last-letter calculation uses identity of word entities even for earlier words that are initially only known to agree in extension.

By Support.split there is a true $b$ with $\mathcal S_{W_\sigma}(g\land\neg b)$ too long to be listed by $W_\sigma$. It is then too long for $\delta$ as well, since a list by $\delta$ could be composed with the second coding to get one by $W_\sigma$. If all these spaces for true $b$ are well-orderable, this gives a well-ordered field $J$ too long for $\delta$. It is also too long for the original $\sigma$ and any $T$ there, using the injective assignment $x\mapsto\lambda z.z=x$. This is the proof in [LongWords.lean](../lean/LongWords.lean) and Lookup.overBase.

For future use, every well-orderable field $S$ on $\delta$ can now be listed by $J$. At each stage in $J$ use §2 to take the least as yet unlisted element of $S$ under a given well-order, and take an empty row if there is none. This deterministic rule respects prior extensions. If an element were missed, the inverse relation of the stages would list $J$ by $\delta$. This is Lookup.shorter. In particular the proof supplies tables of a fixed type for all such fields, including empty ones.

## 6. Replacing one coordinate by any field indexing a cover

Suppose $J$ is as in §5. Consider an admitted field $B$ of labels on any type $\beta$. Suppose a relation $(U_b)_{b\in B}$ presents a family of well-orderable fields on $\delta$ covering $I_g(T)$. For each $b\in B$ there is a table as in the last paragraph of §5. Use membership choice at the type of these tables to obtain an actual graph picking one table per $b$. Combining with (3) gives an admitted relation
$$
                      P(i,j,b,x)
\qquad(i,j\in J,\ b\in B)
\tag{4}
$$
covering $T$ by singleton rows. Namely use the $j$th entry of the table for $b$ as the second coordinate of (3) at $i$. To check coverage, find a representing pair $(i,Z)$ as in §3, a label $b$ with $Z\in U_b$, and an index $j$ at which that table gives $Z$. At this triple any output must be the one required, since the table chosen at $b$ and its value at $j$ are unique, and (3) has only one output when instantiated on these arguments. Set $P$ false when $b\notin B$.

Suppose every $\mathcal S_T(g\land\neg p)$ for true $p$ is well-orderable. If a graph on $B$ indexes a basis of truths, let $U_b$ be $\mathcal S_T(g\land\neg p)$ when $p$ is the unique proposition assigned to $b$ and $p$ is true. Use the empty field for other labels. These fields give the required cover by the same refinement as in §4. We need only that for each true proposition there is a label with a unique output that is true and refines it. Taking $B$ to be all propositions with the identity graph also works.

[Lookup.lean](../lean/Lookup.lean) checks the direct version with a truth coordinate. [SliceLift.lean](../lean/SliceLift.lean) checks the cover and arbitrary basis versions.

## 7. Transferring failure to $B$

Fix an equivalence $E$ on $\sigma$. Say $D$ is covered by a partial transversal if some $Y$ has at most one point per $E$-class and meets every class touching $D$. Representatives need not belong to $D$. Given a well-ordered family of fields each admitting such a partial transversal, their union admits one. Apply membership choice on predicates of $\sigma$ to choose one suitable $Y$ per index. For a class touching the union take the representative from the earliest index whose field touches that class. The minimum is independent of the point used to test which class it is. Restrict a candidate representative to the case that its own class touches the corresponding field at that first index. This removes extraneous classes and gives the desired partial transversal by comprehension.

In (4) fix $i,j$ and let $D_{ij}$ be the field of points obtained by singleton rows of $P(i,j,-,-)$. On $\beta$ use the equivalence
$$
 b\mathrel L b'\quad\longleftrightarrow\quad b=b'
 \ \lor\ \exists x,y\,(\operatorname{only}(b,x)\land
                      \operatorname{only}(b',y)\land E(x,y)),
$$
where $\operatorname{only}(b,x)$ means that $x$ is the unique output at $b$. This is transitive by uniqueness of the output at the shared label. It has only singleton classes off $B$. A transversal for $L$ gives a partial transversal covering $D_{ij}$ by taking the unique outputs where they exist. In particular any representative of a class containing a label with a unique output has a unique output too.

If every such equivalence on $\beta$ has a transversal, use the well-ordered union argument first over $j$, then over $i$. This gives a partial transversal covering $T$. For $T=\sigma$ it is a full transversal. Consequently, when $E$ on $\sigma$ witnesses failure and the two well-orderability conditions in §1 hold, every field $B$ indexing a basis supports a failed equivalence. In particular for a fixed truth $u$ take $B=\{p:p\land\Box(p\to u)\}$ with its identity graph, since $u\land r$ refines $r$ for every true $r$. This proves the second alternative, and every such $B$ would itself lack a well-order. [CoverLift.lean](../lean/CoverLift.lean) and [SliceLift.lean](../lean/SliceLift.lean) verify this argument.

## 8. Scope

The new Lean files are CurrentRec (7 theorems), OutputBlocks (10), LexOrder (9), OrderedCovers (8), LongWords (6), Lookup (7), CoverLift (9) and SliceLift (7). All 63 passed both repository checks. The strongest combined conclusion uses just a finite list of unboxed RC instances at each input type. In particular the arguments never push an assumed choice graph inside a necessity.

The proof of §3 works because (2) adds every qualifying output simultaneously. In general the set added may itself have no well-order or transversal. The hypotheses of §§4–7 deliberately address this difficulty. It has not been ruled out that a false region supports a non-well-orderable predicate field, or that all the cofinal label fields in the second alternative fail TC. The second alternative is a strong restriction on models in which every false region supports only well-orderable predicate spaces. It does not describe every hypothetical countermodel.


## 9. A single request against any well-ordered family of procedures

Assume a well-order $J$ too long for $T$ is available. Here $J$ need only be too long for $T$, not for all predicate entities. Say a field is good if it can be covered by a partial transversal for a fixed equivalence $E$ in the sense of §7. Let $T$ be not good. Take a well-ordered field $B$ and any admitted family $F_i(Z,x)$ for $i\in B$. There are no assumptions of functionality or membership on the family. Use one membership selector on predicates of $\sigma$ for combining good fields.

For every true $g$, there exists an inhabited $X\in\mathcal S_T(g)$ such that for **every** $i\in B$ the field
$$
     O_i(X)=\{x:Xx\land
         \exists Z\,(Z\in\mathcal S_T(g)\land Z\sim X\land F_i(Z,x))\}
$$
is either empty or not good. In particular for a family of membership selectors every one of these output sets is not good. This quantifies over a single $X$ for the entire well-ordered family. The variation of the input intension $Z$ is essential.

Here is the proof. Suppose that at every inhabited $X\in\mathcal S_T(g)$ some $O_i(X)$ is inhabited and good. Take the least such $i$ and mark the entire $O_i(X)$ for removal. The output field depends only on the actual extension of $X$, since this is true of each $O_i$ by its definition and the test of goodness is itself extensional. Use this deterministic operation on the remaining field $L(i,H)$ of §3 in recursion (1) along $J$, now using $i$ as the stage index. At an empty field remove nothing. The blocks are disjoint and exhaust $T$, by the same argument with the inverse relation as before. Every block is good, and the well-ordered union argument of §7 proves that $T$ is good. This contradicts the hypothesis.

[Unavoidable.lean](../lean/Unavoidable.lean) implements this by a general procedure on the remaining predicates which need not be single-valued but which must make progress and be extensional on those predicates. To totalize, when no eligible index exists the procedure returns the full remaining field. The obstruction shows it has a non-good output somewhere, hence no eligible index there.

## 10. Application to the case of well-orderable false supports

Suppose TC fails, the unboxed RC schema holds, and at all types every space of predicates supported on a false proposition is well-orderable. The following conclusions require only the corresponding finite instances from §§5–7 and this section. Write $U$ for the field of true propositions.

By §7 some equivalence on $t$ with singleton classes outside $U$ has no transversal. Therefore $U$ is not good for that equivalence, since all outside points could simply be added to a partial transversal covering $U$. By §5 applied with $\sigma=t$, a well-order too long for $U$ is available.

Every subclass of $U$ having a single true common lower bound $p$ under necessary implication is good. Indeed $x\mapsto\lambda z^t.\neg x$ is an injection on such a class into the predicates supported on $\neg p$. The latter field is well-orderable by assumption, hence the subclass has a well-order, and we can select the first point of each represented equivalence class. The injection uses the identity of propositions given necessary equivalence.

Consequently for **any** true $g$ and any admitted well-ordered family of membership selectors $K_i$ at $t$, there exists one inhabited $X$ satisfying
$$
  \Box\forall x(Xx\to x\land g)
$$
such that
$$
 \forall i\in B\ \forall p\,
 \left[p\to
    \exists x,Z\left(
      Xx\land Z\sim X\land\Box\forall y(Zy\to y\land g)
          \land K_i(Z,x)\land\Diamond(p\land\neg x)\right)\right].
$$
This follows from §9 and the lower-bound observation, since having no possible $p\land\neg x$ for each output would give just that common lower bound. An individual $x$ is chosen before entering the possibility. The statement allows $Z$ to depend on $p$ and $i$ and places no requirement on the selector at the later point.

[NoBound.lean](../lean/NoBound.lean) checks this derivation. The 11 theorems in Unavoidable and 5 in NoBound passed both repository audits. A single necessarily truth-implying predicate extending the present $X$ is already supplied by $X$ itself. It does not force each of its current members to remain a member. This last distinction prevents an immediate contradiction with $p=g$.
