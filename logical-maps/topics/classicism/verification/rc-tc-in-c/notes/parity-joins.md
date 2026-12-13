# Parity of the first failed assertion

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

Use C and the unboxed selector instances of RC. The results are internal at the point. In particular the uncolorable permutation argument below does not require a choice of an elementary extension or an automorphism. Write $u\le v$ for $\Box(u\to v)$ and use the Boolean algebra of proposition entities under this order. A family is disjoint if each two distinct indexed entries have meet bottom. Join and meet refer to bounds of the **current family** under $\le$, not to the truth of a quantified formula at later points.

## 1. Results

If all admitted countable disjoint families in the interval below some true $g$ have joins, **every loop-free partial bijection at every type has a proper three-coloring**. Here and below graphs, colorings, number systems and countability are admitted in the model. Consequently if a positive field for some failed equivalence has individually well-orderable class parts, then either every well-order fits into a partial transversal there, or agreement on some well-orderable field has no transversal. This eliminates the third possibility in [shift-truths](shift-truths.md) §1 under a hypothesis about the proposition sort alone.

A further conclusion for countable classes, with no length assumption, is as follows. Suppose $T$ is positive for $E$ and each $T\cap[x]_E$ is at most countable. If the join premise holds below $g$, then TC fails already on propositions, and can be made to fail with all nonsingleton classes **below one currently false proposition $c\le g$**. One can specify the equivalence by a countable array of disjoint possible events below $c$. It is equality of the sets of binary rows read from propositions against this array. The positions of the rows and the number of repetitions do not matter. In particular TC at $t$ together with countable joins under some true guard implies TC for all equivalences with at most countable classes, on any type.

Sections 2–4 analyze the precise missing joins in the other case. Sections 5–6 give the transfer to the proposition type and a version for larger classes. Countable joins have not been derived from RC.

## 2. A one-sided family of events

Fix a free integer action given by a permutation $f$ of a field $X$, and use one direction of the permutation for now. Let $g$ be true. Assign true propositions $p(x)\le g$ to vertices by a graph. Define, by graphs,
$$
 P_n(x)=p(f^n x),\qquad
 H_n(x)=g\land\bigwedge_{i<n}P_i(x),\qquad
 D_n(x)=H_n(x)\land\neg P_n(x)
 \quad(n\ge0).
$$
The infima are finite. One may use the actual infimum definition to specify each $H_n$ uniquely since the bound condition for $g$ is included as well. Induction gives existence by starting with $g$ and taking the conjunction at a successor. Uniqueness is by the modalized Fregean principle. In particular these formulas do not require an operation returning intensions for arbitrary graph values.

The $D_n$ are disjoint and presently false. The identities
$$
 D_0(x)=g\land\neg p(x),\qquad
 D_{n+1}(x)=p(x)\land D_n(fx)
 \tag{1}
$$
are identities of propositions. For the second, $p(x)\land H_n(fx)$ is the infimum of exactly the required family for $H_{n+1}(x)$. Also $P_{n+1}(x)=P_n(fx)$ by functionality and iteration. These arguments are pointwise about the original admitted graph.

Call a proposition $e$ a separator at $x$ if it satisfies
$$
     D_{2n}(x)\le e,\qquad D_{2n+1}(x)\le\neg e
                                  \qquad(\text{all }n).
$$
The join of the even events, if it exists, is a separator, since the complement of each odd event bounds them. The complement of the odd join would work as well.

**Parity lemma.** Let $e$ separate at $x$ and let $d$ separate at $fx$. If $e$ and $d$ have the same current sign, then
$$
             r=p(x)\land(e\leftrightarrow d)
$$
is a true lower bound of every $P_n(x)$.

Indeed $r$ excludes $D_0(x)$. By (1) on $D_{n+1}(x)$ the two separators have opposite signs, since the parity at $fx$ has been reversed. Thus $r\le\neg D_n(x)$ for every $n$. Prove $r\le P_n(x)$ by ordinary induction, using the infimum definition to obtain $r\le H_n(x)$ from the previous inequalities and $r\le g$. The exclusion of $D_n(x)$ now suffices. No assertion that a countable join is true only if some summand is true has been made. In particular none of this relies on countable completeness of the filter of truths.

On the field of vertices where the forward $P_n(x)$ have no common true lower bound but a separator exists, choose one separator per vertex by RC at $t$. The color given by its present sign is proper on this field by the lemma. The same applies to the backward direction, using $f^{-1}$ in the definitions. The absence of a true lower bound is unchanged by shifting the starting point by one, by adding one true conjunct when necessary. Existence of a separator at $fx$ implies existence at $x$ via $(g\land\neg p(x))\lor(p(x)\land\neg d)$. In the other direction the complement of a separator at $x$ would only control the part under $p(x)$. The proof uses colorability on the stated field and needs no invariance of that field.

## 3. A dichotomy below every true guard

Use the graph of §2 with orbit equivalence $O$, taking singleton classes off $X$, and assume there is no proper three-coloring. Set
$$
     p(x)=g\land Q_O(x,fx),\qquad
     Q_O(x,y)=\forall z\,(O(x,z)\leftrightarrow O(y,z)).
$$
One can also take any true assigned refinements of these propositions. For each $x$ use the whole integer list of $p(f^i x)$.

First consider the field on which this list has a true infimum $r$. This is a common proposition entity for every vertex in that orbit since the family of current members is the same. It gives a coloring by offsets. In detail, whenever $y=fx$ the implication $r\le Q_O(x,y)$ makes the predicates $F_r(x,-)$ and $F_r(y,-)$ identical, where $F_r(u,z)=\Box(r\to Q_O(u,z))$. The two requests to the membership selector have a common answer in the orbit by the fragment calculation of [shift-truths](shift-truths.md) §5. Its integer displacement from the current vertex changes by one across the edge. Apply the coloring lemma of that note to obtain three colors.

If the list has a true lower bound but no true infimum, it has no infimum at all. Take a true lower bound $r$ below $g$. The family $g\land\neg p(f^i x)$ has no join, by complementation in the interval below $g$. All its members are bounded by the **currently false** event $g\land\neg r$. Enumerate by nonnegative integers and subtract all earlier events from each term. Each finite prefix then has the same union as the corresponding original prefix, so the two full lists have exactly the same upper bounds. This gives a disjoint sequence without a join inside that single false region. Existence of a join below $g$ or below the smaller bound would give an unrestricted join by intersecting any proposed upper bound with that bound.

In the remaining case the full list has no true lower bound. In at least one of the two directions the one-sided list has no true lower bound, since otherwise the conjunction of two true bounds would work. For each direction the part of this field with that failure but admitting a separator is two-colorable by §2. By [shift-truths](shift-truths.md) §2 any finite union of colorable fields is colorable with three colors. Thus at least one of the following two cases occurs on a field still not three-colorable.

* There is a true lower bound for the integer list but no infimum, giving the missing joins on false regions just proved.
* In some one direction the list lacks a true lower bound **and even and odd first failures cannot be separated by any proposition**. In particular neither the even nor the odd disjoint subfamily has a join. Both have infinitely many nonzero terms, since a finite join for either side would suffice. This is an interpolation failure between two disjoint countable families.

All the events in the two alternatives lie below $g$. For the second alternative, any true condition below $g$ meets at least one of the first failures by the induction from §2. Such a family cannot be confined to one false event. This distinguishes the two kinds of failure.

## 4. Consequences for partial bijections

From an uncolorable loop-free partial bijection obtain the uncolorable free permutation of [shift-truths](shift-truths.md) §4, by removing all points at a finite distance from an endpoint and then all finite cycles. Therefore §3 proves the first assertion of §1. For the coloring alone the premise on the Boolean algebra can be weakened to the conjunction of the following at a single true $g$.

* Below each currently false $c\le g$, every countable disjoint family has a join.
* For a countable disjoint sequence below $g$ of currently false terms, a proposition separates the even terms from the odd terms.

Indeed these exclude respectively the two alternatives in §3. At the level of abstract Boolean algebras these are different requirements. For example the finite-cofinite algebra on the natural numbers with the cofinite ultrafilter has finite intervals below false elements, yet the sequence of singletons has no separator. This algebra example asserts no realization in a model of C.

There is a stronger observation in the automorphism model of [shift-truths](shift-truths.md) §§7–8. Use its integer translates $h_i$, an invariant true $g$, and a true $p\le g$ with no true fixed refinement. Take $P_i=h_i p$. There is no true infimum of this full orbit, since the infimum would be fixed. For either direction lacking a true bound, take a hypothetical separator $e$ for the first failures. Its corresponding unit translate is a separator for the list shifted in that direction, since the automorphism fixes all integers and preserves finite meets. Their signs agree, contradicting the parity lemma. This holds for **every** such $p$ in that model. In the case with a true common bound $r$, the upper bounds of the failure family include every $g\land\neg h_i r$. Dually the lower family of all $h_i r$ has no join, since its join would be a fixed true refinement of $p$.

## 5. Encoding class profiles

For an actual equivalence $E$ on $\sigma$ and a field $T$, suppose every $T\cap[x]_E$ for $x\in T$ separately injects into a nonempty field $I$. Under the conclusion that every partial bijection without loops can be three-colored, we obtain a single graph of bit profiles $F(x,b)$ for $x\in T$ and $b$ in $B=I\times I\times\{0,1\}$, such that
$$
  x,y\in T,\quad E(x,y),\quad
  \forall b\in B\ (F(x,b)\leftrightarrow F(y,b))
                    \quad\Longrightarrow\quad x=y .
 \tag{2}
$$
Indeed use the partial bijections of [shift-truths](shift-truths.md) §3, with $I$ for the injection labels, and two bits for each chosen coloring. This argument does not use a length bound or choice on the quotient. It does not even need $I$ to be well-orderable.

Let $G(c,i,b)$ on any field of codes realize every current bit matrix on $I\times B$. Define the range of $c$ by
$$
  \mathcal R_c(P)\quad\longleftrightarrow\quad
      \exists i\in I\ \forall b\in B\,(G(c,i,b)\leftrightarrow P b).
$$
Say $c\equiv d$ when the two ranges agree on all predicates $P$. Suppose this equivalence has a transversal. Then $T$ is covered for $E$.

Indeed fix $x\in T$. Using any injection of $T\cap[x]_E$ into $I$, put the corresponding profiles $F(y,-)$ in the assigned rows and the profile of $x$ in the unused rows. This defines an admitted matrix by comprehension. Hence some code has range precisely the set of profiles in that class part. The selected representative of this range is determined by the class alone. Fix $i_0\in I$. The row at $i_0$ in the selected code is the profile of a unique member of that part by (2). Taking these members gives an admitted partial transversal covering $T$. By (2) equal profiles in unrelated classes are harmless. No named object corresponding to an abstract set of profiles was needed. This is the argument checked in [RangeChoice.lean](../lean/RangeChoice.lean).

Thus when $I$ is the number field, one **specific** equivalence on binary matrices suffices once the partial bijections can be colored. With no premise on the Boolean algebra, a positive field with at most countable class parts implies at least one of two failures. Either equality of the row ranges of binary matrices on the naturals lacks a transversal, or the shift obstruction of [shift-truths](shift-truths.md) holds. This follows by using the tables themselves for the codes in the preceding argument and the usual number pairing to enumerate $B$. More generally if a single field $I$ bounds the class sizes, one uses the indicated larger matrices. This result needs no bound on lengths of partial transversals.

## 6. A fixed failure on propositions under countable joins

Return to the full join hypothesis in §1, and suppose the class parts in the positive field are at most countable. Since there is a failure of TC, Vicinity fails by the Logical Maps theorem. There is an admitted infinite disjoint sequence of nonzero currently false events under the given true $g$. For detail, start at $s_0=g$. At a true $s_n$ there is a true $u$ with $d_n=s_n\land\neg\Diamond u$ possible, since $s_n$ cannot witness Vicinity. Choose one such $u$ using a membership selector at $t$ on the predicate defined from $s_n$. Iterate this functional step with $s_{n+1}=s_n\land\Diamond u$. Each $s_{n+1}$ is true by reflexivity and disjoint from $d_n$. All later events are below $s_{n+1}$. This is ordinary current functional iteration.

The joins of the even and odd subfamilies exist and are incompatible. Each event of either family is below the complement of the join of the other, by the bound property. Consequently one of these joins $c$ is currently false. It is below $g$ and supports a countably infinite disjoint sequence of nonzero events. Use the usual bijections of finite products of the naturals with the naturals to arrange them as $d_{ib}$ on $I\times B$ for $I$ the number field, with $B$ as in §5. The construction also works using a subfamily. On propositions $z\le c$ read the bit
$$
                      G(z,i,b)\quad\longleftrightarrow\quad d_{ib}\le z.
$$
Every admitted matrix has a code. Take the join of the events in its positive positions, using bottom on other entries. At a negative position, the complement of its nonzero event bounds the listed family, so that event is not below the join. This gives the claimed matrix exactly. A join in the interval suffices, since intersecting any unrestricted upper bound with $g$ gives an interval bound. This coding even supplies unique chosen codes by taking the indicated least upper bounds.

By §5 equality of row ranges on $z\le c$ cannot have a transversal. Extend by singleton classes elsewhere. This is the asserted failure inside one false interval at $t$. It uses only the specified matrix test on that interval and a single equivalence, whose parameters may depend on the chosen guard and disjoint sequence. A transversal on a larger ambient code field with arbitrary behaviors outside the interval is unnecessary. The same proof applies without countability to a field $I$ as in §5 if the coloring conclusion and a disjoint array with all the needed subjoins are given.

## 7. Verification boundary

[ParityGuard.lean](../lean/ParityGuard.lean) verifies the passage between exclusion of first failures and a lower bound by induction on the current order, the parity calculation under the one-step relation of the event fields, and the separation consequence of an even join. [RangeChoice.lean](../lean/RangeChoice.lean) checks matrix coding, recovery of the selected profile, and transcription to a disjoint array of propositions with joins. Together they add 13 declarations passing both repository checks. The internal integer arithmetic, application to the automorphism model, colorability cases, assembly of the bit matrices from the partial bijections and the construction of the false interval in §6 are mathematical arguments. The unrestricted implication remains unresolved.
