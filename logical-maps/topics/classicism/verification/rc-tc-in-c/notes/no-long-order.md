# When no well-order is long enough

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

This note concerns the assumption used in [false-regions](false-regions.md) §§8–9. These are mathematical arguments in the ordinary extensional fragment of C with RC at the point, apart from the modal application in §4. Comparisons are always by admitted graphs. The results do not assume that the universe contains any sort of actual ordinals.

## 1. An exact alternative for the length assumption

Let $H_\sigma$ be the field of codes for strict well-orders of subsets of $\sigma$. One can use reflexive relations with field on the diagonal, requiring that all endpoints of edges lie in the field, and use the strict part of the coded order. Compare codes by isomorphism with an initial segment, and let $\equiv$ mean equal length by actual order-isomorphism. A position means an equivalence class in this comparison. Equality of codes themselves is still entity identity.

The ordinary comparison theorem works by taking the union of all isomorphisms of initial segments, as in [reordering-and-cofinality](reordering-and-cofinality.md) §5. Every two agree on overlaps by induction. If both sides have remainders then their first points extend the resulting isomorphism, which is impossible. An increasing embedding of a well-order into a proper initial part of itself is ruled out by induction as well. In particular the positions below a code $C$ are precisely the lengths of its strict initial segments cut off at points in its field. These are uniformly represented by restricting the code at each such point. A nonempty admitted collection of codes has a least position. Fix any of its members, and if a smaller position occurs then take the first point of its field where the preceding segment has a length in the collection.

With RC the following are equivalent.

1. Some well-ordered field $J$ of some type is too long to be listed by $\sigma$.
2. The equivalence of equal length has a transversal on $H_\sigma$, treating off-field codes as singleton classes if desired.

Any list by $\sigma$ supplies an injection from its target $J$ to $\sigma$. For each $j$ use RC at $\sigma$ to choose a label with unique output $j$. Distinct $j$ get distinct labels. The converse uses the inverse relation. This argument uses no ordering of $\sigma$.

Given 1, each length on $\sigma$ occurs as a strict initial segment of $J$. Otherwise comparison would give an injection of $J$ into $\sigma$. For each point of $J$ whose preceding length is represented on $\sigma$, choose a code of that length by RC at the code type. Its range is the transversal in 2. Conversely the transversal in 2 is well-ordered by length. If it could be listed by $\sigma$, copy its order onto a subset of $\sigma$ by the injection above. Its code has a representative in the transversal. But the lengths before that representative are precisely the points of the copied order, by taking strict initial segments in the code and matching with the unique representatives. This gives an isomorphism of the transversal with a proper initial part, impossible.

In particular a failure of 1 already gives a fixed failed equivalence with ordered quotient. No dependent choice premise is needed for this result. If 1 fails, for every internal well-order at every type the entire length occurs as a position of $H_\sigma$. There is no last position, by adjoining a top on a higher type and copying back. Finite tagged sums can for instance use predicates representing a label paired with truth or falsity, with one extra label in the second component. If $\sigma$ is empty, 1 holds using a singleton, so the empty case is harmless.

## 2. Bounded images

For the rest assume 1 fails. No admitted map from a well-order is cofinal in the positions. A map here may give a family of codes per input provided all codes in that family have equal length. RC then chooses one per index. The lexicographic sum of the chosen orders on pairs of index and label is a well-order. The first occupied block and then the first occupied element there give minima. Its successor has a code at $\sigma$ by failure of 1, and is strictly larger than all the summands. An initial embedding comparison suffices for that last assertion, since each block embeds increasingly in the sum. Pair coding and graph-valued block assignments are as in the earlier comparison proof.

Call a field $D$ bounded for this comparison if every admitted partial single-valued map from $D$ to $H_\sigma$ has a strict upper bound on its positions. This is a formula at each type. The same condition handles maps which are single-valued only in position by first applying RC, with a default outside the domain. Every well-orderable field is bounded by the preceding argument.

If $\mathrm{TC}[D]$ holds then $D$ is bounded. For any proposed cofinal map, partition its active domain by equal length of the values, with singleton classes outside. A transversal would give an admitted well-order of the representatives of the active classes, ordered by their values. The restricted map contradicts §2's first paragraph. In particular $H_\sigma$ itself is unbounded.

Here are operations preserving boundedness.

* Admitted subfields and partial graph images preserve it by restriction and composition.
* If a bounded field $D$ indexes an admitted family of bounded fields $D_i$ on a common type, then every field covered by the family is bounded. Given the proposed map, first restrict it to the field to be covered. At each $i$ take the property of codes strictly bounding its values on $D_i$. These properties are instantiated by the hypothesis on the pieces. Use RC to choose one such bound per $i$. The resulting graph on $D$ itself has a bound, which works for the union by transitivity.
* The same reasoning works on pairs consisting of an index and an element of its field. Thus finite products work. A finite union may instead use the larger of two bounds.

In particular a single boundedness test handles variable families even though a transversal of a union cannot in general be obtained just from transversals on the individual sets together with TC on their index set. Boundedness is weaker than having all those transversals. No converse is used.

## 3. Scope of the length alternative

Suppose $E$ on $\sigma$ fails TC with RC. Under the additional condition that every well-orderable family of true propositions has a common true refinement, [false-regions](false-regions.md) §§2–3 show that 1 fails. Both the original $E$ and this particular ordinal comparison equivalence then fail TC. The latter has transversals on every proper initial segment, by restricting any one bounding code.

In general if 1 holds, [false-regions](false-regions.md) §8 produces a failed equivalence on the currently empty predicates supported on $g$. If 1 fails, the argument of §1 here supplies a failed equivalence on the codes, yet gives no reason for it to be coded inside that empty coextension class. In particular the ordinary Hartogs argument has a genuine missing hypothesis if used to assert 1 outright in this theory.

## 4. Application to false supports

Continue with failure of 1. Fix a true $g$ and suppose every space $\mathcal S_\tau(g\land\neg p)$ of false support, for $p$ true, is bounded in the sense of §2. It suffices to assume this at the finitely many types used in each application below. This applies in particular if TC holds on all those spaces. Say a family is wide if its members are true and have no common true refinement.

First, $O_g$ of [false-regions](false-regions.md) is a basis. Apply the projection there to the field of ordinal codes $H_\sigma$ at the binary relation type, which is unbounded. An injection into the corresponding false support would make $H_\sigma$ bounded by composing with the inverse partial graph. Equal projections at distinct codes give the required refinements. Next, the Boolean intervals below $g\land\neg p$ are bounded by using constant predicates in a corresponding false support. By the relative complement map, each interval from a true proposition through $g$ is bounded. By the proof of [false-regions](false-regions.md) §5, each field $\{x\in O_g:x\not\le p\}$ is bounded, this time using §2's union rule instead of the well-ordered cover lemma.

It follows that if there is **any bounded wide family**, then $O_g$ is bounded. Consequently $I_g(T)$ is bounded at every type, by covering it with the corresponding false supports indexed by $O_g$. In fact every coextension class in the space of predicates necessarily supported on $g$ is bounded. Fix one predicate in the class. Taking pointwise exclusive or with that predicate injects the class into $I_g$ on the full domain. In particular for $g=\top$ an arbitrary assignment of lengths to predicate entities then has bounded image on every individual current coextension class. This conclusion concerns one class at a time.

On the other hand, if every bounded family of truths has a common true refinement, the guard argument applies to **any bounded field with an actual well-founded relation**, including nonlinear relations. In detail, choose a witness for guard accessibility where one exists as in [false-regions](false-regions.md) §2. The partial graph image is bounded, so a single true refinement works. The concluding induction only uses the ordinary well-founded induction axiom for the active edges. Thus a single guard for modal induction exists on each such field, with no condition of linearity. Also, given any admitted relation on a bounded field, use the truth of the entry or its negation according to its present value. This defines a graph on the bounded field of pairs. A common guard preserves the whole current table on all current entries. The same argument works for any fixed finite tuple and any finite family of tables.

Neither outcome yields a transversal on $H_\sigma$. In the first outcome taking upper bounds on individual coextension classes would still require a well-defined choice of such bounds across classes to give an actual representative system. In the second outcome new inputs can arise within the guard, despite preservation of all original entries of a table. These are limitations of the present argument, not assertions about which additional assumptions are necessary.
