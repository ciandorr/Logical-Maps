# Cardinal-ideal retraction with a Cohen forcing excursion [many Cohen reals]

<p class='cert'>Model — Source: Misc.; produced by OpenAI Codex (GPT-6), prompted by Daniel Kodsi; recorded by OpenAI Codex (GPT-6), prompted by Daniel Kodsi; checked by Two further GPT-6 researchers independently checked the missing countable join, the analytical sentence, and the two CH signs..</p>

## Package

- **Functional Choice.** Every serial binary relation admits a selecting operation. Its output type is relational, as required by the type system.
- **Gallin Extensional Comprehension.** Every relation is coextensive with one that is persistent and has a persistent pointwise negation. This is the source’s comparison with Gallin’s different rigidity convention.
- **Modal Well-Ordering.** Every type, including e, has a relation that is necessarily a well-order of it.
- **□Tame Rigidity.** Necessarily, every weakly rigid relation, including a proposition, is rigid.
- **□Weakly Inextensible Comprehension.** Necessarily, every relation, including a proposition, is coextensive with a weakly inextensible one.
- **Countable Boolean Completeness.** Every countable property of entities of a relational type has a least upper bound in that type, where a property is countable relative to a type $\sigma$ when it injects into the finite cardinalities of properties of type $\sigma$; one instance for each $\sigma$.
- **Arithmetic Necessitism.** Given that necessarily zero is not a successor and successor is injective on numbers, the numbers at $\sigma$ form a rigid property. One sentence for each type $\sigma$.
- **Necessity of Arithmetic.** Every arithmetical sentence is either necessarily true or necessarily false, given that possibly zero is not a successor and successor is injective on numbers, where the numbers are the finite cardinalities of properties of a type $\sigma$. One sentence for each type $\sigma$ and each arithmetical sentence at $\sigma$.
- **□Axiom of Infinity (type e).** Necessarily, there are not finitely many individuals.
- **□Axiom of Infinity (type t).** Necessarily, there are not finitely many propositions.
- **□Atoms are strong atoms.** Necessarily, at each relational type, every atom is a strong atom: it necessarily entails every entity of the type or its negation.
- **□Self-atoms are strong atoms.** Necessarily, at each relational type, every self-atom is a strong atom: it necessarily entails every entity of the type or its negation.
- **□Strong Actuality.** Necessarily, there is a true strong atom: a true proposition that necessarily entails every proposition or its negation.
- **¬ Rigid Power.** If a relation is rigid, so is the property of being a rigid relation that entails it.
- **¬ Weakly Rigid Power.** If a relation is weakly rigid, so is the property of being a weakly rigid relation that entails it.
- **¬ □Countable Boolean Completeness.** Necessarily, every countable property of entities of a relational type has a least upper bound in that type, with countability relative to a type $\sigma$ as in Countable Boolean Completeness; one instance for each $\sigma$.
- **¬ Boolean Completeness (type t).** Every property of propositions has a greatest lower bound.
- **¬ Analytic Necessitism.** If there could be a real number structure, there is a rigid one that is necessarily a real number structure: rigid numbers and reals, necessarily distinct, with rigid successor and membership. One sentence for each type $\sigma$.
- **¬ Necessity of Analysis.** Every first-order analytical sentence is either true in every real number structure in every possible world or false in every real number structure in every possible world. One sentence for each type $\sigma$ and each first-order analytical sentence.
- **¬ Atomicity (type t).** Every non-bottom proposition has an atom below it.
- **¬ Self-Atomicity (type t).** Every possible proposition is entailed by a self-atom: a possible proposition that necessarily, if true, is an atom, that is, one that entails that it is the actual world.
- **¬ Non-contingency of the Continuum Hypothesis.** Either necessarily every real number structure satisfies the continuum hypothesis, or necessarily every real number structure falsifies it: that every subproperty of the continuum either injects into the natural numbers or is in bijection with the continuum. One sentence for each type $\sigma$.

## Definition

Start with the transitive collapse of a countable elementary substructure of a sufficiently large regular $H_\theta$ of the constructible universe, so that the ground satisfies GCH. Two kinds of [[core-and-stages|stage]] alternate, roots and sites: an [[roots-and-entrances|entrance]] leads from a root to a site, and a [[loops-and-returns|return]] from a site to a root. The entrance indices are $\lambda^+$ for $\lambda=2^{\aleph_0}$, and $J$ is the ideal of sets of size at most $\lambda$, both computed in the ground. At a root an entity of relational type has two coordinates. One is its actual extension, an arbitrary set of tuples of root arguments. The other is the [[reduced-returns|germ]] of a sequence of sets of tuples of site arguments, one set for each entrance index: two sequences have the same germ when their terms agree, as whole sets, off a set of indices in $J$. No loops are added at the roots. At a site an entity of relational type also has two coordinates: its actual extension, an arbitrary set of tuples of site arguments, and a return coordinate, an entity of the corresponding root type. The two are independent, so a site has many entities with the same return coordinate. An entity that arrives by an entrance has as its return coordinate the image in the ultrapower of the entire root entity it came from. The return sends each site entity to its return coordinate, and leads to a fresh root, not back to the root that the entrance left. For every generic ultrapower of the ground by the quotient of $\mathcal P(\lambda^+)$ by $J$ there is an entrance, which takes the extension at the generic index. Iterate along finite histories. Add to each root relation a name for its actual extension at a Cohen forcing site, given by the forcing below. A forcing-site relation consists of an arbitrary actual extension in the extension and one entire ground root entity. The forcing entrance reads the name and retains the entire ground entity, to which the deterministic return goes back, as in [[cardinal-ideal-retraction-with-continuum-collapse]]. Use finite partial functions adding one Cohen real for each member of the second uncountable ordinal of the ground. There are no entrances into [[terminals|sinks]] or old models. Both kinds of stage have the ground's internal natural numbers as individuals. The designated point is the initial root. Individual names denote zero and relational names top.

*A member of the group Reduced-power retractions, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds Functional Choice, Gallin Extensional Comprehension, Modal Well-Ordering, □Tame Rigidity, □Weakly Inextensible Comprehension. Fails Rigid Power, Weakly Rigid Power.

Ground selectors extend to both entrances by their return tags. Weakly rigid bounds at a root have size at most the ground continuum and have exact images. At a forcing site the return of a weakly rigid bound is itself weakly rigid. The high entrance produces a rigid subproperty that no ground power test can lift.

*Write-up: [cohen-returns-and-countable-joins](cohen-returns-and-countable-joins.html). From the group *Reduced-power retractions*, shared argument `reduced-power-retractions#selection-and-rigid-bounds`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-27.*

### Holds Countable Boolean Completeness, Arithmetic Necessitism, Necessity of Arithmetic, □Axiom of Infinity (type e), □Axiom of Infinity (type t). Fails □Countable Boolean Completeness, Boolean Completeness (type t), Analytic Necessitism, Necessity of Analysis.

Root joins of internally countable families are coordinatewise. At the forcing site a Cohen real picks from an old disjoint sequence. Its join in the return coordinate would recover that real in the ground. All numbers remain standard. Every real is constructible in the ground, and the same analytical sentence is false at the forcing site. A rigid real structure from the ground also misses the new subset of its number labels.

*Write-up: [cohen-returns-and-countable-joins](cohen-returns-and-countable-joins.html). From the group *Reduced-power retractions*, shared argument `reduced-power-retractions#new-real-and-missing-join`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-27.*

### Holds □Atoms are strong atoms, □Self-atoms are strong atoms, □Strong Actuality. Fails Atomicity (type t), Self-Atomicity (type t).

The forcing algebra and high quotient are atomless. Root atoms are current singletons. A site atom is a current singleton or supported on an atom of the return coordinate. The same computation gives necessary strength of self-atoms.

*Write-up: [cohen-returns-and-countable-joins](cohen-returns-and-countable-joins.html). From the group *Reduced-power retractions*, shared argument `reduced-power-retractions#atoms`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-27.*

### Fails Non-contingency of the Continuum Hypothesis.

Adding the second uncountable cardinal's worth of Cohen reals preserves cardinals and makes CH false. The source and the forcing site both admit a real structure at propositional type.

*Write-up: [cohen-returns-and-countable-joins](cohen-returns-and-countable-joins.html). From the group *Reduced-power retractions*, shared argument `reduced-power-retractions#continuum-changes`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-27.*


## Sources

- **Codex via Kodsi** — OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 27 November 2026.
- **Cardinal-ideal retraction** — The cardinal-ideal retraction with a continuum-collapse return.

<p class='cert'>Record: <code>topics/classicism/models/cardinal-ideal-retraction-with-cohen-returns.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — Appendix D, intensional action models.
