# Retraction over the countable ideal on the first uncountable ordinal [sets of size at most the continuum]

<p class='cert'>Model — Source: Misc.; produced by OpenAI Codex (GPT-6), prompted by Daniel Kodsi; recorded by OpenAI Codex (GPT-6), prompted by Daniel Kodsi; checked by Two additional OpenAI Codex (GPT-6) agents independently checked the typed domains, iterated generic ultrapowers, selection operation and both rigid-power failures..</p>

## Package

- **Functional Choice.** Every serial binary relation admits a selecting operation. Its output type is relational, as required by the type system.
- **□Tame Rigidity.** Necessarily, every weakly rigid relation, including a proposition, is rigid.
- **□Weakly Inextensible Comprehension.** Necessarily, every relation, including a proposition, is coextensive with a weakly inextensible one.
- **□Atoms are strong atoms.** Necessarily, at each relational type, every atom is a strong atom: it necessarily entails every entity of the type or its negation.
- **□Strong Actuality.** Necessarily, there is a true strong atom: a true proposition that necessarily entails every proposition or its negation.
- **□Countable Boolean Completeness.** Necessarily, every countable property of entities of a relational type has a least upper bound in that type, with countability relative to a type $\sigma$ as in Countable Boolean Completeness; one instance for each $\sigma$.
- **Gallin Extensional Comprehension.** Every relation is coextensive with one that is persistent and has a persistent pointwise negation. This is the source’s comparison with Gallin’s different rigidity convention.
- **Modal Well-Ordering.** Every type, including e, has a relation that is necessarily a well-order of it.
- **□Axiom of Infinity (type e).** Necessarily, there are not finitely many individuals.
- **□Axiom of Infinity (type t).** Necessarily, there are not finitely many propositions.
- **Arithmetic Necessitism.** Given that necessarily zero is not a successor and successor is injective on numbers, the numbers at $\sigma$ form a rigid property. One sentence for each type $\sigma$.
- **Necessity of Second-Order Analysis.** Every second-order analytical sentence is either true in every real number structure in every possible world or false in every real number structure in every possible world. One sentence for each type $\sigma$ and each second-order analytical sentence.
- **□Self-atoms are strong atoms.** Necessarily, at each relational type, every self-atom is a strong atom: it necessarily entails every entity of the type or its negation.
- **□Truths are two-hat necessary.** Necessarily, every truth is two-hat necessary. In C this is the identity $\hat{\hat\Box}=\lambda p\, .\,p$.
- **Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **Analytic Necessitism.** If there could be a real number structure, there is a rigid one that is necessarily a real number structure: rigid numbers and reals, necessarily distinct, with rigid successor and membership. One sentence for each type $\sigma$.
- **¬ Rigid Power.** If a relation is rigid, so is the property of being a rigid relation that entails it.
- **¬ Weakly Rigid Power.** If a relation is weakly rigid, so is the property of being a weakly rigid relation that entails it.
- **¬ Weak Rigid Comprehension.** Every relation, including a proposition, is coextensive with a weakly rigid one, that is, with one that is weakly persistent and weakly inextensible.
- **¬ Inextensible Comprehension.** Every relation, including a proposition, is coextensive with a inextensible one.
- **¬ Atomicity (type t).** Every non-bottom proposition has an atom below it.
- **¬ Boolean Completeness (type t).** Every property of propositions has a greatest lower bound.
- **¬ BF (type t).** If every proposition necessarily has a property, then necessarily every proposition has it.
- **¬ Self-Atomicity (type t).** Every possible proposition is entailed by a self-atom: a possible proposition that necessarily, if true, is an atom, that is, one that entails that it is the actual world.
- **¬ Two-hat necessities are ND-necessary.** Whatever is two-hat necessary is ND-necessary: the distinctness-preserving modality agrees with its hat.
- **¬ Mathematical Possibilism.** At each admitted carrier type, every complete Boolean algebra whose carrier contains no power-closed subcollection strictly larger than the inexact ordinal benchmark over individuals is relationally order-isomorphic to the propositions entailing some proposition.
- **¬ Second-Order Analytic Necessitism.** If there could be a real number structure, there is a rigid one, necessarily a real number structure, together with represented powers of every arity up to $n$: rigid properties of rigid relations among the structure's numbers and reals that necessarily represent every relation on them. One sentence for each type $\sigma$ and each $n\ge1$.

## Definition

Start with a countable elementary substructure of $H_{(\beth_\omega)^+}$. Two kinds of [[core-and-stages|stage]] alternate, roots and sites: an [[roots-and-entrances|entrance]] leads from a root to a site, and a [[loops-and-returns|return]] from a site to a root. The entrance indices are $\lambda^+$ for $\lambda=2^{\aleph_0}$, and $J$ is the ideal of sets of size at most $\lambda$, both computed in the ground. At a root an entity of relational type has two coordinates. One is its actual extension, an arbitrary set of tuples of root arguments. The other is the [[reduced-returns|germ]] of a sequence of sets of tuples of site arguments, one set for each entrance index: two sequences have the same germ when their terms agree, as whole sets, off a set of indices in $J$. No loops are added at the roots. At a site an entity of relational type also has two coordinates: its actual extension, an arbitrary set of tuples of site arguments, and a return coordinate, an entity of the corresponding root type. The two are independent, so a site has many entities with the same return coordinate. An entity that arrives by an entrance has as its return coordinate the image in the ultrapower of the entire root entity it came from. The return sends each site entity to its return coordinate, and leads to a fresh root, not back to the root that the entrance left. For every generic ultrapower of the ground by the quotient of $\mathcal P(\lambda^+)$ by $J$ there is an entrance, which takes the extension at the generic index. Iterate along finite histories. There is no forcing entrance. No Cohen reals are added. There are no entrances into [[terminals|sinks]] or old models. Both kinds of stage have the ground's internal natural numbers as individuals. The designated point is the initial root. The sole propositional name has an entrance germ with both its support and its complement positive.

*A member of the group Reduced-power retractions, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds Functional Choice.

Choose an allowed whole output for each current input. At every index the virtual entrance records the whole input in its return coordinate, so the selection operation can give these distinct virtual images the current extensions of the corresponding virtual outputs. Application recovers the prescribed whole output modulo the null ideal.

*Write-up: [countable-ideal-retraction](countable-ideal-retraction.html). Address: `countable-ideal-retraction-bound-continuum#selection`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-27.*

### Fails Rigid Power, Weakly Rigid Power.

A labelled scalar family of size equal to the null bound has a rigid exact-image representative. An injection from the index cardinal into its power set makes the subset at the generic index different from every old subset of labels. A tester accepting all properties except those with this new extension at each entrance necessarily holds of every current weakly rigid subproperty. At the first entrance the omitted extension is represented by a rigid subproperty with its exact-image return.

*Write-up: [countable-ideal-retraction](countable-ideal-retraction.html). Address: `countable-ideal-retraction-bound-continuum#new-rigid-subset`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-27.*

### Holds □Tame Rigidity, □Weakly Inextensible Comprehension. Fails Weak Rigid Comprehension, Inextensible Comprehension.

A weakly rigid extension larger than the null bound would have positively many distinct members that persist at distinct virtual indices. Omitting exactly one chosen member there preserves each fixed member modulo the ideal and violates weak inextensibility at a generic entrance. Extensions of at most the null bound have exact-image representatives because generic embeddings map those sets onto their pointwise images. A weakly rigid relation at a return has a weakly rigid return coordinate, hence is rigid as well. For a fully inextensible relation the same size bound follows by choosing omitted tuples with distinct return projections. Empty entrance or extensions at the returns give weakly inextensible coextensions of all actual extensions.

*Write-up: [countable-ideal-retraction](countable-ideal-retraction.html). Address: `countable-ideal-retraction-bound-continuum#bounded-current-extensions`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-27.*

### Holds □Atoms are strong atoms, □Strong Actuality. Fails Atomicity (type t).

Every positive scalar or relation germ splits on two positive sets of occupied indices. The root atoms are current singletons, each projecting to an atom of the return factor at entrances. The other atoms at an entrance are current singletons with bottom return. These computations are preserved along elementary embeddings. At either kind the singleton of the empty tuple in the actual extension is a true strong atom.

*Write-up: [countable-ideal-retraction](countable-ideal-retraction.html). Address: `countable-ideal-retraction-bound-continuum#strong-atoms`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-27.*

### Holds □Countable Boolean Completeness. Fails Boolean Completeness (type t).

Native countability supplies an internal enumeration, and the ideal absorbs every internal countable union of exceptions. Rowwise union therefore gives a join for any such family at either kind. The scalar germs of a partition into a positive number of positive blocks have no join: removing one covered index per block strictly lowers any upper bound.

*Write-up: [countable-ideal-retraction](countable-ideal-retraction.html). Address: `countable-ideal-retraction-bound-continuum#countable-unions`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-27.*

### Holds Gallin Extensional Comprehension, Modal Well-Ordering. Fails BF (type t).

Use the inverse image of an actual extension under the return projection for every virtual extension at the entrance. Both membership signs then persist, including on newly available tuples. Internal well-orders on the two entire current carriers give a necessary well-order. The tester for the virtual images of the source scalars misses at an entrance a scalar with a changed current bit and the same return.

*Write-up: [countable-ideal-retraction](countable-ideal-retraction.html). Address: `countable-ideal-retraction-bound-continuum#comprehension-and-orders`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-27.*

### Holds □Axiom of Infinity (type e), □Axiom of Infinity (type t), Arithmetic Necessitism, Necessity of Second-Order Analysis.

All stages have the standard naturals and full internal actual extensions. Thus the Frege number properties have exactly the standard numerals as members, and these transport bijectively. Every real-number structure computes the full internal analytic hierarchy of its ground, with the same theory on all branches by elementary equivalence.

*Write-up: [countable-ideal-retraction](countable-ideal-retraction.html). Address: `countable-ideal-retraction-bound-continuum#numbers-and-reals`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-27.*

### Holds □Self-atoms are strong atoms, □Truths are two-hat necessary. Fails Self-Atomicity (type t), Two-hat necessities are ND-necessary.

A root relation with a nonzero germ is instantiated at an entrance where its return is also nonzero, so its transport splits. The remaining root self-atoms are current singletons. At an entrance a self-atom is a current singleton or has a self-atom return alone and is strong. The current-only bit at each entrance disappears after its return, giving ND-necessity of all truths there. The root-only bit holds at every root revisit, where original truths persist by elementarity, and is not ND-possible at any entrance. It witnesses two-hat necessity for every root truth, while every true root guard recurs after the first entrance.

*Write-up: [countable-ideal-retraction](countable-ideal-retraction.html). Address: `countable-ideal-retraction-bound-continuum#self-atoms-and-hats`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-27.*

### Holds Independence (signature Σ). Fails Mathematical Possibilism.

Give the sole propositional name an entrance support with both it and its complement positive. Closed pure scalar terms have constant entrance extension because their virtual entrance evaluation has no parameters. The four-element Boolean algebra is revised-small; any interval isomorphic to it would have two distinct global atoms, while the root scalar algebra has just one.

*Write-up: [countable-ideal-retraction](countable-ideal-retraction.html). Address: `countable-ideal-retraction-bound-continuum#one-name-and-finite-algebras`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-27.*

### Holds Analytic Necessitism. Fails Second-Order Analytic Necessitism.

Coherent labels carry the natural numbers and every internal real, all preserved bijectively by the generic embeddings. Their exact-image carriers and relations witness the analytic guard at each relational type. The individual sort is countable throughout. At propositional type a rigid representing power would require at least two to the continuum many members, exceeding the rigid-extension bound.

*Write-up: [countable-ideal-retraction](countable-ideal-retraction.html). Address: `countable-ideal-retraction-bound-continuum#real-carriers-at-the-continuum`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-27.*


## Sources

- **Codex via Kodsi, 27 Nov** — OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 27 November 2026.
- **Reduced-power retraction** — The reduced-power retraction and its typed entrance and return construction.

<p class='cert'>Record: <code>topics/classicism/models/countable-ideal-retraction.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §§3.4–3.5, pp. 55–61, typed intensional action models
