# Profinite cosets with finite stabilizers and classical exits

<p class='cert'>Model — Source: Misc.; produced by OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 27 November 2026; recorded by OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 27 November 2026; checked by Two other OpenAI Codex (GPT-6) agents, prompted by Daniel Kodsi, independently checked the free tail orbits, absence of a necessary selector and the terminal extension, 27 November 2026..</p>

## Package

- **□Well-Ordering.** Necessarily, every type, including e, is well-ordered by some relation.
- **□Transversal Choice.** Necessarily, every equivalence relation, at any type including e, has a transversal, that is, a property with exactly one instance in each of its cells.
- **□Relational Choice.** Necessarily, every serial binary relation has a functional subrelation.
- **□BF.** Necessarily, the Barcan Formula holds at every type. The predicate formulation closes the formula schema using lambda abstraction.
- **□Atoms are strong atoms.** Necessarily, at each relational type, every atom is a strong atom: it necessarily entails every entity of the type or its negation.
- **Mathematical Possibilism.** At each admitted carrier type, every complete Boolean algebra whose carrier contains no power-closed subcollection strictly larger than the inexact ordinal benchmark over individuals is relationally order-isomorphic to the propositions entailing some proposition.
- **□Tame Rigidity.** Necessarily, every weakly rigid relation, including a proposition, is rigid.
- **□Weakly Rigid Power.** Necessarily, if a relation is weakly rigid, so is the property of being a weakly rigid relation that entails it.
- **□Rigid Power.** Necessarily, if a relation is rigid, so is the property of being a rigid relation that entails it.
- **¬ Intensional Choice.** If a property is necessarily instantiated, then some property entailing it is necessarily uniquely instantiated.
- **¬ Modal Well-Ordering.** Every type, including e, has a relation that is necessarily a well-order of it.

## Definition

Each member is a full action model cut down by support under a group $G$ that acts on it from outside its category. $G$ acts on the individuals at each object, and on the objects and arrows (in most members trivially), commuting with composition and with the arrows' action on the individuals; so a symmetry changes no accessibility. $G$ then acts on the entities of the full action model, type by type, commuting with transport. An entity is supported by a set $P$ of support points if every member of $G$ that fixes $P$ pointwise fixes it. The domains hold the entities with a small support (finite unless the member says otherwise), the support being required in some members only of an entity's extensions at certain arrows, subject to any further restriction the member gives. Unlike the [[symmetric-ideally-full|symmetric ideally-full models]], where a symmetry $g$ is itself an arrow and sends a tagged tuple $\langle\bar x,h\rangle$ to $\langle g\bar x,g\circ h\rangle$, here a symmetry that fixes the objects moves a tuple without moving the arrow it is tagged at.

The worlds of [[profinite-cosets-with-finite-stabilizers]] (one regular orbit of the Cantor group and, for each $n$, the coset space of the $n$th order-two subgroup) form the core, an S5 cluster with one individual and exactly one arrow between any two of its worlds. Add, for each natural number, one independent classical [[terminals|terminal]] with a single individual, and give every core world one entrance to every terminal. The Cantor group acts on the core worlds as in [[profinite-cosets-with-finite-stabilizers]] and fixes the terminals.

A core relation is admitted when its extension at the core arrows is supported by finitely many bits, as in [[profinite-cosets-with-finite-stabilizers]]; its extension at each terminal is arbitrary. Evaluate at the identity of the regular orbit.

*A member of the group Action models supported under an external group, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds □Well-Ordering, □Transversal Choice, □Relational Choice, □BF.

At each core point a sufficiently deep tail group acts freely on its orbit, so every external set of current tuples extends equivariantly there. These extensions give local well-orders and selectors at every stage. Every transport is onto at every type.

*Write-up: [free-tail-orbits-and-intensional-choice](free-tail-orbits-and-intensional-choice.html). Address: `profinite-cosets-with-finite-stabilizers-and-terminals#all-current-graphs`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 27 November 2026.*

### Fails Intensional Choice, Modal Well-Ordering.

On the coset orbit with the nth stabilizer require one of the two propositions distinguishing the nth bit of the regular orbit. For any proposed necessary selector choose an index beyond its support. Its bit flip fixes a site there and swaps the only two candidates.

*Write-up: [free-tail-orbits-and-intensional-choice](free-tail-orbits-and-intensional-choice.html). Address: `profinite-cosets-with-finite-stabilizers-and-terminals#incompatible-local-choices`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 27 November 2026.*

### Holds □Atoms are strong atoms, Mathematical Possibilism.

Every nonempty core observation splits by a smooth scalar test. The atoms are exactly the single-tuple observations in a single terminal, all strong. The unique individual bounds the ordinal benchmark by finitely many uniform truth tables. Only finite algebras are revised-small, and the terminal propositional atoms represent every finite Boolean algebra.

*Write-up: [free-tail-orbits-and-intensional-choice](free-tail-orbits-and-intensional-choice.html). Address: `profinite-cosets-with-finite-stabilizers-and-terminals#terminal-atoms`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 27 November 2026.*

### Holds □Tame Rigidity, □Weakly Rigid Power, □Rigid Power.

Single-tuple deletion tests force every weakly rigid relation to have the same extension at core arrows at every site and exactly its projection at each terminal. For a subrelation at one terminal, take its inverse image in that supported extension at core arrows and use exact terminal projections. This supplies a rigid lift.

*Write-up: [free-tail-orbits-and-intensional-choice](free-tail-orbits-and-intensional-choice.html). Address: `profinite-cosets-with-finite-stabilizers-and-terminals#terminal-subrelations`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 27 November 2026.*


## Sources

- **Kodsi and Codex, 27 Nov** — OpenAI Codex (GPT-6), prompted by Daniel Kodsi, free tail orbits with stabilizers moving the required choice at unbounded bits, 27 November 2026.
- **Supported profinite models** — The profinite Boolean models provide the supported S5 type interpretation and the fixed-code real structures.

<p class='cert'>Record: <code>topics/classicism/models/profinite-cosets-with-finite-stabilizers-and-terminals.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — Appendix D, action models.
