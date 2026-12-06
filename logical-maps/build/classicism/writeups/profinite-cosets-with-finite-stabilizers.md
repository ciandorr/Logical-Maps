# Profinite cosets with finite stabilizers

<p class='cert'>Model — Source: Misc.; produced by OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 27 November 2026; recorded by OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 27 November 2026; checked by Two other OpenAI Codex (GPT-6) agents, prompted by Daniel Kodsi, independently checked the free tail orbits, absence of a necessary selector and the terminal extension, 27 November 2026..</p>

## Package

- **□Well-Ordering.** Necessarily, every type, including e, is well-ordered by some relation.
- **□Transversal Choice.** Necessarily, every equivalence relation, at any type including e, has a transversal, that is, a property with exactly one instance in each of its cells.
- **□Relational Choice.** Necessarily, every serial binary relation has a functional subrelation.
- **□BF.** Necessarily, the Barcan Formula holds at every type. The predicate formulation closes the formula schema using lambda abstraction.
- **□ND.** Necessarily, distinct things of any type are necessarily distinct.
- **No Pure Contingency.** Each closed sentence of the pure language, if true, is necessary. This is a sentence schema, not a quantifier over propositions.
- **Atomlessness.** Atomlessness in the displayed closed propositional formulation.
- **□Atoms are strong atoms.** Necessarily, at each relational type, every atom is a strong atom: it necessarily entails every entity of the type or its negation.
- **Second-Order Analytic Necessitism.** If there could be a real number structure, there is a rigid one, necessarily a real number structure, together with represented powers of every arity up to $n$: rigid properties of rigid relations among the structure's numbers and reals that necessarily represent every relation on them. One sentence for each type $\sigma$ and each $n\ge1$.
- **□Axiom of Infinity (type t).** Necessarily, there are not finitely many propositions.
- **Well-Ordering.** Every type, including e, is well-ordered by some relation.
- **No Contingency (signature Σ).** Each closed sentence of the language of the fixed signature Sigma, if true, is necessary. A sentence schema, standing to No Pure Contingency as Possibility Maximalism (signature Σ) stands to Possibility Maximalism (pure).
- **B for sentences of Σ.** The B instance for every closed sentence of the language of the fixed signature Sigma.
- **¬ Intensional Choice.** If a property is necessarily instantiated, then some property entailing it is necessarily uniquely instantiated.
- **¬ Modal Well-Ordering.** Every type, including e, has a relation that is necessarily a well-order of it.
- **¬ □Boolean Completeness (type t).** Necessarily, every property of propositions has a greatest lower bound.
- **¬ □Countable Boolean Completeness.** Necessarily, every countable property of entities of a relational type has a least upper bound in that type, with countability relative to a type $\sigma$ as in Countable Boolean Completeness; one instance for each $\sigma$.
- **¬ Atomicity (type t).** Every non-bottom proposition has an atom below it.
- **¬ □Actuality.** Necessarily, there is a true proposition that entails every true proposition.
- **¬ Actuality.** There is a true proposition that entails every true proposition.
- **¬ Boolean Completeness (type t).** Every property of propositions has a greatest lower bound.
- **¬ Countable Boolean Completeness.** Every countable property of entities of a relational type has a least upper bound in that type, where a property is countable relative to a type $\sigma$ when it injects into the finite cardinalities of properties of type $\sigma$; one instance for each $\sigma$.
- **¬ Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.
- **¬ Separated Structure.** For each typed nonlogical constant c and closed same-typed terms F,G not containing c, equality after application to c implies equality of F and G.
- **¬ Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **¬ Maximalism (signature Σ).** The Maximalism schema for the fixed nonlogical signature Σ: every closed identity of its language not provable in C(Σ) is false.

## Definition

Each member is a full action model cut down by support under a group $G$ that acts on it from outside its category. $G$ acts on the individuals at each object, and on the objects and arrows (in most members trivially), commuting with composition and with the arrows' action on the individuals; so a symmetry changes no accessibility. $G$ then acts on the entities of the full action model, type by type, commuting with transport. An entity is supported by a set $P$ of support points if every member of $G$ that fixes $P$ pointwise fixes it. The domains hold the entities with a small support (finite unless the member says otherwise), the support being required in some members only of an entity's extensions at certain arrows, subject to any further restriction the member gives. Unlike the [[symmetric-ideally-full|symmetric ideally-full models]], where a symmetry $g$ is itself an arrow and sends a tagged tuple $\langle\bar x,h\rangle$ to $\langle g\bar x,g\circ h\rangle$, here a symmetry that fixes the objects moves a tuple without moving the arrow it is tagged at.

One S5 cluster, as in the frame s5-component, with one individual: there is exactly one arrow between any two worlds, transport is the identity at every type, and an entity of relational type is a set of pairs of a world and an argument tuple. The group is the Cantor group $\{0,1\}^{\mathbb N}$, the countable product of two-element groups, with its decreasing open subgroups $H_n$ fixing the first $n$ bits; it acts on the worlds as the member says, and on relations diagonally. A relation is admitted when it is invariant under some open subgroup, that is, under some $H_n$: when it is supported by the first $n$ bits, the support points being the bits, which the group flips. Every constant of Σ is relational and denotes the top element of its type.

Worlds consist of one regular group orbit and, for each n, the coset space of the nth order-two subgroup. Evaluate at the identity of the regular group orbit.

*A member of the group Action models supported under an external group, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds □Well-Ordering, □Transversal Choice, □Relational Choice, □BF.

At each core point a sufficiently deep tail group acts freely on its orbit, so every external set of current tuples extends equivariantly there. These extensions give local well-orders and selectors at every stage. Every transport is onto at every type.

*Write-up: [free-tail-orbits-and-intensional-choice](free-tail-orbits-and-intensional-choice.html). Address: `profinite-cosets-with-finite-stabilizers#all-current-graphs`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 27 November 2026.*

### Fails Intensional Choice, Modal Well-Ordering.

On the coset orbit with the nth stabilizer require one of the two propositions distinguishing the nth bit of the regular orbit. For any proposed necessary selector choose an index beyond its support. Its bit flip fixes a site there and swaps the only two candidates.

*Write-up: [free-tail-orbits-and-intensional-choice](free-tail-orbits-and-intensional-choice.html). Address: `profinite-cosets-with-finite-stabilizers#incompatible-local-choices`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 27 November 2026.*

### Holds □ND, No Pure Contingency, Atomlessness, □Atoms are strong atoms.

A permutation commuting with a sufficiently deep tail swaps freely acting tail orbits through any chosen pair of worlds and extends through all types. The worlds therefore have the same pure theory. Every occupied core observation splits by varying a sufficiently high bit while fixing its tuple, and identity transports preserve the entire Boolean orders.

*Write-up: [free-tail-orbits-and-intensional-choice](free-tail-orbits-and-intensional-choice.html). Address: `profinite-cosets-with-finite-stabilizers#homogeneous-core`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 27 November 2026.*

### Holds Second-Order Analytic Necessitism, □Axiom of Infinity (type t).

Unions of the countably many components supply continuum many pointwise fixed codes at every relational type. Constant-world relations on them present the full real structure and its rigid finite-arity powers. Current extensions also supply the standard Frege numeral cut on the infinite proposition sort.

*Write-up: [free-tail-orbits-and-intensional-choice](free-tail-orbits-and-intensional-choice.html). Address: `profinite-cosets-with-finite-stabilizers#fixed-codes`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 27 November 2026.*

### Fails □Boolean Completeness (type t), □Countable Boolean Completeness.

Every world sees the free-orbit world. There the countable first-one cylinder family in regular-point has no least upper bound among the supported clopens.

*Write-up: [profinite-s5-boolean-algebras](profinite-s5-boolean-algebras.html). From the group *Action models supported under an external group*, shared argument `externally-supported-action-models#accessible-even-cylinders`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-27.*

### Holds □ND.

Domains are common to all worlds. An entity is its whole profile, and every arrow transports it identically. Consequently both identity and distinctness persist.

*Write-up: [profinite-s5-boolean-algebras](profinite-s5-boolean-algebras.html). From the group *Action models supported under an external group*, shared argument `externally-supported-action-models#extensional-identity`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-26.*

### Fails Atomicity (type t), □Actuality.

Propositions below the regular orbit form the clopen algebra of the Cantor group. Any nonempty clopen there splits on a fresh bit. At its identity every true proposition contains a clopen neighbourhood of the identity and misses the condition for a true atom.

*Write-up: [profinite-s5-boolean-algebras](profinite-s5-boolean-algebras.html). From the group *Action models supported under an external group*, shared argument `externally-supported-action-models#no-atoms-on-regular-orbit`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-26.*

### Holds Well-Ordering. Fails Actuality, Boolean Completeness (type t), Countable Boolean Completeness.

Transport an arbitrary chosen actual extension along the free group orbit, taking the extension empty elsewhere. This admits every current well-order and every counting graph. The cylinders with first 1 at an even position have no least clopen upper bound.

*Write-up: [profinite-s5-boolean-algebras](profinite-s5-boolean-algebras.html). From the group *Action models supported under an external group*, shared argument `externally-supported-action-models#regular-point`. It requires that The evaluation world is the identity of the regular orbit. Here: The evaluation world is the identity of the regular orbit. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-26.*

### Holds No Contingency (signature Σ), B for sentences of Σ.

Each constant of Σ denotes what the closed pure term $\top_\tau$ of its type denotes, so a closed sentence of the language of Σ denotes what the pure sentence with $\top_\tau$ in place of each constant denotes; if true it is necessary by No Pure Contingency, which holds here. So No Contingency (signature Σ) holds, and B for sentences of Σ with it: a true Σ-sentence is necessary, hence necessarily possible.

*General argument `arguments/sigma-top-npc`. It requires that Every constant of Σ is relational, and each denotes the top element of its type. Here: This is the interpretation the frame fixes. By Cian Dorr (observation); recorded by Claude Opus 5.5 (Anthropic), 2026-10-02.*

*Revised 2026-10-03 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* The argument sigma-single-top, for Σ a single constant of type $t$ denoting $\top$, stated for every interpretation of Σ by top elements, now that such interpretations have no individual constants. It replaces that argument and nc-sigma-homogeneous, which reached the same verdicts through an individual constant when the model's automorphisms carry every individual to every other. With an individual constant and no such automorphisms the verdicts were unknown in 19 models, and nowhere did the individual constants settle a verdict differently.

### Fails Witnessed Possibility, Separated Structure, Independence (signature Σ), Maximalism (signature Σ).

Let $c\in\Sigma$ have relational type $\tau$, so $c=\top_\tau$ necessarily. Witnessed Possibility fails for the pure formula $x\ne\top_\tau$, witnessed by $\bot_\tau$ but impossible of $c$; Separated Structure fails since $\lambda x\, .\,x$ and $\lambda x\, .\,\top_\tau$ agree on $c$ and differ; Independence (signature Σ) fails since $c$ denotes what the closed pure term $\top_\tau$ denotes; Distinctness Maximalism (signature Σ) fails since $c=\top_\tau$ is a true identity that C(Σ) does not prove.

*General argument `arguments/sigma-top`. It requires that Every constant of Σ is relational, and each denotes the top element of its type. Here: This is the interpretation the frame fixes. By Claude Fable 5.1 (Anthropic), at Cian Dorr’s request, 2026-09-22.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic; it uses nothing about the model.


## Sources

- **Kodsi and Codex, 27 Nov** — OpenAI Codex (GPT-6), prompted by Daniel Kodsi, free tail orbits with stabilizers moving the required choice at unbounded bits, 27 November 2026.
- **Supported profinite models** — The profinite Boolean models provide the supported S5 type interpretation and the fixed-code real structures.

<p class='cert'>Record: <code>topics/classicism/models/profinite-cosets-with-finite-stabilizers.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — Appendix D, action models.
