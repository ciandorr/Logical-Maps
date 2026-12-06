# Profinite S5 Boolean algebras at a fixed world

<p class='cert'>Model — Source: Misc.; produced by OpenAI Codex (GPT-6), prompted by Daniel Kodsi; recorded by OpenAI Codex (GPT-6), prompted by Daniel Kodsi; checked by OpenAI Codex (GPT-6), prompted by Daniel Kodsi, two independent reviews of the model and its verdicts.</p>

## Package

- **□ND.** Necessarily, distinct things of any type are necessarily distinct.
- **Mathematical Possibilism.** At each admitted carrier type, every complete Boolean algebra whose carrier contains no power-closed subcollection strictly larger than the inexact ordinal benchmark over individuals is relationally order-isomorphic to the propositions entailing some proposition.
- **Second-Order Analytic Necessitism.** If there could be a real number structure, there is a rigid one, necessarily a real number structure, together with represented powers of every arity up to $n$: rigid properties of rigid relations among the structure's numbers and reals that necessarily represent every relation on them. One sentence for each type $\sigma$ and each $n\ge1$.
- **Strong Actuality.** There is a true strong atom: a true proposition that necessarily entails every proposition or its negation.
- **Boolean Completeness.** Every property of entities of a relational type has a greatest lower bound in that type.
- **Rigid Comprehension.** Every relation, including a proposition, is coextensive with a rigid one.
- **□Transversal.** Necessarily, there is a property of properties that picks out exactly one property from each coextension class, that is, exactly one property coextensive with any given property.
- **¬ □Boolean Completeness (type t).** Necessarily, every property of propositions has a greatest lower bound.
- **¬ □Countable Boolean Completeness.** Necessarily, every countable property of entities of a relational type has a least upper bound in that type, with countability relative to a type $\sigma$ as in Countable Boolean Completeness; one instance for each $\sigma$.
- **¬ Atomicity (type t).** Every non-bottom proposition has an atom below it.
- **¬ □Actuality.** Necessarily, there is a true proposition that entails every true proposition.
- **¬ Intensional Choice.** If a property is necessarily instantiated, then some property entailing it is necessarily uniquely instantiated.
- **¬ □Relational Choice.** Necessarily, every serial binary relation has a functional subrelation.
- **¬ □Transversal Choice.** Necessarily, every equivalence relation, at any type including e, has a transversal, that is, a property with exactly one instance in each of its cells.
- **¬ Relational Choice.** Every serial binary relation has a functional subrelation.
- **¬ Transversal Choice.** Every equivalence relation, at any type including e, has a transversal, that is, a property with exactly one instance in each of its cells.
- **¬ Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.
- **¬ Separated Structure.** For each typed nonlogical constant c and closed same-typed terms F,G not containing c, equality after application to c implies equality of F and G.
- **¬ Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **¬ Maximalism (signature Σ).** The Maximalism schema for the fixed nonlogical signature Σ: every closed identity of its language not provable in C(Σ) is false.

## Definition

Each member is a full action model cut down by support under a group $G$ that acts on it from outside its category. $G$ acts on the individuals at each object, and on the objects and arrows (in most members trivially), commuting with composition and with the arrows' action on the individuals; so a symmetry changes no accessibility. $G$ then acts on the entities of the full action model, type by type, commuting with transport. An entity is supported by a set $P$ of support points if every member of $G$ that fixes $P$ pointwise fixes it. The domains hold the entities with a small support (finite unless the member says otherwise), the support being required in some members only of an entity's extensions at certain arrows, subject to any further restriction the member gives. Unlike the [[symmetric-ideally-full|symmetric ideally-full models]], where a symmetry $g$ is itself an arrow and sends a tagged tuple $\langle\bar x,h\rangle$ to $\langle g\bar x,g\circ h\rangle$, here a symmetry that fixes the objects moves a tuple without moving the arrow it is tagged at.

One S5 cluster, as in the frame s5-component, with one individual: there is exactly one arrow between any two worlds, transport is the identity at every type, and an entity of relational type is a set of pairs of a world and an argument tuple. The group is the Cantor group $\{0,1\}^{\mathbb N}$, the countable product of two-element groups, with its decreasing open subgroups $H_n$ fixing the first $n$ bits; it acts on the worlds as the member says, and on relations diagonally. A relation is admitted when it is invariant under some open subgroup, that is, under some $H_n$: when it is supported by the first $n$ bits, the support points being the bits, which the group flips. Every constant of Σ is relational and denotes the top element of its type.

Worlds consist of countably many fixed points, one regular group orbit, and the induced Stone spaces of the countable algebras specified in the write-up. Evaluate at one of the countably many fixed points.

*A member of the group Action models supported under an external group, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Fails □Boolean Completeness (type t), □Countable Boolean Completeness.

Every world sees the free-orbit world. There the countable first-one cylinder family in regular-point has no least upper bound among the supported clopens.

*Write-up: [profinite-s5-boolean-algebras](profinite-s5-boolean-algebras.html). From the group *Action models supported under an external group*, shared argument `externally-supported-action-models#accessible-even-cylinders`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-27.*

### Holds □ND.

Domains are common to all worlds. An entity is its whole profile, and every arrow transports it identically. Consequently both identity and distinctness persist.

*Write-up: [profinite-s5-boolean-algebras](profinite-s5-boolean-algebras.html). From the group *Action models supported under an external group*, shared argument `externally-supported-action-models#extensional-identity`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-26.*

### Holds Mathematical Possibilism.

At a fixed world a small algebra has finite fixed subalgebras for each sufficiently small open subgroup. Otherwise a countably infinite pointwise fixed subset is power-closed above the finite ordinal benchmark. Such a Boolean algebra is countable externally. Its Stone space in the model gives exactly its clopens as supported propositions below the designated fiber. The equivariant Stone graph is represented. At the regular world full current graphs already make every small algebra finite.

*Write-up: [profinite-s5-boolean-algebras](profinite-s5-boolean-algebras.html). From the group *Action models supported under an external group*, shared argument `externally-supported-action-models#small-algebras`. It requires that The worlds are countably many fixed points, one regular orbit of the Cantor group, and the induced Stone spaces of the countable algebras specified in the write-up profinite-s5-boolean-algebras. Here: The worlds are the fixed points, the regular orbit and the Stone spaces. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-26.*

### Fails Atomicity (type t), □Actuality.

Propositions below the regular orbit form the clopen algebra of the Cantor group. Any nonempty clopen there splits on a fresh bit. At its identity every true proposition contains a clopen neighbourhood of the identity and misses the condition for a true atom.

*Write-up: [profinite-s5-boolean-algebras](profinite-s5-boolean-algebras.html). From the group *Action models supported under an external group*, shared argument `externally-supported-action-models#no-atoms-on-regular-orbit`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-26.*

### Holds Second-Order Analytic Necessitism.

At every relational type the profiles supported on arbitrary subsets of the fixed worlds give a continuum of individually fixed codes. The ordinary natural numbers and the sets of natural numbers on those codes give a rigid real number structure everywhere. All constant relations on code tuples and their family are globally fixed and rigid, giving represented powers of every finite arity. At individual type no real number structure is possible.

*Write-up: [profinite-s5-boolean-algebras](profinite-s5-boolean-algebras.html). From the group *Action models supported under an external group*, shared argument `externally-supported-action-models#fixed-code-continuum`. It requires that The worlds are countably many fixed points, one regular orbit of the Cantor group, and the induced Stone spaces of the countable algebras specified in the write-up profinite-s5-boolean-algebras. Here: The worlds are the fixed points, the regular orbit and the Stone spaces. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-26.*

### Fails Intensional Choice, □Relational Choice, □Transversal Choice.

At the nth fixed world ask for one of the two propositions testing bit n on the regular orbit. A single finite-prefix support cannot make all these choices. At a fixed world the same pairs obstruct both a choice relation with distinct fixed inputs and a transversal of the equivalence relation with these paired classes.

*Write-up: [profinite-s5-boolean-algebras](profinite-s5-boolean-algebras.html). From the group *Action models supported under an external group*, shared argument `externally-supported-action-models#necessary-choice-failures`. It requires that The worlds are countably many fixed points, one regular orbit of the Cantor group, and the induced Stone spaces of the countable algebras specified in the write-up profinite-s5-boolean-algebras. Here: The worlds are the fixed points, the regular orbit and the Stone spaces. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-26.*

### Holds Strong Actuality, Boolean Completeness, Rigid Comprehension. Fails Relational Choice, Transversal Choice.

The fixed-world singleton is a true strong atom. Any supported current set gives a rigid constant-world coextension. Intersecting a supported current family of global relations gives a supported greatest lower bound. The paired bit propositions have no supported selector at this world.

*Write-up: [profinite-s5-boolean-algebras](profinite-s5-boolean-algebras.html). From the group *Action models supported under an external group*, shared argument `externally-supported-action-models#fixed-point`. It requires that The evaluation world is one of the countably many fixed points. Here: The evaluation world is a fixed point. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-26.*

### Holds □Transversal.

For each actual extension at a world take its least sufficient finite-prefix support relative to the world stabilizer. Extend its extension equivariantly over the corresponding orbit and take empty extensions elsewhere. The construction commutes with the entire world stabilizer. Its range is therefore an admitted actual extension selecting exactly one representative per coextension class.

*Write-up: [profinite-s5-boolean-algebras](profinite-s5-boolean-algebras.html). From the group *Action models supported under an external group*, shared argument `externally-supported-action-models#equivariant-coextension-representatives`. It requires that The worlds are countably many fixed points, one regular orbit of the Cantor group, and the induced Stone spaces of the countable algebras specified in the write-up profinite-s5-boolean-algebras. Here: The worlds are the fixed points, the regular orbit and the Stone spaces. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-26.*

### Fails Witnessed Possibility, Separated Structure, Independence (signature Σ), Maximalism (signature Σ).

Let $c\in\Sigma$ have relational type $\tau$, so $c=\top_\tau$ necessarily. Witnessed Possibility fails for the pure formula $x\ne\top_\tau$, witnessed by $\bot_\tau$ but impossible of $c$; Separated Structure fails since $\lambda x\, .\,x$ and $\lambda x\, .\,\top_\tau$ agree on $c$ and differ; Independence (signature Σ) fails since $c$ denotes what the closed pure term $\top_\tau$ denotes; Distinctness Maximalism (signature Σ) fails since $c=\top_\tau$ is a true identity that C(Σ) does not prove.

*General argument `arguments/sigma-top`. It requires that Every constant of Σ is relational, and each denotes the top element of its type. Here: This is the interpretation the frame fixes. By Claude Fable 5.1 (Anthropic), at Cian Dorr’s request, 2026-09-22.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic; it uses nothing about the model.


## Sources

- **Kodsi and Codex, 26 Nov** — OpenAI Codex (GPT-6), prompted by Daniel Kodsi, profinite S5 Henkin models, 26 November 2026.
- **Stone 1936** — M. H. Stone, The theory of representations for Boolean algebras, Transactions of the American Mathematical Society 40 (1936), 37–111.

<p class='cert'>Record: <code>topics/classicism/models/profinite-s5-fixed-world.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — Appendix D, action models.
