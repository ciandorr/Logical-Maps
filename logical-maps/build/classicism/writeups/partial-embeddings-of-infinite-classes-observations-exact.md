# Finite-rank partial class embeddings with a glued name [countable pins and exact tags]

<p class='cert'>Model — Source: Misc.; produced by OpenAI Codex (GPT-6), prompted by Daniel Kodsi; recorded by OpenAI Codex (GPT-6), prompted by Daniel Kodsi; checked by Independent GPT-6 researchers checked the modal guards, rank saturation, countable-pin joins, choice and the two Boolean representation arguments..</p>

## Package

- **□Truths are ND-necessary.** Necessarily, every truth is ND-necessary. In C this is the identity $\Box_{\ne}=\lambda p\, .\,p$.
- **□Axiom of Infinity (type t).** Necessarily, there are not finitely many propositions.
- **Arithmetic Necessitism.** Given that necessarily zero is not a successor and successor is injective on numbers, the numbers at $\sigma$ form a rigid property. One sentence for each type $\sigma$.
- **Second-Order Analytic Necessitism.** If there could be a real number structure, there is a rigid one, necessarily a real number structure, together with represented powers of every arity up to $n$: rigid properties of rigid relations among the structure's numbers and reals that necessarily represent every relation on them. One sentence for each type $\sigma$ and each $n\ge1$.
- **□Countable Boolean Completeness.** Necessarily, every countable property of entities of a relational type has a least upper bound in that type, with countability relative to a type $\sigma$ as in Countable Boolean Completeness; one instance for each $\sigma$.
- **Mathematical Possibilism.** At each admitted carrier type, every complete Boolean algebra whose carrier contains no power-closed subcollection strictly larger than the inexact ordinal benchmark over individuals is relationally order-isomorphic to the propositions entailing some proposition.
- **Logical Necessity.** The Logical Necessity schema: necessity at distinct matching constants is equivalent to universal truth of the pure-formula. Preserve the side conditions of Witnessed Possibility.
- **¬ Actuality.** There is a true proposition that entails every true proposition.
- **¬ Self-Atomicity (type t).** Every possible proposition is entailed by a self-atom: a possible proposition that necessarily, if true, is an atom, that is, one that entails that it is the actual world.
- **¬ Transversal.** There is a property of properties that picks out exactly one property from each coextension class, that is, exactly one property coextensive with any given property.
- **¬ Relational Choice.** Every serial binary relation has a functional subrelation.
- **¬ Transversal Choice.** Every equivalence relation, at any type including e, has a transversal, that is, a property with exactly one instance in each of its cells.
- **¬ Potential Infinity (type e).** For every natural number, there could be at least that many individuals: each number counted at type $e$ possibly holds of some property of individuals.
- **¬ Atomicity (type t).** Every non-bottom proposition has an atom below it.
- **¬ Boolean Completeness (type t).** Every property of propositions has a greatest lower bound.

## Definition

At one object, take a [[words-and-coefficients|free word]] on countably many letters and a partial injection, its [[words-and-coefficients|coefficient]], of a set of [[words-and-coefficients|index points]], which an equivalence relation divides into infinitely many infinite classes; extend it to send undefined inputs to a default point. On its live domain the partial injection must preserve and reflect the relation. Compose the partial injections and the words, taking the minimum of any rank tags. All undefined index points map to the default when the index points are individuals. Extensions depend on the [[words-and-coefficients|live]] coefficient on a [[pins-and-supports|pin]], the word and the available tag observations, and are equivariant under postcomposition by class automorphisms. Use aleph-one classes of size aleph-one, countable pins and singleton individuals. Keep the same bounds on rank, but allow every extension to read the exact tag. Realize Logical Necessity for the signature by finite last-letter gluing and Henkin compactness, retaining the whole pure theory.

Restricts the coefficients of [[bounded-partial-injections-logical-necessity]] to class embeddings, adapting Dorr's guard for [[symmetric-class-reflecting-surjections]].

*A member of the group Tagged partial injections on infinite classes, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds □Truths are ND-necessary, □Axiom of Infinity (type t), Arithmetic Necessitism, Second-Order Analytic Necessitism. Fails Actuality, Self-Atomicity (type t), Transversal, Relational Choice, Transversal Choice.

The guard keeps every pinned site live with empty word and sufficient tag. Any partial embedding meeting these requirements agrees on the pin with a class automorphism. A current truth is therefore ND-necessary. A partial identity erasing the second of two pins precludes a transversal for properties representing fresh classes. The independent word coordinate supplies persistent real labels and exact representatives of all their powers.

*Write-up: [partial-embeddings-of-infinite-classes](partial-embeddings-of-infinite-classes.html). From the group *Tagged partial injections on infinite classes*, shared argument `partial-embeddings-of-infinite-classes#class-guards`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-27.*

### Holds □Countable Boolean Completeness.

Countably many pins have a common pin and an arbitrary countable union of whole extensions still meets the word and tag restrictions.

*Write-up: [partial-embeddings-of-infinite-classes](partial-embeddings-of-infinite-classes.html). From the group *Tagged partial injections on infinite classes*, shared argument `partial-embeddings-of-infinite-classes#countable-unions`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-27.*

### Fails Potential Infinity (type e).

Exactly one individual exists at every stage.

*Write-up: [partial-embeddings-of-infinite-classes](partial-embeddings-of-infinite-classes.html). From the group *Tagged partial injections on infinite classes*, shared argument `partial-embeddings-of-infinite-classes#singleton-individuals`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-27.*

### Holds Mathematical Possibilism. Fails Atomicity (type t), Boolean Completeness (type t).

The zero-tag atoms supply all finite Boolean intervals, and singletons bound the ordinal benchmark. A scalar requiring infinitely many live inputs has no atom below it. The tag-one atoms labelled by one class have no least upper bound.

*Write-up: [partial-embeddings-of-infinite-classes](partial-embeddings-of-infinite-classes.html). From the group *Tagged partial injections on infinite classes*, shared argument `partial-embeddings-of-infinite-classes#exact-tag`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-27.*

### Holds Logical Necessity.

At finitely many distinct final letters prescribe whole witnessing profiles and pass to a Henkin model by compactness.

*Write-up: [partial-embeddings-of-infinite-classes](partial-embeddings-of-infinite-classes.html). From the group *Tagged partial injections on infinite classes*, shared argument `partial-embeddings-of-infinite-classes#logical-necessity`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-27.*


## Sources

- **Dorr's class-pattern argument** — Cian Dorr, the class-pattern guard in the symmetric model with class-reflecting surjections, 16 October 2026.
- **Codex via Kodsi** — OpenAI Codex (GPT-6), prompted by Daniel Kodsi, partial injections on equivalence classes and their modal comparisons, 27 November 2026.

<p class='cert'>Record: <code>topics/classicism/models/partial-embeddings-of-infinite-classes.yaml</code></p>

## Paper references

- **Background: Boolean Completeness does not imply Rigid Comprehension.** Dorr, Cian. Boolean Completeness does not imply Rigid Comprehension. Unpublished draft in progress, 30 July 2026, 27 pages. All page, proposition and lemma locators for this source refer to that draft. Parts of the draft were drafted with AI assistance; its mathematical claims are attributed to the author. — Section 3, symmetric models and finite pinning.
