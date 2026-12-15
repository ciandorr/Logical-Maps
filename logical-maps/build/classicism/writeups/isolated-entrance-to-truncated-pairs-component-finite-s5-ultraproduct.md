# Isolated entrance to truncated paired stages [finite s5 ultraproduct]

<p class='cert'>Model — Source: Misc.; produced by OpenAI Codex (GPT-6), prompted by Daniel Kodsi; recorded by OpenAI Codex (GPT-6), prompted by Daniel Kodsi; checked by An independent GPT-6 researcher checked both directions of the atom transfer and the Barcan and comprehension arguments..</p>

## Package

- **□Weakly Rigid Power.** Necessarily, if a relation is weakly rigid, so is the property of being a weakly rigid relation that entails it.
- **Strong Actuality.** There is a true strong atom: a true proposition that necessarily entails every proposition or its negation.
- **Well-Ordering.** Every type, including e, is well-ordered by some relation.
- **Truths are ND-necessary.** Every truth is ND-necessary, that is, necessary under the distinctness-preserving modality.
- **Inextensible Comprehension.** Every relation, including a proposition, is coextensive with a inextensible one.
- **Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **Arithmetic Necessitism.** Given that necessarily zero is not a successor and successor is injective on numbers, the numbers at $\sigma$ form a rigid property. One sentence for each type $\sigma$.
- **Axiom of Infinity (type e).** There are not finitely many individuals. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **Axiom of Infinity (type t).** There are not finitely many propositions. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **Modalized Relational Choice.** Every necessarily serial relation is entailed by a necessarily functional relation.
- **□BF.** Necessarily, the Barcan Formula holds at every type. The predicate formulation closes the formula schema using lambda abstraction.
- **□Self-atoms are strong atoms (type t).** Necessarily, every self-atom is a strong atom.
- **□Strong Atomicity (type t).** Necessarily, every possible proposition is entailed by a strong atom, one that is possible and necessarily entails every proposition or its negation.
- **Necessity of Second-Order Analysis.** Every second-order analytical sentence is either true in every real number structure in every possible world or false in every real number structure in every possible world. One sentence for each type $\sigma$ and each second-order analytical sentence.
- **¬ Grz.** The Grzegorczyk axiom: every truth could be true and necessarily impossible if false.
- **¬ Possibly Witnessed Possibility.** For pure formulas P with free variables among a finite tuple x and distinct matching constants c, a possible witness to P entails that P at those constants is possible. Equivalently, P necessary at the constants is necessary universally.
- **¬ Analytic Necessitism.** If there could be a real number structure, there is a rigid one that is necessarily a real number structure: rigid numbers and reals, necessarily distinct, with rigid successor and membership. One sentence for each type $\sigma$.
- **¬ □Potential Infinity (type e).** Necessarily, for every natural number there could be at least that many individuals.
- **¬ □Potential Infinity (type t).** Necessarily, for every natural number there could be at least that many propositions.
- **¬ □Truths are 5-necessary.** Necessarily, every truth is 5-necessary: necessary under every S5 operator. In C this is the identity $\Box_5=\lambda p\, .\,p$.

## Definition

A root is added in front of one old action model, with designated point $w$. The root's individuals are the old individuals at $w$, the entrance acting on them as the identity. Σ is a single operator name, of type $tt$, whose transport along every arrow other than the root's identity is $\bot$ and whose actual extension is not that of any closed pure term. Evaluation point: the root.

The component is the pure reduct of [[ultraproduct-finite-full-s5]].

The root has only its identity arrow and a single [[roots-and-entrances|entrance]] to the designated point $w$ of the one component, together with the composites of the old arrows with it; with a Stone catalogue, it has besides one entrance to each terminal of the catalogue. No arrow returns to the root.

A root relation has an arbitrary actual extension and one freely chosen whole value at $w$, its transport along the entrance. With a Stone catalogue, its whole values at the catalogue's terminals form a locally constant section.

Σ is a single operator name, of type $tt$, whose transport along every arrow other than the root's identity is $\bot$ and whose actual extension is not that of any closed pure term.

*A member of the group Coalesced sums, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Fails Grz.

Let Grz fail at the point of $C$ for $q$: $q$ holds there, and after every $q$-world of $C$ some $\neg q$-world is followed by a $q$-world. Let $p$ be true at the root, $q$ in $C$ and false elsewhere. The $p$-worlds after the root are the root and the $q$-worlds of $C$; neither witnesses Grz, since the root sees the point of $C$ and so the pattern that follows it. So Grz fails at the root.

*From the group *Coalesced sums*, shared argument `coalesced-sums#component-fails-grz-root`. It requires that The root's only arrow to itself is its identity; every other arrow out of it is an entrance into a component followed by an arrow of that component; no arrow returns to the root. A root proposition holds at such an arrow just when its transport along the entrance, a proposition of the component, holds at the component arrow. Here: This is the construction: the identity, the entrance and its composites with old arrows, and the catalogue entrances, with no arrow back; a root relation is its actual extension with its transports. It requires that For each component $C$ and proposition $q$ of $C$ at the point its entrance reaches, some root proposition is true at the root, has transport $q$ into $C$, and is false throughout every other component. Here: Take the actual extension true and the whole value $q$ at $w$; with a Stone catalogue, the constantly false section at its terminals. It requires that Grz fails at the point of some component that its entrance reaches. Here: Grz fails in [[ultraproduct-finite-full-s5]], whose pure reduct is the component; Grz is a pure sentence. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-09.*

### Holds □Weakly Rigid Power.

The old S5 point has necessary distinctness, Tame Rigidity and both hereditary powers. The old coordinate of a weakly rigid root bound is weakly rigid. Testing against each old tuple's persistent inequality removes anything outside the image of its extension at the root. Old subbounds therefore lift by retaining them as the entire old coordinate and taking their preimages in the extension at the root. These lifts and the old power's inextensibility cover every later test. This proves the weak power necessarily and yields both other boxed conclusions.

*Write-up: [isolated-entrances-to-existing-components](isolated-entrances-to-existing-components.html). From the group *Coalesced sums*, shared argument `coalesced-sums#powers-over-s5-entrances`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-27.*

### Holds Strong Actuality, Well-Ordering, Truths are ND-necessary, Inextensible Comprehension.

The identity-only truth is a true strong atom and guards the ND-necessity of each present truth. Every current well-order is available. A relation with all exit values bottom is inextensible.

*Write-up: [isolated-entrances-to-existing-components](isolated-entrances-to-existing-components.html). From the group *Coalesced sums*, shared argument `coalesced-sums#isolated-root`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-27.*

### Holds Independence (signature Σ). Fails Possibly Witnessed Possibility.

The new name is independent and is never top, while the pure matrix asking for top has a witness.

*Write-up: [isolated-entrances-to-existing-components](isolated-entrances-to-existing-components.html). From the group *Coalesced sums*, shared argument `coalesced-sums#isolated-root-operator-name`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-27.*

### Holds Arithmetic Necessitism, Axiom of Infinity (type e), Axiom of Infinity (type t), Modalized Relational Choice, □BF, □Self-atoms are strong atoms (type t), □Strong Atomicity (type t), Necessity of Second-Order Analysis. Fails Analytic Necessitism, □Potential Infinity (type e), □Potential Infinity (type t), □Truths are 5-necessary.

Each old standard sort is internally finite, while the source individual and scalar carriers are both externally infinite. The resulting arithmetic and real-structure guards are computed in the shared proof.

*Write-up: [isolated-entrances-to-existing-components](isolated-entrances-to-existing-components.html). From the group *Coalesced sums*, shared argument `coalesced-sums#finite-s5-ultraproduct-component`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-27.*


## Sources

- **Original component records** — The original component constructions, linked with each setting.
- **Coalesced sums and Stone catalogue** — The isolated entrance, coalesced models of Bacon and Dorr, and the Stone-terminal catalogue.
- **Codex via Kodsi 27 Nov** — OpenAI Codex (GPT-6), prompted by Daniel Kodsi, combined source and local transfers, 27 November 2026.

<p class='cert'>Record: <code>topics/classicism/models/isolated-entrance-to-truncated-pairs.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — Appendices D and E, action models and coalesced sums.
