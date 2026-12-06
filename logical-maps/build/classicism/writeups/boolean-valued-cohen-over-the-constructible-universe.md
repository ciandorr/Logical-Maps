# Boolean-valued Cohen extension over the constructible universe

<p class='cert'>Model — Source: Misc.; produced by OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 27 November 2026; recorded by OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 27 November 2026; checked by Two further GPT-6 researchers independently checked the forcing, full analytical semantics and exclusion of all candidate represented powers..</p>

## Package

- **Analytic Necessitism.** If there could be a real number structure, there is a rigid one that is necessarily a real number structure: rigid numbers and reals, necessarily distinct, with rigid successor and membership. One sentence for each type $\sigma$.
- **Non-contingency of the Continuum Hypothesis.** Either necessarily every real number structure satisfies the continuum hypothesis, or necessarily every real number structure falsifies it: that every subproperty of the continuum either injects into the natural numbers or is in bijection with the continuum. One sentence for each type $\sigma$.
- **□Countable Boolean Completeness.** Necessarily, every countable property of entities of a relational type has a least upper bound in that type, with countability relative to a type $\sigma$ as in Countable Boolean Completeness; one instance for each $\sigma$.
- **Boolean Completeness.** Every property of entities of a relational type has a greatest lower bound in that type.
- **Functional Choice.** Every serial binary relation admits a selecting operation. Its output type is relational, as required by the type system.
- **Rigid Comprehension.** Every relation, including a proposition, is coextensive with a rigid one.
- **□Intensional Choice.** Necessarily, if a property is necessarily instantiated, then some property entailing it is necessarily uniquely instantiated.
- **Modal Well-Ordering.** Every type, including e, has a relation that is necessarily a well-order of it.
- **□ND.** Necessarily, distinct things of any type are necessarily distinct.
- **□BF.** Necessarily, the Barcan Formula holds at every type. The predicate formulation closes the formula schema using lambda abstraction.
- **Strong Actuality.** There is a true strong atom: a true proposition that necessarily entails every proposition or its negation.
- **¬ Second-Order Analytic Necessitism.** If there could be a real number structure, there is a rigid one, necessarily a real number structure, together with represented powers of every arity up to $n$: rigid properties of rigid relations among the structure's numbers and reals that necessarily represent every relation on them. One sentence for each type $\sigma$ and each $n\ge1$.
- **¬ Necessity of Second-Order Analysis.** Every second-order analytical sentence is either true in every real number structure in every possible world or false in every real number structure in every possible world. One sentence for each type $\sigma$ and each second-order analytical sentence.
- **¬ □Boolean Completeness (type t).** Necessarily, every property of propositions has a greatest lower bound.
- **¬ Atomicity (type t).** Every non-bottom proposition has an atom below it.
- **¬ Mathematical Possibilism.** At each admitted carrier type, every complete Boolean algebra whose carrier contains no power-closed subcollection strictly larger than the inexact ordinal benchmark over individuals is relationally order-isomorphic to the propositions entailing some proposition.
- **¬ Infinity Schema (type e).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.

## Definition

Use the constructible universe as the ground. In that ground use the full Boolean-valued model on the product of the two-element algebra and the regular-open algebra of countable partial binary functions on omega-one. The individual carrier is a singleton. Evaluate at the two-element coordinate and interpret relational names by top.

## Arguments

### Holds Analytic Necessitism. Fails Second-Order Analytic Necessitism.

No new reals appear, so crisp ground labels and relations give a necessary rigid continuum at every relational type. A represented unary power of any proposed rigid continuum at propositional type would be crisp, with crisp ground members. The new subset of omega-one, placed on a ground family of real labels, agrees with no ground member on any positive condition.

*Write-up: [countably-closed-cohen-forcing-and-analysis](countably-closed-cohen-forcing-and-analysis.html). Address: `boolean-valued-cohen-over-the-constructible-universe#the-continuum-and-its-powers`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 27 November 2026.*

### Holds Non-contingency of the Continuum Hypothesis. Fails Necessity of Second-Order Analysis.

Both coordinates satisfy CH. Well-founded extensional binary relations on sets of real labels code every hereditarily size-at-most-continuum set. The second-order analytical translation of constructibility of every such set is true in the constructible ground and fails in the forcing extension at the new subset of omega-one.

*Write-up: [countably-closed-cohen-forcing-and-analysis](countably-closed-cohen-forcing-and-analysis.html). Address: `boolean-valued-cohen-over-the-constructible-universe#constructibility-and-ch`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 27 November 2026.*

### Holds □Countable Boolean Completeness, Boolean Completeness. Fails □Boolean Completeness (type t).

Countable sequences of ground elements remain ground sequences, so their pointwise bounds are available in both coordinates. Any ground meet of complements of omega-one disjoint Boolean cells selected by the generic subset would determine that subset by ground comparisons.

*Write-up: [countably-closed-cohen-forcing-and-analysis](countably-closed-cohen-forcing-and-analysis.html). Address: `boolean-valued-cohen-over-the-constructible-universe#countable-bounds`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 27 November 2026.*

### Holds Functional Choice, Rigid Comprehension, □Intensional Choice, Modal Well-Ordering, □ND, □BF, Strong Actuality. Fails Atomicity (type t), Mathematical Possibilism, Infinity Schema (type e).

Crisp ground predicates rigidify actual rows, and full ground functions admit choice at the designated atom. Disjoint refinement gives modal singleton choices and ground well-orders persist. Ground identity and constant domains give boxed ND and Barcan. There is one atom and an atomless factor, giving no interval representing the four-element algebra.

*Write-up: [countably-closed-cohen-forcing-and-analysis](countably-closed-cohen-forcing-and-analysis.html). Address: `boolean-valued-cohen-over-the-constructible-universe#designated-atom`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 27 November 2026.*


## Sources

- **Bacon, Boolean-valued model** — Andrew Bacon, Could the truths of mathematics have been different?, online appendix §B.2, full Boolean-valued semantics.
- **Countably closed collapse** — The map's Boolean-valued collapse without new reals for the designated-atom calculation.
- **Codex via Kodsi, 27 Nov** — OpenAI Codex (GPT-6), prompted by Daniel Kodsi, countably closed Cohen forcing and analytical powers, 27 November 2026.

<p class='cert'>Record: <code>topics/classicism/models/boolean-valued-cohen-over-the-constructible-universe.yaml</code></p>

## Paper references

- **Background: [Could the truths of mathematics have been different?](https://andrew-bacon.github.io/papers/Could%20mathematics%20have%20been%20different.pdf).** Bacon, Andrew (2025). Could the truths of mathematics have been different? Draft dated 9 October 2025, with online appendix; published in Philosophical Review 135(3), 2026, pp. 221–285, as cited by Barton and Goodsell. Locators refer to the draft. The full Boolean-valued construction is in appendix §B.2, pp. 7–9 of the separately paginated appendix (PDF pp. 41–43); Theorem 4.4 and its proof (Appendix C.1) and Lemma C.6 (Appendix C.2) were read directly on 19 October 2026. — Online appendix §B.2, Lemmas B.1–B.4
- **Formulation: Continuum Contingency.** Barton, Neil, and Zachary Goodsell. Continuum Contingency. Draft dated 14 October 2026, 47 pages. Stitches a ground model of set theory to the canonical model of a forcing extension to show that Classicism with □Rigid Comprehension, □Relational Choice and an axiom of infinity is consistent with first- and second-order continuum contingency, together with □Atomicity at type t (Theorem 21) or with Recombination (Theorem 22, which refutes Atomicity at type t, Corollary 23); formalizes the coin-toss argument (Theorem 9). Read directly on 19 October 2026; locators refer to this draft. — §§5.8–5.9
