# Integer stages of paired individuals with a top proposition name

<p class='cert'>Model — Source: Misc.; produced by OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 26 November 2026, reinterpretation of the source model; recorded by OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 26 November 2026; checked by Independent OpenAI Codex review of signature substitution, preservation of pure schemata and their side conditions, 26 November 2026.</p>

## Package

- **Modal Well-Ordering.** Every type, including e, has a relation that is necessarily a well-order of it.
- **□Atomlessness.** Necessarily, every possible proposition has a possible proposition strictly below it.
- **□Axiom of Infinity (type e).** Necessarily, there are not finitely many individuals.
- **□BF.** Necessarily, the Barcan Formula holds at every type. The predicate formulation closes the formula schema using lambda abstraction.
- **□Countable Boolean Completeness.** Necessarily, every countable property of entities of a relational type has a least upper bound in that type, with countability relative to a type $\sigma$ as in Countable Boolean Completeness; one instance for each $\sigma$.
- **No Pure Contingency.** Each closed sentence of the pure language, if true, is necessary. This is a sentence schema, not a quantifier over propositions.
- **No Contingency (signature Σ).** Each closed sentence of the language of the fixed signature Sigma, if true, is necessary. A sentence schema, standing to No Pure Contingency as Possibility Maximalism (signature Σ) stands to Possibility Maximalism (pure).
- **B for sentences of Σ.** The B instance for every closed sentence of the language of the fixed signature Sigma.
- **□Tame Rigidity.** Necessarily, every weakly rigid relation, including a proposition, is rigid.
- **□Rigid Power.** Necessarily, if a relation is rigid, so is the property of being a rigid relation that entails it.
- **□Weakly Rigid Power.** Necessarily, if a relation is weakly rigid, so is the property of being a weakly rigid relation that entails it.
- **¬ Boolean Completeness (type t).** Every property of propositions has a greatest lower bound.
- **¬ 5-necessities are two-hat necessary.** Whatever is 5-necessary is two-hat necessary.
- **¬ Weakly Inextensible Comprehension.** Every relation, including a proposition, is coextensive with a weakly inextensible one.
- **¬ Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.
- **¬ Separated Structure.** For each typed nonlogical constant c and closed same-typed terms F,G not containing c, equality after application to c implies equality of F and G.
- **¬ Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **¬ Maximalism (signature Σ).** The Maximalism schema for the fixed nonlogical signature Σ: every closed identity of its language not provable in C(Σ) is false.

## Definition

Start with [[integer-stages-paired-individuals-glued-constants]]. Take its pure reduct with the same arrow action, type domains and evaluation point. In the signature with one propositional constant $c$, interpret $c$ by $\top$ throughout. A pure formula has the same denotation on every parameter assignment as in the source model, by induction on terms. The consistency side conditions of the pure Maximalism and Possibility schemata use the same pure theory before and after this change.

*A member of the group Expansions and reinterpretations of pure reducts, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds Modal Well-Ordering, □Atomlessness, □Axiom of Infinity (type e), □BF, □Countable Boolean Completeness, No Pure Contingency. Fails Boolean Completeness (type t), 5-necessities are two-hat necessary.

Translated stages agree on pure sentences, and the return maps for the paired coordinate give the same separations of the intermediate necessities. The pure verdicts below are those of the source or consequences of its recorded verdicts over C. They transfer by the pure term induction in the group definition.

*Address: `integer-stages-paired-individuals-glued-constants-top#pure-reduct`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 26 November 2026, reinterpretation of the source model.*

### Fails Weakly Inextensible Comprehension.

Give one proposition per ordinary pair a different nonempty-word profile and make its empty-word test ask whether the coefficient fixes the selected seat of that pair. A predicate representing this whole current family repeats its extension at an endomorphism collapsing a pair off its pin. The tester deleting that pair's proposition on empty-word endomorphisms moving its seat still necessarily accepts every old family member, by the distinct word profiles and the selected seat's truth bit. It misses the repeated member, so no such predicate is weakly inextensible.

*Write-up: [weak-inextensibility-at-the-paired-stages](weak-inextensibility-at-the-paired-stages.html). General argument `arguments/no-weakly-inextensible-coextension`. It requires that The pure action model, including its admitted profiles at every type, is isomorphic to one of [[integer-stages-paired-individuals-glued-constants]], [[fixed-or-collapsed-pairs]] or [[paired-stages-with-zero-arrows]]. Ordinary arrows have free words and their extensions have countable pins in the paired coordinates. In the zero-arrow construction those coordinates are external, the individual domain is a singleton and the zero extensions are unrestricted. Here: The top interpretation preserves the pure action and all its type domains from [[integer-stages-paired-individuals-glued-constants]]. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-27.*

### Holds No Contingency (signature Σ), B for sentences of Σ.

Each constant of Σ denotes what the closed pure term $\top_\tau$ of its type denotes, so a closed sentence of the language of Σ denotes what the pure sentence with $\top_\tau$ in place of each constant denotes; if true it is necessary by No Pure Contingency, which holds here. So No Contingency (signature Σ) holds, and B for sentences of Σ with it: a true Σ-sentence is necessary, hence necessarily possible.

*General argument `arguments/sigma-top-npc`. It requires that Every constant of Σ is relational, and each denotes the top element of its type. Here: The sole constant is propositional and denotes top. By Cian Dorr (observation); recorded by Claude Opus 5.5 (Anthropic), 2026-10-02.*

*Revised 2026-10-03 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* The argument sigma-single-top, for Σ a single constant of type $t$ denoting $\top$, stated for every interpretation of Σ by top elements, now that such interpretations have no individual constants. It replaces that argument and nc-sigma-homogeneous, which reached the same verdicts through an individual constant when the model's automorphisms carry every individual to every other. With an individual constant and no such automorphisms the verdicts were unknown in 19 models, and nowhere did the individual constants settle a verdict differently.

### Fails Witnessed Possibility, Separated Structure, Independence (signature Σ), Maximalism (signature Σ).

Let $c\in\Sigma$ have relational type $\tau$, so $c=\top_\tau$ necessarily. Witnessed Possibility fails for the pure formula $x\ne\top_\tau$, witnessed by $\bot_\tau$ but impossible of $c$; Separated Structure fails since $\lambda x\, .\,x$ and $\lambda x\, .\,\top_\tau$ agree on $c$ and differ; Independence (signature Σ) fails since $c$ denotes what the closed pure term $\top_\tau$ denotes; Distinctness Maximalism (signature Σ) fails since $c=\top_\tau$ is a true identity that C(Σ) does not prove.

*General argument `arguments/sigma-top`. It requires that Every constant of Σ is relational, and each denotes the top element of its type. Here: The sole constant is propositional and denotes top. By Claude Fable 5.1 (Anthropic), at Cian Dorr’s request, 2026-09-22.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic; it uses nothing about the model.

### Holds □Tame Rigidity.

A weakly rigid relation has the union of the images of its current members over arrows agreeing on any enlarged countable pin. Enlarge the source pin to include the source copies of intermediate ordinary pairs meeting the next tester's pin or the image of the enlarged source pin. Pairs required to stay fixed can now stay fixed through both factors. Fresh intermediate pairs implement the prescribed values on the remaining member support. Thus any tester necessarily covering an intermediate extension also covers every later extension. Zeros, when present, have exact current images by their isolated addresses.

*Write-up: [tame-rigidity-at-the-paired-stages](tame-rigidity-at-the-paired-stages.html). General argument `arguments/tame-rigidity-by-countable-factorization`. It requires that The pure action model, including its admitted profiles at every type, is isomorphic to one of [[integer-stages-paired-individuals-glued-constants]], [[fixed-or-collapsed-pairs]] or [[paired-stages-with-zero-arrows]]. Ordinary arrows have free words and their extensions have countable pins in the paired coordinates. In the zero-arrow construction those coordinates are external, the individual domain is a singleton and the zero extensions are unrestricted. Here: The top interpretation preserves the pure action and all its type domains from [[integer-stages-paired-individuals-glued-constants]]. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-27.*

### Holds □Rigid Power, □Weakly Rigid Power.

Match an ordinary arrow on a common pin of the bound and tester by a map split on every target block. Pull a future rigid subrelation back through this map and saturate its preimage over an enlarged source pin. The resulting rigid subrelation has the required whole image. Zero arrows, when present, already give exact images, and absorb the endomorphisms used in the saturation. Necessary Tame Rigidity identifies the two power properties at every stage.

*Write-up: [rigid-powers-at-the-unrestricted-paired-stages](rigid-powers-at-the-unrestricted-paired-stages.html). General argument `arguments/both-powers-by-split-block-maps`. It requires that The pure action model, including its admitted profiles at every type, is isomorphic to one of [[integer-stages-paired-individuals-glued-constants]], [[fixed-or-collapsed-pairs]] or [[paired-stages-with-zero-arrows]]. Ordinary arrows have free words and their extensions have countable pins in the paired coordinates. In the zero-arrow construction those coordinates are external, the individual domain is a singleton and the zero extensions are unrestricted. Here: The top interpretation preserves the pure action and all its type domains from [[integer-stages-paired-individuals-glued-constants]]. It requires that Between every two paired stages, all coordinate-preserving block-respecting maps of their paired coordinates are admitted as ordinary coefficients. In particular an ordinary pair may be sent bijectively to a different ordinary pair in its coordinate. Here: The ordinary coefficients are exactly those of [[integer-stages-paired-individuals-glued-constants]] under the change of names. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-27.*


## Sources

- **Integer stages of paired individuals** — Underlying construction and pure verdicts in [[integer-stages-paired-individuals-glued-constants]]. OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 26 November 2026.
- **Signature substitution** — Signature substitution uses Cian Dorr’s sigma-top-npc argument.

<p class='cert'>Record: <code>topics/classicism/models/integer-stages-paired-individuals-glued-constants-top.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §2.5, pp. 37–39, pure and signature schemata.
