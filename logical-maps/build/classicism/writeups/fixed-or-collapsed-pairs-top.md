# Fixed or collapsed pairs with a top proposition name

<p class='cert'>Model — Source: Misc.; produced by OpenAI Codex (GPT-6), prompted by Daniel Kodsi; recorded by OpenAI Codex (GPT-6), prompted by Daniel Kodsi; checked by Independently reviewed by a second OpenAI Codex (GPT-6) agent prompted by Daniel Kodsi..</p>

## Package

- **□Truths are 5-necessary.** Necessarily, every truth is 5-necessary: necessary under every S5 operator. In C this is the identity $\Box_5=\lambda p\, .\,p$.
- **□Countable Boolean Completeness.** Necessarily, every countable property of entities of a relational type has a least upper bound in that type, with countability relative to a type $\sigma$ as in Countable Boolean Completeness; one instance for each $\sigma$.
- **Modal Well-Ordering.** Every type, including e, has a relation that is necessarily a well-order of it.
- **□Axiom of Infinity (type e).** Necessarily, there are not finitely many individuals.
- **□Atomlessness.** Necessarily, every possible proposition has a possible proposition strictly below it.
- **□BF.** Necessarily, the Barcan Formula holds at every type. The predicate formulation closes the formula schema using lambda abstraction.
- **No Pure Contingency.** Each closed sentence of the pure language, if true, is necessary. This is a sentence schema, not a quantifier over propositions.
- **No Contingency (signature Σ).** Each closed sentence of the language of the fixed signature Sigma, if true, is necessary. A sentence schema, standing to No Pure Contingency as Possibility Maximalism (signature Σ) stands to Possibility Maximalism (pure).
- **B for sentences of Σ.** The B instance for every closed sentence of the language of the fixed signature Sigma.
- **□Tame Rigidity.** Necessarily, every weakly rigid relation, including a proposition, is rigid.
- **¬ 5-necessities are two-hat necessary.** Whatever is 5-necessary is two-hat necessary.
- **¬ Two-hat necessities are ND-necessary.** Whatever is two-hat necessary is ND-necessary: the distinctness-preserving modality agrees with its hat.
- **¬ Boolean Completeness (type t).** Every property of propositions has a greatest lower bound.
- **¬ Weakly Inextensible Comprehension.** Every relation, including a proposition, is coextensive with a weakly inextensible one.
- **¬ Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.
- **¬ Separated Structure.** For each typed nonlogical constant c and closed same-typed terms F,G not containing c, equality after application to c implies equality of F and G.
- **¬ Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **¬ Maximalism (signature Σ).** The Maximalism schema for the fixed nonlogical signature Σ: every closed identity of its language not provable in C(Σ) is false.

## Definition

Start with [[fixed-or-collapsed-pairs]]. Take its pure reduct with the same arrow action, type domains and evaluation point. In the signature with one propositional constant $c$, interpret $c$ by $\top$ throughout. A pure formula has the same denotation on every parameter assignment as in the source model, by induction on terms. The consistency side conditions of the pure Maximalism and Possibility schemata use the same pure theory before and after this change.

*A member of the group Expansions and reinterpretations of pure reducts, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds □Truths are 5-necessary, □Countable Boolean Completeness, Modal Well-Ordering, □Axiom of Infinity (type e), □Atomlessness, □BF, No Pure Contingency. Fails 5-necessities are two-hat necessary, Two-hat necessities are ND-necessary, Boolean Completeness (type t).

The two singleton tests, the loop guard fixing a truth's pin with its partners, countable unions of pins, target-chosen well-orders, the fresh-pair splitting and the integer-stage Barcan lift of [[fixed-or-collapsed-pairs]] concern only the pure typed structure; translation of stages and coordinate labels gives pure homogeneity. The pure verdicts below are those of the source or consequences of its recorded verdicts over C. They transfer by the pure term induction in the group definition.

*Address: `fixed-or-collapsed-pairs-top#pure-reduct`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi; consolidated by Claude Opus 5.5, prompted by Cian Dorr, 1 December 2026, 2026-11-26.*

### Fails Weakly Inextensible Comprehension.

Give one proposition per ordinary pair a different nonempty-word profile and make its empty-word test ask whether the coefficient fixes the selected seat of that pair. A predicate representing this whole current family repeats its extension at an endomorphism collapsing a pair off its pin. The tester deleting that pair's proposition on empty-word endomorphisms moving its seat still necessarily accepts every old family member, by the distinct word profiles and the selected seat's truth bit. It misses the repeated member, so no such predicate is weakly inextensible.

*Write-up: [weak-inextensibility-at-the-paired-stages](weak-inextensibility-at-the-paired-stages.html). General argument `arguments/no-weakly-inextensible-coextension`. It requires that The pure action model, including its admitted profiles at every type, is isomorphic to one of [[integer-stages-paired-individuals-glued-constants]], [[fixed-or-collapsed-pairs]] or [[paired-stages-with-zero-arrows]]. Ordinary arrows have free words and their extensions have countable pins in the paired coordinates. In the zero-arrow construction those coordinates are external, the individual domain is a singleton and the zero extensions are unrestricted. Here: The top interpretation preserves the pure action and all its type domains from [[fixed-or-collapsed-pairs]]. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-27.*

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

*Write-up: [tame-rigidity-at-the-paired-stages](tame-rigidity-at-the-paired-stages.html). General argument `arguments/tame-rigidity-by-countable-factorization`. It requires that The pure action model, including its admitted profiles at every type, is isomorphic to one of [[integer-stages-paired-individuals-glued-constants]], [[fixed-or-collapsed-pairs]] or [[paired-stages-with-zero-arrows]]. Ordinary arrows have free words and their extensions have countable pins in the paired coordinates. In the zero-arrow construction those coordinates are external, the individual domain is a singleton and the zero extensions are unrestricted. Here: The top interpretation preserves the pure action and all its type domains from [[fixed-or-collapsed-pairs]]. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-27.*


## Sources

- **Kodsi and Codex, 26 Nov** — OpenAI Codex (GPT-6), prompted by Daniel Kodsi, fixed-or-collapsed pair restriction, 26 November 2026.
- **Dorr and Fable, 14 Oct** — Cian Dorr and Claude Fable 5.1 (Anthropic), paired-individuals necessity separation, 14 October 2026.
- **Symmetric integer stages** — Integer stages of paired individuals with glued constants, for the symmetric family and last-letter gluing.

<p class='cert'>Record: <code>topics/classicism/models/fixed-or-collapsed-pairs-top.yaml</code></p>

## Paper references

- **Background: The Bounds of Possibility.** Dorr, Cian, John Hawthorne, and Juhani Yli-Vakkuri (2021). The Bounds of Possibility. Oxford University Press. Appendix D, Narrower Modalities in Higher-Order S4, pp. 400–409; locators follow the OUP corrected proof dated 9 May 2024. Its background logic HS4 (a primitive S4 operator over higher-order logic) is read into C by interpreting the primitive box as $\lambda p\, .\,p=\top$, under which every theorem of HS4 is a theorem of C. — Appendix D, the hat operation and Barcan for 5-necessity.
