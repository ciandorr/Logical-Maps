# Finitely pinned root with substitution arrows with a top proposition name

<p class='cert'>Model — Source: Misc.; produced by OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 26 November 2026, reinterpretation of the source model; recorded by OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 26 November 2026; checked by Independent OpenAI Codex review of signature substitution, preservation of pure schemata and their side conditions, 26 November 2026.</p>

## Package

- **Atomlessness.** Atomlessness in the displayed closed propositional formulation.
- **BF.** The Barcan Formula at every type. The predicate formulation closes the formula schema using lambda abstraction.
- **5-necessities are two-hat necessary.** Whatever is 5-necessary is two-hat necessary.
- **Possibility+ (pure).** The strengthened Possibility Maximalism schema for pure C-consistent formulas whose only free variables are the displayed individual variables; include the empty tuple.
- **Transversal Choice.** Every equivalence relation, at any type including e, has a transversal, that is, a property with exactly one instance in each of its cells.
- **Two-hat necessities are ND-necessary.** Whatever is two-hat necessary is ND-necessary: the distinctness-preserving modality agrees with its hat.
- **¬ Boolean Completeness (type t).** Every property of propositions has a greatest lower bound.
- **¬ Truths are ND-necessary.** Every truth is ND-necessary, that is, necessary under the distinctness-preserving modality.
- **¬ Vicinity.** There is a true proposition that entails the possibility of each true proposition.
- **¬ Weakly Inextensible Comprehension.** Every relation, including a proposition, is coextensive with a weakly inextensible one.
- **¬ Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.
- **¬ Separated Structure.** For each typed nonlogical constant c and closed same-typed terms F,G not containing c, equality after application to c implies equality of F and G.
- **¬ Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **¬ Maximalism (signature Σ).** The Maximalism schema for the fixed nonlogical signature Σ: every closed identity of its language not provable in C(Σ) is false.

## Definition

Start with [[coalesced-pinned-substitutions-root]]. Take its pure reduct with the same arrow action, type domains and evaluation point. In the signature with one propositional constant $c$, interpret $c$ by $\top$ throughout. A pure formula has the same denotation on every parameter assignment as in the source model, by induction on terms. The consistency side conditions of the pure Maximalism and Possibility schemata use the same pure theory before and after this change.

*A member of the group Expansions and reinterpretations of pure reducts, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds Atomlessness, BF, 5-necessities are two-hat necessary, Possibility+ (pure), Transversal Choice, Two-hat necessities are ND-necessary. Fails Boolean Completeness (type t), Truths are ND-necessary, Vicinity, Weakly Inextensible Comprehension.

The interpretation and substitution arrows, supports and component interpretations all remain part of the underlying action. Its pure Possibility statements still use the same pure benchmark theory. The pure verdicts below are those of the source or consequences of its recorded verdicts over C. They transfer by the pure term induction in the group definition.

*Address: `coalesced-pinned-substitutions-root-top#pure-reduct`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 26 November 2026, reinterpretation of the source model.*

### Fails Witnessed Possibility, Separated Structure, Independence (signature Σ), Maximalism (signature Σ).

Let $c\in\Sigma$ have relational type $\tau$, so $c=\top_\tau$ necessarily. Witnessed Possibility fails for the pure formula $x\ne\top_\tau$, witnessed by $\bot_\tau$ but impossible of $c$; Separated Structure fails since $\lambda x\, .\,x$ and $\lambda x\, .\,\top_\tau$ agree on $c$ and differ; Independence (signature Σ) fails since $c$ denotes what the closed pure term $\top_\tau$ denotes; Distinctness Maximalism (signature Σ) fails since $c=\top_\tau$ is a true identity that C(Σ) does not prove.

*General argument `arguments/sigma-top`. It requires that Every constant of Σ is relational, and each denotes the top element of its type. Here: The sole constant is propositional and denotes top. By Claude Fable 5.1 (Anthropic), at Cian Dorr’s request, 2026-09-22.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic; it uses nothing about the model.


## Sources

- **Finitely pinned root with substitution arrows** — Underlying construction and pure verdicts in [[coalesced-pinned-substitutions-root]]. Cian Dorr, 19 October 2026 (the construction, a variant of coalesced-pinned-interpretations-root with substitutions of constants as further root arrows), with Claude Opus 5.5 (Anthropic), who wrote the verification.
- **Signature substitution** — Signature substitution uses Cian Dorr’s sigma-top-npc argument.

<p class='cert'>Record: <code>topics/classicism/models/coalesced-pinned-substitutions-root-top.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §2.5, pp. 37–39, pure and signature schemata.
