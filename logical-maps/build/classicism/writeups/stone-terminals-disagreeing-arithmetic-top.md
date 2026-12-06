# Stone terminals with disagreement on arithmetic and CH with a top proposition name

<p class='cert'>Model — Source: Misc.; produced by OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 26 November 2026, reinterpretation of the source model; recorded by OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 26 November 2026; checked by Independent OpenAI Codex review of signature substitution, preservation of pure schemata and their side conditions, 26 November 2026.</p>

## Package

- **Mathematical Possibilism.** At each admitted carrier type, every complete Boolean algebra whose carrier contains no power-closed subcollection strictly larger than the inexact ordinal benchmark over individuals is relationally order-isomorphic to the propositions entailing some proposition.
- **Modal Well-Ordering.** Every type, including e, has a relation that is necessarily a well-order of it.
- **□Axiom of Infinity (type e).** Necessarily, there are not finitely many individuals.
- **□Boolean Completeness (type t).** Necessarily, every property of propositions has a greatest lower bound.
- **□Strong Actuality.** Necessarily, there is a true strong atom: a true proposition that necessarily entails every proposition or its negation.
- **□Truths are ND-necessary.** Necessarily, every truth is ND-necessary. In C this is the identity $\Box_{\ne}=\lambda p\, .\,p$.
- **□Weakly Rigid Weak Rigidity.** Necessarily, being weakly rigid is a weakly rigid property of relations, including propositions.
- **¬ Atomicity (type t).** Every non-bottom proposition has an atom below it.
- **¬ □Potential Infinity (type t).** Necessarily, for every natural number there could be at least that many propositions.
- **¬ Necessity of Arithmetic.** Every arithmetical sentence is either necessarily true or necessarily false, given that possibly zero is not a successor and successor is injective on numbers, where the numbers are the finite cardinalities of properties of a type $\sigma$. One sentence for each type $\sigma$ and each arithmetical sentence at $\sigma$.
- **¬ Non-contingency of the Continuum Hypothesis.** Either necessarily every real number structure satisfies the continuum hypothesis, or necessarily every real number structure falsifies it: that every subproperty of the continuum either injects into the natural numbers or is in bijection with the continuum. One sentence for each type $\sigma$.
- **¬ Weakly Rigid Power.** If a relation is weakly rigid, so is the property of being a weakly rigid relation that entails it.
- **¬ Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.
- **¬ Separated Structure.** For each typed nonlogical constant c and closed same-typed terms F,G not containing c, equality after application to c implies equality of F and G.
- **¬ Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **¬ Maximalism (signature Σ).** The Maximalism schema for the fixed nonlogical signature Σ: every closed identity of its language not provable in C(Σ) is false.

## Definition

Start with [[stone-terminals-disagreeing-arithmetic]]. Take its pure reduct with the same arrow action, type domains and evaluation point. In the signature with one propositional constant $c$, interpret $c$ by $\top$ throughout. A pure formula has the same denotation on every parameter assignment as in the source model, by induction on terms. The consistency side conditions of the pure Maximalism and Possibility schemata use the same pure theory before and after this change.

*A member of the group Expansions and reinterpretations of pure reducts, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds Mathematical Possibilism, Modal Well-Ordering, □Axiom of Infinity (type e), □Boolean Completeness (type t), □Strong Actuality, □Truths are ND-necessary, □Weakly Rigid Weak Rigidity. Fails Atomicity (type t), □Potential Infinity (type t), Necessity of Arithmetic, Non-contingency of the Continuum Hypothesis, Weakly Rigid Power.

The root sees the same ordinary and nonstandard components whose internal arithmetic and continuums disagree. The pure verdicts below are those of the source or consequences of its recorded verdicts over C. They transfer by the pure term induction in the group definition.

*Address: `stone-terminals-disagreeing-arithmetic-top#pure-reduct`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 26 November 2026, reinterpretation of the source model.*

### Fails Witnessed Possibility, Separated Structure, Independence (signature Σ), Maximalism (signature Σ).

Let $c\in\Sigma$ have relational type $\tau$, so $c=\top_\tau$ necessarily. Witnessed Possibility fails for the pure formula $x\ne\top_\tau$, witnessed by $\bot_\tau$ but impossible of $c$; Separated Structure fails since $\lambda x\, .\,x$ and $\lambda x\, .\,\top_\tau$ agree on $c$ and differ; Independence (signature Σ) fails since $c$ denotes what the closed pure term $\top_\tau$ denotes; Distinctness Maximalism (signature Σ) fails since $c=\top_\tau$ is a true identity that C(Σ) does not prove.

*General argument `arguments/sigma-top`. It requires that Every constant of Σ is relational, and each denotes the top element of its type. Here: The sole constant is propositional and denotes top. By Claude Fable 5.1 (Anthropic), at Cian Dorr’s request, 2026-09-22.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic; it uses nothing about the model.


## Sources

- **Stone terminals with disagreement on arithmetic and CH** — Underlying construction and pure verdicts in [[stone-terminals-disagreeing-arithmetic]]. OpenAI Codex (GPT-6), prompted by Daniel Kodsi.
- **Signature substitution** — Signature substitution uses Cian Dorr’s sigma-top-npc argument.

<p class='cert'>Record: <code>topics/classicism/models/stone-terminals-disagreeing-arithmetic-top.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §2.5, pp. 37–39, pure and signature schemata.
