# Pure models with two independent disjoint propositions [Symmetric ideally-full model: all surjections of N (Base 1)]

<p class='cert'>Model — Source: Misc.; produced by OpenAI Codex (GPT-6), prompted by Daniel Kodsi; recorded by OpenAI Codex (GPT-6), prompted by Daniel Kodsi.</p>

## Package

- **Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **□Atomlessness.** Necessarily, every possible proposition has a possible proposition strictly below it.
- **□Inextensible Comprehension.** Necessarily, every relation, including a proposition, is coextensive with an inextensible one.
- **□Truths are ND-necessary.** Necessarily, every truth is ND-necessary. In C this is the identity $\Box_{\ne}=\lambda p\, .\,p$.
- **No Pure Contingency.** Each closed sentence of the pure language, if true, is necessary. This is a sentence schema, not a quantifier over propositions.
- **¬ Modal Freedom (signature Σ).** For pure formulas P and Q with free variables among the disjoint tuples x and y, and distinct constants c and d of matching types, if P is possible at c and Q is possible at d then P and Q are jointly possible there.
- **¬ No Contingency (signature Σ).** Each closed sentence of the language of the fixed signature Sigma, if true, is necessary. A sentence schema, standing to No Pure Contingency as Possibility Maximalism (signature Σ) stands to Possibility Maximalism (pure).
- **¬ Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.

## Definition

Take the pure reduct of [[symmetric-all-surjections]], whose propositional domain satisfies [[infinity-t]]. Adjoin two propositional constants. Take a model of the complete pure theory, the Independence schema for these two names, and the assertions that they are nonzero and disjoint.

*A member of the group Expansions and reinterpretations of pure reducts, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds Independence (signature Σ). Fails Modal Freedom (signature Σ), No Contingency (signature Σ), Witnessed Possibility.

With $k$ disjoint nonzero propositions, each forbidden equation for one name in terms of the other rules out at most $k$ ordered choices. A sufficiently large finite family avoids every equation in a finite list. Compactness gives two independent nonzero disjoint names. Their joint truth is impossible although both are possible; the actual pair $(\top,\top)$ witnesses that the conjunction can be true of a pair.

*Write-up: [independent-numeral-predicates](independent-numeral-predicates.html). From the group *Expansions and reinterpretations of pure reducts*, shared argument `expansions-of-pure-reducts#finite-avoidance`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-27.*

### Holds □Atomlessness, □Inextensible Comprehension, □Truths are ND-necessary, No Pure Contingency.

These pure verdicts hold at the designated point of [[symmetric-all-surjections]] and are preserved by its complete pure theory.

*Write-up: [independent-numeral-predicates](independent-numeral-predicates.html). From the group *Expansions and reinterpretations of pure reducts*, shared argument `expansions-of-pure-reducts#pure-theory-symmetric-all-surjections`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-27.*


## Sources

- **Codex via Kodsi 27 Nov** — OpenAI Codex (GPT-6), prompted by Daniel Kodsi, the disjoint proposition construction, 27 November 2026.
- **Classicism map model records** — The original models and their selected settings are identified in each variant.

<p class='cert'>Record: <code>topics/classicism/models/independent-disjoint-propositions.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §2.5, pp. 37–39, signature schemata.
