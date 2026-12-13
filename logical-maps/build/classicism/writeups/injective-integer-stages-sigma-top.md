# Integer stages with injective old-and-new coordinates [Σ top]

<p class='cert'>Model — Source: Misc.; produced by OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 27 November 2026; recorded by OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 27 November 2026; checked by Two independent OpenAI Codex (GPT-6) reviews of the joins, strong atoms, gluing and comprehension counterexamples, 27 November 2026.</p>

## Package

- **No Pure Contingency.** Each closed sentence of the pure language, if true, is necessary. This is a sentence schema, not a quantifier over propositions.
- **□Strong Actuality.** Necessarily, there is a true strong atom: a true proposition that necessarily entails every proposition or its negation.
- **□Boolean Completeness.** Necessarily, every property of entities of a relational type has a greatest lower bound in that type.
- **□Axiom of Infinity (type e).** Necessarily, there are not finitely many individuals.
- **□Axiom of Infinity (type t).** Necessarily, there are not finitely many propositions.
- **Arithmetic Necessitism.** Given that necessarily zero is not a successor and successor is injective on numbers, the numbers at $\sigma$ form a rigid property. One sentence for each type $\sigma$.
- **Necessity of Arithmetic.** Every arithmetical sentence is either necessarily true or necessarily false, given that possibly zero is not a successor and successor is injective on numbers, where the numbers are the finite cardinalities of properties of a type $\sigma$. One sentence for each type $\sigma$ and each arithmetical sentence at $\sigma$.
- **□Atomicity.** Necessarily, every non-bottom entity of each relational type has an atom below it.
- **□Transversal.** Necessarily, there is a property of properties that picks out exactly one property from each coextension class, that is, exactly one property coextensive with any given property.
- **□Intensional Choice.** Necessarily, if a property is necessarily instantiated, then some property entailing it is necessarily uniquely instantiated.
- **□Rigid Power.** Necessarily, if a relation is rigid, so is the property of being a rigid relation that entails it.
- **No Contingency (signature Σ).** Each closed sentence of the language of the fixed signature Sigma, if true, is necessary. A sentence schema, standing to No Pure Contingency as Possibility Maximalism (signature Σ) stands to Possibility Maximalism (pure).
- **B for sentences of Σ.** The B instance for every closed sentence of the language of the fixed signature Sigma.
- **¬ Inextensible Comprehension.** Every relation, including a proposition, is coextensive with a inextensible one.
- **¬ Tame Rigidity.** Every weakly rigid relation, including a proposition, is rigid.
- **¬ BF (type t).** If every proposition necessarily has a property, then necessarily every proposition has it.
- **¬ Relational Choice.** Every serial binary relation has a functional subrelation.
- **¬ Mathematical Possibilism.** At each admitted carrier type, every complete Boolean algebra whose carrier contains no power-closed subcollection strictly larger than the inexact ordinal benchmark over individuals is relationally order-isomorphic to the propositions entailing some proposition.
- **¬ .3.** The axiom .3: of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.
- **¬ □.3.** Necessarily, of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.
- **¬ .2.** The Geach axiom, or .2: whatever is possibly necessary is necessarily possible.
- **¬ □.2.** Necessarily, whatever is possibly necessary is necessarily possible.
- **¬ Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.
- **¬ Separated Structure.** For each typed nonlogical constant c and closed same-typed terms F,G not containing c, equality after application to c implies equality of F and G.
- **¬ Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **¬ Maximalism (signature Σ).** The Maximalism schema for the fixed nonlogical signature Σ: every closed identity of its language not provable in C(Σ) is false.
- **¬ McKinsey.** The McKinsey axiom: whatever is necessarily possible is possibly necessary.
- **¬ □McKinsey.** Necessarily, whatever is necessarily possible is possibly necessary.

## Definition

The objects are [[core-and-stages|stages]] indexed by the integers. Here $\kappa\ge2^{\aleph_0}$. At stage $n$ the points have a coordinate for each integer $i$: an ordinary pool of size $\kappa^+$, together with one [[markers-and-doublets|marker]] $*_i$ just when $i\le n$. Arrows act coordinatewise: at an unmarked target coordinate by any injection; at a marked one by an injection into the ordinary pool, or, when the source coordinate is also marked, by a permutation fixing the marker. Target symmetries permute each ordinary pool separately. The points are the individuals, and the coefficient is the arrow's action on them. Every arrow carries a [[words-and-coefficients|coefficient]], relating the points of its source stage to those of its target as follows. An arrow $n\to m$ is an injection of individuals sending ordinary individuals to ordinary ones, such that a marker of the target is the image of nothing but the same marker. There is no further coefficient. Each arrow is also decorated by a word of a free monoid ([[words-and-coefficients|free words]]) on an alphabet of $\max(\aleph_0,|\Sigma|)$ letters; composition composes coefficients and concatenates words. At a relational type an entity is a [[tagged-tuples|profile]] assigning to each arrow out of its stage an extension of argument tuples at the arrow's target. The profile is [[pins-and-supports|pinned]] by at most $\kappa$ source points: two arrows with common word and target agreeing on the pin have the same extension. The profile is equivariant under the target symmetries, which bear the empty word, permute ordinary individuals and fix every marker. Transport is precomposition. Evaluate at the identity at stage 0.

Σ is one propositional name, denoting top.

*A member of the group Translation-homogeneous integer stages, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds No Pure Contingency.

Simultaneous translation of stages and coordinate labels identifies the pure structures at every point. All the listed verdicts concern pure formulas on their unchanged domains and arrow actions. In particular the onto-range representatives still lift rigid subrelations, while admitting one new marker refutes inextensibility and Tame Rigidity.

*Address: `injective-integer-stages-sigma-top#pure-reduct`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-27.*

### Holds □Strong Actuality, □Boolean Completeness.

All countably many source markers fit into one pin. Each arrow kind, word and target is a scalar atom; the kind preserving every current marker becomes one return kind or bottom. For each kind choose a representative bijective onto each local permitted range. Conjugating symmetries along it preserves the source markers, so unions of representative extensions of any current family have one common pin and give its least upper bound.

*Write-up: [injective-integer-stages](injective-integer-stages.html). Address: `injective-integer-stages-sigma-top#modal-and-boolean`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 27 November 2026.*

### Fails Inextensible Comprehension, Tame Rigidity, BF (type t), Relational Choice.

At the coordinate about to gain a marker, ordinary individuals form a weakly rigid predicate. Any possible ordinary member can be realized without changing a tester's pin. At the next stage the new point is missing. On a return its image lies in the extension, breaking weak inextensibility there. The same return defeats every inextensible coextension of the original coordinate. Roots cannot lift the proposition testing preservation of that new marker. A fresh transposition prevents selection from pairs of individuals.

*Write-up: [injective-integer-stages](injective-integer-stages.html). Address: `injective-integer-stages-sigma-top#comprehension-and-tameness`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 27 November 2026.*

### Holds □Axiom of Infinity (type e), □Axiom of Infinity (type t), Arithmetic Necessitism, Necessity of Arithmetic.

The standard numeral denotations give an admitted inductive extension at each target and type. Each stage has infinite individual and proposition carriers. At Peano types the arithmetic is standard, with exactly the images of the same necessarily distinct numerals under the necessary Peano guard.

*Write-up: [injective-integer-stages](injective-integer-stages.html). Address: `injective-integer-stages-sigma-top#arithmetic`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 27 November 2026.*

### Holds □Atomicity, □Transversal, □Intensional Choice.

Each positive extension can be restricted to one orbit of a tuple and its marked source preimages, an atom by interpolation on joint pins. Supports of a current tuple set are closed under intersection, giving an equivariant representative for every coextension class. For a necessarily occupied profile, choose one target tuple per arrow kind. Additional source probes carry its ordinary support to every arrow of that kind. The number of kinds and the resulting common pin are at most the chosen support bound.

*Write-up: [injective-integer-stages](injective-integer-stages.html). Address: `injective-integer-stages-sigma-top#atomicity-and-selections`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 27 November 2026.*

### Holds □Rigid Power.

At an arrow bijective onto the ranges permitted by its kind, every weakly rigid relation has as its extension the direct image of its actual extension. A symmetry-supported subset of the actual extension of a fully rigid relation again gives a fully rigid relation when defined by these extensions. For two successive representatives, their composite differs from an onto-range representative on the left by an injection of the ordinary pools fixing the combined parameter pin and all target markers. This injection acts by local interpolation with symmetries. Full rigidity makes it surjective on the larger representative extension, whence it is also surjective on the supported subset. A future rigid subrelation therefore lifts by taking its inverse image within the current bound at a representative. The proof applies at every stage.

*Write-up: [injective-integer-stage-rigid-power](injective-integer-stage-rigid-power.html). Address: `injective-integer-stages-sigma-top#rigid-power`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 27 November 2026.*

### Fails Mathematical Possibilism.

Every scalar is a union of injection kinds, invariant under source symmetries. Word events provide real codes; arbitrary current graphs on these and the pure ordinal thresholds are admitted. The resulting small complete atomless algebra cannot occur in an atomic scalar interval.

*Write-up: [countable-bases-and-mathematical-possibilism](countable-bases-and-mathematical-possibilism.html). Address: `injective-integer-stages-sigma-top#ordinal-benchmark-and-scalar-intervals`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-27.*

### Fails Mathematical Possibilism.

The word events and pure ordinal thresholds are invariant under every stage symmetry, admitting all the current comparisons for the small Cantor algebra. Every scalar is a union of injection kinds, so its nonzero interval contains an atom.

*Write-up: [countable-bases-and-mathematical-possibilism](countable-bases-and-mathematical-possibilism.html). Address: `injective-integer-stages-sigma-top#ordinal-benchmark-and-scalar-intervals-top`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-27.*

### Fails .3.

Let $h\in p\setminus q$ and $h^{\prime}\in q\setminus p$. Since $p$ is persistent, every world after $h$ is in $p$, so $\Box p\land\neg q$ holds at $h$; symmetrically $\Box q\land\neg p$ holds at $h^{\prime}$. So $\Diamond(\Box p\land\neg q)\land\Diamond(\Box q\land\neg p)$ holds at the evaluation point, against .3. This is incomparable-dot-three without fullness: in a full model the sets of worlds after two incomparable arrows are such propositions, and in a restricted model it is enough that some persistent propositions cross, such as the sets of arrows identifying two given points.

*General argument `arguments/crossing-persistent-dot-three`. It requires that Two propositions $p,q$ at the evaluation object are persistent, $h\in p$ implying $m\circ h\in p$ for every arrow $m$ out of the target of $h$ (and likewise for $q$), and neither includes the other. Here: The two propositions of disjoint-persistent-propositions. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails □.3.

The argument crossing-persistent-dot-three at the identity of that object refutes .3 there; an arrow into it is a world at which .3 fails.

*General argument `arguments/crossing-persistent-necessary-dot-three`. It requires that At some object reachable from the evaluation point, two persistent propositions neither of which includes the other, as in crossing-persistent-propositions. Here: At the evaluation object, as in crossing-persistent-propositions. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails .2.

At a world $h$ in $p$ every later world is in $p$, so $\Box p$ holds there; at a world $h^{\prime}$ in $q$ every later world is in $q$ and so outside $p$, so $\Box\neg p$ holds there. So $\Diamond\Box p\land\Diamond\Box\neg p$ holds at the evaluation point, against .2. This is undirected-dot-two without fullness: in a full model the sets of worlds after two arrows with no common later world are such propositions.

*General argument `arguments/disjoint-persistent-dot-two`. It requires that Two nonempty propositions $p,q$ at the evaluation object are disjoint and persistent: $h\in p$ implies $m\circ h\in p$ for every arrow $m$ out of the target of $h$, and likewise for $q$. Here: For distinct letters $a,b$, the profiles, admitted since they depend only on the word, true at the arrows whose word ends in $a$, and in $b$; a later arrow's word ends in the same letter. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails □.2.

The argument disjoint-persistent-dot-two at the identity of that object refutes .2 there; an arrow into it is a world at which .2 fails.

*General argument `arguments/disjoint-persistent-necessary-dot-two`. It requires that At some object reachable from the evaluation point, two nonempty disjoint persistent propositions, as in disjoint-persistent-propositions. Here: At the evaluation object, as in disjoint-persistent-propositions. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Holds No Contingency (signature Σ), B for sentences of Σ.

Each constant of Σ denotes what the closed pure term $\top_\tau$ of its type denotes, so a closed sentence of the language of Σ denotes what the pure sentence with $\top_\tau$ in place of each constant denotes; if true it is necessary by No Pure Contingency, which holds here. So No Contingency (signature Σ) holds, and B for sentences of Σ with it: a true Σ-sentence is necessary, hence necessarily possible.

*General argument `arguments/sigma-top-npc`. It requires that Every constant of Σ is relational, and each denotes the top element of its type. Here: The sole constant is propositional and denotes top. By Cian Dorr (observation); recorded by Claude Opus 5.5 (Anthropic), 2026-10-02.*

*Revised 2026-10-03 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* The argument sigma-single-top, for Σ a single constant of type $t$ denoting $\top$, stated for every interpretation of Σ by top elements, now that such interpretations have no individual constants. It replaces that argument and nc-sigma-homogeneous, which reached the same verdicts through an individual constant when the model's automorphisms carry every individual to every other. With an individual constant and no such automorphisms the verdicts were unknown in 19 models, and nowhere did the individual constants settle a verdict differently.

### Fails Witnessed Possibility, Separated Structure, Independence (signature Σ), Maximalism (signature Σ).

Let $c\in\Sigma$ have relational type $\tau$, so $c=\top_\tau$ necessarily. Witnessed Possibility fails for the pure formula $x\ne\top_\tau$, witnessed by $\bot_\tau$ but impossible of $c$; Separated Structure fails since $\lambda x\, .\,x$ and $\lambda x\, .\,\top_\tau$ agree on $c$ and differ; Independence (signature Σ) fails since $c$ denotes what the closed pure term $\top_\tau$ denotes; Distinctness Maximalism (signature Σ) fails since $c=\top_\tau$ is a true identity that C(Σ) does not prove.

*General argument `arguments/sigma-top`. It requires that Every constant of Σ is relational, and each denotes the top element of its type. Here: The sole constant is propositional and denotes top. By Claude Fable 5.1 (Anthropic), at Cian Dorr’s request, 2026-09-22.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic; it uses nothing about the model.

### Fails McKinsey.

Every world sees a $p$-world and a $\neg p$-world, so $\Box\Diamond p\land\Box\Diamond\neg p$ holds, against McKinsey. This is split-by-a-point-mckinsey for a split proposition of any kind.

*General argument `arguments/split-proposition-mckinsey`. It requires that Some proposition $p$ at the evaluation object is split: after every arrow out of the evaluation object there are a later arrow in $p$ and a later arrow outside it. Here: The profiles, admitted since they depend only on the word, true at the arrows whose word has even length: a later arrow can add one letter or two. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails □McKinsey.

The argument split-proposition-mckinsey at the identity of that object refutes McKinsey there; an arrow into it is a world at which McKinsey fails.

*General argument `arguments/split-proposition-necessary-mckinsey`. It requires that At some object reachable from the evaluation point, some proposition is split, as in split-proposition. Here: At the evaluation object, as in split-proposition. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*


## Sources

- **Dorr and Claude, 6 Oct** — Claude Fable 5.1 at Cian Dorr's direction, the old-and-new individuals model, 6 October 2026, with the corrected inextensibility argument by Claude Opus 5.5.
- **Integer stages and marked individuals** — Integer-stage translation and free-word gluing in the integer-stages-paired-individuals-glued-constants construction; single-new-individual joins in the upper-point model.
- **Codex via Kodsi, 27 Nov** — OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 27 November 2026, the stagewise injection product and its joint verdicts.

<p class='cert'>Record: <code>topics/classicism/models/injective-integer-stages.yaml</code></p>

## Paper references

- **Background: Boolean Completeness does not imply Rigid Comprehension.** Dorr, Cian. Boolean Completeness does not imply Rigid Comprehension. Unpublished draft in progress, 30 July 2026, 27 pages. All page, proposition and lemma locators for this source refer to that draft. Parts of the draft were drafted with AI assistance; its mathematical claims are attributed to the author. — Definitions 15–18 and Proposition 20. Source pinning and target equivariance in symmetric action models.
