# Fixed or collapsed pairs: glued proposition name [Σ top]

<p class='cert'>Model — Source: Misc.; produced by OpenAI Codex (GPT-6), prompted by Daniel Kodsi; recorded by OpenAI Codex (GPT-6), prompted by Daniel Kodsi; checked by Independently reviewed by a second OpenAI Codex (GPT-6) agent prompted by Daniel Kodsi..</p>

## Package

- **No Pure Contingency.** Each closed sentence of the pure language, if true, is necessary. This is a sentence schema, not a quantifier over propositions.
- **□Truths are 5-necessary.** Necessarily, every truth is 5-necessary: necessary under every S5 operator. In C this is the identity $\Box_5=\lambda p\, .\,p$.
- **□Countable Boolean Completeness.** Necessarily, every countable property of entities of a relational type has a least upper bound in that type, with countability relative to a type $\sigma$ as in Countable Boolean Completeness; one instance for each $\sigma$.
- **Modal Well-Ordering.** Every type, including e, has a relation that is necessarily a well-order of it.
- **□Axiom of Infinity (type e).** Necessarily, there are not finitely many individuals.
- **□Atomlessness.** Necessarily, every possible proposition has a possible proposition strictly below it.
- **□BF.** Necessarily, the Barcan Formula holds at every type. The predicate formulation closes the formula schema using lambda abstraction.
- **No Contingency (signature Σ).** Each closed sentence of the language of the fixed signature Sigma, if true, is necessary. A sentence schema, standing to No Pure Contingency as Possibility Maximalism (signature Σ) stands to Possibility Maximalism (pure).
- **B for sentences of Σ.** The B instance for every closed sentence of the language of the fixed signature Sigma.
- **□Tame Rigidity.** Necessarily, every weakly rigid relation, including a proposition, is rigid.
- **¬ Boolean Completeness (type t).** Every property of propositions has a greatest lower bound.
- **¬ 5-necessities are two-hat necessary.** Whatever is 5-necessary is two-hat necessary.
- **¬ Two-hat necessities are ND-necessary.** Whatever is two-hat necessary is ND-necessary: the distinctness-preserving modality agrees with its hat.
- **¬ .3.** The axiom .3: of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.
- **¬ □.3.** Necessarily, of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.
- **¬ .2.** The Geach axiom, or .2: whatever is possibly necessary is necessarily possible.
- **¬ □.2.** Necessarily, whatever is possibly necessary is necessarily possible.
- **¬ Weakly Inextensible Comprehension.** Every relation, including a proposition, is coextensive with a weakly inextensible one.
- **¬ Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.
- **¬ Separated Structure.** For each typed nonlogical constant c and closed same-typed terms F,G not containing c, equality after application to c implies equality of F and G.
- **¬ Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **¬ Maximalism (signature Σ).** The Maximalism schema for the fixed nonlogical signature Σ: every closed identity of its language not provable in C(Σ) is false.
- **¬ McKinsey.** The McKinsey axiom: whatever is necessarily possible is possibly necessary.
- **¬ □McKinsey.** Necessarily, whatever is necessarily possible is possibly necessary.

## Definition

The objects are [[core-and-stages|stages]] indexed by the integers. At stage $n$ there is a labelled coordinate for every $i\in\mathbb Z$; each coordinate has $\aleph_1$ ordinary pairs ([[markers-and-doublets|doublets]]) of points and, just when $i\le n$, also a singleton block. The points are the individuals, and the coefficient is the arrow's action on them. Every arrow carries a [[words-and-coefficients|coefficient]], relating the points of its source stage to those of its target as follows. A coefficient fixes each ordinary pair pointwise or collapses it to one point, and sends a singleton to any point in its target coordinate. Each arrow is also decorated by a word of a free monoid ([[words-and-coefficients|free words]]) on an alphabet of $\max(\aleph_0,|\Sigma|)$ letters; composition composes coefficients and concatenates words. At a relational type an entity is a [[tagged-tuples|profile]] assigning to each arrow out of its stage an extension of argument tuples at the arrow's target. Among ordinary arrows with common target and word, the extension depends only on the images of a countable [[pins-and-supports|pin]] of source points, except as the coefficients above allow. No further condition is imposed on profiles. Transport is precomposition. Evaluate at the identity at stage 0.

Σ is one propositional name, denoting top.

*A member of the group Translation-homogeneous integer stages, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds No Pure Contingency.

The two singleton tests, the loop guard fixing a truth's pin with its partners, countable unions of pins, target-chosen well-orders, the fresh-pair splitting and the integer-stage Barcan lift of [[fixed-or- collapsed-pairs]] concern only the pure typed structure; translation of stages and coordinate labels gives pure homogeneity. The pure verdicts below are those of the source or consequences of its recorded verdicts over C. They transfer by the pure term induction in the group definition.

*Address: `fixed-or-collapsed-pairs-sigma-top#pure-reduct`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi; consolidated by Claude Opus 5.5, prompted by Cian Dorr, 1 December 2026, 2026-11-26.*

### Holds □Truths are 5-necessary.

The original two singleton tests still separate the adjacent operators. Their conjunction says the target is the present stage and is 5-necessary. A loop guard fixes the support of a given truth together with its partners. If the guard is ND-possible at an endomorphism, no tested pair collapsed, so each is fixed. Moving a tested singleton would force a return to collapse its image pair and fail the test fixing both mates. Thus the endomorphism fixes the pin and the truth holds there. Its conditional on the stage predicate is two-hat and hence 5-necessary. K now gives 5-necessity of each truth at every stage.

*Write-up: [fixed-or-collapsed-pairs](fixed-or-collapsed-pairs.html). Address: `fixed-or-collapsed-pairs-sigma-top#five-necessity-of-truth`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-26.*

### Holds □Countable Boolean Completeness, Modal Well-Ordering, □Axiom of Infinity (type e), □Atomlessness.

Actual extensions are unrestricted, countable unions preserve countable pins, and well-orders can be chosen by target. The individual domains are uncountable. A test of the image of one member of a pair outside the pin splits any nonzero proposition; alternative arrows may collapse that pair to either of two points.

*Write-up: [fixed-or-collapsed-pairs](fixed-or-collapsed-pairs.html). Address: `fixed-or-collapsed-pairs-sigma-top#countable-completeness`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-26.*

### Holds □BF. Fails Boolean Completeness (type t).

The integer-stage Barcan lift changes a tester's arrow only off its pin and can cover any countable target pin by collapsing fresh pairs to its members. The uncountable family without a join likewise needs only the freedom to collapse two distinct source pairs to prescribed targets.

*Write-up: [fixed-or-collapsed-pairs](fixed-or-collapsed-pairs.html). Address: `fixed-or-collapsed-pairs-sigma-top#ordinary-barcan`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-26.*

### Fails 5-necessities are two-hat necessary, Two-hat necessities are ND-necessary.

The proposition that coordinate 1 still lacks a singleton fails after the inclusion from stage 0 to 1. Every current truth is distinctness-preservingly possible there: return by sending the new singleton to a fresh pair outside the next test's pin, then collapse that pair back. For 5-necessity use the property of admitting a pin that omits that singleton at targets where it exists. Its universal quantification is exactly the stage proposition. Each current proposition satisfies the property two-hat necessarily, for an arrow undoable on its pin together with the partners at coordinate 1 cannot send that part of the pin onto a singleton. The Barcan formula for 5-necessity gives the claim.
The proposition that coordinate 0 has a singleton is two-hat necessary. A loop test can demand that the singleton be fixed; at a target lacking it, test both members of the pair containing its image, which a return to the singleton must collapse. Distinctness-preserving necessity fails: send the singleton to a fresh pair outside any given pin and collapse that pair on return. The composite fixes the given pin. Translation repeats both separations at every stage.
The same returns are available in each setting. Fix-or-collapse coefficients may send a singleton anywhere in its coordinate and collapse a pair. With truncations, tail maps moving the new singleton to a sufficiently late pair and collapsing the tail back are nonexpansive and fix the two countable pins on return. With zero arrows, give both stage propositions and the pin-omission tester full extensions on the zero arrows; an ordinary empty-word guard can only be recovered by ordinary composition, and the 5-Barcan theorem applies to the universal pin-omission tester as an equality of whole proposition entities. With equivariance the pin-omission property is equivariant, a possible return is required to be injective on the original pin and its partners, and the reverse test asks for distinct images of the singleton's replacement doublet.

*Write-up: [integer-stages-paired-individuals-glued-constants](integer-stages-paired-individuals-glued-constants.html). From the group *Translation-homogeneous integer stages*, shared argument `integer-stages#modal-separations`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi; merged from the members' texts by Claude Opus 5.5, prompted by Cian Dorr, 1 December 2026, 2026-11-26.*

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

### Fails Weakly Inextensible Comprehension.

Give one proposition per ordinary pair a different nonempty-word profile and make its empty-word test ask whether the coefficient fixes the selected seat of that pair. A predicate representing this whole current family repeats its extension at an endomorphism collapsing a pair off its pin. The tester deleting that pair's proposition on empty-word endomorphisms moving its seat still necessarily accepts every old family member, by the distinct word profiles and the selected seat's truth bit. It misses the repeated member, so no such predicate is weakly inextensible.

*Write-up: [weak-inextensibility-at-the-paired-stages](weak-inextensibility-at-the-paired-stages.html). General argument `arguments/no-weakly-inextensible-coextension`. It requires that The pure action model, including its admitted profiles at every type, is isomorphic to one of [[integer-stages-paired-individuals-glued-constants]], [[fixed-or-collapsed-pairs]] or [[paired-stages-with-zero-arrows]]. Ordinary arrows have free words and their extensions have countable pins in the paired coordinates. In the zero-arrow construction those coordinates are external, the individual domain is a singleton and the zero extensions are unrestricted. Here: Each ordinary pair is fixed pointwise or collapsed, and all profiles with a countable pin are admitted. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-27.*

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

### Holds □Tame Rigidity.

A weakly rigid relation has the union of the images of its current members over arrows agreeing on any enlarged countable pin. Enlarge the source pin to include the source copies of intermediate ordinary pairs meeting the next tester's pin or the image of the enlarged source pin. Pairs required to stay fixed can now stay fixed through both factors. Fresh intermediate pairs implement the prescribed values on the remaining member support. Thus any tester necessarily covering an intermediate extension also covers every later extension. Zeros, when present, have exact current images by their isolated addresses.

*Write-up: [tame-rigidity-at-the-paired-stages](tame-rigidity-at-the-paired-stages.html). General argument `arguments/tame-rigidity-by-countable-factorization`. It requires that The pure action model, including its admitted profiles at every type, is isomorphic to one of [[integer-stages-paired-individuals-glued-constants]], [[fixed-or-collapsed-pairs]] or [[paired-stages-with-zero-arrows]]. Ordinary arrows have free words and their extensions have countable pins in the paired coordinates. In the zero-arrow construction those coordinates are external, the individual domain is a singleton and the zero extensions are unrestricted. Here: Each ordinary pair is fixed pointwise or collapsed, and all profiles with a countable pin are admitted. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-27.*


## Sources

- **Kodsi and Codex, 26 Nov** — OpenAI Codex (GPT-6), prompted by Daniel Kodsi, fixed-or-collapsed pair restriction, 26 November 2026.
- **Dorr and Fable, 14 Oct** — Cian Dorr and Claude Fable 5.1 (Anthropic), paired-individuals necessity separation, 14 October 2026.
- **Symmetric integer stages** — Integer stages of paired individuals with glued constants, for the symmetric family and last-letter gluing.

<p class='cert'>Record: <code>topics/classicism/models/fixed-or-collapsed-pairs.yaml</code></p>

## Paper references

- **Background: The Bounds of Possibility.** Dorr, Cian, John Hawthorne, and Juhani Yli-Vakkuri (2021). The Bounds of Possibility. Oxford University Press. Appendix D, Narrower Modalities in Higher-Order S4, pp. 400–409; locators follow the OUP corrected proof dated 9 May 2024. Its background logic HS4 (a primitive S4 operator over higher-order logic) is read into C by interpreting the primitive box as $\lambda p\, .\,p=\top$, under which every theorem of HS4 is a theorem of C. — Appendix D, the hat operation and Barcan for 5-necessity.
