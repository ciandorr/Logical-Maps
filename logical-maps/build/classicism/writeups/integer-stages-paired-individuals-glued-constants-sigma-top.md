# Integer stages of paired individuals with glued constants [Σ top]

<p class='cert'>Model — Source: Misc.; produced by OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 26 November 2026; recorded by OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 26 November 2026; checked by Independently reviewed by two further OpenAI Codex (GPT-6) agents, prompted by Daniel Kodsi, 26 November 2026.</p>

## Package

- **No Pure Contingency.** Each closed sentence of the pure language, if true, is necessary. This is a sentence schema, not a quantifier over propositions.
- **□BF.** Necessarily, the Barcan Formula holds at every type. The predicate formulation closes the formula schema using lambda abstraction.
- **□Countable Boolean Completeness.** Necessarily, every countable property of entities of a relational type has a least upper bound in that type, with countability relative to a type $\sigma$ as in Countable Boolean Completeness; one instance for each $\sigma$.
- **Modal Well-Ordering.** Every type, including e, has a relation that is necessarily a well-order of it.
- **□Atomlessness.** Necessarily, every possible proposition has a possible proposition strictly below it.
- **□Axiom of Infinity (type e).** Necessarily, there are not finitely many individuals.
- **□Axiom of Infinity (type t).** Necessarily, there are not finitely many propositions.
- **No Contingency (signature Σ).** Each closed sentence of the language of the fixed signature Sigma, if true, is necessary. A sentence schema, standing to No Pure Contingency as Possibility Maximalism (signature Σ) stands to Possibility Maximalism (pure).
- **B for sentences of Σ.** The B instance for every closed sentence of the language of the fixed signature Sigma.
- **□Tame Rigidity.** Necessarily, every weakly rigid relation, including a proposition, is rigid.
- **□Rigid Power.** Necessarily, if a relation is rigid, so is the property of being a rigid relation that entails it.
- **□Weakly Rigid Power.** Necessarily, if a relation is weakly rigid, so is the property of being a weakly rigid relation that entails it.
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

The objects are [[core-and-stages|stages]] indexed by the integers. At stage $n$ there is a labelled coordinate for every $i\in\mathbb Z$; each coordinate has $\aleph_1$ ordinary pairs ([[markers-and-doublets|doublets]]) of points and, just when $i\le n$, also a singleton block. The points are the individuals, and the coefficient is the arrow's action on them. Every arrow carries a [[words-and-coefficients|coefficient]], relating the points of its source stage to those of its target as follows. The coefficients are all coordinate-preserving maps sending each block into a block. Each arrow is also decorated by a word of a free monoid ([[words-and-coefficients|free words]]) on an alphabet of $\max(\aleph_0,|\Sigma|)$ letters; composition composes coefficients and concatenates words. At a relational type an entity is a [[tagged-tuples|profile]] assigning to each arrow out of its stage an extension of argument tuples at the arrow's target. Among ordinary arrows with common target and word, the extension depends only on the images of a countable [[pins-and-supports|pin]] of source points, except as the coefficients above allow. No further condition is imposed on profiles. Transport is precomposition. Evaluate at the identity at stage 0.

Σ is one propositional name, denoting top.

*A member of the group Translation-homogeneous integer stages, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds No Pure Contingency.

Translated stages agree on pure sentences, and the return maps for the paired coordinate give the same separations of the intermediate necessities. The pure verdicts below are those of the source or consequences of its recorded verdicts over C. They transfer by the pure term induction in the group definition.

*Address: `integer-stages-paired-individuals-glued-constants-sigma-top#pure-reduct`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-26.*

### Holds □BF.

At each stage and every type, one may modify a given arrow off a tester's pin to cover a pin of any proposed target argument. Source extensions on the resulting cylinders lift the argument; the chosen preimages control its pin and right cancellation controls word labels. The modified arrow agrees with the original tester. Therefore whatever necessarily holds of every current argument necessarily holds universally.

*Write-up: [integer-stages-paired-individuals-glued-constants](integer-stages-paired-individuals-glued-constants.html). Address: `integer-stages-paired-individuals-glued-constants-sigma-top#barcan`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 26 November 2026.*

### Holds □Countable Boolean Completeness.

Every possible actual extension is available, so the current Frege numbers consist of standard numeral denotations at every counting type. Internally countable families are externally at most countable. The pointwise union of any such family of relational profiles is pinned by the countable union of its members' pins.

*Write-up: [integer-stages-paired-individuals-glued-constants](integer-stages-paired-individuals-glued-constants.html). Address: `integer-stages-paired-individuals-glued-constants-sigma-top#countable-completeness`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 26 November 2026.*

### Holds Modal Well-Ordering.

Externally choose a well-order on the local type domain of every stage. Its graph at the target of each arrow is an empty-pinned profile necessarily well-ordering that type. This also gives necessary Relational Choice and Transversal Choice.

*Write-up: [integer-stages-paired-individuals-glued-constants](integer-stages-paired-individuals-glued-constants.html). Address: `integer-stages-paired-individuals-glued-constants-sigma-top#modal-well-ordering`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 26 November 2026.*

### Holds □Atomlessness.

Given an arrow supporting the truth of a nonzero proposition, vary its value on a pair outside a countable pin of the proposition while keeping its target and word. A one-point image test splits off a nonzero proper part.

*Write-up: [integer-stages-paired-individuals-glued-constants](integer-stages-paired-individuals-glued-constants.html). Address: `integer-stages-paired-individuals-glued-constants-sigma-top#atomlessness`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 26 November 2026.*

### Holds □Axiom of Infinity (type e).

Local arbitrary actual extensions admit the inductive set of standard Frege numeral denotations. No such count applies to the uncountable individual domain at any stage.

*Write-up: [integer-stages-paired-individuals-glued-constants](integer-stages-paired-individuals-glued-constants.html). Address: `integer-stages-paired-individuals-glued-constants-sigma-top#individual-infinity`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 26 November 2026.*

### Fails Boolean Completeness (type t).

Use uncountably many cylinders distinguished by one individual's target image; cylinder $j$ tests a further individual $a_j$ in its own fresh pair. Their family is an admitted actual extension. Any proposed join misses one tested pair in its countable pin. Varying that pair's image then puts two arrows agreeing on the pin on opposite sides of the join.

*Write-up: [integer-stages-paired-individuals-glued-constants](integer-stages-paired-individuals-glued-constants.html). Address: `integer-stages-paired-individuals-glued-constants-sigma-top#no-full-boolean-completeness`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 26 November 2026.*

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

### Holds □Axiom of Infinity (type e).

In an action model a closed sentence holds at an arrow out of the evaluation object exactly when it holds at the identity arrow of the arrow's target, closed terms denoting entities that every arrow carries to the corresponding denotations at its target (in a one-world or Kripke-style model, the reachable objects are the worlds the evaluation point sees); so it suffices that the Axiom of Infinity at type $e$ holds at the identity arrow of every reachable object $v$. Fix such a $v$, and let $\Phi$ be the entity of type $(et)t$ in the domain at $v$ that holds there of exactly the properties with finite extension. The domain is closed under the operations defined by closed terms, so it contains $W:=\lambda Y^{(et)t}\, .\,\forall X^{et}\, .\,YX\to\Phi X$, which holds at $1_v$ of exactly the cardinalities holding there only of properties with finite extension. $W$ holds of $\mathbf 0_e$, which holds only of properties with empty extension. It passes from $Y$ to $\operatorname{Suc}_e Y$: if $\operatorname{Suc}_e Y$ holds of $X$, then $Xy$ and $Y(\lambda u\, .\,Xu\land u\ne y)$ for some $y$, and since identity at $e$ is literal at $1_v$ the extension of $\lambda u\, .\,Xu\land u\ne y$ is that of $X$ less $y$, which is finite as $W$ holds of $Y$; so $X$ has finite extension. Hence every $Z$ that is a finite cardinality at $1_v$ falls under $W$, and does not hold of $\lambda u\, .\,\top$, whose extension, all the individuals at $v$, is infinite. The step from the domain's entity $\Phi$ is what rules out a nonstandard finite cardinality: without it the impredicative ancestral ranges only over the domain's properties of cardinalities, which need not include one that excludes the universal property. No choice is used: "finite" means in bijection with a natural number, and an infinite set need not be Dedekind infinite.

*General argument `arguments/necessary-axiom-of-infinity-individuals`. It requires that At every object $v$ reachable from the evaluation point, and for $\sigma=e$ and $\sigma=t$: identity at type $\sigma$ is literal at the identity arrow of $v$, and some entity of type $(\sigma t)t$ in the domain at $v$ holds, at the identity arrow of $v$, of exactly those entities of type $\sigma t$ in the domain there whose extension at that arrow is finite. Extensional fullness at every object gives this, and so does codomain-intensions, the intension with value $S_U$ at every arrow into $U$ being in the domain for any sets $S_U$. Here: For $\sigma=e,t$, use at an arrow to $v$ the extension of properties whose current extension at $v$ is finite. It depends only on $v$ and is preserved by target automorphisms, which act by bijections. This is an empty-pinned profile; equality at each identity is literal. Equivalently, the targetwise extension of the external standard closed Frege numerals is admitted and inductive. It requires that There are infinitely many individuals at every object reachable from the evaluation point. Here: Each stage contains infinitely many doublets in every coordinate. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-31.*

### Holds □Axiom of Infinity (type t).

As for individuals (necessary-axiom-of-infinity-individuals), at type $t$. At the identity arrow of each reachable object $v$, with $\Phi$ of type $(tt)t$ holding there of exactly the properties of propositions with finite extension, $\lambda Y^{(tt)t}\, .\,\forall X^{tt}\, .\,YX\to\Phi X$ is in the domain, holds of $\mathbf 0_t$, and passes to successors, identity at $t$ being literal at $1_v$; so every finite cardinality holds only of properties with finite extension, and none holds of the universal property of propositions, whose extension is the infinite set of propositions at $v$. So the Axiom of Infinity at type $t$ holds at every reachable object, and its necessitation at the evaluation point.

*General argument `arguments/necessary-axiom-of-infinity-propositions`. It requires that At every object $v$ reachable from the evaluation point, and for $\sigma=e$ and $\sigma=t$: identity at type $\sigma$ is literal at the identity arrow of $v$, and some entity of type $(\sigma t)t$ in the domain at $v$ holds, at the identity arrow of $v$, of exactly those entities of type $\sigma t$ in the domain there whose extension at that arrow is finite. Extensional fullness at every object gives this, and so does codomain-intensions, the intension with value $S_U$ at every arrow into $U$ being in the domain for any sets $S_U$. Here: For $\sigma=e,t$, use at an arrow to $v$ the extension of properties whose current extension at $v$ is finite. It depends only on $v$ and is preserved by target automorphisms, which act by bijections. This is an empty-pinned profile; equality at each identity is literal. Equivalently, the targetwise extension of the external standard closed Frege numerals is admitted and inductive. It requires that There are infinitely many propositions at every object reachable from the evaluation point. Here: For every word the proposition true at exactly the arrows bearing that word has empty pin; these propositions are all distinct. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-31.*

### Fails Weakly Inextensible Comprehension.

Give one proposition per ordinary pair a different nonempty-word profile and make its empty-word test ask whether the coefficient fixes the selected seat of that pair. A predicate representing this whole current family repeats its extension at an endomorphism collapsing a pair off its pin. The tester deleting that pair's proposition on empty-word endomorphisms moving its seat still necessarily accepts every old family member, by the distinct word profiles and the selected seat's truth bit. It misses the repeated member, so no such predicate is weakly inextensible.

*Write-up: [weak-inextensibility-at-the-paired-stages](weak-inextensibility-at-the-paired-stages.html). General argument `arguments/no-weakly-inextensible-coextension`. It requires that The pure action model, including its admitted profiles at every type, is isomorphic to one of [[integer-stages-paired-individuals-glued-constants]], [[fixed-or-collapsed-pairs]] or [[paired-stages-with-zero-arrows]]. Ordinary arrows have free words and their extensions have countable pins in the paired coordinates. In the zero-arrow construction those coordinates are external, the individual domain is a singleton and the zero extensions are unrestricted. Here: The construction uses all coordinate-preserving block maps, with a countable pin for profiles at every relational type. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-27.*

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

*Write-up: [tame-rigidity-at-the-paired-stages](tame-rigidity-at-the-paired-stages.html). General argument `arguments/tame-rigidity-by-countable-factorization`. It requires that The pure action model, including its admitted profiles at every type, is isomorphic to one of [[integer-stages-paired-individuals-glued-constants]], [[fixed-or-collapsed-pairs]] or [[paired-stages-with-zero-arrows]]. Ordinary arrows have free words and their extensions have countable pins in the paired coordinates. In the zero-arrow construction those coordinates are external, the individual domain is a singleton and the zero extensions are unrestricted. Here: The construction uses all coordinate-preserving block maps, with a countable pin for profiles at every relational type. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-27.*

### Holds □Rigid Power, □Weakly Rigid Power.

Match an ordinary arrow on a common pin of the bound and tester by a map split on every target block. Pull a future rigid subrelation back through this map and saturate its preimage over an enlarged source pin. The resulting rigid subrelation has the required whole image. Zero arrows, when present, already give exact images, and absorb the endomorphisms used in the saturation. Necessary Tame Rigidity identifies the two power properties at every stage.

*Write-up: [rigid-powers-at-the-unrestricted-paired-stages](rigid-powers-at-the-unrestricted-paired-stages.html). General argument `arguments/both-powers-by-split-block-maps`. It requires that The pure action model, including its admitted profiles at every type, is isomorphic to one of [[integer-stages-paired-individuals-glued-constants]], [[fixed-or-collapsed-pairs]] or [[paired-stages-with-zero-arrows]]. Ordinary arrows have free words and their extensions have countable pins in the paired coordinates. In the zero-arrow construction those coordinates are external, the individual domain is a singleton and the zero extensions are unrestricted. Here: The construction uses all coordinate-preserving block maps, with a countable pin for profiles at every relational type. It requires that Between every two paired stages, all coordinate-preserving block-respecting maps of their paired coordinates are admitted as ordinary coefficients. In particular an ordinary pair may be sent bijectively to a different ordinary pair in its coordinate. Here: All coordinate-preserving block-respecting maps with any word are available as ordinary arrows. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-27.*


## Notes

Logical Necessity is equivalent to Converse Witnessed Possibility together with Possibly Witnessed Possibility. Thus the model refutes the implication from their conjunction to the assertion that 5-necessities are two-hat necessary. At every stage both intermediate implications are strict: there are 5-necessities that are not two-hat necessary, and two-hat necessities that are not distinctness-preservingly necessary.

## Sources

- **Codex via Kodsi, 26 Nov** — OpenAI Codex (GPT-6), prompted by Daniel Kodsi, translated stages, countable pins and free-word gluing, 26 November 2026; see the write-up.
- **Dorr and Fable, 14 Oct** — Cian Dorr and Claude Fable 5.1 (Anthropic), the block-respecting two-object separation of two-hat necessity and 5-necessity, 14 October 2026; see paired-individuals-two-object.
- **Supported free-monoid gluing** — The earlier free-word gluing of typed constants in supported-product-free-monoids-glued-constants.

<p class='cert'>Record: <code>topics/classicism/models/integer-stages-paired-individuals-glued-constants.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §3.5, pp. 58–61; Appendix D, pp. 73–76
- **Background: The Bounds of Possibility.** Dorr, Cian, John Hawthorne, and Juhani Yli-Vakkuri (2021). The Bounds of Possibility. Oxford University Press. Appendix D, Narrower Modalities in Higher-Order S4, pp. 400–409; locators follow the OUP corrected proof dated 9 May 2024. Its background logic HS4 (a primitive S4 operator over higher-order logic) is read into C by interpreting the primitive box as $\lambda p\, .\,p=\top$, under which every theorem of HS4 is a theorem of C. — Appendix D, pp. 400–409. The hat operation, 5-necessity, and its Barcan formula.
