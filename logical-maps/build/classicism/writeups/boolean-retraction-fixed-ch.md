# Universal Boolean retraction with standard and nonstandard terminals sharing the sign of CH

<p class='cert'>Model — Source: Misc.; produced by OpenAI Codex (GPT-6), prompted by Daniel Kodsi; recorded by OpenAI Codex (GPT-6), prompted by Daniel Kodsi; checked by OpenAI Codex (GPT-6), prompted by Daniel Kodsi, two independent mathematical reviews of the fixed-CH components, the base and ultrapower guards, and the transfer of the original arguments.</p>

## Package

- **□Rigid Power.** Necessarily, if a relation is rigid, so is the property of being a rigid relation that entails it.
- **□Weakly Rigid Power.** Necessarily, if a relation is weakly rigid, so is the property of being a weakly rigid relation that entails it.
- **□Tame Rigidity.** Necessarily, every weakly rigid relation, including a proposition, is rigid.
- **□Axiom of Infinity (type e).** Necessarily, there are not finitely many individuals.
- **Mathematical Possibilism.** At each admitted carrier type, every complete Boolean algebra whose carrier contains no power-closed subcollection strictly larger than the inexact ordinal benchmark over individuals is relationally order-isomorphic to the propositions entailing some proposition.
- **Modal Well-Ordering.** Every type, including e, has a relation that is necessarily a well-order of it.
- **□Strong Actuality.** Necessarily, there is a true strong atom: a true proposition that necessarily entails every proposition or its negation.
- **Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **□Truths are two-hat necessary.** Necessarily, every truth is two-hat necessary. In C this is the identity $\hat{\hat\Box}=\lambda p\, .\,p$.
- **Non-contingency of the Continuum Hypothesis.** Either necessarily every real number structure satisfies the continuum hypothesis, or necessarily every real number structure falsifies it: that every subproperty of the continuum either injects into the natural numbers or is in bijection with the continuum. One sentence for each type $\sigma$.
- **Finite Inextensibility.** Every inextensible relation, including a proposition, is finite.
- **Finite Weak Rigidity.** Every weakly rigid relation, including a proposition, is finite.
- **¬ Necessity of Arithmetic.** Every arithmetical sentence is either necessarily true or necessarily false, given that possibly zero is not a successor and successor is injective on numbers, where the numbers are the finite cardinalities of properties of a type $\sigma$. One sentence for each type $\sigma$ and each arithmetical sentence at $\sigma$.
- **¬ Necessity of Analysis.** Every first-order analytical sentence is either true in every real number structure in every possible world or false in every real number structure in every possible world. One sentence for each type $\sigma$ and each first-order analytical sentence.
- **¬ Analytic Necessitism.** If there could be a real number structure, there is a rigid one that is necessarily a real number structure: rigid numbers and reals, necessarily distinct, with rigid successor and membership. One sentence for each type $\sigma$.
- **¬ Countable Boolean Completeness (type t).** Every countable property of propositions has a least upper bound, where a property is countable relative to a type $\sigma$ when it injects into the finite cardinalities of properties of type $\sigma$; one instance for each $\sigma$.
- **¬ Atomicity (type t).** Every non-bottom proposition has an atom below it.
- **¬ Rigid Comprehension.** Every relation, including a proposition, is coextensive with a rigid one.
- **¬ Truths are ND-necessary.** Every truth is ND-necessary, that is, necessary under the distinctness-preserving modality.
- **¬ B for pure sentences.** The B instance for every closed sentence in the pure language.
- **¬ □Potential Infinity (type t).** Necessarily, for every natural number there could be at least that many propositions.
- **¬ BF (type t).** If every proposition necessarily has a property, then necessarily every proposition has it.
- **¬ Inextensible Comprehension.** Every relation, including a proposition, is coextensive with a inextensible one.
- **¬ Gallin Extensional Comprehension.** Every relation is coextensive with one that is persistent and has a persistent pointwise negation. This is the source’s comparison with Gallin’s different rigidity convention.
- **¬ Rigid Rigidity.** Being rigid is a rigid property of relations, including propositions.
- **¬ Weakly Rigid Weak Rigidity.** Being weakly rigid is a weakly rigid property of relations, including propositions.
- **¬ Boolean Completeness (type t).** Every property of propositions has a greatest lower bound.
- **¬ Self-Atomicity (type t).** Every possible proposition is entailed by a self-atom: a possible proposition that necessarily, if true, is an atom, that is, one that entails that it is the actual world.
- **¬ Atoms are self-atoms (type t).** Every atom is a self-atom: necessarily, if it is true, it is an atom.
- **¬ Self-atoms are atoms (type t).** Every self-atom is an atom.
- **¬ Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.
- **¬ Separated Structure.** For each typed nonlogical constant c and closed same-typed terms F,G not containing c, equality after application to c implies equality of F and G.
- **¬ □Finite Rigidity.** Necessarily, every rigid relation, including a proposition, is finite.
- **¬ □Irrecoverability.** Necessarily, every truth could be true in such a way that, once it has been given up, it can be regained only at worlds from which everything then true is still possible.

## Definition

Work in the universe of sets. Two kinds of [[core-and-stages|stage]] alternate, roots and sites: an [[roots-and-entrances|entrance]] leads from a root to a site, and a [[loops-and-returns|return]] from a site to a root. Fix a strong-limit $\mu>2^{2^{\aleph_0}}$ and form the product $L$ of all nontrivial complete Boolean algebras of size below $\mu$ up to isomorphism. Represent $L=\mathcal P(A)/K$ by Sikorski's theorem. The entrance indices are $A\sqcup B$ with $B$ disjoint and countably infinite, and $J=K\oplus\mathrm{Fin}(B)$. At a root an entity of relational type has two coordinates. One is its actual extension, an arbitrary set of tuples of root arguments. The other is the [[reduced-returns|germ]] of a sequence of sets of tuples of site arguments, one set for each entrance index: two sequences have the same germ when their terms agree, as whole sets, off a set of indices in $J$. No loops are added at the roots. At a site an entity of relational type also has two coordinates: its actual extension, an arbitrary set of tuples of site arguments, and a return coordinate, an entity of the corresponding root type. The two are independent, so a site has many entities with the same return coordinate. An entity that arrives by an entrance has as its return coordinate the image in the ultrapower of the entire root entity it came from. The return sends each site entity to its return coordinate, and leads to a fresh root, not back to the root that the entrance left. The initial root has an entrance for each ultrafilter $U$ on the entrance indices that is disjoint from $J$. The site it leads to has as its domains the ultrapowers by $U$ of the site domains. The entrance sends a root entity to the class of the sequence of site entities whose term at index $i$ has for its actual extension the $i$th set of a sequence representing the entity's germ. The fresh root after the return has the ultrapowers by $U$ of the root domains, and the round trip sends each root entity to its constant sequence. Later stages repeat this. A root whose domains are ultrapowers over an index set $I$ has an entrance for each choice of such an ultrafilter at every index in $I$, into a site whose indices are the pairs of an index in $I$ and an entrance index; a set of pairs is large when, for almost every $l$ in $I$, its slice at $l$ belongs to the ultrafilter chosen at $l$. Every arrow acts index by index, and application at a stage is computed index by index, modulo the stage's ultrafilter. There is no forcing entrance. No Cohen reals are added. At a root a relational entity also has four independent coordinates in one-world classical hierarchies, the [[terminals|terminals]]: with T Zermelo set theory with Choice plus the actual sign of CH, two copies of the full hierarchy on the naturals and two copies of the internal full hierarchy on the naturals of a countable model of T + ¬Con(T). A root indexed by an ultrafilter $D$ may enter the corresponding $D$-ultrapower of each terminal by coordinate projection; a site keeps its single return. The propositional name is top at all four terminals. Individuals are $\mathbb N$ at a root and $\mathbb N\sqcup\{\star\}$ at a site, with inclusion at each entrance and a return sending $\star$ to zero. The designated point is the initial root. The signature has one propositional name whose root denotation differs from that of every closed pure term.

*A member of the group Reduced-power retractions, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds □Rigid Power, □Weakly Rigid Power, □Tame Rigidity.

The mod-finite part still forces each weakly rigid bound at the base $r$ to have finitely many current tuples. The separating tester is full on the four terminal coordinates. At $s$ a weakly rigid bound has rigid return with actual extension the projected current tuples. A finite subcollection at a later stage lifts by taking the inverse image of its chosen finite list at the return. Both powers follow at the base kinds and throughout the iterated stages by Łoś.

*Write-up: [boolean-retraction-disagreeing-arithmetic](boolean-retraction-disagreeing-arithmetic.html). From the group *Reduced-power retractions*, shared argument `reduced-power-retractions#necessary-powers`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-27.*

### Holds □Axiom of Infinity (type e). Fails Necessity of Arithmetic, Necessity of Analysis, Analytic Necessitism.

All base and terminal individual domains are infinite in their local hierarchy. The classical terminals disagree on a fixed arithmetic consistency sentence in their Frege numbers and their real number structures. There is a current real structure on propositions, while each terminal has only two propositions.

*Write-up: [boolean-retraction-disagreeing-arithmetic](boolean-retraction-disagreeing-arithmetic.html). From the group *Reduced-power retractions*, shared argument `reduced-power-retractions#arithmetic-and-analysis`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-27.*

### Holds Mathematical Possibilism.

The two extension-invariant order/field tables and the four fixed terminal coordinates bound all current ordinal codes independently of the universal Boolean factor. Rigid limit families are finite. Each revised-small complete algebra occurs in its own factor of the proposition order.

*Write-up: [boolean-retraction-disagreeing-arithmetic](boolean-retraction-disagreeing-arithmetic.html). From the group *Reduced-power retractions*, shared argument `reduced-power-retractions#representing-algebras`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-27.*

### Holds Modal Well-Ordering, □Strong Actuality, Independence (signature Σ). Fails Countable Boolean Completeness (type t), Atomicity (type t), Rigid Comprehension.

Choose the component well-orders in their respective hierarchies and use the current-only true atoms at the two retraction modes. The mod-finite proposition factor is atomless and has a countable family without a join. No finite weakly rigid actual extension is coextensive with the infinite individual domain. The propositional name avoids all pure closed terms.

*Write-up: [boolean-retraction-disagreeing-arithmetic](boolean-retraction-disagreeing-arithmetic.html). From the group *Reduced-power retractions*, shared argument `reduced-power-retractions#local-tests`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-27.*

### Holds □Truths are two-hat necessary. Fails Truths are ND-necessary, B for pure sentences, □Potential Infinity (type t).

The current-only root truth is two-hat necessary by the odd-stage current guard; it becomes bottom at the new terminals. Its ND-necessity fails on the old entrance-return pair. A classical terminal lacks contingent truths and cannot possibly realize the third propositional numeral.

*Write-up: [boolean-retraction-disagreeing-arithmetic](boolean-retraction-disagreeing-arithmetic.html). From the group *Reduced-power retractions*, shared argument `reduced-power-retractions#return-guards`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-27.*

### Fails BF (type t), Inextensible Comprehension, Gallin Extensional Comprehension, Rigid Rigidity, Weakly Rigid Weak Rigidity, Boolean Completeness (type t).

Take the old diagonal testers full at the new terminals. The constant individual projection also identifies two distinct current individuals. Every current rigid or weakly rigid property has finite image in the standard terminal and misses the infinite rigid universal property there.

*Write-up: [boolean-retraction-disagreeing-arithmetic](boolean-retraction-disagreeing-arithmetic.html). From the group *Reduced-power retractions*, shared argument `reduced-power-retractions#old-and-new-tests`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-27.*

### Fails Self-Atomicity (type t), Atoms are self-atoms (type t), Self-atoms are atoms (type t).

Every nonzero element of the mod-finite factor splits as soon as its entrance extension is true, since its nonzero return is also visible. The same splitting applies to a scalar atom in the universal Boolean factor. Two isolated terminal units together are a self-atom with a proper nonzero part.

*Write-up: [boolean-retraction-disagreeing-arithmetic](boolean-retraction-disagreeing-arithmetic.html). From the group *Reduced-power retractions*, shared argument `reduced-power-retractions#three-kinds-of-propositional-part`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-27.*

### Fails Witnessed Possibility, Separated Structure.

The named proposition has top terminal coordinates and cannot possibly equal bottom. Its meet with the Fregean Axiom agrees with that axiom everywhere, although the corresponding pure operations differ at bottom.

*Write-up: [boolean-retraction-disagreeing-arithmetic](boolean-retraction-disagreeing-arithmetic.html). From the group *Reduced-power retractions*, shared argument `reduced-power-retractions#one-independent-name`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-27.*

### Holds Non-contingency of the Continuum Hypothesis.

The base modes have full actual extensions, so each real structure there has the ambient continuum and CH sign. All four classical terminals have the same sign by construction. Each fixed guarded CH sentence passes to all iterated stages by Łoś. The standard and nonstandard terminals still disagree about the arithmetical sentence Con(T).

*Write-up: [fixed-ch-and-disagreeing-arithmetic](fixed-ch-and-disagreeing-arithmetic.html). From the group *Reduced-power retractions*, shared argument `reduced-power-retractions#agreement-on-ch`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-27.*

### Holds Finite Inextensibility, Finite Weak Rigidity.

At the root every inextensible relation and every weakly rigid relation has a finite actual extension: these are the arguments of the write-up's sections "Inextensible comprehension" and "Finite weakly rigid bounds at the root", which the mixed and universal models and the models with terminals repeat with their testers full on the new coordinates. The root's actual extensions are arbitrary sets of tuples, so a finite one of size $n$ is counted by $\operatorname{Suc}^n\mathbf 0$, and these relations are [[finite-relations|finite]].

*Write-up: [reduced-power-retraction](reduced-power-retraction.html). From the group *Reduced-power retractions*, shared argument `reduced-power-retractions#finite-root-bounds`. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-07.*

### Fails □Finite Rigidity.

At a site of kind $s$ an entity of relational type is a pair of an actual extension and a return coordinate, and by the write-up's section "Weak rigidity at a return and both necessary powers" $G=(S,H)$ is rigid whenever $H$ is rigid at $r$ with actual extension $j[S]$, every proper continuation going through the return. At the type $\sigma=tt$, whose site carrier is infinite, fix $x$ at the root and let $S$ be all the site entities with return coordinate $x$: one for each set of site propositions, infinitely many. With $H$ the haecceity of $x$, $G$ is rigid with an infinite extension, and since the site's actual extensions are arbitrary sets, it is not [[finite-relations|finite]] there. The first entrance is a Łoś ultrapower of such a site, so Finite Rigidity fails at a world the root sees.

*Write-up: [reduced-power-retraction](reduced-power-retraction.html). From the group *Reduced-power retractions*, shared argument `reduced-power-retractions#infinite-rigid-relations-at-sites`. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-07.*

### Fails □Irrecoverability.

Irrecoverability fails at every site. At a site let $x$ be the root proposition that is false at every loop, if there are loops, whose germ at every loop has every set of indices full, and whose further coordinates, if there are any, are bottom; and let $p$ be the site proposition with actual value $1$ and return coordinate $x$. A return and the loops that follow send $x$ to an entity of the same description, and the diagonal round trips do too, so $x$ is false at every root after the site, and so is $p$; and at every site entered from such a root the actual value of the image of $p$ is a term of a full germ, so $p$ is true there. Terminals and old models see $x$ as bottom. So the worlds the site sees where $p$ is true are sites. At any such site $w$ let $q$ be the proposition with actual value $1$ and bottom return coordinate: it is true at $w$ and bottom from the return on. From $w$ the return leads to a root where $p$ is false, and an entrance from there to a site where $p$ is true and $q$ is not possible. So no world that the site sees witnesses Irrecoverability for $p$. The first entrance leads to a site, so □Irrecoverability fails at the root.

*Write-up: [reduced-power-retraction](reduced-power-retraction.html). From the group *Reduced-power retractions*, shared argument `reduced-power-retractions#site-current-truths`. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-12.*


## Sources

- **Boolean retraction** — The universal Boolean retraction and the reduced-power retraction, OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 26 November 2026.
- **Coalesced arithmetic models** — The arithmetically disagreeing Henkin components of the infinite-individual Stone-terminal models, building on Cian Dorr's coalesced arithmetic and analysis models.

<p class='cert'>Record: <code>topics/classicism/models/boolean-retraction-fixed-ch.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — Appendices D and E, action models and coalesced components
