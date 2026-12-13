# Uncountable word monoid with supported flips of individual pairs

<p class='cert'>Model — Source: Misc.; produced by OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 26 November 2026; recorded by OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 26 November 2026; checked by Independently reviewed by a second OpenAI Codex (GPT-6) agent, prompted by Daniel Kodsi, 26 November 2026.</p>

## Package

- **Logical Necessity.** The Logical Necessity schema: necessity at distinct matching constants is equivalent to universal truth of the pure-formula. Preserve the side conditions of Witnessed Possibility.
- **□Rigid Comprehension.** Necessarily, every relation, including a proposition, is coextensive with a rigid one.
- **□Rigid Power.** Necessarily, if a relation is rigid, so is the property of being a rigid relation that entails it.
- **□BF.** Necessarily, the Barcan Formula holds at every type. The predicate formulation closes the formula schema using lambda abstraction.
- **□Strong Atomicity.** Necessarily, at each relational type, every possible entity (one distinct from bottom) is entailed by a strong atom: a possible entity that necessarily entails every entity of the type or its negation.
- **□Strong Actuality.** Necessarily, there is a true strong atom: a true proposition that necessarily entails every proposition or its negation.
- **□Axiom of Infinity (type e).** Necessarily, there are not finitely many individuals.
- **□Axiom of Infinity (type t).** Necessarily, there are not finitely many propositions.
- **□Boolean Completeness.** Necessarily, every property of entities of a relational type has a greatest lower bound in that type.
- **Second-Order Analytic Necessitism.** If there could be a real number structure, there is a rigid one, necessarily a real number structure, together with represented powers of every arity up to $n$: rigid properties of rigid relations among the structure's numbers and reals that necessarily represent every relation on them. One sentence for each type $\sigma$ and each $n\ge1$.
- **¬ Relational Choice.** Every serial binary relation has a functional subrelation.
- **¬ Transversal Choice.** Every equivalence relation, at any type including e, has a transversal, that is, a property with exactly one instance in each of its cells.
- **¬ Well-Ordering.** Every type, including e, is well-ordered by some relation.
- **¬ Intensional Choice.** If a property is necessarily instantiated, then some property entailing it is necessarily uniquely instantiated.
- **¬ Mathematical Possibilism.** At each admitted carrier type, every complete Boolean algebra whose carrier contains no power-closed subcollection strictly larger than the inexact ordinal benchmark over individuals is relationally order-isomorphic to the propositions entailing some proposition.
- **¬ .3.** The axiom .3: of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.
- **¬ □.3.** Necessarily, of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.
- **¬ .2.** The Geach axiom, or .2: whatever is possibly necessary is necessarily possible.
- **¬ □.2.** Necessarily, whatever is possibly necessary is necessarily possible.
- **¬ McKinsey.** The McKinsey axiom: whatever is necessarily possible is possibly necessary.
- **¬ □McKinsey.** Necessarily, whatever is necessarily possible is possibly necessary.

## Definition

Each member is a full action model cut down by support under a group $G$ that acts on it from outside its category. $G$ acts on the individuals at each object, and on the objects and arrows (in most members trivially), commuting with composition and with the arrows' action on the individuals; so a symmetry changes no accessibility. $G$ then acts on the entities of the full action model, type by type, commuting with transport. An entity is supported by a set $P$ of support points if every member of $G$ that fixes $P$ pointwise fixes it. The domains hold the entities with a small support (finite unless the member says otherwise), the support being required in some members only of an entity's extensions at certain arrows, subject to any further restriction the member gives. Unlike the [[symmetric-ideally-full|symmetric ideally-full models]], where a symmetry $g$ is itself an arrow and sends a tagged tuple $\langle\bar x,h\rangle$ to $\langle g\bar x,g\circ h\rangle$, here a symmetry that fixes the objects moves a tuple without moving the arrow it is tagged at.

Individuals form $\omega_1$ disjoint pairs. The one-object arrow monoid is a free monoid of words and acts trivially on individuals. Separately let the group of all independent pair flips act on the individuals and fix every word. A relational entity assigns each word an arbitrary extension on admitted tuples, subject to the whole profile having a countable atom support under the flips. Arrow transport is suffix precomposition, commuting with the group. At the empty word interpret the relational constants by gluing chosen tuples of pure witnesses at distinct final letters. Every purely relational signature is allowed, and one individual name can be added. One propositional constant already witnesses the separation; that version works with ordinary finite supports and countably many individual pairs. The member fixes the cardinality of the word alphabet.

Alphabet: an uncountable alphabet with enough letters for the named instances.

*A member of the group Action models supported under an external group, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds Logical Necessity.

Pure truth is constant across arrows because there is one object. Choose a witness tuple per realizable pure matrix and type list. Assign each instance with distinct matching names a final letter. Stripping that letter realizes their witness tuple simultaneously; the union of countably many atom supports supports each interpreted relational constant.

*Write-up: [free-words-supported-pair-flips](free-words-supported-pair-flips.html). From the group *Action models supported under an external group*, shared argument `externally-supported-action-models#logical-necessity`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-26.*

### Holds □Rigid Comprehension.

For the actual extension $E$ of a relation, take the profile whose extension at $h$ is the direct image $h[E]$ under componentwise transport. It has the same atom support. At a later word $vh$ its instances are exactly the $v$-images of its instances at $h$. This gives both persistence and inextensibility at every word.

*Write-up: [free-words-supported-pair-flips](free-words-supported-pair-flips.html). From the group *Action models supported under an external group*, shared argument `externally-supported-action-models#rigid-comprehension`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-26.*

### Holds □Rigid Power.

Every rigid relation equals the direct-image profile of its actual extension by uniqueness of rigid coextensions. A rigid subrelation with extension $U\subseteq h[E]$ at $h$ lifts to the rigid profile on the supported extension $E\cap h^{-1}[U]$. Its entire transport at $h$ is the original rigid subrelation. Thus the power property itself is generated by direct images.

*Write-up: [free-words-supported-pair-flips](free-words-supported-pair-flips.html). From the group *Action models supported under an external group*, shared argument `externally-supported-action-models#rigid-power`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-26.*

### Holds □BF.

Each transport is onto. The suffix lift of a profile $F$ along $h$ prescribes $F_v$ on words $vh$ and an empty extension elsewhere. Right cancellation makes it well defined and atom support is preserved. Individual transport is identity.

*Write-up: [free-words-supported-pair-flips](free-words-supported-pair-flips.html). From the group *Action models supported under an external group*, shared argument `externally-supported-action-models#suffix-lift-barcan`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-26.*

### Holds □Strong Atomicity, □Strong Actuality.

A singleton tuple at a single word has a countable atom support. Every transport is a singleton of the same form or bottom, hence decides every subrelation or its complement. These strong atoms cover each nonzero relation. The singleton of the identity word is a true strong proposition atom.

*Write-up: [free-words-supported-pair-flips](free-words-supported-pair-flips.html). From the group *Action models supported under an external group*, shared argument `externally-supported-action-models#strong-atoms`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-26.*

### Holds □Axiom of Infinity (type e), □Axiom of Infinity (type t).

The standard numerals form an equivariant inductive current property. No standard numeral counts all individuals or all propositions; both carriers are infinite.

*Write-up: [free-words-supported-pair-flips](free-words-supported-pair-flips.html). From the group *Action models supported under an external group*, shared argument `externally-supported-action-models#infinity`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-26.*

### Fails Relational Choice, Transversal Choice, Well-Ordering.

Flip the two individuals of a pair outside a proposed choice relation's support. The constant profile of their pair is unchanged, but neither possible output of the membership selector is fixed. For a transversal of the pair equivalence the same flip rules out single occupancy. It also rules out an antisymmetric total ordering.

*Write-up: [free-words-supported-pair-flips](free-words-supported-pair-flips.html). From the group *Action models supported under an external group*, shared argument `externally-supported-action-models#unsupported-pair`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-26.*

### Fails Intensional Choice.

At distinct one-letter words prescribe distinct two-element individual pairs, using every one of the $\omega_1$ pairs. Use the full individual domain at all remaining words. Every extension is invariant under every flip. The support of a proposed selector misses some pair, so flipping that pair fixes the selector and exchanges its two possible values at the designated word.

*Write-up: [free-words-supported-pair-flips](free-words-supported-pair-flips.html). From the group *Action models supported under an external group*, shared argument `externally-supported-action-models#uncountable-word-choice`. It requires that The word alphabet is uncountable, with enough letters for the named instances. Here: The alphabet is uncountable. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-26.*

### Holds □Boolean Completeness.

If a common atom support fixes the current family of relations, it also fixes the union of their extensions at every word. These extensions therefore form an admitted relation. Since entailment is inclusion at each word, this relation is the least upper bound.

*Write-up: [free-words-supported-pair-flips](free-words-supported-pair-flips.html). From the group *Action models supported under an external group*, shared argument `externally-supported-action-models#unions-at-each-arrow`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-26.*

### Fails Mathematical Possibilism.

All current subsets and graphs among scalar codes have empty atom support. Represent the full atomless regular-open algebra of Cantor space on such codes. Every countable subcarrier injects into the inexact ordinal benchmark through its distinct fixed finite-order thresholds. An uncountable subcarrier has size at most continuum and contains a countably infinite set whose powers need continuum many representatives, ruling out power closure in the revised test. Thus the algebra is small. Every actual propositional interval is a power set and has atoms whenever nontrivial.

*Write-up: [mathematics-in-the-pair-flip-word-models](mathematics-in-the-pair-flip-word-models.html). From the group *Action models supported under an external group*, shared argument `externally-supported-action-models#small-atomless-regular-open-algebra`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-27.*

### Holds Second-Order Analytic Necessitism.

At each relational type encode numbers and reals by group-fixed labels testing the first letter of a nonempty word. They remain distinct after every suffix. Relations on these tuples and their full powers have group-fixed exact-image profiles, hence are rigid. At the individual type, a support for a real structure would fix each standard iterate of zero, their admitted inductive set, and every real by membership extensionality. The stabilizer fixes only countably many individuals, whereas all subsets of the number extension are admitted.

*Write-up: [mathematics-in-the-pair-flip-word-models](mathematics-in-the-pair-flip-word-models.html). From the group *Action models supported under an external group*, shared argument `externally-supported-action-models#necessary-rigid-powers-of-real-structures`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-27.*

### Fails .3.

Let $h\in p\setminus q$ and $h^{\prime}\in q\setminus p$. Since $p$ is persistent, every world after $h$ is in $p$, so $\Box p\land\neg q$ holds at $h$; symmetrically $\Box q\land\neg p$ holds at $h^{\prime}$. So $\Diamond(\Box p\land\neg q)\land\Diamond(\Box q\land\neg p)$ holds at the evaluation point, against .3. This is incomparable-dot-three without fullness: in a full model the sets of worlds after two incomparable arrows are such propositions, and in a restricted model it is enough that some persistent propositions cross, such as the sets of arrows identifying two given points.

*General argument `arguments/crossing-persistent-dot-three`. It requires that Two propositions $p,q$ at the evaluation object are persistent, $h\in p$ implying $m\circ h\in p$ for every arrow $m$ out of the target of $h$ (and likewise for $q$), and neither includes the other. Here: The two propositions of disjoint-persistent-propositions. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails □.3.

The argument crossing-persistent-dot-three at the identity of that object refutes .3 there; an arrow into it is a world at which .3 fails.

*General argument `arguments/crossing-persistent-necessary-dot-three`. It requires that At some object reachable from the evaluation point, two persistent propositions neither of which includes the other, as in crossing-persistent-propositions. Here: At the sole object, as in crossing-persistent-propositions. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails .2.

At a world $h$ in $p$ every later world is in $p$, so $\Box p$ holds there; at a world $h^{\prime}$ in $q$ every later world is in $q$ and so outside $p$, so $\Box\neg p$ holds there. So $\Diamond\Box p\land\Diamond\Box\neg p$ holds at the evaluation point, against .2. This is undirected-dot-two without fullness: in a full model the sets of worlds after two arrows with no common later world are such propositions.

*General argument `arguments/disjoint-persistent-dot-two`. It requires that Two nonempty propositions $p,q$ at the evaluation object are disjoint and persistent: $h\in p$ implies $m\circ h\in p$ for every arrow $m$ out of the target of $h$, and likewise for $q$. Here: For distinct letters $a,b$, the propositions true at the words ending in $a$, and in $b$, supported by the empty set since the flips fix every word; a later word keeps the last letter. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails □.2.

The argument disjoint-persistent-dot-two at the identity of that object refutes .2 there; an arrow into it is a world at which .2 fails.

*General argument `arguments/disjoint-persistent-necessary-dot-two`. It requires that At some object reachable from the evaluation point, two nonempty disjoint persistent propositions, as in disjoint-persistent-propositions. Here: At the sole object, as in disjoint-persistent-propositions. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails McKinsey.

Every world sees a $p$-world and a $\neg p$-world, so $\Box\Diamond p\land\Box\Diamond\neg p$ holds, against McKinsey. This is split-by-a-point-mckinsey for a split proposition of any kind.

*General argument `arguments/split-proposition-mckinsey`. It requires that Some proposition $p$ at the evaluation object is split: after every arrow out of the evaluation object there are a later arrow in $p$ and a later arrow outside it. Here: The proposition true at the words of even length: a later word can add one letter or two. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails □McKinsey.

The argument split-proposition-mckinsey at the identity of that object refutes McKinsey there; an arrow into it is a world at which McKinsey fails.

*General argument `arguments/split-proposition-necessary-mckinsey`. It requires that At some object reachable from the evaluation point, some proposition is split, as in split-proposition. Here: At the sole object, as in split-proposition. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*


## Sources

- **Codex via Kodsi, 26 Nov** — OpenAI Codex (GPT-6), prompted by Daniel Kodsi, combination of free-word gluing with supported individual pairs and direct-image rigidification, 26 November 2026.
- **Free-word gluing and supported choice** — The map's full-free-monoid-glued-constants model for the single-object word action and gluing; the relational choice conjecture write-up for supported reversals of pairs.
- **Kodsi and Codex, word cardinality and choice** — OpenAI Codex (GPT-6), prompted by Daniel Kodsi, dependence of Intensional Choice on the cardinality of the word alphabet, 26 November 2026.

<p class='cert'>Record: <code>topics/classicism/models/uncountable-words-supported-pair-flips.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §§3.4–3.5, pp. 55–61
- **Background: Logical Combinatorialism.** Bacon, Andrew (2020). Logical Combinatorialism. Philosophical Review 129(4), 537–589. As cited in Classicism, §§2.5 and 3.5. Read directly for the import of 22 September 2026; section, footnote and page locators refer to the published pagination. — Appendix A.3. Gluing interpretations of constants.
