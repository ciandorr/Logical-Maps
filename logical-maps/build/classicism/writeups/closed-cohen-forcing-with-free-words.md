# Homogeneous forcing with free words: countable partial functions from ω₁ to 2

<p class='cert'>Model — Source: Misc.; produced by OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 27 November 2026; recorded by OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 27 November 2026; checked by Two further GPT-6 researchers independently checked the forced profiles, signature witnesses and rigid direct images..</p>

## Package

- **Logical Necessity.** The Logical Necessity schema: necessity at distinct matching constants is equivalent to universal truth of the pure-formula. Preserve the side conditions of Witnessed Possibility.
- **□Rigid Comprehension.** Necessarily, every relation, including a proposition, is coextensive with a rigid one.
- **□Tame Rigidity.** Necessarily, every weakly rigid relation, including a proposition, is rigid.
- **□Boolean Completeness.** Necessarily, every property of entities of a relational type has a greatest lower bound in that type.
- **□BF.** Necessarily, the Barcan Formula holds at every type. The predicate formulation closes the formula schema using lambda abstraction.
- **Modal Well-Ordering.** Every type, including e, has a relation that is necessarily a well-order of it.
- **□Strong Actuality.** Necessarily, there is a true strong atom: a true proposition that necessarily entails every proposition or its negation.
- **Analytic Necessitism.** If there could be a real number structure, there is a rigid one that is necessarily a real number structure: rigid numbers and reals, necessarily distinct, with rigid successor and membership. One sentence for each type $\sigma$.
- **¬ Rigid Power.** If a relation is rigid, so is the property of being a rigid relation that entails it.
- **¬ Weakly Rigid Power.** If a relation is weakly rigid, so is the property of being a weakly rigid relation that entails it.
- **¬ Infinity Schema (type e).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **¬ Second-Order Analytic Necessitism.** If there could be a real number structure, there is a rigid one, necessarily a real number structure, together with represented powers of every arity up to $n$: rigid properties of rigid relations among the structure's numbers and reals that necessarily represent every relation on them. One sentence for each type $\sigma$ and each $n\ge1$.
- **¬ .3.** The axiom .3: of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.
- **¬ □.3.** Necessarily, of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.
- **¬ .2.** The Geach axiom, or .2: whatever is possibly necessary is necessarily possible.
- **¬ □.2.** Necessarily, whatever is possibly necessary is necessarily possible.
- **¬ McKinsey.** The McKinsey axiom: whatever is necessarily possible is possibly necessary.
- **¬ □McKinsey.** Necessarily, whatever is necessarily possible is possibly necessary.

## Definition

Let $Q$ consist of the countable partial functions from omega-one to two. Each object is a countable set universe; start, at the base object, after one generic extension for $Q$. The arrows are [[words-and-coefficients|words]] in three letters: from each object two ordinary letters preserve the current universe and a forcing letter takes it to any further generic extension. A relation has an independent name for its extension at each finite word, using one forcing factor for each forcing letter. Individuals form a singleton.

*A member of the group Homogeneous forcing with free words, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds Logical Necessity, □Rigid Comprehension, □Tame Rigidity, □Boolean Completeness, □BF, Modal Well-Ordering, □Strong Actuality.

Homogeneity and absorption of finite products preserve pure truth. Disjoint word cylinders realize the named witnesses. Direct images of actual extensions give rigid representatives, pointwise unions give joins, and forcing names lift whole profiles through each entrance. Each word admits a name for a well-order. The identity-only scalar is a true strong atom.

*Write-up: [homogeneous-forcing-with-free-words](homogeneous-forcing-with-free-words.html). From the group *Homogeneous forcing with free words*, shared argument `homogeneous-forcing-with-free-words#signature-and-rigid-relations`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-27.*

### Fails Rigid Power, Weakly Rigid Power, Infinity Schema (type e).

A new subset of separated labels also gives a rigid subrelation outside the exact image of the old family of all rigid subrelations. The individual carrier always has one member.

*Write-up: [homogeneous-forcing-with-free-words](homogeneous-forcing-with-free-words.html). From the group *Homogeneous forcing with free words*, shared argument `homogeneous-forcing-with-free-words#rigid-power-and-singleton`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-27.*

*Revised 2026-12-01 by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr:* The common last two sentences of the members' arguments continuum-and-power, with the verdicts they support; the rest of each is closed-continuum or finite-continuum.

### Holds Analytic Necessitism. Fails Second-Order Analytic Necessitism.

No new subsets of the numbers appear, so rigid continuum labels continue to represent every real. The forcing adds a subset of an omega-one sequence of real labels. No rigid represented power can have a ground member with this new trace.

*Write-up: [homogeneous-forcing-with-free-words](homogeneous-forcing-with-free-words.html). From the group *Homogeneous forcing with free words*, shared argument `homogeneous-forcing-with-free-words#closed-continuum`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-27.*

*Revised 2026-12-01 by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr:* The first part of closed-cohen-forcing-with-free-words's argument continuum-and-power.

### Fails .3.

Let $h\in p\setminus q$ and $h^{\prime}\in q\setminus p$. Since $p$ is persistent, every world after $h$ is in $p$, so $\Box p\land\neg q$ holds at $h$; symmetrically $\Box q\land\neg p$ holds at $h^{\prime}$. So $\Diamond(\Box p\land\neg q)\land\Diamond(\Box q\land\neg p)$ holds at the evaluation point, against .3. This is incomparable-dot-three without fullness: in a full model the sets of worlds after two incomparable arrows are such propositions, and in a restricted model it is enough that some persistent propositions cross, such as the sets of arrows identifying two given points.

*General argument `arguments/crossing-persistent-dot-three`. It requires that Two propositions $p,q$ at the evaluation object are persistent, $h\in p$ implying $m\circ h\in p$ for every arrow $m$ out of the target of $h$ (and likewise for $q$), and neither includes the other. Here: The two propositions of disjoint-persistent-propositions. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails □.3.

The argument crossing-persistent-dot-three at the identity of that object refutes .3 there; an arrow into it is a world at which .3 fails.

*General argument `arguments/crossing-persistent-necessary-dot-three`. It requires that At some object reachable from the evaluation point, two persistent propositions neither of which includes the other, as in crossing-persistent-propositions. Here: At the evaluation object, as in crossing-persistent-propositions. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails .2.

At a world $h$ in $p$ every later world is in $p$, so $\Box p$ holds there; at a world $h^{\prime}$ in $q$ every later world is in $q$ and so outside $p$, so $\Box\neg p$ holds there. So $\Diamond\Box p\land\Diamond\Box\neg p$ holds at the evaluation point, against .2. This is undirected-dot-two without fullness: in a full model the sets of worlds after two arrows with no common later world are such propositions.

*General argument `arguments/disjoint-persistent-dot-two`. It requires that Two nonempty propositions $p,q$ at the evaluation object are disjoint and persistent: $h\in p$ implies $m\circ h\in p$ for every arrow $m$ out of the target of $h$, and likewise for $q$. Here: For the two ordinary letters $a,b$, the propositions, given at each word by a name for truth or falsity, true at the arrows whose word ends in $a$, and in $b$; a later arrow's word ends in the same letter. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails □.2.

The argument disjoint-persistent-dot-two at the identity of that object refutes .2 there; an arrow into it is a world at which .2 fails.

*General argument `arguments/disjoint-persistent-necessary-dot-two`. It requires that At some object reachable from the evaluation point, two nonempty disjoint persistent propositions, as in disjoint-persistent-propositions. Here: At the evaluation object, as in disjoint-persistent-propositions. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails McKinsey.

Every world sees a $p$-world and a $\neg p$-world, so $\Box\Diamond p\land\Box\Diamond\neg p$ holds, against McKinsey. This is split-by-a-point-mckinsey for a split proposition of any kind.

*General argument `arguments/split-proposition-mckinsey`. It requires that Some proposition $p$ at the evaluation object is split: after every arrow out of the evaluation object there are a later arrow in $p$ and a later arrow outside it. Here: The propositions, given at each word by a name for truth or falsity, true at the arrows whose word has even length: a later arrow can add one letter or two. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails □McKinsey.

The argument split-proposition-mckinsey at the identity of that object refutes McKinsey there; an arrow into it is a world at which McKinsey fails.

*General argument `arguments/split-proposition-necessary-mckinsey`. It requires that At some object reachable from the evaluation point, some proposition is split, as in split-proposition. Here: At the evaluation object, as in split-proposition. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*


## Sources

- **Codex via Kodsi, 27 Nov** — OpenAI Codex (GPT-6), prompted by Daniel Kodsi, homogeneous forcing with free words, 27 November 2026.
- **Continuum Contingency** — Neil Barton and Zachary Goodsell, Continuum Contingency, sections 5.8 and 5.9.

<p class='cert'>Record: <code>topics/classicism/models/closed-cohen-forcing-with-free-words.yaml</code></p>

## Paper references

- **Formulation: Continuum Contingency.** Barton, Neil, and Zachary Goodsell. Continuum Contingency. Draft dated 14 October 2026, 47 pages. Stitches a ground model of set theory to the canonical model of a forcing extension to show that Classicism with □Rigid Comprehension, □Relational Choice and an axiom of infinity is consistent with first- and second-order continuum contingency, together with □Atomicity at type t (Theorem 21) or with Recombination (Theorem 22, which refutes Atomicity at type t, Corollary 23); formalizes the coin-toss argument (Theorem 9). Read directly on 19 October 2026; locators refer to this draft. — Sections 5.8 and 5.9, represented powers
