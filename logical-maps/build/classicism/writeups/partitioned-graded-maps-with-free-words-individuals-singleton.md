# Graded maps collapsing a large part into a pair [one individual]

<p class='cert'>Model — Source: Misc.; produced by OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 27 November 2026; recorded by OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 27 November 2026; checked by An independent GPT-6 researcher checked signature gluing, the Barcan lifts, the small-or-full extension test and the interval obstruction., For the single-individual version (formerly the model partitioned-graded-maps-with-a-single-individual): An independent GPT-6 researcher checked scalar site codes, the Barcan lifts, both power failures, the finite benchmark and the represented powers of the reals..</p>

## Package

- **Logical Necessity.** The Logical Necessity schema: necessity at distinct matching constants is equivalent to universal truth of the pure-formula. Preserve the side conditions of Witnessed Possibility.
- **□BF.** Necessarily, the Barcan Formula holds at every type. The predicate formulation closes the formula schema using lambda abstraction.
- **□Self-Atomicity.** Necessarily, at each relational type, every possible entity (one distinct from bottom) is entailed by a self-atom: a possible entity that necessarily, if instantiated, is an atom.
- **□Strong Actuality.** Necessarily, there is a true strong atom: a true proposition that necessarily entails every proposition or its negation.
- **□Atoms are strong atoms.** Necessarily, at each relational type, every atom is a strong atom: it necessarily entails every entity of the type or its negation.
- **□Inextensible Comprehension.** Necessarily, every relation, including a proposition, is coextensive with an inextensible one.
- **□Truths are ND-necessary.** Necessarily, every truth is ND-necessary. In C this is the identity $\Box_{\ne}=\lambda p\, .\,p$.
- **□Countable Boolean Completeness.** Necessarily, every countable property of entities of a relational type has a least upper bound in that type, with countability relative to a type $\sigma$ as in Countable Boolean Completeness; one instance for each $\sigma$.
- **Modal Well-Ordering.** Every type, including e, has a relation that is necessarily a well-order of it.
- **□Axiom of Infinity (type t).** Necessarily, there are not finitely many propositions.
- **Mathematical Possibilism.** At each admitted carrier type, every complete Boolean algebra whose carrier contains no power-closed subcollection strictly larger than the inexact ordinal benchmark over individuals is relationally order-isomorphic to the propositions entailing some proposition.
- **Second-Order Analytic Necessitism.** If there could be a real number structure, there is a rigid one, necessarily a real number structure, together with represented powers of every arity up to $n$: rigid properties of rigid relations among the structure's numbers and reals that necessarily represent every relation on them. One sentence for each type $\sigma$ and each $n\ge1$.
- **No Pure Contingency.** Each closed sentence of the pure language, if true, is necessary. This is a sentence schema, not a quantifier over propositions.
- **¬ Tame Rigidity.** Every weakly rigid relation, including a proposition, is rigid.
- **¬ Rigid Power.** If a relation is rigid, so is the property of being a rigid relation that entails it.
- **¬ Weakly Rigid Power.** If a relation is weakly rigid, so is the property of being a weakly rigid relation that entails it.
- **¬ Atomicity (type t).** Every non-bottom proposition has an atom below it.
- **¬ Boolean Completeness (type t).** Every property of propositions has a greatest lower bound.
- **¬ Potential Infinity (type e).** For every natural number, there could be at least that many individuals: each number counted at type $e$ possibly holds of some property of individuals.
- **¬ .3.** The axiom .3: of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.
- **¬ □.3.** Necessarily, of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.
- **¬ .2.** The Geach axiom, or .2: whatever is possibly necessary is necessarily possible.
- **¬ □.2.** Necessarily, whatever is possibly necessary is necessarily possible.
- **¬ Axiom of Infinity (type e).** There are not finitely many individuals. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **¬ Infinity Schema (type e).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **¬ Possible Infinity (type e).** Possibly there are not finitely many individuals: the Axiom of Infinity at this type, under a diamond.
- **¬ McKinsey.** The McKinsey axiom: whatever is necessarily possible is possibly necessary.
- **¬ □McKinsey.** Necessarily, whatever is necessarily possible is possibly necessary.

## Definition

Fix a signature Σ and an infinite cardinal $\kappa$: $\kappa\ge\max(2^{\aleph_0},|\Sigma|)$. Let $W$ be the [[words-and-coefficients|free monoid]] of finite words on an alphabet of $\kappa$ letters, with empty word $\varepsilon$, and let $C$ be a monoid of [[words-and-coefficients|coefficients]], each a function on an index set $I$: $C$ consists of the pairs $(f,n)$ of a grade and a map $f:I\to I$, where $I=L\sqcup C_0$ with $|L|=|C_0|=\kappa^+$ and $B\subseteq L$ a pair: at grade zero only the identity, at positive grades the maps sending $L$ into $B$ and arbitrary on $C_0$. The observation is the grade. There is one object. Its arrows are the pairs $(c,w)$ with $c\in C$ and $w\in W$, composed componentwise, $(c',w')(c,w):=(c'c,w'w)$, the later word prepended; the identity is $(1,\varepsilon)$. There is a single individual, fixed by every arrow; the index set only carries the pins. At a relational type an entity is a profile $X$ assigning to each arrow an extension of argument tuples, admitted when one [[pins-and-supports|pin]] $N\subseteq I$ of [[words-and-coefficients|index points]], of size at most $\kappa$ unless the coefficients say otherwise, makes the extensions equal at any two arrows with the same word and the same [[words-and-coefficients|observations]] whose coefficients agree on $N$; at the propositional type the extensions are truth values. Transport is precomposition, $(h\cdot X)_j:=X_{jh}$. Σ is interpreted by [[gluing|gluing]]: each relational constant takes, on the words ending in a letter ([[words-and-coefficients|final-letter sector]]) reserved for one realizable assignment, that assignment's chosen value (lifted along the coefficient that places the individual names, when the individuals move), and the empty extension elsewhere. Evaluation point: the identity.

A variant of [[graded-maps-free-words-glued-constants]] that combines the pair collapse of [[graded-maps-with-a-preserved-pair]] with a second, unrestricted part of the index set.

*A member of the group Pinned coefficients with free words, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds Logical Necessity, □BF.

Every positive-grade function agrees on the tested pin with a surjection, using the unrestricted part C. All typed entities lift through this surjection by choosing preimages of the pin. Simultaneous suffix gluing and the unique individual assignment implement every realizable assignment on the symbols of a sentence.

*Write-up: [partitioned-graded-maps-with-free-words](partitioned-graded-maps-with-free-words.html). Address: `partitioned-graded-maps-with-free-words-individuals-singleton#necessity-and-barcan-one-individual`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 27 November 2026.*

### Fails Tame Rigidity, Rigid Power, Weakly Rigid Power.

A site x is coded by the proposition testing whether the coefficient sends x to a fixed member of B. These distinct codes transport by the coefficient function. The property whose extensions consist of L-codes at grade zero and B-codes at positive grades is weakly rigid and loses weak inextensibility after a positive arrow. The set of all site codes gives a rigid bound. Every weakly rigid subrelation has small or full-code positive extensions, whereas a rigid subrelation at the positive target can have a large proper current code set.

*Write-up: [partitioned-graded-maps-with-free-words](partitioned-graded-maps-with-free-words.html). Address: `partitioned-graded-maps-with-free-words-individuals-singleton#power-and-tameness-one-individual`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 27 November 2026.*

### Holds □Self-Atomicity, □Strong Actuality, □Atoms are strong atoms, □Inextensible Comprehension, □Truths are ND-necessary. Fails Atomicity (type t).

A single occupied tuple, grade and word defines a self-atom. A positive-grade occurrence splits by changing a fresh C-input, so genuine atoms are singletons of one grade-zero address. These transport to atoms or bottom, and the identity-only truth is a true strong atom which witnesses ND-necessity of every truth. A current-only extension gives an inextensible coextension.

*Write-up: [partitioned-graded-maps-with-free-words](partitioned-graded-maps-with-free-words.html). Address: `partitioned-graded-maps-with-free-words-individuals-singleton#grading-and-atoms-one-individual`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 27 November 2026.*

### Holds □Countable Boolean Completeness, Modal Well-Ordering, □Axiom of Infinity (type t). Fails Boolean Completeness (type t), Potential Infinity (type e).

The countable union of pins is a pin. A large family distinguished on the unrestricted C sites lacks a scalar join. Constant extensions provide necessary well-orders. There are infinitely many propositions and the standard numeral cut is admitted. The unique individual remains the only individual at every point.

*Write-up: [partitioned-graded-maps-with-free-words](partitioned-graded-maps-with-free-words.html). Address: `partitioned-graded-maps-with-free-words-individuals-singleton#countability-and-orders-one-individual`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 27 November 2026.*

### Holds Mathematical Possibilism, Second-Order Analytic Necessitism.

Singleton individuals give a finite ordinal benchmark. Every infinite current carrier contains a countably infinite power-closed set larger than the benchmark, while the grade-zero word atoms realize every finite Boolean interval. At each relational type leftmost-letter labels encode continuum many objects that stay distinct. Their exact subsets of tuples, and the family of all such exact relations at each finite arity, depend only on the word, so they form rigid real structures and their represented powers.

*Write-up: [partitioned-graded-maps-with-free-words](partitioned-graded-maps-with-free-words.html). Address: `partitioned-graded-maps-with-free-words-individuals-singleton#small-algebras-and-real-labels-one-individual`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 27 November 2026.*

### Holds Logical Necessity.

Give each realizable sentence over Σ (with each realizable assignment to its constants) its own last letter and choose a realizing assignment at the sole object. With one individual there is nothing to choose for the individual names. With moving individuals choose a coefficient whose map is surjective (on the relevant pin) and sends the initially distinct names to the assignment's values: a positive-grade surjection for graded maps; a grade-zero surjection fixing $B$ when the pair is preserved, with the relational witnesses lifted by a right inverse fixing $B$; for partitioned maps a positive-grade map, surjective on the unrestricted part $C_0$ in which the names start. Lift the relational witnesses along it by choosing preimages of their pins. On the words ending in the letter put the lifted profiles, after stripping off the letter, and the empty extension elsewhere; the letters are not the distinguished letter of the two-colour model, so its colour observation is preserved, and the bit of the involution model is kept. Each constant unites at most $\kappa$ pins, of size at most $\kappa$ (for truncations, of size below $\lambda$, by the regularity of $\lambda$; in the two-colour model, whose pins are countable, a witness tuple is chosen once for each pure matrix, type tuple and pattern of repeated names, of which there are countably many, so each constant's pins have countable union). Transport along the letter, with the chosen coefficient, realizes the whole assignment at once; with one object, a Σ-sentence is possible iff it is true under some interpretation, which gives Logical Necessity.

*From the group *Pinned coefficients with free words*, shared argument `pinned-coefficients-with-free-words#logical-necessity`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-26.*

### Holds □Countable Boolean Completeness.

The external set of standard numeral values at any base type is an admitted current inductive extension, with constant extensions and the empty pin. All current internal numbers therefore belong to this at most countable set. A countable family's nonempty, pairwise disjoint numerical fibers then show that it is externally at most countable. Its rowwise union is admitted by taking the union of a countable choice of pins (still of size at most $\kappa$, countable in the two-colour model, or below $\lambda$ for truncations), and it is the least upper bound, entailment being inclusion at each arrow. The argument holds at the sole object, so necessarily.

*From the group *Pinned coefficients with free words*, shared argument `pinned-coefficients-with-free-words#countable-joins`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-26.*

### Holds □Strong Actuality.

The proposition true at the identity alone is admitted and true. Its transport along an arrow $h$ is true exactly at the arrows $j$ with $jh=1$: at most one arrow, since $jh=1$ needs the empty word and the identity's observation on both sides (with grade-zero coefficients only the identity, with multisets only the empty one) and leaves at most the inverse of a unit, such as the involution's bit. So the transport is a singleton or bottom, and at every arrow it entails each proposition or its complement. So it is a true strong atom, at the sole object, and Strong Actuality holds necessarily.

*From the group *Pinned coefficients with free words*, shared argument `pinned-coefficients-with-free-words#identity-only-atom`. It requires that The identity is the only arrow with its word, its observation and its coefficient's values on some pin, so the proposition true at the identity alone is admitted. Here: Only the identity map occurs at grade zero, so the empty pin isolates the identity among the arrows of grade zero and empty word. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-26.*

### Holds □Truths are ND-necessary.

Let $q$ be true only at the identity. At every proper arrow its transport is bottom, since no proper arrow has a left inverse, so for every currently true $p$ the identity witnesses $q$ and every arrow satisfies $\Diamond q\to p$. Thus $p$ is ND-necessary. The universally quantified pure sentence holds throughout the model.

*From the group *Pinned coefficients with free words*, shared argument `pinned-coefficients-with-free-words#identity-only-guard`. It requires that The identity is the only arrow with its word, its observation and its coefficient's values on some pin, so the proposition true at the identity alone is admitted. Here: Only the identity map occurs at grade zero, so the empty pin isolates the identity among the arrows of grade zero and empty word. It requires that No arrow other than the identity has a left inverse: $jh=1$ only if $h=1$. Here: Grades add and words concatenate, so $jh=1$ forces grade zero and the empty word on both sides, where the only coefficient is the identity. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-26.*

### Holds Modal Well-Ordering.

Constant extensions of an external well-order of a type, with the empty pin, form a single relation that well-orders the type at every arrow.

*From the group *Pinned coefficients with free words*, shared argument `pinned-coefficients-with-free-words#constant-extension-well-orders`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-27.*

### Fails .3.

Let $h\in p\setminus q$ and $h^{\prime}\in q\setminus p$. Since $p$ is persistent, every world after $h$ is in $p$, so $\Box p\land\neg q$ holds at $h$; symmetrically $\Box q\land\neg p$ holds at $h^{\prime}$. So $\Diamond(\Box p\land\neg q)\land\Diamond(\Box q\land\neg p)$ holds at the evaluation point, against .3. This is incomparable-dot-three without fullness: in a full model the sets of worlds after two incomparable arrows are such propositions, and in a restricted model it is enough that some persistent propositions cross, such as the sets of arrows identifying two given points.

*General argument `arguments/crossing-persistent-dot-three`. It requires that Two propositions $p,q$ at the evaluation object are persistent, $h\in p$ implying $m\circ h\in p$ for every arrow $m$ out of the target of $h$ (and likewise for $q$), and neither includes the other. Here: The two propositions of disjoint-persistent-propositions. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails □.3.

The argument crossing-persistent-dot-three at the identity of that object refutes .3 there; an arrow into it is a world at which .3 fails.

*General argument `arguments/crossing-persistent-necessary-dot-three`. It requires that At some object reachable from the evaluation point, two persistent propositions neither of which includes the other, as in crossing-persistent-propositions. Here: At the sole object, as in crossing-persistent-propositions. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails .2.

At a world $h$ in $p$ every later world is in $p$, so $\Box p$ holds there; at a world $h^{\prime}$ in $q$ every later world is in $q$ and so outside $p$, so $\Box\neg p$ holds there. So $\Diamond\Box p\land\Diamond\Box\neg p$ holds at the evaluation point, against .2. This is undirected-dot-two without fullness: in a full model the sets of worlds after two arrows with no common later world are such propositions.

*General argument `arguments/disjoint-persistent-dot-two`. It requires that Two nonempty propositions $p,q$ at the evaluation object are disjoint and persistent: $h\in p$ implies $m\circ h\in p$ for every arrow $m$ out of the target of $h$, and likewise for $q$. Here: For distinct letters $a,b$, the profiles true at the arrows whose word ends in $a$, and in $b$, admitted with the empty pin; a later word keeps the last letter. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails □.2.

The argument disjoint-persistent-dot-two at the identity of that object refutes .2 there; an arrow into it is a world at which .2 fails.

*General argument `arguments/disjoint-persistent-necessary-dot-two`. It requires that At some object reachable from the evaluation point, two nonempty disjoint persistent propositions, as in disjoint-persistent-propositions. Here: At the sole object, as in disjoint-persistent-propositions. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Holds No Pure Contingency.

Closed pure terms denote entities fixed by every arrow (§3.5, p. 58). With a single object, a proposition fixed by every arrow contains every arrow if it contains the identity and no arrow otherwise, so a true closed pure sentence is necessary: the source's one-object No Pure Contingency observation (p. 79), applied to each closed instance.

*Source: Classicism, §3.5, p. 58; p. 79. General argument `arguments/no-pure-contingency-one-object`. It requires that The model is an action model (Classicism, Appendix D), or an intensional action model in the sense of Dorr's draft (Boolean Completeness does not imply Rigid Comprehension), with a single object. Here: There is one object, and the semantics is that of Dorr's intensional action models: a formula holds at an arrow iff it holds at the identity with its parameters transported. By Andrew Bacon and Cian Dorr, 2026-09-17.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic, for every one-object action model; the reason the source's observation holds is spelled out in place of "Boxed positive flags use the source’s explicit one-object No Pure Contingency observation, applied separately to each closed instance."

### Fails Axiom of Infinity (type e), Infinity Schema (type e), Possible Infinity (type e).

No two individuals are distinct, and the numeral $\operatorname{Suc}_e\mathbf{0}_e$ holds of the universal property at type $e$ at every world.

*General argument `arguments/one-individual`. It requires that There is exactly one individual, at every world. Here: There is a single individual at every world. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-02.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic.

### Fails Potential Infinity (type e).

The numeral $\operatorname{Suc}_e\operatorname{Suc}_e\mathbf{0}_e$, a finite cardinality, holds of no property at any world: a property it holds of has two distinct instances, and no two individuals are distinct. So Potential Infinity (type $e$) fails, at that number. This is the strongest of the failures of infinity at type $e$ in such a model, the Axiom of Infinity and Possible Infinity each implying Potential Infinity.

*General argument `arguments/potential-infinity-one-individual`. It requires that There is exactly one individual, at every world. Here: There is a single individual at every world. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*

### Fails McKinsey.

Every world sees a $p$-world and a $\neg p$-world, so $\Box\Diamond p\land\Box\Diamond\neg p$ holds, against McKinsey. This is split-by-a-point-mckinsey for a split proposition of any kind.

*General argument `arguments/split-proposition-mckinsey`. It requires that Some proposition $p$ at the evaluation object is split: after every arrow out of the evaluation object there are a later arrow in $p$ and a later arrow outside it. Here: The profile true at the arrows whose word has even length, admitted with the empty pin: a later arrow can add one letter or two. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails □McKinsey.

The argument split-proposition-mckinsey at the identity of that object refutes McKinsey there; an arrow into it is a world at which McKinsey fails.

*General argument `arguments/split-proposition-necessary-mckinsey`. It requires that At some object reachable from the evaluation point, some proposition is split, as in split-proposition. Here: At the sole object, as in split-proposition. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*


## Sources

- **Graded maps** — The graded maps construction and simultaneous signature gluing in [[graded-maps-free-words-glued-constants]].
- **Pair-preserving graded maps** — The pair-image witness to failure of Tame Rigidity in [[graded-maps-with-a-preserved-pair]].
- **Codex via Kodsi 27 Nov** — OpenAI Codex (GPT-6), prompted by Daniel Kodsi, combined a collapsible large part with a second unrestricted large part, and verified the resulting verdicts.

<p class='cert'>Record: <code>topics/classicism/models/partitioned-graded-maps-with-free-words.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — Section 3.5 and Appendix D, intensional action models
