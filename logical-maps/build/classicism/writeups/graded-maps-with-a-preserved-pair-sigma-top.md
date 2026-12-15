# Graded maps preserving an individual pair [Σ top]

<p class='cert'>Model — Source: Misc.; produced by OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 26 November 2026; recorded by OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 26 November 2026; checked by OpenAI Codex (GPT-6), prompted by Daniel Kodsi, two independent reviews of the construction and its local verdicts, 26 November 2026.</p>

## Package

- **□Countable Boolean Completeness.** Necessarily, every countable property of entities of a relational type has a least upper bound in that type, with countability relative to a type $\sigma$ as in Countable Boolean Completeness; one instance for each $\sigma$.
- **□Atomlessness.** Necessarily, every possible proposition has a possible proposition strictly below it.
- **□Axiom of Infinity (type e).** Necessarily, there are not finitely many individuals.
- **□Axiom of Infinity (type t).** Necessarily, there are not finitely many propositions.
- **Modal Well-Ordering.** Every type, including e, has a relation that is necessarily a well-order of it.
- **No Pure Contingency.** Each closed sentence of the pure language, if true, is necessary. This is a sentence schema, not a quantifier over propositions.
- **No Contingency (signature Σ).** Each closed sentence of the language of the fixed signature Sigma, if true, is necessary. A sentence schema, standing to No Pure Contingency as Possibility Maximalism (signature Σ) stands to Possibility Maximalism (pure).
- **B for sentences of Σ.** The B instance for every closed sentence of the language of the fixed signature Sigma.
- **¬ Weakly Inextensible Comprehension.** Every relation, including a proposition, is coextensive with a weakly inextensible one.
- **¬ Mathematical Possibilism.** At each admitted carrier type, every complete Boolean algebra whose carrier contains no power-closed subcollection strictly larger than the inexact ordinal benchmark over individuals is relationally order-isomorphic to the propositions entailing some proposition.
- **¬ Tame Rigidity.** Every weakly rigid relation, including a proposition, is rigid.
- **¬ Boolean Completeness (type t).** Every property of propositions has a greatest lower bound.
- **¬ BF (type t).** If every proposition necessarily has a property, then necessarily every proposition has it.
- **¬ BF.** The Barcan Formula at every type. The predicate formulation closes the formula schema using lambda abstraction.
- **¬ Analytic Necessitism.** If there could be a real number structure, there is a rigid one that is necessarily a real number structure: rigid numbers and reals, necessarily distinct, with rigid successor and membership. One sentence for each type $\sigma$.
- **¬ Second-Order Analytic Necessitism.** If there could be a real number structure, there is a rigid one, necessarily a real number structure, together with represented powers of every arity up to $n$: rigid properties of rigid relations among the structure's numbers and reals that necessarily represent every relation on them. One sentence for each type $\sigma$ and each $n\ge1$.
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

Fix a signature Σ and an infinite cardinal $\kappa$: $\kappa\ge\max(2^{\aleph_0},|\Sigma|)$. Let $W$ be the [[words-and-coefficients|free monoid]] of finite words on an alphabet of $\kappa$ letters, with empty word $\varepsilon$, and let $C$ be a monoid of [[words-and-coefficients|coefficients]], each a function on an index set $I$: $C$ consists of the pairs $(f,n)$ of a grade and a map $f:I\to I$, $|I|=\kappa^+$, with a distinguished two-element $B\subseteq I$: at grade zero the maps with $f[B]\subseteq B$, at positive grades the maps with $f[I]\subseteq B$. The observation is the grade. There is one object. Its arrows are the pairs $(c,w)$ with $c\in C$ and $w\in W$, composed componentwise, $(c',w')(c,w):=(c'c,w'w)$, the later word prepended; the identity is $(1,\varepsilon)$. The coefficients here are maps of $I$, and the individuals are the members of $I$, moved by them; the individual constants start at distinct individuals. At a relational type an entity is a profile $X$ assigning to each arrow an extension of argument tuples, admitted when one [[pins-and-supports|pin]] $N\subseteq I$ of [[words-and-coefficients|index points]], of size at most $\kappa$ unless the coefficients say otherwise, makes the extensions equal at any two arrows with the same word and the same [[words-and-coefficients|observations]] whose coefficients agree on $N$; at the propositional type the extensions are truth values. Transport is precomposition, $(h\cdot X)_j:=X_{jh}$. In place of gluing, keep the pure reduct of the model so described, with the same arrow action, domains and evaluation point, and let Σ be a single propositional constant denoting $\top$ throughout. A pure formula has the same denotation on every assignment as in the glued model, by induction on terms. Evaluation point: the identity.

A variant of [[graded-maps-free-words-glued-constants]]: grade-zero maps preserve the pair $B$, and positive-grade maps send everything into it.

*A member of the group Pinned coefficients with free words, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Fails Weakly Inextensible Comprehension, Mathematical Possibilism.

Give κ⁺ propositions distinct nonempty-word labels. On grade-zero empty-word arrows let each test whether its own private site stays fixed. For any alleged weakly inextensible coextension of their current family, move a private site outside its pin. Its extension still contains that whole proposition, while an admitted tester omits it there and necessarily accepts every old family member. Countable scalar intersections and full current coding with infinite individuals also exclude the revised-small Cantor regular-open algebra.

*Write-up: [graded-maps-with-a-preserved-pair](graded-maps-with-a-preserved-pair.html). Address: `graded-maps-with-a-preserved-pair-sigma-top#inextensibility-with-moving-word-labels`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-27.*

### Fails Tame Rigidity.

Take the individual property with full grade-zero extensions and extension $B$ at every positive arrow. It is weakly persistent. A tester covering all its old members necessarily must contain every required target: change the image of one fresh input outside its pin and $B$. After a positive arrow its transport is the constant extension at $B$ property. The tester with extensions $g[B]$ covers both current members necessarily, but misses one at a collapse of $B$. Thus the transport fails weak inextensibility.

*Write-up: [graded-maps-with-a-preserved-pair](graded-maps-with-a-preserved-pair.html). Address: `graded-maps-with-a-preserved-pair-sigma-top#tame-rigidity`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 26 November 2026.*

### Holds □Countable Boolean Completeness. Fails Boolean Completeness (type t).

An admitted actual extension of standard numeral values bounds the numbers. Any countable family is externally countable, so the union of its pins supports its rowwise join. A family of grade-zero cylinders indexed by $\kappa^+$ distinct values on one fixed input can test a different fresh input in each fiber. A supremum would require a pin containing all these tested inputs.

*Write-up: [graded-maps-with-a-preserved-pair](graded-maps-with-a-preserved-pair.html). Address: `graded-maps-with-a-preserved-pair-sigma-top#countable-completeness`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 26 November 2026.*

### Fails BF (type t), BF.

All positive arrows send every old individual into $B$ and every old proposition to a $B$-pinned proposition. A tester imposing the corresponding condition only at positive grades admits every old argument necessarily but omits a target.

*Write-up: [graded-maps-with-a-preserved-pair](graded-maps-with-a-preserved-pair.html). Address: `graded-maps-with-a-preserved-pair-sigma-top#ordinary-barcan`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 26 November 2026.*

### Holds □Atomlessness.

A fresh input outside the pin and $B$ can be sent to either member of the pair at any grade. This splits a nonempty proposition at its witnessing grade and word.

*Write-up: [graded-maps-with-a-preserved-pair](graded-maps-with-a-preserved-pair.html). Address: `graded-maps-with-a-preserved-pair-sigma-top#atomlessness`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 26 November 2026.*

### Holds □Axiom of Infinity (type e), □Axiom of Infinity (type t). Fails Analytic Necessitism, Second-Order Analytic Necessitism.

The individual and proposition domains are infinite and their standard numeral cuts are admitted. The individual sort has room for a current ordinary real number structure, but a positive constant map can identify any two distinct individuals, precluding its rigid number sort with necessarily distinct members.

*Write-up: [graded-maps-with-a-preserved-pair](graded-maps-with-a-preserved-pair.html). Address: `graded-maps-with-a-preserved-pair-sigma-top#infinite-domains`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 26 November 2026.*

### Holds □Countable Boolean Completeness.

The external set of standard numeral values at any base type is an admitted current inductive extension, with constant extensions and the empty pin. All current internal numbers therefore belong to this at most countable set. A countable family's nonempty, pairwise disjoint numerical fibers then show that it is externally at most countable. Its rowwise union is admitted by taking the union of a countable choice of pins (still of size at most $\kappa$, countable in the two-colour model, or below $\lambda$ for truncations), and it is the least upper bound, entailment being inclusion at each arrow. The argument holds at the sole object, so necessarily.

*From the group *Pinned coefficients with free words*, shared argument `pinned-coefficients-with-free-words#countable-joins`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-26.*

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

### Fails Witnessed Possibility, Separated Structure, Independence (signature Σ), Maximalism (signature Σ).

Let $c\in\Sigma$ have relational type $\tau$, so $c=\top_\tau$ necessarily. Witnessed Possibility fails for the pure formula $x\ne\top_\tau$, witnessed by $\bot_\tau$ but impossible of $c$; Separated Structure fails since $\lambda x\, .\,x$ and $\lambda x\, .\,\top_\tau$ agree on $c$ and differ; Independence (signature Σ) fails since $c$ denotes what the closed pure term $\top_\tau$ denotes; Distinctness Maximalism (signature Σ) fails since $c=\top_\tau$ is a true identity that C(Σ) does not prove.

*General argument `arguments/sigma-top`. It requires that Every constant of Σ is relational, and each denotes the top element of its type. Here: The sole constant is propositional and denotes top. By Claude Fable 5.1 (Anthropic), at Cian Dorr’s request, 2026-09-22.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic; it uses nothing about the model.

### Fails McKinsey.

Every world sees a $p$-world and a $\neg p$-world, so $\Box\Diamond p\land\Box\Diamond\neg p$ holds, against McKinsey. This is split-by-a-point-mckinsey for a split proposition of any kind.

*General argument `arguments/split-proposition-mckinsey`. It requires that Some proposition $p$ at the evaluation object is split: after every arrow out of the evaluation object there are a later arrow in $p$ and a later arrow outside it. Here: The profile true at the arrows whose word has even length, admitted with the empty pin: a later arrow can add one letter or two. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails □McKinsey.

The argument split-proposition-mckinsey at the identity of that object refutes McKinsey there; an arrow into it is a world at which McKinsey fails.

*General argument `arguments/split-proposition-necessary-mckinsey`. It requires that At some object reachable from the evaluation point, some proposition is split, as in split-proposition. Here: At the sole object, as in split-proposition. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Holds No Contingency (signature Σ), B for sentences of Σ.

Each constant of Σ denotes what the closed pure term $\top_\tau$ of its type denotes, so a closed sentence of the language of Σ denotes what the pure sentence with $\top_\tau$ in place of each constant denotes; if true it is necessary by No Pure Contingency, which holds here. So No Contingency (signature Σ) holds, and B for sentences of Σ with it: a true Σ-sentence is necessary, hence necessarily possible.

*General argument `arguments/sigma-top-npc`. It requires that Every constant of Σ is relational, and each denotes the top element of its type. Here: The sole constant is propositional and denotes top. By Cian Dorr (observation); recorded by Claude Opus 5.5 (Anthropic), 2026-10-02.*

*Revised 2026-10-03 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* The argument sigma-single-top, for Σ a single constant of type $t$ denoting $\top$, stated for every interpretation of Σ by top elements, now that such interpretations have no individual constants. It replaces that argument and nc-sigma-homogeneous, which reached the same verdicts through an individual constant when the model's automorphisms carry every individual to every other. With an individual constant and no such automorphisms the verdicts were unknown in 19 models, and nowhere did the individual constants settle a verdict differently.


## Sources

- **Codex via Kodsi, 26 Nov** — OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 26 November 2026, preserving a pair at grade zero and sending all individuals into it at positive grades.
- **Graded maps and free-word gluing** — The map's graded-maps-free-words-glued-constants and symmetric-surjection-products constructions for bounded pins and last-letter gluing.

<p class='cert'>Record: <code>topics/classicism/models/graded-maps-with-a-preserved-pair.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §§3.4–3.5, pp. 55–61
- **Background: Logical Combinatorialism.** Bacon, Andrew (2020). Logical Combinatorialism. Philosophical Review 129(4), 537–589. As cited in Classicism, §§2.5 and 3.5. Read directly for the import of 22 September 2026; section, footnote and page locators refer to the published pagination. — Appendix A.3
