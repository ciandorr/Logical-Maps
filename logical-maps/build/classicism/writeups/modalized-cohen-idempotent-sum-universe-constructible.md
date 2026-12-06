# Modalized domains: Cohen–idempotent rooted sum [built in L]

<p class='cert'>Model — Source: Modalized Domains (2026); produced by Andrew Bacon and Claude Opus 5.5 (Anthropic); recorded by OpenAI Codex, prompted by Andrew Bacon, 21 October 2026.</p>

## Package

- **Strong Actuality.** There is a true strong atom: a true proposition that necessarily entails every proposition or its negation.
- **□Strong Actuality.** Necessarily, there is a true strong atom: a true proposition that necessarily entails every proposition or its negation.
- **□Rigid Comprehension.** Necessarily, every relation, including a proposition, is coextensive with a rigid one.
- **□Intensional Choice.** Necessarily, if a property is necessarily instantiated, then some property entailing it is necessarily uniquely instantiated.
- **Axiom of Infinity (type e).** There are not finitely many individuals. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **Axiom of Infinity (type t).** There are not finitely many propositions. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **□Truths are ND-necessary.** Necessarily, every truth is ND-necessary. In C this is the identity $\Box_{\ne}=\lambda p\, .\,p$.
- **□Relational Choice.** Necessarily, every serial binary relation has a functional subrelation.
- **Non-contingency of the Continuum Hypothesis.** Either necessarily every real number structure satisfies the continuum hypothesis, or necessarily every real number structure falsifies it: that every subproperty of the continuum either injects into the natural numbers or is in bijection with the continuum. One sentence for each type $\sigma$.
- **¬ Self-Atomicity (type t).** Every possible proposition is entailed by a self-atom: a possible proposition that necessarily, if true, is an atom, that is, one that entails that it is the actual world.
- **¬ Atoms are self-atoms (type t).** Every atom is a self-atom: necessarily, if it is true, it is an atom.
- **¬ Self-atoms are atoms (type t).** Every self-atom is an atom.
- **¬ BF (type t).** If every proposition necessarily has a property, then necessarily every proposition has it.
- **¬ Atomicity (type t).** Every non-bottom proposition has an atom below it.
- **¬ ND (type t).** Distinct propositions are necessarily distinct.
- **¬ Rigid Power.** If a relation is rigid, so is the property of being a rigid relation that entails it.
- **¬ Mathematical Possibilism.** At each admitted carrier type, every complete Boolean algebra whose carrier contains no power-closed subcollection strictly larger than the inexact ordinal benchmark over individuals is relationally order-isomorphic to the propositions entailing some proposition.
- **¬ B for pure sentences.** The B instance for every closed sentence in the pure language.
- **¬ Analytic Necessitism.** If there could be a real number structure, there is a rigid one that is necessarily a real number structure: rigid numbers and reals, necessarily distinct, with rigid successor and membership. One sentence for each type $\sigma$.
- **¬ Necessity of Analysis.** Every first-order analytical sentence is either true in every real number structure in every possible world or false in every real number structure in every possible world. One sentence for each type $\sigma$ and each first-order analytical sentence.
- **¬ □Potential Infinity (type e).** Necessarily, for every natural number there could be at least that many individuals.
- **¬ □Potential Infinity (type t).** Necessarily, for every natural number there could be at least that many propositions.
- **¬ □Axiom of Infinity (type e).** Necessarily, there are not finitely many individuals.
- **¬ □Axiom of Infinity (type t).** Necessarily, there are not finitely many propositions.

## Definition

Carry out the entire construction inside Gödel's constructible universe L. The algebras, domains and evaluations are those formed in L. Use the one-element family consisting of the Cohen algebra RO(Fn(ω,2)). Form M_C ⊕ M_k by Definition 5.2. M_C is the full modalized-domain model on the forcing frame of the Cohen algebra, with constant individuals ω. M_k is the rooted Kripke modalized-domain model obtained by unravelling the full one-object action model on the monoid {1,k}, k²=k, with a single individual ([[full-idempotent-monoid]]), as in §5.3. The new refinement-isolated root sees both components and itself. Actual individuals are a disjoint copy of ω, mapping identically into M_C and constantly to the sole individual of M_k. Underlying domains, component projections and root partial identities are those of Definition 5.2, not the full function-space construction. Evaluate at the new root. Interpret any relational signature constants as top; no signature verdict is recorded.

*A member of the group Modalized domains on possibility frames, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds Strong Actuality, □Strong Actuality. Fails Self-Atomicity (type t), Atoms are self-atoms (type t), Self-atoms are atoms (type t).

In the chain component $M_k$, the unravelling of the idempotent monoid, the proposition $q$ true at $a_1,a_2,\ldots$ and false at $a_0$ exists at $a_0$ and is an atom there, its only parts existing at $a_0$ being itself and bottom; but at $a_1$ it is identical to $\top$, which has the strict nonzero part $\{a_1\}$ there, so $q$ is not an atom at $a_1$ and not a self-atom. The root proposition with chain component $q$ and the other components bottom is therefore an atom at the root that is not a self-atom, with no self-atom below it: Atoms are self-atoms (type t) and Self-Atomicity (type t) fail. The root proposition with the Cohen component the whole cloud and the rest bottom is a self-atom (the argument self-atoms of the cloud models) with no atom below it, so Self-atoms are atoms (type t) fails. Strong Actuality holds at the root, whose singleton is the true atom and is seen by no other point, so transports to bottom everywhere; at the chain points the singleton of the point is the true atom and is likewise unseen from later points; and at the cloud points every proposition is $\top$ or $\bot$, so the true atom decides everything. Hence □Strong Actuality holds.

*By Claude Fable 5.1 (Anthropic), prompted by Cian Dorr, 25 October 2026.*

### Holds □Rigid Comprehension, □Intensional Choice.

The Cohen component is rigidifiable and admits global choice by Lemma 5.5(a). The idempotent action model validates □RC, is extensionally full at its root, and validates □IC by the natural selector constructed in Lemma 5.7. Its unravelled modalized-domain model therefore satisfies Lemma 5.5(b). The transfer theorem 5.6(b,c) gives RC and IC at the new root and throughout both components, hence □RC and □IC.

*Source: Modalized Domains on Possibility Frames, Lemmas 5.5 and 5.7; Theorems 5.6(b,c) and 5.8, pp. 24–27. [Paper](https://andrew-bacon.github.io/techdoc/modalized-domains.pdf) By Andrew Bacon and Claude Opus 5.5 (Anthropic), 2026-10-21.*

### Fails BF (type t).

In the full action model on {1,k}, k sends every proposition to top or bottom while four propositions remain available at the target. Thus its action at t is not surjective and BF_t fails (Lemma 5.7(c)). Unravelling preserves the relevant truth at its minimal root. Theorem 5.6(d) lifts a witnessing predicate to the rooted sum, using top in the other component and an everywhere-true root extension. All actual propositions satisfy it necessarily, while universal instantiation fails in the idempotent component.

*Source: Modalized Domains on Possibility Frames, Theorem 5.6(d), Lemma 5.7(c), and Theorem 5.8, pp. 25–27. [Paper](https://andrew-bacon.github.io/techdoc/modalized-domains.pdf) By Andrew Bacon and Claude Opus 5.5 (Anthropic), 2026-10-21.*

### Fails Atomicity (type t).

The everywhere-existing propositions of the Cohen component form its atomless complete Boolean algebra. Extend its top to be false at the new root and in the other component. It is a nonzero actual proposition with no atom below it, by Theorem 5.6(f).

*Source: Modalized Domains on Possibility Frames, Theorems 5.6(f) and 5.8, pp. 25–27. [Paper](https://andrew-bacon.github.io/techdoc/modalized-domains.pdf) By Andrew Bacon and Claude Opus 5.5 (Anthropic), 2026-10-21.*

### Fails ND (type t).

S and S minus the new root exist there and are distinct, but have identical component projections and hence are identical throughout both components. Theorem 5.6(e) gives failure of ND_t.

*Source: Modalized Domains on Possibility Frames, Theorems 5.6(e) and 5.8, pp. 25–27. [Paper](https://andrew-bacon.github.io/techdoc/modalized-domains.pdf) By Andrew Bacon and Claude Opus 5.5 (Anthropic), 2026-10-21.*

### Holds Axiom of Infinity (type e), Axiom of Infinity (type t).

As for the cloud models: identity at the root is literal for individuals and propositions, there are infinitely many of each, and every $\sim_r$-closed set of root tuples is the root extension of a relation existing there, with bottom components.

*Address: `modalized-cohen-idempotent-sum-universe-constructible#infinity`. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, in a trawl for cheaply settled verdicts; checked by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-29.*

### Holds □Truths are ND-necessary.

At the root $\{r\}$ is true and possible only at the root; at the Cohen points the box is idle; and full-idempotent-monoid satisfies the boxed principle, so it holds at every point of $M_k$, closed sentences holding there as in that model (Lemma 5.3).

*Address: `modalized-cohen-idempotent-sum-universe-constructible#truth-implies-nd-necessity`. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, in a trawl for cheaply settled verdicts; checked by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-29.*

### Holds □Relational Choice.

At the root, choose for each $\sim_r$-class of inputs of a relation serial there a related class of outputs; the pairs from chosen classes, with bottom components, form a functional subrelation existing at the root. At the Cohen points the model is the full Boolean-valued model, whose type hierarchy is that of $V^B$, a model of ZFC. In $M_k$ it holds by □Relational Choice in full- idempotent-monoid.

*Address: `modalized-cohen-idempotent-sum-universe-constructible#relational-choice`. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, in a trawl for cheaply settled verdicts; checked by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-29.*

### Holds Non-contingency of the Continuum Hypothesis.

At the root and the Cohen points as in modalized-cohen-cloud; the points of $M_k$ have finitely many entities of every type, so no real number structure.

*Address: `modalized-cohen-idempotent-sum-universe-constructible#ch-non-contingent`. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, in a trawl for cheaply settled verdicts; checked by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-29.*

### Fails Rigid Power.

As the group's argument in modalized-atomless-cloud, at type $e\to t$ on the Cohen component, with the rigidifier of Theorem 5.6(b) in place of the check-closure.

*Address: `modalized-cohen-idempotent-sum-universe-constructible#rigid-power`. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, in a trawl for cheaply settled verdicts; checked by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-29.*

### Fails Mathematical Possibilism.

The root algebra has three atoms, $\{r\}$ and the two atoms of the four propositions of $M_k$, and an atomless Cohen part. These four disjoint parts generate a complete sixteen-element algebra, while the propositions below one other than $\top$ form a sixteen-element algebra only if it is a join of four atoms.

*Address: `modalized-cohen-idempotent-sum-universe-constructible#forcing-possibilism`. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, in a trawl for cheaply settled verdicts; checked by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-29.*

### Fails B for pure sentences.

As for the clouds: the negation of Extensionality at $t$ is true at the root and impossible at every Cohen point.

*Address: `modalized-cohen-idempotent-sum-universe-constructible#pure-b`. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, in a trawl for cheaply settled verdicts; checked by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-29.*

### Fails Analytic Necessitism.

At type $e$: at the points of $M_C$, which the root sees, the individuals are $\omega$ with full Boolean-valued domains, so a real number structure is possible. The root also sees the points of $M_k$, each with one individual and finitely many entities of every type, where nothing is a real number structure, whose numbers are infinitely many. So no structure is necessarily a real number structure.

*Address: `modalized-cohen-idempotent-sum-universe-constructible#finite-idempotent-points`. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, checking a proposal made in a survey of filling-in verdicts the same day, 2026-12-03.*

### Fails Necessity of Analysis.

The Cohen algebra occurs as a factor (in the lottery it has size below the strong limit $\mu$). The parameter-free analytical sentence that every real is constructible holds at the isolated root built in $L$. The Cohen factor forces a nonconstructible real. At type $et$ there is a real number structure at the root and a forced one in that factor, so neither necessity disjunct holds. In an arbitrary ground universe the verdict depends on its analytical theory.

*Write-up: [modalized-cloud-analysis](modalized-cloud-analysis.html). From the group *Modalized domains on possibility frames*, shared argument `modalized-atomless-cloud#necessity-of-analysis-constructible`. It requires that The family contains the Cohen algebra $\mathrm{RO}(\mathrm{Fn}(\omega,2))$. Here: The family's one algebra is the Cohen algebra, the component M_C. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, independently checked by a second GPT-6 agent, 2026-11-26.*

*Revised 2026-12-01 by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr:* Merged from the members' own arguments of the same id, whose texts differed only in their first sentence ("Its one factor is the Cohen algebra." for modalized-cohen-cloud; "The Cohen algebra has size below the strong limit $\mu$ and occurs as a factor." for modalized-lottery-cloud).

*Revised 2026-12-02 by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr:* Now also applies to the variant of modalized-cohen-idempotent-sum built in $L$: its Cohen component is the full modalized-domain model on the Cohen algebra, and its refinement-isolated root has every $\sim_r$-closed set of root tuples as a root extension (its argument infinity), so the same two real number structures exist and the same sentence separates them. Text unchanged.

### Fails □Potential Infinity (type e).

Let $v$ and $n$ be as the condition says. By the argument boundedly-many-individuals, with $v$ in place of the evaluation object, Potential Infinity (type $e$) fails at the identity arrow of $v$: the numeral $\operatorname{Suc}^{n+1}_e\mathbf 0_e$ is a finite cardinality there and holds of no property at the identity arrow of any object reachable from $v$. A closed sentence holds at an arrow out of the evaluation object exactly when it holds at the identity arrow of the arrow's target (at the world seen, in a Kripke-style model), so the arrow into $v$ is a world at which Potential Infinity fails, and its necessitation fails at the evaluation point. No choice is used.

*General argument `arguments/boundedly-many-individuals-somewhere`. It requires that There are an object $v$ reachable from the evaluation point and a natural number $n$ such that every object reachable from $v$ has at most $n$ individuals. Here: The points of $M_k$, which the root sees, see only points of $M_k$, each with the single individual of $M_k$. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*

### Fails □Potential Infinity (type t).

As for individuals (the argument boundedly-many-individuals-somewhere), at type $t$. With $v$ and $n$ as the condition says, the numeral $\operatorname{Suc}^{n+1}_t\mathbf 0_t$ is a finite cardinality at $v$ and holds of no property of propositions at the identity arrow of any object reachable from $v$, so Potential Infinity (type $t$) fails at the identity arrow of $v$, and at the arrow into $v$; its necessitation fails at the evaluation point. No choice is used.

*General argument `arguments/boundedly-many-propositions-somewhere`. It requires that There are an object $v$ reachable from the evaluation point and a natural number $n$ such that every object reachable from $v$ has at most $n$ propositions. Here: The points of $M_k$, which the root sees, see only points of $M_k$; $M_k$ unravels the full one-object action model on $\{1,k\}$, so all of them have the same finitely many propositions, those of that model's one object. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*

### Fails □Axiom of Infinity (type e).

At the identity arrow of a reachable object $v$ with $n$ individuals there are not $n+1$ individuals any two of which are distinct, distinctness implying literal distinctness, identity being reflexive. So the Infinity schema at type $e$ fails there, and with it the Axiom of Infinity at type $e$, which implies it in C (axiom-of-infinity-e-implies-infinity-e). A closed sentence holds at an arrow out of the evaluation object exactly when it holds at the identity arrow of the arrow's target (at the world seen, in a Kripke-style model), so the arrow into $v$ is a world at which the Axiom fails, and its necessitation fails at the evaluation point.

*General argument `arguments/finitely-many-individuals-somewhere`. It requires that Some object reachable from the evaluation point has finitely many individuals. Here: The points of $M_k$, which the root sees, have the single individual of $M_k$. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-31.*

### Fails □Axiom of Infinity (type t).

As for individuals (finitely-many-individuals-somewhere), at type $t$: at the identity arrow of a reachable object with $n$ propositions the Infinity schema at type $t$ fails, and so does the Axiom of Infinity at type $t$, which implies it in C (axiom-of-infinity-t-implies-infinity-t); so its necessitation fails at the evaluation point.

*General argument `arguments/finitely-many-propositions-somewhere`. It requires that Some object reachable from the evaluation point has finitely many propositions. Here: $M_k$, which the root sees, unravels the full one-object action model on $\{1,k\}$, so its points have finitely many propositions. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-31.*


## Notes

Theorem B. The chain description in §5.3 is intuition for the unravelling, not a replacement for the source’s action-model construction. No propositionally full world–cloud model is claimed here: Proposition 5.1 explains why that simpler construction cannot refute BF_t. Mathematical evidence is supplied by the cited paper; no independent checker or Lean certificate is asserted.

## Sources

- **Modalized Domains (2026)** — Andrew Bacon and Claude Opus 5.5 (Anthropic), Modalized Domains on Possibility Frames, draft of 20 October 2026, Theorem B; Theorem 5.8, p. 27.

<p class='cert'>Record: <code>topics/classicism/models/modalized-cohen-idempotent-sum.yaml</code></p>

## Paper references

- **Proof: [Modalized Domains on Possibility Frames](https://andrew-bacon.github.io/techdoc/modalized-domains.pdf).** Andrew Bacon and Claude Opus 5.5 (Anthropic), Modalized Domains on Possibility Frames, draft of 20 October 2026. — Theorem B; Theorem 5.8, p. 27
