# Stitched forcing model: ground-model root with a countably closed collapse at its one other world [over L]

<p class='cert'>Model — Source: Continuum Contingency (draft); produced by Neil Barton and Zachary Goodsell (the stitching construction and the bare CH-reversing collapse); OpenAI Codex (GPT-6), prompted by Daniel Kodsi (all-type Analytic Necessitism and the verdicts at the type of sets of reals).; recorded by OpenAI Codex (GPT-6), prompted by Daniel Kodsi; checked by OpenAI Codex (GPT-6), prompted by Daniel Kodsi, independent mathematical review.</p>

## Package

- **Analytic Necessitism.** If there could be a real number structure, there is a rigid one that is necessarily a real number structure: rigid numbers and reals, necessarily distinct, with rigid successor and membership. One sentence for each type $\sigma$.
- **□Rigid Comprehension.** Necessarily, every relation, including a proposition, is coextensive with a rigid one.
- **□Boolean Completeness.** Necessarily, every property of entities of a relational type has a greatest lower bound in that type.
- **□Well-Ordering.** Necessarily, every type, including e, is well-ordered by some relation.
- **□Strong Atomicity (type t).** Necessarily, every possible proposition is entailed by a strong atom, one that is possible and necessarily entails every proposition or its negation.
- **□BF (type t).** Necessarily, if every proposition necessarily has a property, then necessarily every proposition has it.
- **□Self-atoms are strong atoms.** Necessarily, at each relational type, every self-atom is a strong atom: it necessarily entails every entity of the type or its negation.
- **□Truths are ND-necessary.** Necessarily, every truth is ND-necessary. In C this is the identity $\Box_{\ne}=\lambda p\, .\,p$.
- **□Self-atoms are atoms.** Necessarily, at each relational type, every self-atom is an atom.
- **□Atoms are self-atoms (type t).** Necessarily, every atom is a self-atom: necessarily, if it is true, it is an atom.
- **□Atoms are strong atoms (type t).** Necessarily, every atom is a strong atom.
- **□Relational Choice.** Necessarily, every serial binary relation has a functional subrelation.
- **Axiom of Infinity (type e).** There are not finitely many individuals. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **□Atomicity (type t).** Necessarily, every non-bottom proposition has an atom below it.
- **Non-contingency of the Continuum Hypothesis.** Either necessarily every real number structure satisfies the continuum hypothesis, or necessarily every real number structure falsifies it: that every subproperty of the continuum either injects into the natural numbers or is in bijection with the continuum. One sentence for each type $\sigma$.
- **.3.** The axiom .3: of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.
- **□.3.** Necessarily, of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.
- **McKinsey.** The McKinsey axiom: whatever is necessarily possible is possibly necessary.
- **□McKinsey.** Necessarily, whatever is necessarily possible is possibly necessary.
- **.2.** The Geach axiom, or .2: whatever is possibly necessary is necessarily possible.
- **□.2.** Necessarily, whatever is possibly necessary is necessarily possible.
- **Grz.** The Grzegorczyk axiom: every truth could be true and necessarily impossible if false.
- **□Grz.** Necessarily, every truth could be true and necessarily impossible if false.
- **□Axiom of Infinity (type e).** Necessarily, there are not finitely many individuals.
- **¬ Weakly Rigid Power.** If a relation is weakly rigid, so is the property of being a weakly rigid relation that entails it.
- **¬ Rigid Power.** If a relation is rigid, so is the property of being a rigid relation that entails it.
- **¬ Weakly Rigid Weak Rigidity.** Being weakly rigid is a weakly rigid property of relations, including propositions.
- **¬ Rigid Rigidity.** Being rigid is a rigid property of relations, including propositions.
- **¬ BF (relational types).** The Barcan Formula at every relational type, that is, at every type other than e.
- **¬ Intensional Choice.** If a property is necessarily instantiated, then some property entailing it is necessarily uniquely instantiated.
- **¬ Atomicity.** Every non-bottom entity of each relational type has an atom below it.
- **¬ Modal Well-Ordering.** Every type, including e, has a relation that is necessarily a well-order of it.
- **¬ Infinity Schema (type t).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **¬ Atoms are self-atoms.** At each relational type, every atom is a self-atom: necessarily, if it is instantiated, it is an atom.
- **¬ Atoms are strong atoms.** At each relational type, every atom is a strong atom: it necessarily entails every entity of the type or its negation.
- **¬ B for pure sentences.** The B instance for every closed sentence in the pure language.
- **¬ Possible Infinity (type t).** Possibly there are not finitely many propositions: the Axiom of Infinity at this type, under a diamond.
- **¬ Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.
- **¬ Separated Structure.** For each typed nonlogical constant c and closed same-typed terms F,G not containing c, equality after application to c implies equality of F and G.
- **¬ Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **¬ Maximalism (signature Σ).** The Maximalism schema for the fixed nonlogical signature Σ: every closed identity of its language not provable in C(Σ) is false.

## Definition

The stitching construction of Barton and Goodsell (Continuum Contingency, §8). Work in a generic extension $V[G]$ of a ground model $V$ of ZFC by a weakly homogeneous, hence $V$-decisive, forcing $P$ (§7.1): a set of ordinals definable in $V[G]$ from parameters in $V$ lies in $V$.

Here $P$ is the bare countably closed collapse $\operatorname{Col}(\omega_1,2^{\aleph_0})$ of Barton and Goodsell's Theorem 20, whose conditions are the countable partial functions from $\omega_1$ to $(2^{\aleph_0})^V$: the forcing of the second case of [[stitched-ch-reversing]] without its Cohen factor. It adds no countable sequences of ground objects, so no reals, and maps $\omega_1$ onto the old continuum. The signature has a propositional name.

Ground model, fixed for this record: $V$ is Gödel's constructible universe, so that $V[G]=L[G]$; that is, the construction is carried out over $L$, which ZFC proves to be a model of ZFC + $V=L$, so this adds nothing to what the construction presupposes. In particular $V\models\mathrm{CH}$.

Let $C_0$ be the canonical extensional model of $V[G]$ (§7.2.5): one object with its identity arrow, the natural numbers as individuals, two propositions, and at each relational type every function of $V[G]$ between the lower domains, so that its relations of a type are, up to extension, all the subsets in $V[G]$ of the tuples of that type. Call an element of $C_0$ definable when it is definable in $V[G]$ from parameters in $V$. The [[roots-and-entrances|root]] $\hat M$ is built in $V$ (§8.3, Definition 1, with the group $W$ trivial): its individuals are the natural numbers; its propositions are the pairs $\langle a,b\rangle$ of a truth value $a$ at the root and a truth value $b$ at $C_0$; and an element of a relational type at the root is a pair of a function in $V$ on the root domains, which gives its extension at the root, and a definable element of $C_0$ of the same type, which gives its extension at $C_0$, the two compatible in that the $C_0$-coordinate of the function's value at an argument is the definable element applied to the argument's $C_0$-component. Every such pair is in the domain, so a root relation may be any set in $V$ of root tuples together with any definable relation of $C_0$. The [[action-model|action model]] $M$ (§8.4) has the two objects $\hat M$ and $C_0$, their identities, and one arrow $h\colon\hat M\to C_0$, the identity on the individuals, which sends every other element to its $C_0$-component. Truth at the root is the first coordinate, so at the root $\Box p$ holds iff $p$ is true at both objects, and $C_0$ sees only itself. The source works in the full simple type hierarchy; the restriction of its model to the map's relational types is an action model of the same kind. Evaluation point: $\hat M$, at its identity arrow.

Interpretation of Σ, fixed for these records: every constant of Σ is relational, and each denotes the top element of its type.

*A member of the group Stitched forcing models, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds Analytic Necessitism.

A relational type with an individual argument anywhere in its type tree has a ground-coded continuum of root labels with distinct terminal images. Exact images of the natural numbers and reals on these labels give a rigid real number structure at both objects, because the forcing adds no reals. The purely propositional types are finite and individuals remain countable.

*Write-up: [stitched-countably-closed-collapse](stitched-countably-closed-collapse.html). Address: `stitched-countably-closed-collapse-universe-constructible#retained-reals`. By Neil Barton and Zachary Goodsell (the stitching construction and the bare CH-reversing collapse); OpenAI Codex (GPT-6), prompted by Daniel Kodsi (all-type Analytic Necessitism and the verdicts at the type of sets of reals)., 2026-11-26.*

*Revised 2026-12-01 by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr:* Its last sentence, on CH, is now the argument changed-ch, which applies only over a ground where CH fails; this argument applies over every ground.

### Holds □Rigid Comprehension, □Boolean Completeness, □Well-Ordering.

For every ground actual extension its exact terminal image is ground-definable. Pairing the two gives its rigid coextension. Current unions and unions of the corresponding terminal values give both coordinates of each requested join. Each universe has well-orders of its own carriers.

*Write-up: [stitched-countably-closed-collapse](stitched-countably-closed-collapse.html). Address: `stitched-countably-closed-collapse-universe-constructible#exact-images-and-unions`. By Neil Barton and Zachary Goodsell (the stitching construction and the bare CH-reversing collapse); OpenAI Codex (GPT-6), prompted by Daniel Kodsi (all-type Analytic Necessitism and the verdicts at the type of sets of reals)., 2026-11-26.*

### Fails Weakly Rigid Power, Rigid Power, Weakly Rigid Weak Rigidity, Rigid Rigidity, BF (relational types), Intensional Choice, Atomicity, Modal Well-Ordering.

Ground and terminal reals agree, but the collapse adds a subset of that ground set. Weak homogeneity rules out any ground-parameter definition of a new subset. The property of being an old subset tests the power of the rigid universal bound on individual properties and the rigidity predicates. Its complement has no ground-definable singleton or selected element.

*Write-up: [stitched-countably-closed-collapse](stitched-countably-closed-collapse.html). Address: `stitched-countably-closed-collapse-universe-constructible#first-new-subsets`. By Neil Barton and Zachary Goodsell (the stitching construction and the bare CH-reversing collapse); OpenAI Codex (GPT-6), prompted by Daniel Kodsi (all-type Analytic Necessitism and the verdicts at the type of sets of reals)., 2026-11-26.*

### Holds □Strong Atomicity (type t), □BF (type t), □Self-atoms are strong atoms, □Truths are ND-necessary. Fails Infinity Schema (type t).

Propositions are arbitrary truth bits at the two objects; the root-only bit guards every root truth. A self-atom has one root tuple and empty terminal value or empty extension at the root and one definable terminal tuple, and its transport is an atom or bottom.

*Write-up: [stitched-countably-closed-collapse](stitched-countably-closed-collapse.html). Address: `stitched-countably-closed-collapse-universe-constructible#finite-proposition-profile`. By Neil Barton and Zachary Goodsell (the stitching construction and the bare CH-reversing collapse); OpenAI Codex (GPT-6), prompted by Daniel Kodsi (all-type Analytic Necessitism and the verdicts at the type of sets of reals)., 2026-11-26.*

### Holds □Self-atoms are atoms, □Self-atoms are strong atoms, □Atoms are self-atoms (type t), □Atoms are strong atoms (type t).

A root self-atom with a current instance is already an atom and must have exactly that tuple and empty terminal extension. A root self-atom instantiated only at the terminal has a singleton extension there. These entities transport to atoms or bottom. The two terminal truth values and four root truth profiles also give strongness of all propositional atoms.

*Write-up: [stitched-forcing-generic-orbits](stitched-forcing-generic-orbits.html). From the group *Stitched forcing models*, shared argument `stitched-forcing#self-atoms-and-strong-atoms`. By Claude Fable 5.1 (Anthropic), prompted by Cian Dorr, 25 October 2026; corrected by OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 26 November 2026.*

*Revised 2026-11-26 by OpenAI Codex (GPT-6), prompted by Daniel Kodsi, independent mathematical reviews by two further GPT-6 agents:* The 25 October argument also asserted that all higher-type root atoms transport to atoms or bottom. It assumed that an atom of the algebra of ground-parameter-definable subsets is a singleton. The generic-orbit argument gives the opposite verdict in the recorded forcing instances. The two self-atom implications and the propositional cases still hold.

### Fails Atoms are self-atoms, Atoms are strong atoms.

Take the root predicate with empty actual extension whose terminal members are the small-change orbits of ground generics producing this same extension. Weak homogeneity decides every ground-parameter formula about the orbit name, so this definable set has no proper nonempty definable subfamily. It has at least two terminal members. The root predicate is therefore an atom, whereas its instantiated terminal transport splits.

For the bare collapse of stitched-countably-closed-collapse: countably supported coordinate permutations of the collapse act weakly homogeneously. A common range derangement at every coordinate sends the generic to a different orbit. The root predicate for the orbits generating this extension has no definable proper nonempty terminal subpredicate, yet its terminal extension splits.

*Write-up: [stitched-forcing-generic-orbits](stitched-forcing-generic-orbits.html). From the group *Stitched forcing models*, shared argument `stitched-forcing#generic-orbit-atom`. It requires that The forcing admits a ground subgroup $N$ of automorphisms acting weakly homogeneously, and another ground automorphism sending the generic filter outside its $N$-orbit in every generic extension. The forcing set injects in the ground universe into the powerset of the ground reals. Here: Countably supported range permutations of the collapse act weakly homogeneously, and a common fixed-point-free range permutation at every coordinate sends the generic outside its orbit. A countable collapse condition is coded by a sequence of reals, so the set of conditions injects into the powerset of the ground reals. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-26.*

*Revised 2026-12-01 by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr:* The second paragraph is the text of the argument indistinguishable-generics of stitched-countably-closed-collapse (OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 26 November 2026), with the same verdicts, merged here when that model joined the group.

### Holds □Rigid Comprehension.

Lemma 16 of the source, in the map's terms. Write a root relation as the pair of its root extension $E$, a set in $V$ of root tuples, and its $C_0$-extension $g$, a definable relation of $C_0$; transport along $h$ sends it to $g$, and $h[E]$, the set of $C_0$-components of the members of $E$, is definable from the set in $V$ of their names. The relation is persistent iff $h[E]\subseteq g$. It is weakly inextensible iff $g\subseteq h[E]$: the root relation with root extension $E$ and $C_0$-extension $h[E]$ necessarily holds of every member of $E$, so weak inextensibility gives $g\subseteq h[E]$; conversely, a root relation that necessarily holds of each member of $E$ has root extension including $E$ and $C_0$-extension including $h[E]$. So a root relation is weakly rigid iff $g=h[E]$, and then rigid, since at $C_0$, which sees only itself, every relation is rigid. Hence $(E,g)$ is coextensive with the rigid $(E,h[E])$, and Rigid Comprehension holds at the root; at $C_0$ it holds trivially.

*Source: Continuum Contingency, Lemma 16. From the group *Stitched forcing models*, shared argument `stitched-forcing#rigid-comprehension`. By Neil Barton and Zachary Goodsell; in the map's terms by Claude Fable 5.1 (Anthropic), prompted by Zachary Goodsell, 2026-10-19.*

### Holds □Relational Choice.

Lemma 17 of the source. A serial root relation $U$ has, by choice in $V$, a functional subrelation $E_S$ of its root extension; the root relation with root extension $E_S$ and the $C_0$-extension of $U$ is in the domain, lies within $U$ at the root and is functional there, which is all the unboxed principle asks. At $C_0$, $V[G]$ supplies a functional subrelation of any serial relation, and the full domain contains it.

*Source: Continuum Contingency, Lemma 17. From the group *Stitched forcing models*, shared argument `stitched-forcing#relational-choice`. By Neil Barton and Zachary Goodsell; in the map's terms by Claude Fable 5.1 (Anthropic), prompted by Zachary Goodsell, 2026-10-19.*

### Holds Axiom of Infinity (type e).

The individuals are the natural numbers at both objects (Lemma 15 of the source). At the root the finite cardinalities of type $(et)t$ are the numerals $\operatorname{Suc}^k\mathbf 0$: the root property of cardinalities whose root extension is the set of numerals, with the corresponding definable property at $C_0$, holds of $\mathbf 0$ and is closed under successor, so every finite cardinality is a numeral; and the $k$-th numeral holds of a root property of individuals iff its root extension has exactly $k$ members, which the universal property has not.

*Source: Continuum Contingency, Lemma 15. From the group *Stitched forcing models*, shared argument `stitched-forcing#axiom-of-infinity-e`. By Neil Barton and Zachary Goodsell; in the map's terms by Claude Fable 5.1 (Anthropic), prompted by Zachary Goodsell, 2026-10-19.*

### Holds □Atomicity (type t).

Theorem 21 of the source, with the trivial group. The root has four propositions, the pairs of a truth value at the root and one at $C_0$, ordered coordinatewise, and $C_0$ has two; both algebras are finite, hence atomic.

*Source: Continuum Contingency, Theorem 21. From the group *Stitched forcing models*, shared argument `stitched-forcing#atomicity-t`. By Neil Barton and Zachary Goodsell; in the map's terms by Claude Fable 5.1 (Anthropic), prompted by Zachary Goodsell, 2026-10-19.*

### Holds □BF (type t).

Both propositions of $C_0$ are transports of root propositions, so a property of propositions at the root that necessarily holds of every root proposition holds at $C_0$ of both propositions there; at $C_0$, which sees only itself, BF is trivial.

*From the group *Stitched forcing models*, shared argument `stitched-forcing#barcan-t`. By Claude Fable 5.1 (Anthropic), prompted by Zachary Goodsell, 2026-10-19.*

### Holds □Truths are ND-necessary.

At the root let $q$ be the proposition true at the root alone. $\Diamond q$ is true at the root and false at $C_0$, so for any truth $p$, $\Box(\Diamond q\to p)$ holds, and $q$ witnesses $\Box_{\ne}p$. At $C_0$, where necessity is truth, $\top$ witnesses $\Box_{\ne}p$ for every truth $p$.

*From the group *Stitched forcing models*, shared argument `stitched-forcing#truths-are-nd-necessary`. By Claude Fable 5.1 (Anthropic), prompted by Zachary Goodsell, 2026-10-19.*

### Fails Infinity Schema (type t).

The root has four propositions, so the instance of the schema asking for five pairwise distinct ones fails.

*From the group *Stitched forcing models*, shared argument `stitched-forcing#infinity-t`. By Claude Fable 5.1 (Anthropic), prompted by Zachary Goodsell, 2026-10-19.*

### Holds Non-contingency of the Continuum Hypothesis.

At each object, every real number structure satisfies the continuum hypothesis iff the universe that object is built in does: at the root $V$, at $C_0$ $V[G]$. At $C_0$ this is because $C_0$ is the full extensional model of $V[G]$ over the natural numbers: a real number structure there has a copy of the natural numbers for its numbers and, every property and every relation of $V[G]$ being available, a real for each set of them in $V[G]$, so it has $V[G]$'s continuum, and its satisfying CH is CH in $V[G]$. At the root it is because every set in $V$ of root tuples is the root extension of a root relation, whatever its $C_0$-extension: so the root, read at the root, is the full hierarchy of $V$ over its domains, and the same reasoning applies in $V$. Real number structures exist at both objects, at type $et$ (see the argument for the failure of Analytic Necessitism, or take $\mathcal P(\mathbb N)$ for the reals at $C_0$, with the singletons for numbers). When $P$ leaves CH unchanged, every real number structure, of any type, satisfies CH at both objects, or every one falsifies it at both; since the root sees exactly the two objects, one of the two disjuncts holds there.

*From the group *Stitched forcing models*, shared argument `stitched-forcing#continuum-hypothesis-preserved`. It requires that The continuum hypothesis has the same truth value in $V[G]$ as in $V$. Here: CH holds in $L$, and in $L[G]$, the collapse adding no reals and preserving $\omega_1$. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-25.*

*Revised 2026-11-26 by Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell:* Reworded for real number structures as numbers and reals with a membership relation (Background, Analysis), in place of complete ordered fields. The verdict is unchanged.

### Holds .3.

Suppose $\Box p\land\neg q$ holds at an arrow $h$ and $\Box q\land\neg p$ at $h^{\prime}$. They are comparable; if $h^{\prime}=m\circ h$, then $\Box p$ at $h$ gives $p$ at $h^{\prime}$, and if $h=m\circ h^{\prime}$, then $\Box q$ at $h^{\prime}$ gives $q$ at $h$. Either way a contradiction, so the no-branching form of .3 holds. No fullness is needed.

*General argument `arguments/comparable-dot-three`. It requires that Any two arrows $h,h^{\prime}$ out of the evaluation object are comparable: $h^{\prime}=m\circ h$ or $h=m\circ h^{\prime}$ for some arrow $m$. Here: The arrows out of $\hat M$ are $1$ and $h=h\circ1$. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Holds □.3.

The argument comparable-dot-three at the identity of every reachable object gives .3 there, so .3 is necessary.

*General argument `arguments/comparable-necessary-dot-three`. It requires that At every object reachable from the evaluation point, any two arrows out of it are comparable, one a left multiple of the other. Here: Out of $\hat M$ the arrows are $1$ and $h$; out of $C_0$ only $1$. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Holds McKinsey.

At a dead end $h$ the only world seen is $h$ itself, so for every proposition $p$ at the evaluation object, $\Box p$ holds at $h$ if $p$ does and $\Box\neg p$ if not. So $\Diamond(\Box p\lor\Box\neg p)$ holds at the evaluation point for every $p$: the settled form of McKinsey. No fullness is needed.

*General argument `arguments/dead-end-mckinsey`. It requires that Some arrow $h$ out of the evaluation object is a dead end, a world that sees only itself: $m\circ h=h$ for every arrow $m$ out of its target. Here: $h$, since $C_0$ has only its identity. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-09.*

### Holds □McKinsey.

The argument dead-end-mckinsey at the identity of every reachable object gives McKinsey there; a closed sentence holds at an arrow out of the evaluation object just when it holds at the identity of the arrow's target, so McKinsey is necessary.

*General argument `arguments/dead-end-necessary-mckinsey`. It requires that Out of every object reachable from the evaluation point there is a dead-end arrow $h$, with $m\circ h=h$ for every arrow $m$ out of its target. Here: $h$ out of $\hat M$, and the identity of $C_0$. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-09.*

### Holds .2.

Suppose $\Box p$ holds at an arrow $h$, so $p$ holds at every $m\circ h$. Every arrow $h^{\prime}$ has a later world $m^{\prime}\circ h^{\prime}=m\circ h$ in common with $h$, at which $p$ holds; so $\Box\Diamond p$ holds at the evaluation point. This is .2, and no fullness is needed.

*General argument `arguments/directed-dot-two`. It requires that Any two arrows $h,h^{\prime}$ out of the evaluation object have a common later world: $m\circ h=m^{\prime}\circ h^{\prime}$ for some arrows $m,m^{\prime}$. Here: Every arrow out of $\hat M$ leads to $h$. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-09.*

### Holds □.2.

The argument directed-dot-two at the identity of every reachable object gives .2 there, so .2 is necessary.

*General argument `arguments/directed-necessary-dot-two`. It requires that At every object reachable from the evaluation point, any two arrows $h,h^{\prime}$ out of it have a common later world, $m\circ h=m^{\prime}\circ h^{\prime}$ for some arrows $m,m^{\prime}$. Here: Out of $\hat M$ every arrow leads to $h$; $C_0$ has one arrow. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-09.*

### Fails B for pure sentences.

The pure sentence $\exists p_1\ldots p_n\bigwedge_{i<j}p_i\ne p_j$ is true at the evaluation object and false at the world $V$ after it and at every world after $V$; so $\Diamond$ of it is false at $V$, and $\Box\Diamond$ of it false at the evaluation object. (The chain's own argument of 25 September, stated once.)

*General argument `arguments/fewer-propositions-after`. It requires that For some $n$, the evaluation object has $n$ distinct propositions, while some world after it, and every world after that one, has fewer. Here: The root has four propositions; $C_0$, after which there is only itself, has two. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-06.*

### Fails Possible Infinity (type t).

At a world with $n$ propositions, the numeral $\operatorname{Suc}^n_t\mathbf{0}_t$, a finite cardinality, holds of the universal property of propositions, so the Axiom of Infinity at type $t$ fails there. It fails at every world, so Possible Infinity at type $t$ fails.

*General argument `arguments/finitely-many-propositions-everywhere`. It requires that There are finitely many propositions at every object reachable from the evaluation point. Here: The root has four propositions and $C_0$ two. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-06.*

### Holds Grz.

Let $p$ be a proposition true at the evaluation point, and $x$ a maximal member of the set of worlds where $p$ holds. If a world $y$ after $x$ had $\neg p$ and a world $z$ after $y$ had $p$, then $z$ would be after $x$ and in the set, so $z=x$ by maximality; then $x$ and $y$ are each after the other, so $y=x$ by antisymmetry, against $\neg p$ at $y$. So $p\land\Box(\neg p\to\Box\neg p)$ holds at $x$, and Grz holds. Grz is valid on such a frame, so no fullness is needed: it holds whatever propositions the domain contains. Maximal members are taken outright, so no choice is used.

*General argument `arguments/maximal-partial-order-grz`. It requires that The arrows out of the evaluation object, each seeing its later arrows $m\circ h$, form a partial order in which every nonempty set of arrows has a maximal member: no two distinct arrows are each later than the other, and every nonempty set contains an arrow after which no other member of the set comes. Here: The worlds are $1$ and $h$, and $h$ sees only itself. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-09.*

### Holds □Grz.

The argument maximal-partial-order-grz at the identity of every reachable object gives Grz there, so Grz is necessary.

*General argument `arguments/maximal-partial-order-necessary-grz`. It requires that At every object reachable from the evaluation point, the arrows out of it form a partial order in which every nonempty set has a maximal member, as in maximal-partial-order. Here: At $\hat M$ the worlds are $1$ and $h$; $C_0$ has one world. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-09.*

### Holds □Axiom of Infinity (type e).

In an action model a closed sentence holds at an arrow out of the evaluation object exactly when it holds at the identity arrow of the arrow's target, closed terms denoting entities that every arrow carries to the corresponding denotations at its target (in a one-world or Kripke-style model, the reachable objects are the worlds the evaluation point sees); so it suffices that the Axiom of Infinity at type $e$ holds at the identity arrow of every reachable object $v$. Fix such a $v$, and let $\Phi$ be the entity of type $(et)t$ in the domain at $v$ that holds there of exactly the properties with finite extension. The domain is closed under the operations defined by closed terms, so it contains $W:=\lambda Y^{(et)t}\, .\,\forall X^{et}\, .\,YX\to\Phi X$, which holds at $1_v$ of exactly the cardinalities holding there only of properties with finite extension. $W$ holds of $\mathbf 0_e$, which holds only of properties with empty extension. It passes from $Y$ to $\operatorname{Suc}_e Y$: if $\operatorname{Suc}_e Y$ holds of $X$, then $Xy$ and $Y(\lambda u\, .\,Xu\land u\ne y)$ for some $y$, and since identity at $e$ is literal at $1_v$ the extension of $\lambda u\, .\,Xu\land u\ne y$ is that of $X$ less $y$, which is finite as $W$ holds of $Y$; so $X$ has finite extension. Hence every $Z$ that is a finite cardinality at $1_v$ falls under $W$, and does not hold of $\lambda u\, .\,\top$, whose extension, all the individuals at $v$, is infinite. The step from the domain's entity $\Phi$ is what rules out a nonstandard finite cardinality: without it the impredicative ancestral ranges only over the domain's properties of cardinalities, which need not include one that excludes the universal property. No choice is used: "finite" means in bijection with a natural number, and an infinite set need not be Dedekind infinite.

*General argument `arguments/necessary-axiom-of-infinity-individuals`. It requires that At every object $v$ reachable from the evaluation point, and for $\sigma=e$ and $\sigma=t$: identity at type $\sigma$ is literal at the identity arrow of $v$, and some entity of type $(\sigma t)t$ in the domain at $v$ holds, at the identity arrow of $v$, of exactly those entities of type $\sigma t$ in the domain there whose extension at that arrow is finite. Extensional fullness at every object gives this, and so does codomain-intensions, the intension with value $S_U$ at every arrow into $U$ being in the domain for any sets $S_U$. Here: At $C_0$, whose domains hold every function of $V[G]$ between the lower domains, the function true of exactly the entities with finite extension is in the domain, and definable without parameters; so are the singletons, making identity literal. At the root, the function in $V$ sending a root entity of type $\sigma t$ to the proposition whose root coordinate says that its root extension is finite and whose $C_0$-coordinate is that definable function applied to its $C_0$-component is compatible with it, so the pair is in the domain, finiteness being absolute between $V$ and $V[G]$; the singleton of a root tuple, with the definable singleton of its $C_0$-component, is in the domain too. It requires that There are infinitely many individuals at every object reachable from the evaluation point. Here: The individuals are the natural numbers at both objects. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-31.*

### Fails Witnessed Possibility, Separated Structure, Independence (signature Σ), Maximalism (signature Σ).

Let $c\in\Sigma$ have relational type $\tau$, so $c=\top_\tau$ necessarily. Witnessed Possibility fails for the pure formula $x\ne\top_\tau$, witnessed by $\bot_\tau$ but impossible of $c$; Separated Structure fails since $\lambda x\, .\,x$ and $\lambda x\, .\,\top_\tau$ agree on $c$ and differ; Independence (signature Σ) fails since $c$ denotes what the closed pure term $\top_\tau$ denotes; Distinctness Maximalism (signature Σ) fails since $c=\top_\tau$ is a true identity that C(Σ) does not prove.

*General argument `arguments/sigma-top`. It requires that Every constant of Σ is relational, and each denotes the top element of its type. Here: This is the interpretation the definition fixes. By Claude Fable 5.1 (Anthropic), at Cian Dorr’s request, 2026-09-22.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic; it uses nothing about the model.


## Sources

- **Continuum Contingency** — Neil Barton and Zachary Goodsell, Continuum Contingency, §7.1, §7.2.5 and §8, Definition 1, Lemmas 15–19 and Theorem 20.
- **Stitched CH-reversing model** — Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 25 October 2026, stitched-ch-reversing, noting that the bare collapse preserves reals.

<p class='cert'>Record: <code>topics/classicism/models/stitched-countably-closed-collapse.yaml</code></p>

## Paper references

- **Proof: Continuum Contingency.** Barton, Neil, and Zachary Goodsell. Continuum Contingency. Draft dated 14 October 2026, 47 pages. Stitches a ground model of set theory to the canonical model of a forcing extension to show that Classicism with □Rigid Comprehension, □Relational Choice and an axiom of infinity is consistent with first- and second-order continuum contingency, together with □Atomicity at type t (Theorem 21) or with Recombination (Theorem 22, which refutes Atomicity at type t, Corollary 23); formalizes the coin-toss argument (Theorem 9). Read directly on 19 October 2026; locators refer to this draft. — §7.1, §7.2.5 and §8, Definition 1, Lemmas 15–19 and Theorem 20
