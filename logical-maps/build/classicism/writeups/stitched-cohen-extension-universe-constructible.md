# Stitched forcing model: ground-model root with a Cohen extension at its one other world [over L]

<p class='cert'>Model — Source: Continuum Contingency (draft); produced by Neil Barton and Zachary Goodsell (the construction, □Rigid Comprehension, Relational Choice, the infinite individual domain, □Atomicity at type t and the failure of Rigid Power at the reals, Lemmas 15–19 and Theorems 20–21); Claude Fable 5.1 (Anthropic), prompted by Zachary Goodsell, 19 October 2026 (the remaining verdicts, in the map's terms); recorded by Claude Fable 5.1 (Anthropic), prompted by Zachary Goodsell, 19 October 2026.</p>

## Package

- **□Self-atoms are atoms.** Necessarily, at each relational type, every self-atom is an atom.
- **□Self-atoms are strong atoms.** Necessarily, at each relational type, every self-atom is a strong atom: it necessarily entails every entity of the type or its negation.
- **□Atoms are self-atoms (type t).** Necessarily, every atom is a self-atom: necessarily, if it is true, it is an atom.
- **□Atoms are strong atoms (type t).** Necessarily, every atom is a strong atom.
- **□Rigid Comprehension.** Necessarily, every relation, including a proposition, is coextensive with a rigid one.
- **□Relational Choice.** Necessarily, every serial binary relation has a functional subrelation.
- **Axiom of Infinity (type e).** There are not finitely many individuals. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **□Atomicity (type t).** Necessarily, every non-bottom proposition has an atom below it.
- **□BF (type t).** Necessarily, if every proposition necessarily has a property, then necessarily every proposition has it.
- **□Truths are ND-necessary.** Necessarily, every truth is ND-necessary. In C this is the identity $\Box_{\ne}=\lambda p\, .\,p$.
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
- **¬ Atoms are self-atoms.** At each relational type, every atom is a self-atom: necessarily, if it is instantiated, it is an atom.
- **¬ Atoms are strong atoms.** At each relational type, every atom is a strong atom: it necessarily entails every entity of the type or its negation.
- **¬ Infinity Schema (type t).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **¬ Rigid Power.** If a relation is rigid, so is the property of being a rigid relation that entails it.
- **¬ Rigid Rigidity.** Being rigid is a rigid property of relations, including propositions.
- **¬ BF (relational types).** The Barcan Formula at every relational type, that is, at every type other than e.
- **¬ Intensional Choice.** If a property is necessarily instantiated, then some property entailing it is necessarily uniquely instantiated.
- **¬ Analytic Necessitism.** If there could be a real number structure, there is a rigid one that is necessarily a real number structure: rigid numbers and reals, necessarily distinct, with rigid successor and membership. One sentence for each type $\sigma$.
- **¬ Necessity of Analysis.** Every first-order analytical sentence is either true in every real number structure in every possible world or false in every real number structure in every possible world. One sentence for each type $\sigma$ and each first-order analytical sentence.
- **¬ B for pure sentences.** The B instance for every closed sentence in the pure language.
- **¬ Possible Infinity (type t).** Possibly there are not finitely many propositions: the Axiom of Infinity at this type, under a diamond.
- **¬ Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.
- **¬ Separated Structure.** For each typed nonlogical constant c and closed same-typed terms F,G not containing c, equality after application to c implies equality of F and G.
- **¬ Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **¬ Maximalism (signature Σ).** The Maximalism schema for the fixed nonlogical signature Σ: every closed identity of its language not provable in C(Σ) is false.

## Definition

The stitching construction of Barton and Goodsell (Continuum Contingency, §8). Work in a generic extension $V[G]$ of a ground model $V$ of ZFC by a weakly homogeneous, hence $V$-decisive, forcing $P$ (§7.1): a set of ordinals definable in $V[G]$ from parameters in $V$ lies in $V$.

Here $P$ is Cohen forcing, which adds one real.

Ground model, fixed for this record: $V$ is Gödel's constructible universe, so that $V[G]=L[G]$; that is, the construction is carried out over $L$, which ZFC proves to be a model of ZFC + $V=L$, so this adds nothing to what the construction presupposes. In particular $V\models\mathrm{CH}$.

Let $C_0$ be the canonical extensional model of $V[G]$ (§7.2.5): one object with its identity arrow, the natural numbers as individuals, two propositions, and at each relational type every function of $V[G]$ between the lower domains, so that its relations of a type are, up to extension, all the subsets in $V[G]$ of the tuples of that type. Call an element of $C_0$ definable when it is definable in $V[G]$ from parameters in $V$. The [[roots-and-entrances|root]] $\hat M$ is built in $V$ (§8.3, Definition 1, with the group $W$ trivial): its individuals are the natural numbers; its propositions are the pairs $\langle a,b\rangle$ of a truth value $a$ at the root and a truth value $b$ at $C_0$; and an element of a relational type at the root is a pair of a function in $V$ on the root domains, which gives its extension at the root, and a definable element of $C_0$ of the same type, which gives its extension at $C_0$, the two compatible in that the $C_0$-coordinate of the function's value at an argument is the definable element applied to the argument's $C_0$-component. Every such pair is in the domain, so a root relation may be any set in $V$ of root tuples together with any definable relation of $C_0$. The [[action-model|action model]] $M$ (§8.4) has the two objects $\hat M$ and $C_0$, their identities, and one arrow $h\colon\hat M\to C_0$, the identity on the individuals, which sends every other element to its $C_0$-component. Truth at the root is the first coordinate, so at the root $\Box p$ holds iff $p$ is true at both objects, and $C_0$ sees only itself. The source works in the full simple type hierarchy; the restriction of its model to the map's relational types is an action model of the same kind. Evaluation point: $\hat M$, at its identity arrow.

Interpretation of Σ, fixed for these records: every constant of Σ is relational, and each denotes the top element of its type.

*A member of the group Stitched forcing models, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds □Self-atoms are atoms, □Self-atoms are strong atoms, □Atoms are self-atoms (type t), □Atoms are strong atoms (type t).

A root self-atom with a current instance is already an atom and must have exactly that tuple and empty terminal extension. A root self-atom instantiated only at the terminal has a singleton extension there. These entities transport to atoms or bottom. The two terminal truth values and four root truth profiles also give strongness of all propositional atoms.

*Write-up: [stitched-forcing-generic-orbits](stitched-forcing-generic-orbits.html). From the group *Stitched forcing models*, shared argument `stitched-forcing#self-atoms-and-strong-atoms`. By Claude Fable 5.1 (Anthropic), prompted by Cian Dorr, 25 October 2026; corrected by OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 26 November 2026.*

*Revised 2026-11-26 by OpenAI Codex (GPT-6), prompted by Daniel Kodsi, independent mathematical reviews by two further GPT-6 agents:* The 25 October argument also asserted that all higher-type root atoms transport to atoms or bottom. It assumed that an atom of the algebra of ground-parameter-definable subsets is a singleton. The generic-orbit argument gives the opposite verdict in the recorded forcing instances. The two self-atom implications and the propositional cases still hold.

### Fails Atoms are self-atoms, Atoms are strong atoms.

Take the root predicate with empty actual extension whose terminal members are the small-change orbits of ground generics producing this same extension. Weak homogeneity decides every ground-parameter formula about the orbit name, so this definable set has no proper nonempty definable subfamily. It has at least two terminal members. The root predicate is therefore an atom, whereas its instantiated terminal transport splits.

For the bare collapse of stitched-countably-closed-collapse: countably supported coordinate permutations of the collapse act weakly homogeneously. A common range derangement at every coordinate sends the generic to a different orbit. The root predicate for the orbits generating this extension has no definable proper nonempty terminal subpredicate, yet its terminal extension splits.

*Write-up: [stitched-forcing-generic-orbits](stitched-forcing-generic-orbits.html). From the group *Stitched forcing models*, shared argument `stitched-forcing#generic-orbit-atom`. It requires that The forcing admits a ground subgroup $N$ of automorphisms acting weakly homogeneously, and another ground automorphism sending the generic filter outside its $N$-orbit in every generic extension. The forcing set injects in the ground universe into the powerset of the ground reals. Here: Finite bit flips act weakly homogeneously on Cohen conditions. Flipping all bits yields another generic outside the finite-flip orbit. The forcing is countable. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-26.*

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

### Fails Rigid Power, Rigid Rigidity.

Lemma 19 of the source, with the universal property of individuals in place of the natural numbers. Let $F:=\lambda x^e\, .\,\top$; it is rigid, its root extension being $\mathbb N$ and its $C_0$-extension $h[\mathbb N]=\mathbb N$. Its power property $P:=\lambda X^{et}\, .\,\operatorname{Rigid}(X)\land X\le F$ is $\lambda X\, .\,\operatorname{Rigid}(X)$, as $X\le F$ is a theorem. By the criterion in the argument for Rigid Comprehension, the rigid root properties of individuals are the pairs $(E,E)$ with $E\subseteq\mathbb N$ in $V$, whose $C_0$-components are the reals of $V$, while at $C_0$ every property is rigid, so the $C_0$-extension of $P$ is the whole power set of $\mathbb N$ in $V[G]$. The root property of properties with the root extension of $P$ and $C_0$-extension $\mathcal P(\mathbb N)^V$, definable from that parameter, necessarily holds of every root instance of $P$, but not, at $C_0$, of a real of $V[G]$ not in $V$, which is rigid there. So $P$ is not weakly inextensible: Rigid Power fails at type $(et)t$ and, $P$ being rigidity itself, Rigid Rigidity fails at type $et$.

*Source: Continuum Contingency, Lemma 19. From the group *Stitched forcing models*, shared argument `stitched-forcing#rigid-power-new-real`. It requires that The forcing $P$ adds a real: some subset of $\mathbb N$ in $V[G]$ is not in $V$. Here: Cohen forcing adds the Cohen real. By Neil Barton and Zachary Goodsell; in the map's terms by Claude Fable 5.1 (Anthropic), prompted by Zachary Goodsell, 2026-10-19.*

*Revised 2026-10-25 by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr:* Moved from stitched-cohen-extension into the group, for every member whose forcing adds a real; the Cohen real of the original text is now any real of $V[G]$ not in $V$, and the appeal to the weak homogeneity of Cohen forcing is to the $V$-decisiveness of $P$.

### Fails BF (relational types).

By the $V$-decisiveness of $P$, a real of $V[G]$ definable there from parameters in $V$ lies in $V$; so the $C_0$-components of the root properties of individuals are exactly the reals of $V$, and a real $c$ of $V[G]$ not in $V$ is the component of none. The root property of properties of individuals whose root extension is everything and whose $C_0$-extension is $\mathcal P(\mathbb N)^V$ necessarily holds of every root property of individuals, but $c$ does not fall under it at $C_0$: BF fails at type $et$.

*From the group *Stitched forcing models*, shared argument `stitched-forcing#barcan-new-real`. It requires that The forcing $P$ adds a real: some subset of $\mathbb N$ in $V[G]$ is not in $V$. Here: Cohen forcing adds the Cohen real. By Claude Fable 5.1 (Anthropic), prompted by Zachary Goodsell, 2026-10-19.*

*Revised 2026-10-25 by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr:* Moved from stitched-cohen-extension into the group, for every member whose forcing adds a real; the Cohen real of the original text is now any real of $V[G]$ not in $V$, and the appeal to the weak homogeneity of Cohen forcing is to the $V$-decisiveness of $P$.

### Fails Intensional Choice.

At type $(et)t$. Let $F$ be the root property of properties of individuals whose root extension is a single root property and whose $C_0$-extension is the reals of $V[G]$ not in $V$. It is necessarily instantiated. A property $G\le F$ that is necessarily uniquely instantiated would have a one-element $C_0$-extension $\{c\}$, definable from parameters in $V$, with $c$ a new real, which the $V$-decisiveness of $P$ forbids.

*From the group *Stitched forcing models*, shared argument `stitched-forcing#intensional-choice-new-real`. It requires that The forcing $P$ adds a real: some subset of $\mathbb N$ in $V[G]$ is not in $V$. Here: Cohen forcing adds the Cohen real. By Claude Fable 5.1 (Anthropic), prompted by Zachary Goodsell, 2026-10-19.*

*Revised 2026-10-25 by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr:* Moved from stitched-cohen-extension into the group, for every member whose forcing adds a real; the Cohen real of the original text is now any real of $V[G]$ not in $V$, and the appeal to the weak homogeneity of Cohen forcing is to the $V$-decisiveness of $P$.

### Fails Analytic Necessitism.

At type $et$, at the root. A real number structure exists there: the rigid properties of individuals are the pairs $(E,E)$ with $E\subseteq\mathbb N$ in $V$. Take them for the reals and those with $E$ a singleton for the numbers, with zero, successor and membership read off the sets $E$; these are root relations (a function in $V$ with the corresponding definable $C_0$-relation), and fullness at the root holds because every root property of the numbers is a set in $V$. Now let $\mathfrak R$ be any rigid real number structure at $et$ with necessarily distinct numbers and reals. At the root it is a real number structure, so its numbers are a copy of the natural numbers and the sets of members of its reals are the sets of numbers in $V$. The root extensions of its numbers, reals and membership are sets in $V$ and, these being rigid, their $C_0$-extensions are their images under $h$, which is one-to-one on its numbers and reals since they are necessarily distinct: the same numbers and reals with the same members. At $C_0$ every property is available, in particular one holding of just the numbers in a set of $V[G]$ that is not in $V$; no real has just those for its members, the members of each real making up a set in $V$. So the structure is not full at $C_0$, $\Box\operatorname{Real}_{et}(\mathfrak R)$ fails, and the instance fails: a real number structure is possible, indeed actual, and no rigid one is necessarily a real number structure.

*From the group *Stitched forcing models*, shared argument `stitched-forcing#analytic-necessitism-new-real`. It requires that The forcing $P$ adds a real: some subset of $\mathbb N$ in $V[G]$ is not in $V$. Here: Cohen forcing adds the Cohen real. By Claude Fable 5.1 (Anthropic), prompted by Zachary Goodsell, 2026-10-23.*

*Revised 2026-10-25 by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr:* Moved from stitched-cohen-extension into the group, for every member whose forcing adds a real; the Cohen real of the original text is now any real of $V[G]$ not in $V$, and the appeal to the weak homogeneity of Cohen forcing is to the $V$-decisiveness of $P$.

*Revised 2026-11-26 by Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell:* Reworded for real number structures as numbers and reals with a membership relation (Background, Analysis), in place of complete ordered fields. The verdict is unchanged. The new real is a set of the structure's numbers with no real for it, where it was a cut with no least upper bound.

### Holds Non-contingency of the Continuum Hypothesis.

At each object, every real number structure satisfies the continuum hypothesis iff the universe that object is built in does: at the root $V$, at $C_0$ $V[G]$. At $C_0$ this is because $C_0$ is the full extensional model of $V[G]$ over the natural numbers: a real number structure there has a copy of the natural numbers for its numbers and, every property and every relation of $V[G]$ being available, a real for each set of them in $V[G]$, so it has $V[G]$'s continuum, and its satisfying CH is CH in $V[G]$. At the root it is because every set in $V$ of root tuples is the root extension of a root relation, whatever its $C_0$-extension: so the root, read at the root, is the full hierarchy of $V$ over its domains, and the same reasoning applies in $V$. Real number structures exist at both objects, at type $et$ (see the argument for the failure of Analytic Necessitism, or take $\mathcal P(\mathbb N)$ for the reals at $C_0$, with the singletons for numbers). When $P$ leaves CH unchanged, every real number structure, of any type, satisfies CH at both objects, or every one falsifies it at both; since the root sees exactly the two objects, one of the two disjuncts holds there.

*From the group *Stitched forcing models*, shared argument `stitched-forcing#continuum-hypothesis-preserved`. It requires that The continuum hypothesis has the same truth value in $V[G]$ as in $V$. Here: Cohen forcing is countable, so $V[G]$ has the cardinals of $V$ and $(\aleph_0^{\aleph_0})^V$ nice names for reals, so the same continuum. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-25.*

*Revised 2026-11-26 by Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell:* Reworded for real number structures as numbers and reals with a membership relation (Background, Analysis), in place of complete ordered fields. The verdict is unchanged.

### Fails Necessity of Analysis.

At type $et$, for the analytical sentence $\Phi$ saying that every real is constructible: membership of a real in $L$ is $\Sigma^1_2$ (Shoenfield), so $\Phi$ is $\Pi^1_3$, a first-order analytical sentence, the reals of a real number structure standing for the sets of its numbers. Real number structures exist at type $et$ at both objects (see the argument for the failure of Analytic Necessitism). At $C_0$, the full extensional model of $L[G]$, every real number structure has the reals of $L[G]$, among them a real not in $L$, and Shoenfield absoluteness makes the $\Sigma^1_2$ definition of constructibility mean the same in $L[G]$; so $\Phi$ fails in every real number structure there. At the root every set in $L$ of root tuples is the root extension of a root relation, whatever its $C_0$-extension, so the root read at the root is the full hierarchy of $L$ over its domains, and $\Phi$ holds in every real number structure there, as it does in $L$. The root sees both objects, so neither disjunct of the instance holds there.

*From the group *Stitched forcing models*, shared argument `stitched-forcing#necessity-of-analysis-constructible`. It requires that The forcing $P$ adds a real: some subset of $\mathbb N$ in $V[G]$ is not in $V$. Here: Cohen forcing adds the Cohen real. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-25.*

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


## Notes

Verdicts the engine derives, checked directly. □Well-Ordering: a well-ordering in $V$ of a root domain is the root extension of a root relation with any definable $C_0$-extension, the well-ordering conditions being unboxed, and at $C_0$ the full domain contains a well-ordering of each type. Functionality fails at type $(et)t$: the property of properties of individuals in the argument for the failure of BF and the one with $C_0$-extension $\mathcal P(\mathbb N)^{V[G]}$ take the same value, the necessary proposition, at every root property of individuals and differ at $C_0$ on the Cohen real. ND fails at type $t$: the proposition true at the root alone and the one true nowhere are distinct at the root and both become the false proposition at $C_0$; and the pure sentence that ND fails at type $t$ is true at the root and false at $C_0$, so No Pure Contingency fails. Atomicity fails at type $(et)t$, as atomicity-and-rigid-comprehension-imply-rigid-power requires: the root property $Z$ of properties of individuals with empty root extension and $C_0$-extension the reals of $V[G]$ not in $V$ is not bottom, and a root property $A$ below it has a definable $C_0$-extension $g$ of new reals; were $A$ an atom with $c\in g$, then for each $n$ the root property with $C_0$-extension $\{x\in g : x(n)=c(n)\}$, definable from $g$ and the bit $c(n)$, would lie below $A$ and not be bottom, hence be $A$, so that $g=\{c\}$ and $c$ would be definable from parameters in $V$, hence in $V$. At type $et$, by contrast, every nonbottom property has an atom below it, since a nonempty definable set of natural numbers has a definable singleton below it.

The source's Theorem 20 (first- and second-order continuum contingency with □Rigid Comprehension and □Relational Choice, though not the contingency of CH) and Theorem 21 (the same with □Atomicity at type $t$), in the simplest instance of the construction. In the source's terms the reals, the rigid properties of natural numbers, are persistent but not inextensible: new reals appear at $C_0$. The construction presupposes a generic filter, so, as always with forcing, what it establishes is consistency relative to ZFC; a countable transitive ground model, or Boolean-valued names, turns it into a construction in ZFC. The source varies the construction: any $V$-decisive forcing in place of Cohen forcing (Theorem 20 varies the continuum hypothesis either way), a finite group $W$ of automorphisms of the root (Theorem 21), the canonical coin-toss model in place of the extensional one with $W$ the reals of $V$ (Theorem 22, which gives Recombination, not a principle of the map, and refutes Atomicity at type $t$, Corollary 23, answering a conjecture of Christopher Sun; on the map □Rigid Comprehension without Atomicity at type $t$ is already witnessed by symmetric-collapse-pair), and iterated stitching (§10). This record is the simplest instance; a single Cohen real leaves CH as it was, so Non-contingency of CH holds here, and the instance of Theorem 20 that changes CH is stitched-ch-reversing. It is the first model on the map with Atomicity at type $t$ and □Rigid Comprehension in which Rigid Power fails; it separates □Strong Atomicity (type $t$) with □Rigid Comprehension from BF at the relational types and from Atomicity at the higher types; and it shows that the Atomicity in atomicity-and-rigid-comprehension-imply-rigid-power cannot be weakened to type $t$.

## Sources

- **Continuum Contingency** — Neil Barton and Zachary Goodsell, Continuum Contingency, draft of 14 October 2026, §7.1 (V-decisive forcing), §7.2 (BBK and action models, the canonical extensional model), §8 (the stitching construction, Definition 1 and Lemmas 11–19), Theorem 20 and Theorem 21.

<p class='cert'>Record: <code>topics/classicism/models/stitched-cohen-extension.yaml</code></p>

## Paper references

- **Proof: Continuum Contingency.** Barton, Neil, and Zachary Goodsell. Continuum Contingency. Draft dated 14 October 2026, 47 pages. Stitches a ground model of set theory to the canonical model of a forcing extension to show that Classicism with □Rigid Comprehension, □Relational Choice and an axiom of infinity is consistent with first- and second-order continuum contingency, together with □Atomicity at type t (Theorem 21) or with Recombination (Theorem 22, which refutes Atomicity at type t, Corollary 23); formalizes the coin-toss argument (Theorem 9). Read directly on 19 October 2026; locators refer to this draft. — §8, Definition 1, Lemmas 11–19, Theorems 20–21; §7.2.5; §7.1
- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §3, pp. 44–61. Action models, of which the stitched model is one; see §7.2 of the draft.
