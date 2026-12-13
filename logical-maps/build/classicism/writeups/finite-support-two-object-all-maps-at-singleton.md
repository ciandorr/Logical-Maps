# Finite-support action model: N and singleton, all maps, evaluated at the singleton

<p class='cert'>Model — Source: Misc.; produced by Cian Dorr, 16 October 2026 (the re-rooting, to separate Atomicity from □Atomicity), with Claude Opus 5.5 (Anthropic), who wrote the verification; recorded by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 16 October 2026.</p>

## Package

- **Strong Actuality.** There is a true strong atom: a true proposition that necessarily entails every proposition or its negation.
- **□Self-atoms are strong atoms.** Necessarily, at each relational type, every self-atom is a strong atom: it necessarily entails every entity of the type or its negation.
- **Atomicity.** Every non-bottom entity of each relational type has an atom below it.
- **Boolean Completeness.** Every property of entities of a relational type has a greatest lower bound in that type.
- **Actuality.** There is a true proposition that entails every true proposition.
- **Possible Infinity (type e).** Possibly there are not finitely many individuals: the Axiom of Infinity at this type, under a diamond.
- **Plenitude.** Every total single-valued binary relation is represented by an operation. Its output type is relational, as required by the type system.
- **□5-necessities are two-hat necessary.** Necessarily, whatever is 5-necessary is two-hat necessary. In C this is the identity $\Box_5=\hat{\hat\Box}$.
- **□Rigid Power.** Necessarily, if a relation is rigid, so is the property of being a rigid relation that entails it.
- **Tame Rigidity.** Every weakly rigid relation, including a proposition, is rigid.
- **Truths are two-hat necessary.** Every truth is two-hat necessary.
- **Analytic Necessitism.** If there could be a real number structure, there is a rigid one that is necessarily a real number structure: rigid numbers and reals, necessarily distinct, with rigid successor and membership. One sentence for each type $\sigma$.
- **Second-Order Analytic Necessitism.** If there could be a real number structure, there is a rigid one, necessarily a real number structure, together with represented powers of every arity up to $n$: rigid properties of rigid relations among the structure's numbers and reals that necessarily represent every relation on them. One sentence for each type $\sigma$ and each $n\ge1$.
- **Arithmetic Necessitism.** Given that necessarily zero is not a successor and successor is injective on numbers, the numbers at $\sigma$ form a rigid property. One sentence for each type $\sigma$.
- **.2.** The Geach axiom, or .2: whatever is possibly necessary is necessarily possible.
- **□.2.** Necessarily, whatever is possibly necessary is necessarily possible.
- **□Intensional Choice.** Necessarily, if a property is necessarily instantiated, then some property entailing it is necessarily uniquely instantiated.
- **□Axiom of Infinity (type t).** Necessarily, there are not finitely many propositions.
- **□Relational Choice.** Necessarily, every serial binary relation has a functional subrelation.
- **□Transversal Choice.** Necessarily, every equivalence relation, at any type including e, has a transversal, that is, a property with exactly one instance in each of its cells.
- **Necessity of Arithmetic.** Every arithmetical sentence is either necessarily true or necessarily false, given that possibly zero is not a successor and successor is injective on numbers, where the numbers are the finite cardinalities of properties of a type $\sigma$. One sentence for each type $\sigma$ and each arithmetical sentence at $\sigma$.
- **Necessity of Second-Order Analysis.** Every second-order analytical sentence is either true in every real number structure in every possible world or false in every real number structure in every possible world. One sentence for each type $\sigma$ and each second-order analytical sentence.
- **Transversal Choice.** Every equivalence relation, at any type including e, has a transversal, that is, a property with exactly one instance in each of its cells.
- **¬ □Strong Actuality.** Necessarily, there is a true strong atom: a true proposition that necessarily entails every proposition or its negation.
- **¬ □Atomicity (type t).** Necessarily, every non-bottom proposition has an atom below it.
- **¬ □Boolean Completeness (type t).** Necessarily, every property of propositions has a greatest lower bound.
- **¬ No Pure Contingency.** Each closed sentence of the pure language, if true, is necessary. This is a sentence schema, not a quantifier over propositions.
- **¬ BF.** The Barcan Formula at every type. The predicate formulation closes the formula schema using lambda abstraction.
- **¬ Infinity Schema (type e).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **¬ □Countable Boolean Completeness.** Necessarily, every countable property of entities of a relational type has a least upper bound in that type, with countability relative to a type $\sigma$ as in Countable Boolean Completeness; one instance for each $\sigma$.
- **¬ □Truths are two-hat necessary.** Necessarily, every truth is two-hat necessary. In C this is the identity $\hat{\hat\Box}=\lambda p\, .\,p$.
- **¬ □Vicinity.** Necessarily, there is a true proposition that entails the possibility of each true proposition.
- **¬ □Weakly Inextensible Comprehension.** Necessarily, every relation, including a proposition, is coextensive with a weakly inextensible one.
- **¬ □Weakly Rigid Power.** Necessarily, if a relation is weakly rigid, so is the property of being a weakly rigid relation that entails it.
- **¬ Mathematical Possibilism.** At each admitted carrier type, every complete Boolean algebra whose carrier contains no power-closed subcollection strictly larger than the inexact ordinal benchmark over individuals is relationally order-isomorphic to the propositions entailing some proposition.
- **¬ □.3.** Necessarily, of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.
- **¬ Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.
- **¬ Separated Structure.** For each typed nonlogical constant c and closed same-typed terms F,G not containing c, equality after application to c implies equality of F and G.
- **¬ Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **¬ Maximalism (signature Σ).** The Maximalism schema for the fixed nonlogical signature Σ: every closed identity of its language not provable in C(Σ) is false.
- **¬ McKinsey.** The McKinsey axiom: whatever is necessarily possible is possibly necessary.

## Definition

An ideally full action model in the sense of Classicism, Appendix D (Definitions D.1–D.3): the arrows out of each object act on a set of points, each object carries an ideal of pinning sets of points, and an entity at an object is in the domain just when it is [[pinning|pinned down]] by a set in the ideal. A proposition is thus a set of arrows whose membership depends only on the arrows’ values on some pinning set, and an entity of a higher type is an applicative behaviour profile pinned down by one in the same sense. By Proposition D.4 it is a model of C. The category, its objects and its evaluation point are the member's. Its arrows are functions between the objects' sets of points, which are the individuals there unless the member says otherwise, and the pinning sets at each object are its finite sets of points.

The model of [[finite-support-two-object-all-maps]], re-rooted: two objects, $W_0=\mathbb N$ and $W_1=\{0\}$, with all functions between them as arrows, $W_i^\ddagger$ the finite subsets of $W_i$, ideally full. Evaluation point: $W_1$, at its identity arrow. The worlds it sees are its identity and the maps $c_n:0\mapsto n$ into $W_0$. The individuals at each object are its points, moved by the arrows as described.

Interpretation of Σ, fixed for this record: every constant of Σ is relational, and each denotes the top element of its type.

*A member of the group Ideally full (pinned) action models, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds Strong Actuality, □Self-atoms are strong atoms. Fails □Strong Actuality.

At $W_1$ the true atom is $\{1_{W_1}\}$, which under $c_n$ becomes $\{!\}$, a set of one arrow, so it is a strong atom and Strong Actuality holds. It fails at $W_0$, which $c_n$ reaches, since Actuality fails there; so □Strong Actuality fails. The self-atoms are $\{1_{W_1}\}$ at $W_1$ and $\{!\}$ at $W_0$, both strong atoms, and at relational types they carry one tuple (the argument of finite-support-two-object-all-maps); so Self-atoms are strong atoms holds at both objects, at every type.

*By Claude Fable 5.1 (Anthropic), prompted by Cian Dorr, 25 October 2026.*

### Holds Atomicity, Boolean Completeness, Actuality.

An arrow out of $W_1$ is fixed by its value at $0$, so any two arrows with a common target that agree on $\{0\}$ are equal, and every intension at $W_1$ is pinned down by $\{0\}$. The model being ideally full, every domain at $W_1$ holds all intensions of its type, ordered by inclusion at each arrow: a complete atomic Boolean algebra. So Atomicity and Boolean Completeness hold at every type, and the singleton of the identity arrow is a true proposition entailing every truth.

*Address: `finite-support-two-object-all-maps-at-singleton#full-at-singleton`. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-16.*

### Fails □Atomicity (type t), □Boolean Completeness (type t).

A closed sentence holds at $c_n$ iff it holds at the identity of $W_0$, the evaluation point of finite-support-two-object-all-maps. Boolean Completeness (type t) fails there by that model's argument; and Atomicity (type t) fails there, since BF holds and Inextensible Comprehension fails, while Atomicity (type t) with BF gives $\Box$Actuality, hence Actuality, which with BF gives Inextensible Comprehension. So neither is necessary at $W_1$.

*Address: `finite-support-two-object-all-maps-at-singleton#necessary-atomicity-t`. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-16.*

### Holds Possible Infinity (type e). Fails No Pure Contingency, BF, Infinity Schema (type e).

At $W_1$ there is one individual, at $c_n$ the natural numbers. The closed pure sentence that there is exactly one individual is true at $W_1$ and false at each $c_n$, so No Pure Contingency fails, as does the Infinity Schema (type e) at $W_1$. BF fails for the haecceity of $0$: it holds necessarily of every individual, but not of every individual at $c_n$. The Axiom of Infinity (type e) holds at $c_n$, by the argument of finite-support-two-object-all-maps, so it is possible.

*Address: `finite-support-two-object-all-maps-at-singleton#one-individual`. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-16.*

### Holds Plenitude.

ND holds at $W_1$: $(c_n\cdot Y)_k=Y_{k\circ c_n}$, and $k\circ c_n$ is $1_{W_1}$ for the map back to $W_1$ and $c_m$ for each $m$ as $k$ ranges over the maps on $\mathbb N$, so transport along $c_n$ determines $Y$ at every world. Given $U$ functional at the identity with values $Z_y$, put $X_k:=\{(k\cdot y,\bar a):\bar a\in(Z_y)_k\}$, well defined by ND, and in the domain, which at $W_1$ holds every intension (see full-at-singleton); and $Xy=Z_y$.

*Address: `finite-support-two-object-all-maps-at-singleton#plenitude`. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-16.*

### Fails Analytic Necessitism.

*Withdrawn 2026-10-29 by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, after a trawl subagent's report: The step from the equality of transports to membership in the carrier by inextensibility does not follow: inextensibility bounds a rigid carrier from above, by the transports of its actual instances, and puts nothing new into its actual extension.*

At $W_1$, at type $t$. The propositions at $W_1$ are all the sets of its arrows out, the identity and the $c_n$, each such set being pinned down by $\{0\}$; they are continuum many, and the model being extensionally full at $W_1$ there is a real number structure of propositions there, complete since every subset of its carrier is the extension of a subproperty. Suppose $\mathfrak R$ were a rigid one, necessarily a real number structure, with carrier $X$. Its boxed clauses hold at $c_1$ and along the arrows after it, and $X_{c_1}$, its instances at $W_0$, is a complete ordered field there. But no proposition $x$ at $W_0$ is determined by its transport along the arrow $k$ of $W_0$ collapsing $0$ and $1$: with $q$ the set of arrows out of $W_0$ separating $0$ from $1$, pinned down by $\{0,1\}$ and containing no arrow after $k$, $y:=x\mathbin{\triangle}q$ is in the domain, differs from $x$, and has $k\cdot y=k\cdot x$; for $x\in X_{c_1}$ persistence gives $k\cdot y\in X_{k\circ c_1}$, inextensibility $y\in X_{c_1}$, and necessary distinctness $k\cdot y\ne k\cdot x$. So $X_{c_1}$ is empty, a contradiction, and Analytic Necessitism fails.

*By Claude Fable 5.1 (Anthropic), prompted by Zachary Goodsell, 2026-10-23.*

### Holds □5-necessities are two-hat necessary, □Rigid Power. Fails □Countable Boolean Completeness, □Truths are two-hat necessary, □Vicinity, □Weakly Inextensible Comprehension, □Weakly Rigid Power.

All maps between the objects are arrows, so from $1_{W_1}$ and from $1_{W_0}$ both identities are reachable, and a closed sentence holds at an arrow iff at its codomain's identity. So a boxed sentence holds at $W_1$ iff at $W_0$, the evaluation point of finite-support-two-object-all-maps, whose verdicts these are.

*Address: `finite-support-two-object-all-maps-at-singleton#transfer-boxed`. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, in a trawl for cheaply settled verdicts; checked by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-29.*

### Holds Tame Rigidity.

An arrow out of $W_1$ is fixed by its value at $0$, so every intension at $W_1$ is pinned down by $\{0\}$ and in the domain. A weakly rigid $Y$ with extension $E$ is therefore the exact image $h\mapsto h\cdot E$: weak persistence gives one inclusion, weak inextensibility tested against that exact image the other; and exact images are rigid.

*Address: `finite-support-two-object-all-maps-at-singleton#tame-rigidity`. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, in a trawl for cheaply settled verdicts; checked by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-29.*

### Holds Truths are two-hat necessary.

Let $q:=\{1_{W_1}\}$, which transports along $c_n$ to $\{!\}$, $!$ the arrow back to $W_1$. At $1_{W_0}$ the arrows injective on $\{0,1\}$ form a truth, impossible at $!$, from which one sees only $!$ and constant maps; so $\neg\{!\}$ is ND-necessary there and $\Diamond_{\ne}q$ fails at every $c_n$. So every truth $p$ at $W_1$ has $\Box(\Diamond_{\ne}q\to p)$ with $q$ true: it is two- hat necessary.

*Address: `finite-support-two-object-all-maps-at-singleton#truth-implies-two-hat`. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, in a trawl for cheaply settled verdicts; checked by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-29.*

### Fails Mathematical Possibilism.

The arrows from the singleton object reach the object with infinitely many individuals, where each successive closed finite ordinal threshold is distinguished. Their root intensions are therefore distinct. Each root interval is a powerset, hence atomic or trivial. Actual extensions at the root are full, so countably many of the thresholds inject into H. Code the atomless Cantor regular-open algebra at a higher type by subsets of these thresholds. Its carrier is small by the countable-subset power argument in the revised full-action verdict. It cannot be an entailment interval.

*Address: `finite-support-two-object-all-maps-at-singleton#mathematical-possibilism`. By OpenAI Codex (GPT-6), prompted by Andrew Bacon, 2026-11-16.*

### Holds Analytic Necessitism, Second-Order Analytic Necessitism.

*Withdrawn 2026-12-12 by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, after the report of a subagent (M6): Analytic Necessitism and its second-order form are schemas, one sentence for each type $\sigma$, and hold only if every instance does. The argument builds a rigid real number structure at $tt$ alone, so it proves only that instance. The instances at other types are not settled by it, and at the base types they can fail: in a one-object model the only propositions fixed by every arrow are $\bot$ and $\top$, so constant intensions cannot carry a rigid continuum at type $t$, and where arrows collapse individuals none is possible at type $e$ (as in the graded-maps models, whose own argument refutes the instance at $e$ and so conflicted with this one). The construction is kept: it still gives the instance at its type, and with it, by categoricity across types ([[real-structures-isomorphic]]), the necessity of every (second-order) analytical sentence at every type, which other arguments already record.*

At type $\tau:=tt$. For each object $V$ reachable from the evaluation point fix an injection $A\mapsto E^A_V$ from the sets of natural numbers into the sets of propositions at $V$, possible as these are infinitely many, and let $Y_A$ be the intension whose value at an arrow into $V$ is $E^A_V$: it depends only on the codomain, so it is in the domain, and its transport along an arrow into $V$ is the $Y_A$ of $V$, distinct for distinct $A$. Take the $Y_{\{n\}}$ for numbers and all the $Y_A$ for reals, with $Y_{\{n\}}$ a member of $Y_A$ when $n\in A$, and take as numbers, successor, reals and membership the codomain-only intensions whose value at $V$ is the corresponding set of tuples of the $Y_A$ of $V$. Along every arrow the structure is carried to the like structure at the target, an isomorphic copy, which is a real number structure there: every set of its numbers is the set of members of one of its reals, and every property that holds of its zero and is closed under its successor holds of all its numbers. Such a structure is rigid, its numbers and reals are necessarily distinct, and it is necessarily a real number structure; and the codomain-only intension of type $((\tau)^kt)t$ whose value at each object is the set of codomain-only $k$-ary relations among its numbers and reals there is a represented power of arity $k$, since at every world each $k$-ary relation agrees on them with one of them. So the consequents of Analytic Necessitism and of its second-order form hold, and both principles hold. (The argument of the withdrawn analytic-necessitism-unretracted-arrow would refute this structure; its step from inextensibility is the gap.)

*General argument `arguments/analytic-necessitism-codomain-everywhere`. It requires that At every object reachable from the evaluation point, the domain contains every intension whose value at an arrow depends only on the arrow's codomain. Here: The model is ideally full at both objects, and an intension whose value at an arrow depends only on the arrow's codomain is pinned down by $\emptyset$. It requires that There are infinitely many propositions at every object reachable from the evaluation point. Here: At $W_1$ every set of the arrows $1_{W_1}$ and $c_n:0\mapsto n$ is pinned down by $\{0\}$; at $W_0$ the sets of arrows pinned down by a finite set are infinitely many. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, auditing the withdrawn arguments for the failure of Analytic Necessitism, 2026-10-29.*

*Revised 2026-11-26 by Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell:* Reworded for real number structures as numbers and reals with a membership relation (Background, Analysis), in place of complete ordered fields. The verdict is unchanged.

### Holds Analytic Necessitism, Second-Order Analytic Necessitism.

Every instance, type by type (write-up, §§1–3). Call a family $(d_A)_{A\subseteq\mathbb N}$ of entities of one type at the evaluation object a carried separated continuum when every arrow $h$ out of the evaluation object sends its members to pairwise distinct entities and the domain holds the relations $\hat T$ with extension $\{(h\cdot d_{A_1},\dots,h\cdot d_{A_k}):\bar A\in T\}$ at $h$ and the properties $\mathcal P_k$ with extension $\{h\cdot\hat T\}$ at $h$. Given one, take the $d_{\{n\}}$ for numbers and all the $d_A$ for reals, with zero, successor and membership carried over from the numbers and the sets of numbers. At every arrow the structure is an isomorphic copy of the numbers and their sets, so it is a real number structure there: leastness holds by induction in the metatheory and fullness because every set of its numbers is the set of members of one of its reals. Each carried relation has, at $i\circ h$, exactly the transports along $i$ of its instances at $h$, which is persistence and inextensibility; the family is separated, so numbers and reals are necessarily distinct; and $\mathcal P_k$ is a represented power, since at every arrow a $k$-ary relation agrees on the numbers and reals with the transport of some $\hat T$. So the consequents of the instances at that type hold. Type $t$: the propositions $d_A:=\{k:c(k)\in A\}$ of the colouring are separated, since for $A\ne B$ and $n$ in just one of them an arrow $i\circ h$ of colour $n$ puts $i$ in just one of $h\cdot d_A$, $h\cdot d_B$; they are carried by the condition. Relational types $\bar\rho t$: the entities $\lambda\bar x\,.\,d_A$ are separated, the domains being nonempty, and their carried relations and powers are definable from those at $t$, so in the domain. Type $e$: under (a) of the condition the antecedent of the instance is false; under (b) the individuals $a_A$ are a carried separated continuum. So Analytic Necessitism and its second-order form hold. No choice is used.

*Write-up: [analytic-necessitism-instance-by-instance](analytic-necessitism-instance-by-instance.html). General argument `arguments/analytic-necessitism-recurrent-colouring`. It requires that There is a function $c$ from the arrows out of the evaluation object to the natural numbers such that every arrow is followed by arrows of every colour: for every arrow $h$ out of the evaluation object and every $n$, some arrow $i$ out of the target of $h$ has $c(i\circ h)=n$. And the domains at the evaluation object hold the entities carried by $c$: writing $d_A$ for the set of arrows with colour in $A$, the propositions $d_A$ for $A\subseteq\mathbb N$; for each $k$ and each set $T$ of $k$-tuples of sets of natural numbers, the relation whose extension at an arrow $h$ is the set of tuples $(h\cdot d_{A_1},\dots,h\cdot d_{A_k})$ with $(A_1,\dots,A_k)\in T$; and for each $k$ the property whose extension at $h$ is the set of transports along $h$ of those relations. (In a full model they are in the domain; in an ideally full model with finite pins they are when $c(k)$ depends only on the values of $k$ on a fixed finite set of points.) Here: Colour the arrow $c_n$ by $n$ and the identity by $0$. After $c_m$ comes $k\circ c_m=c_{k(m)}$ for every map $k$ of $\mathbb N$, and after the identity come the $c_n$: arrows of every colour. An arrow out of $W_1$ is determined by its value at the one point $0$, so the entities carried by the colouring are pinned down by $\{0\}$ and are in the ideally full domain. It requires that One of the following holds. (a) No object reachable from the evaluation point has a real number structure at type $e$: as when every reachable object has finitely many individuals, or when the model is extensionally full at every reachable object and at none of them do the sets of natural numbers inject into the individuals (for instance, the individuals are countable). (b) There are individuals $a_A$ at the evaluation object, one for each set $A$ of natural numbers, that every arrow out of the evaluation object sends to pairwise distinct individuals, and the domains at the evaluation object hold the relations carried by them, with extension at an arrow $h$ a set of tuples $(h\cdot a_{A_1},\dots,h\cdot a_{A_k})$, and the properties whose extension at $h$ is the set of transports along $h$ of those relations: as when the individuals are the same set at every reachable object, fixed by every arrow, the sets of natural numbers inject into it, and the domains hold every intension whose value at an arrow depends only on the arrow's codomain. Here: (a): the model is ideally full and holds every intension depending only on the codomain, so it is extensionally full at every object, and the individuals at each object are countable (one, in the variant with one individual). By Claude Fable 5.2 (Anthropic), prompted by Cian Dorr; that type $t$ needs transported propositions in place of fixed ones, and that type $e$ is vacuous without a continuum of individuals, were suggested by Cian Dorr, 2026-12-12.*

### Holds Arithmetic Necessitism.

The numbers at a type $\sigma$ are the instances of $\mathbb N_\sigma$, the least property containing $\mathbf 0_\sigma$ and closed under $\operatorname{Suc}_\sigma$ (Background); the numerals $\mathbf 0_\sigma$, $\operatorname{Suc}_\sigma\mathbf 0_\sigma,\ldots$ are closed terms, so each denotes at every object, and transport along an arrow carries its denotation at the source to its denotation at the target. At any object $v$ reachable from the evaluation point, extensional fullness gives a property whose extension at $v$ is exactly the numerals there; it contains $\mathbf 0_\sigma$ and is closed under successor, so the numbers at $v$ are exactly the numerals, every numeral being an instance of every inductive property. Persistence of $\mathbb N_\sigma$ and, given $\Box I^*_\sigma$, the necessary distinctness of the numbers are theorems of C (the proof of necessary-rigid-comprehension-implies-arithmetic-necessitism). Inextensibility, $\Box\forall X\,.\,(\forall n\,.\,\mathbb N_\sigma n\to\Box Xn)\to\mathbb N_\sigma\le X$: at a reachable $v$ and for an arrow $j$ from $v$ to $u$, the numbers at $u$ are the numerals there, which are the transports along $j$ of the numbers at $v$, so any $X$ that necessarily holds of the numbers at $v$ holds at $u$ of the numbers there. So $\mathbb N_\sigma$ is rigid, and Arithmetic Necessitism holds at every type. No choice is used.

*General argument `arguments/arithmetic-necessitism-extensionally-full`. It requires that The model is extensionally full at every object: every set of tuples from the domains at an object is the extension, at the identity arrow, of an element of the domain of the matching relational type there. Here: Every intension at $W_1$ is in the domain (see the argument for Atomicity), so any set of tuples is the extension at the identity of one of them. By Claude Fable 5.1 (Anthropic), prompted by Zachary Goodsell, 2026-10-23.*

### Fails □.3.

The argument crossing-persistent-dot-three at the identity of that object refutes .3 there; an arrow into it is a world at which .3 fails.

*General argument `arguments/crossing-persistent-necessary-dot-three`. It requires that At some object reachable from the evaluation point, two persistent propositions neither of which includes the other, as in crossing-persistent-propositions. Here: At $W_0$, $p=\{k:k(0)=k(1)\}$ and $q=\{k:k(1)=k(2)\}$, persistent since a later arrow keeps identified points identified; the maps of $\mathbb N$ merging $0,1$ but not $1,2$, and the other way round, separate them. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Holds .2.

Suppose $\Box p$ holds at an arrow $h$, so $p$ holds at every $m\circ h$. Every arrow $h^{\prime}$ has a later world $m^{\prime}\circ h^{\prime}=m\circ h$ in common with $h$, at which $p$ holds; so $\Box\Diamond p$ holds at the evaluation point. This is .2, and no fullness is needed.

*General argument `arguments/directed-dot-two`. It requires that Any two arrows $h,h^{\prime}$ out of the evaluation object have a common later world: $m\circ h=m^{\prime}\circ h^{\prime}$ for some arrows $m,m^{\prime}$. Here: Every world sees the identity of $W_1$: $u\circ c_n=1_{W_1}$. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-09.*

### Holds □.2.

The argument directed-dot-two at the identity of every reachable object gives .2 there, so .2 is necessary.

*General argument `arguments/directed-necessary-dot-two`. It requires that At every object reachable from the evaluation point, any two arrows $h,h^{\prime}$ out of it have a common later world, $m\circ h=m^{\prime}\circ h^{\prime}$ for some arrows $m,m^{\prime}$. Here: Out of $W_1$ every arrow leads back to its identity; out of $W_0$ every arrow leads to $u$. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-09.*

### Holds □Intensional Choice.

For each object $U$ and type $\sigma$ fix a well-ordering $<_U$ of the domain $D^\sigma_U$, and let $W$ be the intension of type $\sigma\to\sigma\to t$ with $W(h):={<_{\operatorname{cod}h}}$. Its value depends only on the arrow's codomain, so by the condition it is in the domain, and at every world its extension well-orders that world's type-$\sigma$ domain. Given $F$ with $\Box\exists x\, .\,Fx$, put $G:=\lambda x\, .\,Fx\land\forall y\, .\,(Fy\to\neg Wyx)$, the $W$-least $F$. It is definable from $F$ and $W$, so in the domain; $G\le F$, and its extension at every arrow is the singleton of the least element of $F$'s. So Intensional Choice holds, and the same at every reachable object gives $\Box$Intensional Choice. Cian Dorr's observation that such models are qualitatively full, made precise.

*General argument `arguments/intensional-choice-well-ordering`. It requires that At every object reachable from the evaluation point, the domain contains every intension whose value at an arrow depends only on the arrow's codomain. Here: The model is ideally full at both objects, and an intension whose value at an arrow depends only on the arrow's codomain is pinned down by $\emptyset$. By Claude Fable 5.1 (Anthropic), prompted by Cian Dorr, at Cian Dorr's suggestion, 2026-10-03.*

### Holds □Axiom of Infinity (type t).

As for individuals (necessary-axiom-of-infinity-individuals), at type $t$. At the identity arrow of each reachable object $v$, with $\Phi$ of type $(tt)t$ holding there of exactly the properties of propositions with finite extension, $\lambda Y^{(tt)t}\, .\,\forall X^{tt}\, .\,YX\to\Phi X$ is in the domain, holds of $\mathbf 0_t$, and passes to successors, identity at $t$ being literal at $1_v$; so every finite cardinality holds only of properties with finite extension, and none holds of the universal property of propositions, whose extension is the infinite set of propositions at $v$. So the Axiom of Infinity at type $t$ holds at every reachable object, and its necessitation at the evaluation point.

*General argument `arguments/necessary-axiom-of-infinity-propositions`. It requires that At every object $v$ reachable from the evaluation point, and for $\sigma=e$ and $\sigma=t$: identity at type $\sigma$ is literal at the identity arrow of $v$, and some entity of type $(\sigma t)t$ in the domain at $v$ holds, at the identity arrow of $v$, of exactly those entities of type $\sigma t$ in the domain there whose extension at that arrow is finite. Extensional fullness at every object gives this, and so does codomain-intensions, the intension with value $S_U$ at every arrow into $U$ being in the domain for any sets $S_U$. Here: At each object the domain holds every intension pinned down by a finite set, among them those that depend only on the arrow's codomain, pinned down by $\emptyset$, which give any extension at the identity arrow; the haecceity of an entity is pinned down by the set pinning the entity, so identity is literal. It requires that There are infinitely many propositions at every object reachable from the evaluation point. Here: At $W_1$ every set of the arrows $1_{W_1}$ and $c_n:0\mapsto n$ is pinned down by $\{0\}$; at $W_0$ the sets of arrows pinned down by a finite set are infinitely many. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-31.*

### Holds □Relational Choice, □Transversal Choice.

At any reachable object $W$, let $U$ be a serial relation in the domain there. Using the axiom of choice, pick for each $x$ a $y$ with $(x,y)$ in the extension of $U$ at the identity, and let $S$ be the intension whose value at every arrow $W\to W$ is the graph of this choice and whose value at arrows with any other codomain is empty; it depends only on the codomain, so the condition puts it in the domain, and at the identity it is a functional subrelation of $U$. Likewise a set of representatives of an equivalence relation at $W$, made into such an intension, is a transversal. Since $W$ was any reachable object, both principles hold at every world.

*General argument `arguments/necessary-relational-choice-codomain-intensions`. It requires that At every object reachable from the evaluation point, the domain contains every intension whose value at an arrow depends only on the arrow's codomain. Here: The model is ideally full at both objects, and an intension whose value at an arrow depends only on the arrow's codomain is pinned down by $\emptyset$. By Claude Fable 5.1 (Anthropic), at Cian Dorr's direction, 2026-10-14.*

### Holds Necessity of Arithmetic.

At each type $\sigma$. At any object $v$ reachable from the evaluation point the numbers at $\sigma$ are the numerals there, as in the argument arithmetic-necessitism-extensionally-full. If the numerals are pairwise distinct at $v$, as they are when $\sigma$ has infinitely many entities there, the $n$th being the cardinality of the properties with $n$ instances, then $\operatorname{Sum}_\sigma$ and $\operatorname{Prod}_\sigma$ are the least relations closed under their clauses, and by extensional fullness the relations whose extensions are the graphs of addition and multiplication on the numerals are present and closed under them, so the two are standard. So an arithmetical sentence $A$ at $\sigma$ has at $v$ its truth value in the standard model. If two numerals coincide at $v$, then $I^*_\sigma$ fails at $v$, since zero is a numeral other than every successor and successor is injective on the numerals only when they are pairwise distinct; and then $I_\sigma=\Diamond I^*_\sigma$ is false at $v$ too, $I^*_\sigma$ being true if possible (Background, [[potential-infinity-forms]]). So $\Box(I_\sigma\to A)$ holds when $A$ is true in the standard model and $\Box(I_\sigma\to\neg A)$ when it is false. No choice is used.

*General argument `arguments/necessity-of-arithmetic-extensionally-full`. It requires that The model is extensionally full at every object: every set of tuples from the domains at an object is the extension, at the identity arrow, of an element of the domain of the matching relational type there. Here: Every intension at $W_1$ is in the domain (see the argument for Atomicity), so any set of tuples is the extension at the identity of one of them. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-30.*

*Revised 2026-11-24 by Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell:* The case of a type with finitely many entities at $v$ had argued that two numerals then coincide at every object $v$ sees, the type being finite at each by the condition finite-types-stay-finite. That needs a finite bound on those objects, not only that each is finite: in [[full-omega-chain-new-individuals]] every object has finitely many individuals and the numerals at type $e$ are pairwise distinct at each. The cases are now divided by whether the numerals are pairwise distinct at $v$, and the condition is no longer required: where they coincide $I^*_\sigma$ fails, and with it $I_\sigma$, which is Potential Infinity at $\sigma$.

### Holds Necessity of Second-Order Analysis.

Let $v$ be any object reachable from the evaluation point and $\mathfrak R$ a real number structure at $v$ (Background, Analysis). Its clauses are tested against the properties present at $v$, and by extensional fullness every set of entities of its type there is the extension at the identity of one of them. So the extension of $N$, the least property containing $0$ and closed under $S$, is the closure of $0$ under successor, that set being the extension of a property, and the numbers with $0$ and $S$ are a copy of the natural numbers. Every set of numbers is the set of members of exactly one real, each such set being the extension of a property, so the reals with membership are a copy of the sets of natural numbers. The structure's sum and product are those of the natural numbers, the relations that define them being all the relations on the numbers. A second-order analytical sentence $A(\mathfrak R)$ quantifies over the relations among entities of the structure's type at $v$, applied to the structure's numbers and reals, and their extensions at the identity are all the relations on these, again by extensional fullness. So $A(\mathfrak R)$ holds at $v$ exactly when $A$ holds of the natural numbers with all their sets under full semantics, which depends neither on $v$ nor on $\mathfrak R$. Hence $\Box\forall\mathfrak R\,.\,\operatorname{Real}_\sigma(\mathfrak R)\to A(\mathfrak R)$ holds when $A$ is true of them and $\Box\forall\mathfrak R\,.\,\operatorname{Real}_\sigma(\mathfrak R)\to\neg A(\mathfrak R)$ when it is false: every instance of the Necessity of Second-Order Analysis holds, and with it the Necessity of Analysis and the Non-contingency of the Continuum Hypothesis, as recorded. No choice is used.

*General argument `arguments/second-order-analysis-extensionally-full`. It requires that The model is extensionally full at every object: every set of tuples from the domains at an object is the extension, at the identity arrow, of an element of the domain of the matching relational type there. Here: Every intension at $W_1$ is in the domain (see the argument for Atomicity), so any set of tuples is the extension at the identity of one of them. By Claude Fable 5.1 (Anthropic), prompted by Zachary Goodsell, 2026-10-23.*

*Revised 2026-11-26 by Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell:* Reworded for real number structures as numbers and reals with a membership relation (Background, Analysis), in place of complete ordered fields. The verdict is unchanged. Huntington's theorem is no longer used: the structure is standard because its numbers are the closure of zero under successor and its reals correspond to all the sets of them.

### Fails Witnessed Possibility, Separated Structure, Independence (signature Σ), Maximalism (signature Σ).

Let $c\in\Sigma$ have relational type $\tau$, so $c=\top_\tau$ necessarily. Witnessed Possibility fails for the pure formula $x\ne\top_\tau$, witnessed by $\bot_\tau$ but impossible of $c$; Separated Structure fails since $\lambda x\, .\,x$ and $\lambda x\, .\,\top_\tau$ agree on $c$ and differ; Independence (signature Σ) fails since $c$ denotes what the closed pure term $\top_\tau$ denotes; Distinctness Maximalism (signature Σ) fails since $c=\top_\tau$ is a true identity that C(Σ) does not prove.

*General argument `arguments/sigma-top`. It requires that Every constant of Σ is relational, and each denotes the top element of its type. Here: This is the interpretation. By Claude Fable 5.1 (Anthropic), at Cian Dorr’s request, 2026-09-22.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic; it uses nothing about the model.

### Fails McKinsey.

Every world sees a $p$-world and a $\neg p$-world, so $\Box\Diamond p\land\Box\Diamond\neg p$, against McKinsey.

*General argument `arguments/split-by-a-point-mckinsey`. It requires that For some point $a$ and set $E$ of points, the set $p$ of arrows $h$ out of the evaluation object with $h(a)\in E$ is in the domain, and after every arrow there are a later arrow in $p$ and a later arrow outside it. Here: $a=0$, $E=\{0\}\subseteq W_0$: after any arrow come $c_0$ and $c_1$. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-09.*

### Holds Transversal Choice.

For an equivalence relation at the evaluation point, a transversal of its extension there, chosen in the metatheory, is by extensional fullness the extension of an element of the domain; the equivalence and transversal conditions are unboxed.

*General argument `arguments/transversal-choice-extensionally-full`. It requires that The model is extensionally full at every object: every set of tuples from the domains at an object is the extension, at the identity arrow, of an element of the domain of the matching relational type there. Here: Every intension at $W_1$ is in the domain (see the argument for Atomicity), so any set of tuples is the extension at the identity of one of them. By Cian Dorr (observation); recorded by Claude Fable 5.1 (Anthropic), on a question of Zachary Goodsell, after an observation of Christopher Sun, 2026-09-25.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* The Relational Choice and Transversal Choice arguments merged into one, stated for every extensionally full model.

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic. Its first sentence, deriving extensional fullness from ideal fullness, is now the group's reason for meeting extensionally-full.


## Notes

Suggested by Cian Dorr on 16 October 2026 as a separation of Atomicity from □Atomicity, which no recorded model gave: Atomicity holds at every type at the singleton object, and fails at type t at the worlds into $W_0$. No Lean verification is claimed.

## Sources

- **Dorr 16 Oct** — Cian Dorr, suggestion of 16 October 2026, re-rooting the model of Classicism, Appendix D, p. 79.
- **Classicism** — Andrew Bacon and Cian Dorr, Classicism, draft of 16 May 2023, Appendix D, p. 79, paragraph beginning “One particularly interesting result”.

<p class='cert'>Record: <code>topics/classicism/models/finite-support-two-object-all-maps-at-singleton.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — Appendix D, p. 79, paragraph beginning “One particularly interesting result”. The construction, there evaluated at $W_0$.
