# Stitched Cohen model with a coalesced middle world [over L]

<p class='cert'>Model — Source: Misc.; produced by GPT-6 Astra (OpenAI), prompted by Daniel Kodsi, 22 October 2026; integrated by OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 28 October 2026; recorded by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 29 October 2026; checked by Claude Fable 5.1 (Anthropic), prompted by Cian Dorr, audit of 29 October 2026.</p>

## Package

- **Rigid Comprehension.** Every relation, including a proposition, is coextensive with a rigid one.
- **□Strong Atomicity (type t).** Necessarily, every possible proposition is entailed by a strong atom, one that is possible and necessarily entails every proposition or its negation.
- **□BF (type t).** Necessarily, if every proposition necessarily has a property, then necessarily every proposition has it.
- **□Boolean Completeness (type t).** Necessarily, every property of propositions has a greatest lower bound.
- **□Relational Choice.** Necessarily, every serial binary relation has a functional subrelation.
- **□Truths are ND-necessary.** Necessarily, every truth is ND-necessary. In C this is the identity $\Box_{\ne}=\lambda p\, .\,p$.
- **McKinsey.** The McKinsey axiom: whatever is necessarily possible is possibly necessary.
- **□McKinsey.** Necessarily, whatever is necessarily possible is possibly necessary.
- **Grz.** The Grzegorczyk axiom: every truth could be true and necessarily impossible if false.
- **□Grz.** Necessarily, every truth could be true and necessarily impossible if false.
- **□Axiom of Infinity (type e).** Necessarily, there are not finitely many individuals.
- **¬ □Weak Rigid Comprehension.** Necessarily, every relation, including a proposition, is coextensive with a weakly rigid one.
- **¬ □Boolean Completeness.** Necessarily, every property of entities of a relational type has a greatest lower bound in that type.
- **¬ BF (relational types).** The Barcan Formula at every relational type, that is, at every type other than e.
- **¬ Atomicity.** Every non-bottom entity of each relational type has an atom below it.
- **¬ ND (type t).** Distinct propositions are necessarily distinct.
- **¬ Infinity Schema (type t).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **¬ □Potential Infinity (type t).** Necessarily, for every natural number there could be at least that many propositions.
- **¬ .3.** The axiom .3: of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.
- **¬ □.3.** Necessarily, of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.
- **¬ .2.** The Geach axiom, or .2: whatever is possibly necessary is necessarily possible.
- **¬ □.2.** Necessarily, whatever is possibly necessary is necessarily possible.
- **¬ □Axiom of Infinity (type t).** Necessarily, there are not finitely many propositions.
- **¬ Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.
- **¬ Separated Structure.** For each typed nonlogical constant c and closed same-typed terms F,G not containing c, equality after application to c implies equality of F and G.
- **¬ Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **¬ Maximalism (signature Σ).** The Maximalism schema for the fixed nonlogical signature Σ: every closed identity of its language not provable in C(Σ) is false.

## Definition

The stitching construction of Barton and Goodsell (Continuum Contingency, §8). Work in a generic extension $V[G]$ of a ground model $V$ of ZFC by a weakly homogeneous, hence $V$-decisive, forcing $P$ (§7.1): a set of ordinals definable in $V[G]$ from parameters in $V$ lies in $V$.

Here $P$ is Cohen forcing, which adds one real, the Cohen real $c$.

Ground model, fixed for this record: $V$ is Gödel's constructible universe, so that $V[G]=L[G]$; that is, the construction is carried out over $L$, which ZFC proves to be a model of ZFC + $V=L$, so this adds nothing to what the construction presupposes. In particular $V\models\mathrm{CH}$.

Four objects: $A$, the full extensional one-world hierarchy over $\mathbb N$ built in $V$; $B$, the same built in $V[G]$; $s$, their [[coalesced-sum|coalesced sum]] with the fullest domains, with individuals $\mathbb N\times\mathbb N$, arrows $a\colon s\to A$ and $b\colon s\to B$ acting as the two projections, and $D_{s,\bar\sigma t}=\mathcal P^{V[G]}(D_{s,\bar\sigma})\times D_{A,\bar\sigma t}\times D_{B,\bar\sigma t}$; and the root $r$, with the individuals of $s$ and an arrow $h\colon r\to s$ that is the identity on them. The only other arrows are the identities and the composites $ah$ and $bh$, and every set of arrows out of an object is a proposition. A root entity of type $\bar\sigma t$ is a pair of a set in $V$ of root tuples, its extension at $r$, and a $\mathbb P$-name for an element of $D_{s,\bar\sigma t}$, its transport along $h$, that $1$ forces to be fixed by every finite bit-flip of the Cohen real, taken up to equality forced by $1$; every such pair is admitted. Evaluation point: $r$.

Interpretation of Σ, fixed for these records: every constant of Σ is relational, and each denotes the top element of its type.

*A member of the group Stitched forcing models, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds Rigid Comprehension.

At every relational type, with any argument types. A root relation $(E,[u])$ is coextensive with $Y_E:=(E,[R_E])$, where $R_E:=(hE,a(hE),b(hE))$ consists of the images of the tuples of $E$. $a(hE)$ is a ground set, since the $A$-projection of an invariantly named entity is forced into a ground set and so is a value computed in $V$; and $R_E$ has an invariant name. $Y_E$ is an exact-image relation, persistent and inextensible at $r$ and at $s$, since every member of its extensions there and at $A$ and $B$ is the image of a member of $E$; so it is rigid.

*Write-up: [stitched-cohen-coalesced-middle](stitched-cohen-coalesced-middle.html). Address: `stitched-cohen-coalesced-middle-universe-constructible#rigid-comprehension`. By GPT-6 Astra (OpenAI), prompted by Daniel Kodsi, 22 October 2026; integrated by OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 28 October 2026, 2026-10-29.*

### Holds □Strong Atomicity (type t), □BF (type t), □Boolean Completeness (type t).

At every object every set of arrows out of it is a proposition, so its propositions form a finite power set. The singletons are possible and decide every proposition, and their transports are singletons or $\bot$ (or $\top$ at $A$ and $B$), so they are strong atoms and every nonzero proposition contains one. Transport of propositions along each arrow is onto, so BF holds at type $t$ everywhere; and every family of propositions has a meet.

*Write-up: [stitched-cohen-coalesced-middle](stitched-cohen-coalesced-middle.html). Address: `stitched-cohen-coalesced-middle-universe-constructible#finite-propositional-algebras`. By GPT-6 Astra (OpenAI), prompted by Daniel Kodsi, 22 October 2026; integrated by OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 28 October 2026, 2026-10-29.*

### Holds □Relational Choice.

At $r$, a serial root relation has a serial extension in $V$, and choice in $V$ gives a functional subrelation of it, admitted with transport $\bot$. At $s$, choice in $V[G]$ on the fullest domains does the same, and $A$ and $B$ are full in $V$ and $V[G]$.

*Write-up: [stitched-cohen-coalesced-middle](stitched-cohen-coalesced-middle.html). Address: `stitched-cohen-coalesced-middle-universe-constructible#relational-choice`. By GPT-6 Astra (OpenAI), prompted by Daniel Kodsi, 22 October 2026; integrated by OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 28 October 2026, 2026-10-29.*

### Fails □Weak Rigid Comprehension, □Boolean Completeness.

At $s$, at type $et$. If $Y=(c\times\{0\},C,C^{\prime})$ were weakly rigid, weak persistence would give $c\subseteq C$, and for $n\notin c$ weak inextensibility applied to $Z_n:=(\mathbb N\times\mathbb N,\mathbb N\setminus\{n\},\mathbb N)$, necessary of every $(k,0)$ with $k\in c$, would give $C\subseteq\mathbb N\setminus\{n\}$; so $C=c$, which is not in $V$. Likewise a least upper bound $J$ of the haecceities of the $(k,0)$, $k\in c$, would have $J_A=c$. So Weak Rigid Comprehension and Boolean Completeness fail at $s$, which $r$ sees.

*Write-up: [stitched-cohen-coalesced-middle](stitched-cohen-coalesced-middle.html). Address: `stitched-cohen-coalesced-middle-universe-constructible#new-real-at-middle`. By GPT-6 Astra (OpenAI), prompted by Daniel Kodsi, 22 October 2026; integrated by OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 28 October 2026, 2026-10-29.*

### Fails BF (relational types).

At type $et$. Every root entity of type $et$ has, as transport, an invariantly named element of $D_{s,et}$, whose three components are ground sets. So $Y_{D_{r,et}}$, the exact-image relation of all of them, holds necessarily of every root entity of type $et$, but at $s$ it does not hold of $(c\times\{0\},\varnothing,\varnothing)$. BF fails at $et$; at type $e$ it holds, $h$ being the identity on individuals and $a,b$ onto.

*Write-up: [stitched-cohen-coalesced-middle](stitched-cohen-coalesced-middle.html). Address: `stitched-cohen-coalesced-middle-universe-constructible#barcan-new-entities`. By GPT-6 Astra (OpenAI), prompted by Daniel Kodsi, 22 October 2026; integrated by OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 28 October 2026, 2026-10-29.*

### Fails Atomicity.

At type $(et)t$. The root entity with empty root extension whose transport is the set of $s$-entities of type $et$ that are not transports of root entities, with empty terminal components, is nonzero. A nonzero entity below it with a single instance at $s$ would have that instance invariantly named, hence a transport of a root entity. So every nonzero entity below it has two instances there, which a ground coordinate test separates.

*Write-up: [stitched-cohen-coalesced-middle](stitched-cohen-coalesced-middle.html). Address: `stitched-cohen-coalesced-middle-universe-constructible#atomless-new-entities`. By GPT-6 Astra (OpenAI), prompted by Daniel Kodsi, 22 October 2026; integrated by OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 28 October 2026, 2026-10-29.*

### Fails ND (type t).

$\{1_r\}$ and $\bot$ are distinct propositions at $r$, and both have transport $\bot$ along $h$.

*Write-up: [stitched-cohen-coalesced-middle](stitched-cohen-coalesced-middle.html). Address: `stitched-cohen-coalesced-middle-universe-constructible#nd-t-fails`. By GPT-6 Astra (OpenAI), prompted by Daniel Kodsi, 22 October 2026; integrated by OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 28 October 2026, 2026-10-29.*

### Fails Infinity Schema (type t).

A root proposition is a truth value at $r$ with a $\mathbb P$-name for an element of $D_{s,t}$, the eight triples of truth values, that $1$ forces to be fixed by every finite bit-flip of the Cohen real. Such a name has a value decided by the trivial condition: the Boolean value of each of the eight alternatives is invariant under the finite bit-flips, which act ergodically on the Cohen algebra, so is $0$ or $1$. So there are exactly sixteen propositions at $r$, and seventeen pairwise distinct ones do not exist there.

*Address: `stitched-cohen-coalesced-middle-universe-constructible#sixteen-root-propositions`. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, checking a proposal made in a survey of filling-in verdicts the same day, 2026-12-03.*

### Holds □Truths are ND-necessary.

At $r$ take $q$ true at $1_r$ only (truth value $1$ with the name of $\bot$). No arrow returns to $r$, so $\Diamond q$ holds at $1_r$ and at no other arrow out of $r$; hence $\Box(\Diamond q\to p)$ holds at $r$ for every truth $p$, which is ND-necessary. At $s$ take the proposition true at $1_s$ only, likewise; $A$ and $B$ are one-world, so their truths are necessary.

*Address: `stitched-cohen-coalesced-middle-universe-constructible#isolated-truths`. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, checking a proposal made in a survey of filling-in verdicts the same day, 2026-12-03.*

### Fails □Potential Infinity (type t).

As for individuals (the argument boundedly-many-individuals-somewhere), at type $t$. With $v$ and $n$ as the condition says, the numeral $\operatorname{Suc}^{n+1}_t\mathbf 0_t$ is a finite cardinality at $v$ and holds of no property of propositions at the identity arrow of any object reachable from $v$, so Potential Infinity (type $t$) fails at the identity arrow of $v$, and at the arrow into $v$; its necessitation fails at the evaluation point. No choice is used.

*General argument `arguments/boundedly-many-propositions-somewhere`. It requires that There are an object $v$ reachable from the evaluation point and a natural number $n$ such that every object reachable from $v$ has at most $n$ propositions. Here: $A$, reached by $ah$, is a one-world extensional hierarchy, with two propositions, and only its identity leaves it. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*

### Fails .3.

Let $h\in p\setminus q$ and $h^{\prime}\in q\setminus p$. Since $p$ is persistent, every world after $h$ is in $p$, so $\Box p\land\neg q$ holds at $h$; symmetrically $\Box q\land\neg p$ holds at $h^{\prime}$. So $\Diamond(\Box p\land\neg q)\land\Diamond(\Box q\land\neg p)$ holds at the evaluation point, against .3. This is incomparable-dot-three without fullness: in a full model the sets of worlds after two incomparable arrows are such propositions, and in a restricted model it is enough that some persistent propositions cross, such as the sets of arrows identifying two given points.

*General argument `arguments/crossing-persistent-dot-three`. It requires that Two propositions $p,q$ at the evaluation object are persistent, $h\in p$ implying $m\circ h\in p$ for every arrow $m$ out of the target of $h$ (and likewise for $q$), and neither includes the other. Here: The two propositions of disjoint-persistent-propositions. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails □.3.

The argument crossing-persistent-dot-three at the identity of that object refutes .3 there; an arrow into it is a world at which .3 fails.

*General argument `arguments/crossing-persistent-necessary-dot-three`. It requires that At some object reachable from the evaluation point, two persistent propositions neither of which includes the other, as in crossing-persistent-propositions. Here: At $r$, as in crossing-persistent-propositions. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Holds McKinsey.

At a dead end $h$ the only world seen is $h$ itself, so for every proposition $p$ at the evaluation object, $\Box p$ holds at $h$ if $p$ does and $\Box\neg p$ if not. So $\Diamond(\Box p\lor\Box\neg p)$ holds at the evaluation point for every $p$: the settled form of McKinsey. No fullness is needed.

*General argument `arguments/dead-end-mckinsey`. It requires that Some arrow $h$ out of the evaluation object is a dead end, a world that sees only itself: $m\circ h=h$ for every arrow $m$ out of its target. Here: $ah$, since $A$ has only its identity. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-09.*

### Holds □McKinsey.

The argument dead-end-mckinsey at the identity of every reachable object gives McKinsey there; a closed sentence holds at an arrow out of the evaluation object just when it holds at the identity of the arrow's target, so McKinsey is necessary.

*General argument `arguments/dead-end-necessary-mckinsey`. It requires that Out of every object reachable from the evaluation point there is a dead-end arrow $h$, with $m\circ h=h$ for every arrow $m$ out of its target. Here: $ah$ out of $r$, $a$ out of $s$, and the identities of $A$ and $B$. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-09.*

### Fails .2.

At a world $h$ in $p$ every later world is in $p$, so $\Box p$ holds there; at a world $h^{\prime}$ in $q$ every later world is in $q$ and so outside $p$, so $\Box\neg p$ holds there. So $\Diamond\Box p\land\Diamond\Box\neg p$ holds at the evaluation point, against .2. This is undirected-dot-two without fullness: in a full model the sets of worlds after two arrows with no common later world are such propositions.

*General argument `arguments/disjoint-persistent-dot-two`. It requires that Two nonempty propositions $p,q$ at the evaluation object are disjoint and persistent: $h\in p$ implies $m\circ h\in p$ for every arrow $m$ out of the target of $h$, and likewise for $q$. Here: $\{ah\}$ and $\{bh\}$: every set of arrows is a proposition, and both are dead ends. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails □.2.

The argument disjoint-persistent-dot-two at the identity of that object refutes .2 there; an arrow into it is a world at which .2 fails.

*General argument `arguments/disjoint-persistent-necessary-dot-two`. It requires that At some object reachable from the evaluation point, two nonempty disjoint persistent propositions, as in disjoint-persistent-propositions. Here: At $r$, as in disjoint-persistent-propositions. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails □Axiom of Infinity (type t).

As for individuals (finitely-many-individuals-somewhere), at type $t$: at the identity arrow of a reachable object with $n$ propositions the Infinity schema at type $t$ fails, and so does the Axiom of Infinity at type $t$, which implies it in C (axiom-of-infinity-t-implies-infinity-t); so its necessitation fails at the evaluation point.

*General argument `arguments/finitely-many-propositions-somewhere`. It requires that Some object reachable from the evaluation point has finitely many propositions. Here: $A$, reached by $ah$, is a one-world extensional hierarchy, with two propositions. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-31.*

### Holds Grz.

Let $p$ be a proposition true at the evaluation point, and $x$ a maximal member of the set of worlds where $p$ holds. If a world $y$ after $x$ had $\neg p$ and a world $z$ after $y$ had $p$, then $z$ would be after $x$ and in the set, so $z=x$ by maximality; then $x$ and $y$ are each after the other, so $y=x$ by antisymmetry, against $\neg p$ at $y$. So $p\land\Box(\neg p\to\Box\neg p)$ holds at $x$, and Grz holds. Grz is valid on such a frame, so no fullness is needed: it holds whatever propositions the domain contains. Maximal members are taken outright, so no choice is used.

*General argument `arguments/maximal-partial-order-grz`. It requires that The arrows out of the evaluation object, each seeing its later arrows $m\circ h$, form a partial order in which every nonempty set of arrows has a maximal member: no two distinct arrows are each later than the other, and every nonempty set contains an arrow after which no other member of the set comes. Here: The worlds are $1$, $h$, $ah$ and $bh$, ordered as written with $ah$ and $bh$ both after $h$, and no arrow leads back. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-09.*

### Holds □Grz.

The argument maximal-partial-order-grz at the identity of every reachable object gives Grz there, so Grz is necessary.

*General argument `arguments/maximal-partial-order-necessary-grz`. It requires that At every object reachable from the evaluation point, the arrows out of it form a partial order in which every nonempty set has a maximal member, as in maximal-partial-order. Here: Out of $r$ as in maximal-partial-order; out of $s$ the worlds are $1$, $a$ and $b$, likewise; $A$ and $B$ have one world each. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-09.*

### Holds □Axiom of Infinity (type e).

In an action model a closed sentence holds at an arrow out of the evaluation object exactly when it holds at the identity arrow of the arrow's target, closed terms denoting entities that every arrow carries to the corresponding denotations at its target (in a one-world or Kripke-style model, the reachable objects are the worlds the evaluation point sees); so it suffices that the Axiom of Infinity at type $e$ holds at the identity arrow of every reachable object $v$. Fix such a $v$, and let $\Phi$ be the entity of type $(et)t$ in the domain at $v$ that holds there of exactly the properties with finite extension. The domain is closed under the operations defined by closed terms, so it contains $W:=\lambda Y^{(et)t}\, .\,\forall X^{et}\, .\,YX\to\Phi X$, which holds at $1_v$ of exactly the cardinalities holding there only of properties with finite extension. $W$ holds of $\mathbf 0_e$, which holds only of properties with empty extension. It passes from $Y$ to $\operatorname{Suc}_e Y$: if $\operatorname{Suc}_e Y$ holds of $X$, then $Xy$ and $Y(\lambda u\, .\,Xu\land u\ne y)$ for some $y$, and since identity at $e$ is literal at $1_v$ the extension of $\lambda u\, .\,Xu\land u\ne y$ is that of $X$ less $y$, which is finite as $W$ holds of $Y$; so $X$ has finite extension. Hence every $Z$ that is a finite cardinality at $1_v$ falls under $W$, and does not hold of $\lambda u\, .\,\top$, whose extension, all the individuals at $v$, is infinite. The step from the domain's entity $\Phi$ is what rules out a nonstandard finite cardinality: without it the impredicative ancestral ranges only over the domain's properties of cardinalities, which need not include one that excludes the universal property. No choice is used: "finite" means in bijection with a natural number, and an infinite set need not be Dedekind infinite.

*General argument `arguments/necessary-axiom-of-infinity-individuals`. It requires that At every object $v$ reachable from the evaluation point, and for $\sigma=e$ and $\sigma=t$: identity at type $\sigma$ is literal at the identity arrow of $v$, and some entity of type $(\sigma t)t$ in the domain at $v$ holds, at the identity arrow of $v$, of exactly those entities of type $\sigma t$ in the domain there whose extension at that arrow is finite. Extensional fullness at every object gives this, and so does codomain-intensions, the intension with value $S_U$ at every arrow into $U$ being in the domain for any sets $S_U$. Here: $A$ and $B$ are full extensional hierarchies (in $V$ and in $V[G]$), so they contain the function true of exactly the entities with finite extension, and the singletons. At $s$ an entity of type $\bar\sigma t$ has an arbitrary extension in $V[G]$ as its first coordinate, with any components in $A$ and $B$; at $r$ a root entity has an arbitrary set in $V$ of root tuples as its extension at $r$, paired with any admissible name, the name of $\bot$ for instance. The set of entities of type $\sigma t$ with finite extension at the object is in $V[G]$, resp. $V$, and so are the singletons, so identity is literal. It requires that There are infinitely many individuals at every object reachable from the evaluation point. Here: The individuals are $\mathbb N$ at $A$ and $B$ and $\mathbb N\times\mathbb N$ at $s$ and $r$. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-31.*

### Fails Witnessed Possibility, Separated Structure, Independence (signature Σ), Maximalism (signature Σ).

Let $c\in\Sigma$ have relational type $\tau$, so $c=\top_\tau$ necessarily. Witnessed Possibility fails for the pure formula $x\ne\top_\tau$, witnessed by $\bot_\tau$ but impossible of $c$; Separated Structure fails since $\lambda x\, .\,x$ and $\lambda x\, .\,\top_\tau$ agree on $c$ and differ; Independence (signature Σ) fails since $c$ denotes what the closed pure term $\top_\tau$ denotes; Distinctness Maximalism (signature Σ) fails since $c=\top_\tau$ is a true identity that C(Σ) does not prove.

*General argument `arguments/sigma-top`. It requires that Every constant of Σ is relational, and each denotes the top element of its type. Here: This is the interpretation the definition fixes. By Claude Fable 5.1 (Anthropic), at Cian Dorr’s request, 2026-09-22.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic; it uses nothing about the model.


## Notes

With strong-atomicity-t-rigid-comprehension-and-barcan-relational-imply-necessary-rigid-comprehension, this shows that BF at relational types cannot be weakened to □BF (type $t$), even with □Strong Atomicity (type $t$), □Relational Choice, □Actuality and BF at type $e$. The invariantly named class of the construction is strictly larger than Barton and Goodsell's ground-definable one (the set of finite modifications of the Cohen real is invariantly named but not ground-definable); the arguments work for either. Claude Fable 5.1's audit confirmed every verdict and supplied the absoluteness argument for closure of $A$'s domains in $V[G]$.

## Sources

- **Astra via Kodsi 22 Oct** — GPT-6 Astra (OpenAI), prompted by Daniel Kodsi, Stitched forcing model with a coalesced middle world, research note of 22 October 2026, §§1–7 (unpaginated), in Daniel Kodsi's submission of 24 October 2026, listed in his pull request #18; OpenAI Codex (GPT-6), prompted by Daniel Kodsi, the record and write-up stitched-cohen-coalesced-middle in his pull request #21 of 28 October 2026.
- **Continuum Contingency** — Neil Barton and Zachary Goodsell, Continuum Contingency, draft of 14 October 2026, §7.1 and §8, Definition 1.

<p class='cert'>Record: <code>topics/classicism/models/stitched-cohen-coalesced-middle.yaml</code></p>

## Paper references

- **Background: Continuum Contingency.** Barton, Neil, and Zachary Goodsell. Continuum Contingency. Draft dated 14 October 2026, 47 pages. Stitches a ground model of set theory to the canonical model of a forcing extension to show that Classicism with □Rigid Comprehension, □Relational Choice and an axiom of infinity is consistent with first- and second-order continuum contingency, together with □Atomicity at type t (Theorem 21) or with Recombination (Theorem 22, which refutes Atomicity at type t, Corollary 23); formalizes the coin-toss argument (Theorem 9). Read directly on 19 October 2026; locators refer to this draft. — §7.1; §8, Definition 1. The stitching construction, here applied over a coalesced sum and with invariantly named rather than ground-definable elements.
