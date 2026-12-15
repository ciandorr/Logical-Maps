# Finite-rank partial class embeddings with a glued name [countable pins and exact tags]

<p class='cert'>Model — Source: Misc.; produced by OpenAI Codex (GPT-6), prompted by Daniel Kodsi; recorded by OpenAI Codex (GPT-6), prompted by Daniel Kodsi; checked by Independent GPT-6 researchers checked the modal guards, rank saturation, countable-pin joins, choice and the two Boolean representation arguments..</p>

## Package

- **□Truths are ND-necessary.** Necessarily, every truth is ND-necessary. In C this is the identity $\Box_{\ne}=\lambda p\, .\,p$.
- **□Axiom of Infinity (type t).** Necessarily, there are not finitely many propositions.
- **Arithmetic Necessitism.** Given that necessarily zero is not a successor and successor is injective on numbers, the numbers at $\sigma$ form a rigid property. One sentence for each type $\sigma$.
- **Second-Order Analytic Necessitism.** If there could be a real number structure, there is a rigid one, necessarily a real number structure, together with represented powers of every arity up to $n$: rigid properties of rigid relations among the structure's numbers and reals that necessarily represent every relation on them. One sentence for each type $\sigma$ and each $n\ge1$.
- **□Countable Boolean Completeness.** Necessarily, every countable property of entities of a relational type has a least upper bound in that type, with countability relative to a type $\sigma$ as in Countable Boolean Completeness; one instance for each $\sigma$.
- **Mathematical Possibilism.** At each admitted carrier type, every complete Boolean algebra whose carrier contains no power-closed subcollection strictly larger than the inexact ordinal benchmark over individuals is relationally order-isomorphic to the propositions entailing some proposition.
- **Logical Necessity.** The Logical Necessity schema: necessity at distinct matching constants is equivalent to universal truth of the pure-formula. Preserve the side conditions of Witnessed Possibility.
- **¬ Actuality.** There is a true proposition that entails every true proposition.
- **¬ Self-Atomicity (type t).** Every possible proposition is entailed by a self-atom: a possible proposition that necessarily, if true, is an atom, that is, one that entails that it is the actual world.
- **¬ Transversal.** There is a property of properties that picks out exactly one property from each coextension class, that is, exactly one property coextensive with any given property.
- **¬ Relational Choice.** Every serial binary relation has a functional subrelation.
- **¬ Transversal Choice.** Every equivalence relation, at any type including e, has a transversal, that is, a property with exactly one instance in each of its cells.
- **¬ Potential Infinity (type e).** For every natural number, there could be at least that many individuals: each number counted at type $e$ possibly holds of some property of individuals.
- **¬ Atomicity (type t).** Every non-bottom proposition has an atom below it.
- **¬ Boolean Completeness (type t).** Every property of propositions has a greatest lower bound.
- **¬ .3.** The axiom .3: of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.
- **¬ □.3.** Necessarily, of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.
- **¬ .2.** The Geach axiom, or .2: whatever is possibly necessary is necessarily possible.
- **¬ □.2.** Necessarily, whatever is possibly necessary is necessarily possible.
- **¬ Finite Rigidity.** Every rigid relation, including a proposition, is finite.
- **¬ McKinsey.** The McKinsey axiom: whatever is necessarily possible is possibly necessary.
- **¬ □McKinsey.** Necessarily, whatever is necessarily possible is possibly necessary.

## Definition

At one object, take a [[words-and-coefficients|free word]] on countably many letters and a partial injection, its [[words-and-coefficients|coefficient]], of a set of [[words-and-coefficients|index points]], which an equivalence relation divides into infinitely many infinite classes; extend it to send undefined inputs to a default point. On its live domain the partial injection must preserve and reflect the relation. Compose the partial injections and the words, taking the minimum of any rank tags. All undefined index points map to the default when the index points are individuals. Extensions depend on the [[words-and-coefficients|live]] coefficient on a [[pins-and-supports|pin]], the word and the available tag observations, and are equivariant under postcomposition by class automorphisms. Use aleph-one classes of size aleph-one, countable pins and singleton individuals. Keep the same bounds on rank, but allow every extension to read the exact tag. Realize Logical Necessity for the signature by finite last-letter gluing and Henkin compactness, retaining the whole pure theory.

Restricts the coefficients of [[bounded-partial-injections-logical-necessity]] to class embeddings, adapting Dorr's guard for [[symmetric-class-reflecting-surjections]].

*A member of the group Tagged partial injections on infinite classes, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds □Truths are ND-necessary, □Axiom of Infinity (type t), Arithmetic Necessitism, Second-Order Analytic Necessitism. Fails Actuality, Self-Atomicity (type t), Transversal, Relational Choice, Transversal Choice.

The guard keeps every pinned site live with empty word and sufficient tag. Any partial embedding meeting these requirements agrees on the pin with a class automorphism. A current truth is therefore ND-necessary. A partial identity erasing the second of two pins precludes a transversal for properties representing fresh classes. The independent word coordinate supplies persistent real labels and exact representatives of all their powers.

*Write-up: [partial-embeddings-of-infinite-classes](partial-embeddings-of-infinite-classes.html). From the group *Tagged partial injections on infinite classes*, shared argument `partial-embeddings-of-infinite-classes#class-guards`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-27.*

### Holds □Countable Boolean Completeness.

Countably many pins have a common pin and an arbitrary countable union of whole extensions still meets the word and tag restrictions.

*Write-up: [partial-embeddings-of-infinite-classes](partial-embeddings-of-infinite-classes.html). From the group *Tagged partial injections on infinite classes*, shared argument `partial-embeddings-of-infinite-classes#countable-unions`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-27.*

### Fails Potential Infinity (type e).

Exactly one individual exists at every stage.

*Write-up: [partial-embeddings-of-infinite-classes](partial-embeddings-of-infinite-classes.html). From the group *Tagged partial injections on infinite classes*, shared argument `partial-embeddings-of-infinite-classes#singleton-individuals`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-27.*

### Holds Mathematical Possibilism. Fails Atomicity (type t), Boolean Completeness (type t).

The zero-tag atoms supply all finite Boolean intervals, and singletons bound the ordinal benchmark. A scalar requiring infinitely many live inputs has no atom below it. The tag-one atoms labelled by one class have no least upper bound.

*Write-up: [partial-embeddings-of-infinite-classes](partial-embeddings-of-infinite-classes.html). From the group *Tagged partial injections on infinite classes*, shared argument `partial-embeddings-of-infinite-classes#exact-tag`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-27.*

### Holds Logical Necessity.

At finitely many distinct final letters prescribe whole witnessing profiles and pass to a Henkin model by compactness.

*Write-up: [partial-embeddings-of-infinite-classes](partial-embeddings-of-infinite-classes.html). From the group *Tagged partial injections on infinite classes*, shared argument `partial-embeddings-of-infinite-classes#logical-necessity`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-27.*

### Fails .3.

Let $h\in p\setminus q$ and $h^{\prime}\in q\setminus p$. Since $p$ is persistent, every world after $h$ is in $p$, so $\Box p\land\neg q$ holds at $h$; symmetrically $\Box q\land\neg p$ holds at $h^{\prime}$. So $\Diamond(\Box p\land\neg q)\land\Diamond(\Box q\land\neg p)$ holds at the evaluation point, against .3. This is incomparable-dot-three without fullness: in a full model the sets of worlds after two incomparable arrows are such propositions, and in a restricted model it is enough that some persistent propositions cross, such as the sets of arrows identifying two given points.

*General argument `arguments/crossing-persistent-dot-three`. It requires that Two propositions $p,q$ at the evaluation object are persistent, $h\in p$ implying $m\circ h\in p$ for every arrow $m$ out of the target of $h$ (and likewise for $q$), and neither includes the other. Here: The two propositions of disjoint-persistent-propositions. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails □.3.

The argument crossing-persistent-dot-three at the identity of that object refutes .3 there; an arrow into it is a world at which .3 fails.

*General argument `arguments/crossing-persistent-necessary-dot-three`. It requires that At some object reachable from the evaluation point, two persistent propositions neither of which includes the other, as in crossing-persistent-propositions. Here: At the evaluation object, as in crossing-persistent-propositions. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails .2.

At a world $h$ in $p$ every later world is in $p$, so $\Box p$ holds there; at a world $h^{\prime}$ in $q$ every later world is in $q$ and so outside $p$, so $\Box\neg p$ holds there. So $\Diamond\Box p\land\Diamond\Box\neg p$ holds at the evaluation point, against .2. This is undirected-dot-two without fullness: in a full model the sets of worlds after two arrows with no common later world are such propositions.

*General argument `arguments/disjoint-persistent-dot-two`. It requires that Two nonempty propositions $p,q$ at the evaluation object are disjoint and persistent: $h\in p$ implies $m\circ h\in p$ for every arrow $m$ out of the target of $h$, and likewise for $q$. Here: For distinct letters $a,b$, the propositions, depending only on the word and so admitted with the empty pin, true at the arrows whose word ends in $a$, and in $b$; a later arrow's word ends in the same letter. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails □.2.

The argument disjoint-persistent-dot-two at the identity of that object refutes .2 there; an arrow into it is a world at which .2 fails.

*General argument `arguments/disjoint-persistent-necessary-dot-two`. It requires that At some object reachable from the evaluation point, two nonempty disjoint persistent propositions, as in disjoint-persistent-propositions. Here: At the evaluation object, as in disjoint-persistent-propositions. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails Finite Rigidity.

The argument [[finite-rigidity-pinned-size-classes]] with propositions in place of individuals, which needs only infinitely many propositions and so applies with a single individual. Call an intension *codomain-constant* if its value at an arrow depends only on the arrow's codomain; transport keeps an entity codomain-constant with the same values, and a codomain-constant entity whose values are closed under the symmetries is in the domain. Let $V$ be the evaluation object. Transport by a symmetry $g$ of $V$ is a bijection of each domain at $V$, $g^{-1}$ undoing it. For a set $S$ of $n$ propositions at $V$, the disjunction $D_S$ of their haecceities has extension $S$ at $1_V$, identity being literal there; its transport by $g$ has extension $(D_S)_g$, which is the image of $S$ under transport by $g$ (a symmetric entity has $Y_{g}=g\cdot Y_{1}$), again of size $n$. So the $D_S$ with $|S|=n$, for different $n$, lie in different orbits of $G_V$ on entities of type $tt$, and since there are infinitely many propositions there are such $S$ of every finite size. For a set $A$ of positive integers let $Y_A$ be the codomain-constant intension of type $(tt)t$ whose value at an arrow into $V$ is the union of the $G_V$-orbits of the $D_S$ with $|S|\in A$, and $\varnothing$ at arrows into other objects: its values are closed under the symmetries, so it is in the domain, and the $Y_A$ are pairwise distinct. Let $C$ be the codomain-constant intension of type $((tt)t)t$ whose value at each arrow into $U$ is the set of codomain-constant entities of type $(tt)t$ in the domain at $U$; each of these is fixed by every transport, so $C$'s values are closed under the symmetries and $C$ is in the domain. $C$ is persistent, since transport keeps entities codomain-constant. It is inextensible: at a world $k$, every member $B$ of $C$ at a later world $mk$ is $(mk)\cdot Y$ for the codomain-constant $Y$ at $V$ with $B$'s values at the codomains reachable from $mk$'s codomain and $\varnothing$ elsewhere (in the domain, as $B$'s values are closed under the symmetries), and $k\cdot Y$ is a member of $C$ at $k$; so a tester necessarily true at $k$ of the members of $C$ there is true at $mk$ of $B$. So $C$ is rigid, with the infinitely many members $Y_A$ at $V$. It is not [[finite-relations|finite]] in the model: the codomain-constant intension true at each arrow of the cardinalities that hold, at the identity of its codomain, only of relations with finite extension there has values closed under the symmetries (transport by a symmetry carries a symmetric relation's extension at the identity bijectively onto that of its transport) and so is in the domain; it holds of $\mathbf 0$ and, identity being literal at $1_V$, is closed under successor there, so a finite cardinality holding of $C$ would give $C$ a finite extension. So Finite Rigidity fails at type $((tt)t)t$. No choice is used. In a model without symmetries this is [[finite-rigidity-codomain-constants-propositions]] one type higher; the point of the argument is that a symmetry requirement does not block it, since the symmetries preserve the sizes of finite extensions.

*General argument `arguments/finite-rigidity-invariant-proposition-classes`. It requires that Write $G_U$ for the symmetry group of an object $U$ (its identity alone in a model without symmetries), a group of arrows $U\to U$ acting on the domains at $U$ by transport. At every object reachable from the evaluation point the domain of each relational type holds every intension whose value at an arrow depends only on the arrow's codomain $U$ and is a set of tuples of entities at $U$ closed under transport by $G_U$; and identity at every type is literal at the identity arrow of the evaluation object. Here: There is one object, and the symmetries are the units with the empty word and a class automorphism as coefficient (and, where tags are kept, tag $\infty$). The domains hold exactly the extensions determined by the word, the tag information and the coefficient's restriction to a pin, equivariant under postcomposition by the class automorphisms; the empty pin is a pin, so every constant intension whose value is invariant under the class automorphisms is admitted (as the write-up's S5 operator is). The haecceity of an entity is admitted, pinned where the entity is, so identity is literal at the identity. It requires that There are infinitely many propositions at the evaluation world. Here: The propositions $p_x$ that the site $x$ is live, one for each site, are pairwise distinct, as the partial identity on $\{x\}$ shows (write-up, Selection). By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 12 December 2026.*

### Fails McKinsey.

Every world sees a $p$-world and a $\neg p$-world, so $\Box\Diamond p\land\Box\Diamond\neg p$ holds, against McKinsey. This is split-by-a-point-mckinsey for a split proposition of any kind.

*General argument `arguments/split-proposition-mckinsey`. It requires that Some proposition $p$ at the evaluation object is split: after every arrow out of the evaluation object there are a later arrow in $p$ and a later arrow outside it. Here: The propositions, depending only on the word and so admitted with the empty pin, true at the arrows whose word has even length: a later arrow can add one letter or two. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails □McKinsey.

The argument split-proposition-mckinsey at the identity of that object refutes McKinsey there; an arrow into it is a world at which McKinsey fails.

*General argument `arguments/split-proposition-necessary-mckinsey`. It requires that At some object reachable from the evaluation point, some proposition is split, as in split-proposition. Here: At the evaluation object, as in split-proposition. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*


## Sources

- **Dorr's class-pattern argument** — Cian Dorr, the class-pattern guard in the symmetric model with class-reflecting surjections, 16 October 2026.
- **Codex via Kodsi** — OpenAI Codex (GPT-6), prompted by Daniel Kodsi, partial injections on equivalence classes and their modal comparisons, 27 November 2026.

<p class='cert'>Record: <code>topics/classicism/models/partial-embeddings-of-infinite-classes.yaml</code></p>

## Paper references

- **Background: Boolean Completeness does not imply Rigid Comprehension.** Dorr, Cian. Boolean Completeness does not imply Rigid Comprehension. Unpublished draft in progress, 30 July 2026, 27 pages. All page, proposition and lemma locators for this source refer to that draft. Parts of the draft were drafted with AI assistance; its mathematical claims are attributed to the author. — Section 3, symmetric models and finite pinning.
