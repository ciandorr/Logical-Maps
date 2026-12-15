# Invariant traces before symmetric surjections [Σ independent pair]

<p class='cert'>Model — Source: Misc.; produced by OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 27 November 2026; recorded by OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 27 November 2026; checked by Two independent OpenAI Codex (GPT-6) reviews, 27 November 2026.</p>

## Package

- **□Truths are ND-necessary.** Necessarily, every truth is ND-necessary. In C this is the identity $\Box_{\ne}=\lambda p\, .\,p$.
- **□Transversal.** Necessarily, there is a property of properties that picks out exactly one property from each coextension class, that is, exactly one property coextensive with any given property.
- **□Boolean Completeness.** Necessarily, every property of entities of a relational type has a greatest lower bound in that type.
- **Atomicity.** Every non-bottom entity of each relational type has an atom below it.
- **Well-Ordering.** Every type, including e, is well-ordered by some relation.
- **Truths are ND-necessary.** Every truth is ND-necessary, that is, necessary under the distinctness-preserving modality.
- **Rigid Comprehension.** Every relation, including a proposition, is coextensive with a rigid one.
- **□Tame Rigidity.** Necessarily, every weakly rigid relation, including a proposition, is rigid.
- **□Rigid Power.** Necessarily, if a relation is rigid, so is the property of being a rigid relation that entails it.
- **□Weakly Rigid Power.** Necessarily, if a relation is weakly rigid, so is the property of being a weakly rigid relation that entails it.
- **Mathematical Possibilism.** At each admitted carrier type, every complete Boolean algebra whose carrier contains no power-closed subcollection strictly larger than the inexact ordinal benchmark over individuals is relationally order-isomorphic to the propositions entailing some proposition.
- **Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **¬ McKinsey.** The McKinsey axiom: whatever is necessarily possible is possibly necessary.
- **¬ .2.** The Geach axiom, or .2: whatever is possibly necessary is necessarily possible.
- **¬ □Actuality.** Necessarily, there is a true proposition that entails every true proposition.
- **¬ BF (type t).** If every proposition necessarily has a property, then necessarily every proposition has it.
- **¬ Self-Atomicity (type t).** Every possible proposition is entailed by a self-atom: a possible proposition that necessarily, if true, is an atom, that is, one that entails that it is the actual world.
- **¬ Rigid Rigidity.** Being rigid is a rigid property of relations, including propositions.
- **¬ Weakly Rigid Weak Rigidity.** Being weakly rigid is a weakly rigid property of relations, including propositions.
- **¬ Modal Freedom (signature Σ).** For pure formulas P and Q with free variables among the disjoint tuples x and y, and distinct constants c and d of matching types, if P is possible at c and Q is possible at d then P and Q are jointly possible there.
- **¬ No Contingency (signature Σ).** Each closed sentence of the language of the fixed signature Sigma, if true, is necessary. A sentence schema, standing to No Pure Contingency as Possibility Maximalism (signature Σ) stands to Possibility Maximalism (pure).
- **¬ Axiom of Infinity (type e).** There are not finitely many individuals. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **¬ Infinity Schema (type e).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **¬ Possible Infinity (type e).** Possibly there are not finitely many individuals: the Axiom of Infinity at this type, under a diamond.
- **¬ Potential Infinity (type e).** For every natural number, there could be at least that many individuals: each number counted at type $e$ possibly holds of some property of individuals.

## Definition

A symmetric ideally-full model with two objects and pinning sets of size at most $\kappa$: an isolated-identity [[roots-and-entrances|root]] $R$, whose only arrow to itself is its identity, with one [[roots-and-entrances|entrance]] $e$ into the one object $O$ of a κ-pinned surjection product (the frame surjection-product, with free words and all permutations), every arrow out of $R$ other than $1_R$ being $e$ followed by an arrow of $O$. $O$ keeps its points, pinning sets and symmetries $\{1_K\}\times\operatorname{Sym}(U)$; $R$ has only its identity as symmetry, $e$ acts on the points as the identity, and the pinning sets at $R$ contain no member of $U$. So a root entity's extension at $(k,s)\circ e$ depends only on the word $k$, and by symmetry is invariant under every permutation of $U$: its old value is an old entity fixed by every permutation.

Prepend an isolated-identity root to the symmetric surjection product with free words and singleton individuals. The coefficients are surjections on a set of size $\kappa^+$ and pins have size at most $\kappa$. All exits are the new entrance followed by an old arrow. Each root relation consists of an unrestricted actual extension and one old whole entity fixed by every permutation of the coefficient set. The old object is [[symmetric-surjections-free-words-glued]] with Σ top; compare the roots with a single entrance in [[coalesced-sums]], whose entities are not restricted to invariant traces.

Individuals, fixed for this record: there is a single individual at every object. The arrows still act on the base as the construction says, and the base still supplies the pinning sets and the symmetry groups.

Interpretation of Σ, fixed for this record: Σ is two propositional constants $c, d$ denoting the propositions $p, q$ given for this record under the condition independent-pair.

*A member of the group Symmetric ideally-full models, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Fails McKinsey, .2.

A root proposition may take as its old value any proposition of $O$ fixed by every permutation, such as the arrows whose word ends in a letter $x$, or whose word has even length. The argument of [[symmetric-surjections-free-words-glued]] then applies to the worlds after the entrance: .2 and McKinsey fail.

*Address: `fixed-traces-before-symmetric-surjections-sigma-independent-pair#visible-words`. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-09.*

### Holds □Truths are ND-necessary, □Transversal.

The source has a true identity-only atom and arbitrary actual extensions. At the old object every truth with pin P has the guard that the coefficient is injective on P and the word is empty. Any arrow that can reach this guard already agrees with a permutation on P and has empty word, so it satisfies the truth. The old component also has necessary coextension Transversal by the support-intersection argument. The source and its entire old cone therefore satisfy both principles.

*Write-up: [fixed-traces-before-symmetric-surjections](fixed-traces-before-symmetric-surjections.html). Address: `fixed-traces-before-symmetric-surjections-sigma-independent-pair#old-cone-necessity-and-transversal`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-27.*

### Holds □Boolean Completeness, Atomicity, Well-Ordering, Truths are ND-necessary. Fails □Actuality, BF (type t), Self-Atomicity (type t).

Permuting a pin disjointly away gives a second pin of the same fixed entity. Surjections interpolate both prescriptions, so a fixed old profile is precisely a word-indexed list of invariant tuple sets. These admit all unions. The root algebra is the product with a free current power set and is atomic, with word-and-orbit atoms in its old factor. Its current-only true atom witnesses ND-necessity, and actual extensions admit well-orders. The old point is atomless. No self-atom can lie below a nonzero old-only proposition, since such a self-atom would be instantiated at an atomless old point. A tester for invariant old propositions excludes a noninvariant collision test.

*Write-up: [fixed-traces-before-symmetric-surjections](fixed-traces-before-symmetric-surjections.html). Address: `fixed-traces-before-symmetric-surjections-sigma-independent-pair#complete-algebras`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 27 November 2026.*

### Holds Rigid Comprehension, □Tame Rigidity, □Rigid Power, □Weakly Rigid Power. Fails Rigid Rigidity, Weakly Rigid Weak Rigidity.

Each tuple projected from the root remains fixed and depends only on the word. Its arbitrary image sets give an admitted rigid relation. Weak rigidity forces exactly those images. Every weakly rigid or rigid future subrelation of a root bound lifts using the preimage of its extension inside that bound; the old component supplies both hereditary powers. The old haecceity of a noninvariant proposition is rigid and fails the tester for invariant entities which necessarily accepts all root inputs.

*Write-up: [fixed-traces-before-symmetric-surjections](fixed-traces-before-symmetric-surjections.html). Address: `fixed-traces-before-symmetric-surjections-sigma-independent-pair#rigid-images`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 27 November 2026.*

### Holds Mathematical Possibilism.

Singleton individuals bound the ordinal benchmark by finitely many thresholds. Free actual extensions make every countably infinite subset power-closed, so only finite carriers are revised-small. A suitable finite union of word atoms supplies every finite Boolean interval.

*Write-up: [fixed-traces-before-symmetric-surjections](fixed-traces-before-symmetric-surjections.html). Address: `fixed-traces-before-symmetric-surjections-sigma-independent-pair#mathematical-possibilism`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 27 November 2026.*

### Holds Independence (signature Σ). Fails Modal Freedom (signature Σ), No Contingency (signature Σ).

Let $c,d$ denote $p,q$. A closed pure term denotes, relative to an arrow $h$, an entity depending only on $h$'s target (Classicism, §3.5, p. 58), and its denotation relative to $h$ is the transport along $h$ of its denotation at the evaluation point. So for a closed pure term $A$ and arrows $k,k'$ out of the evaluation object with a common target, $k\cdot A=k'\cdot A$; and transport commutes with application, $k\cdot(A\,x)=(k\cdot A)(k\cdot x)$. Hence two such arrows that agree on $x$ agree on $A$ and on $A\,x$. By (2), $k\cdot q\ne k'\cdot q$ while $k$ and $k'$ agree on $p$, so $q\ne A$ and $q\ne A\,p$ for every closed pure $A$; by (3), likewise $p\ne A$ and $p\ne A\,q$. With $\Sigma=\{c,d\}$ these are all the instances of Independence (signature Σ) ($n\le1$, the constants being distinct), so it holds. Modal Freedom (signature Σ) fails at $P(x):=x$, $Q(y):=y$: $\Diamond c$ and $\Diamond d$ hold since $p$ and $q$ are nonempty, and $\Diamond(c\land d)$ fails since $p\cap q=\varnothing$. No Contingency (signature Σ) fails: if $p$ is true, $c$ is true and not necessary, since $q$ is nonempty and disjoint from $p$; if $p$ is false, $\neg c$ is true and not necessary, since $p$ is nonempty.

*General argument `arguments/independent-pair`. It requires that There are propositions $p,q$ in the domain at the evaluation object such that (1) each is possible (nonempty) and they are jointly impossible ($p\cap q=\varnothing$ as sets of arrows); (2) some arrows $k,k'$ out of the evaluation object with a common target have $k\cdot p=k'\cdot p$ but $k\cdot q\ne k'\cdot q$; and (3) some arrows $l,l'$ out of the evaluation object with a common target have $l\cdot q=l'\cdot q$ but $l\cdot p\ne l'\cdot p$. Here $k\cdot p$ is transport, the proposition $\{j:j\circ k\in p\}$ at the target. Here: For distinct letters $x,y,z$, let $p$ and $q$ be the sets of arrows $(w,s)\circ e$ out of $R$ whose word $w$ ends in $x$, resp. $y$: root propositions whose extension at $(w,s)\circ e$ depends on the word alone and is fixed by every permutation, so admitted; disjoint and nonempty. As $j\circ(w,s)\circ e$ has a word ending in the last letter of $w$ when $w$ is nonempty, along $(u,1)\circ e$ with $u$ one letter a proposition of this kind goes to everything if it asks for $u$ and to $\varnothing$ otherwise. So $k,k':=(y,1)\circ e,(z,1)\circ e$ agree on $p$ and differ on $q$, and $l,l':=(x,1)\circ e,(z,1)\circ e$ agree on $q$ and differ on $p$. It requires that Σ consists of exactly two propositional constants $c,d$ (type $t$), denoting propositions $p,q$ that meet the conditions of independent-pair. Here: This is the interpretation. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-02.*

### Fails Axiom of Infinity (type e), Infinity Schema (type e), Possible Infinity (type e).

No two individuals are distinct, and the numeral $\operatorname{Suc}_e\mathbf{0}_e$ holds of the universal property at type $e$ at every world.

*General argument `arguments/one-individual`. It requires that There is exactly one individual, at every world. Here: There is a single individual at every object. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-02.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic.

### Fails Potential Infinity (type e).

The numeral $\operatorname{Suc}_e\operatorname{Suc}_e\mathbf{0}_e$, a finite cardinality, holds of no property at any world: a property it holds of has two distinct instances, and no two individuals are distinct. So Potential Infinity (type $e$) fails, at that number. This is the strongest of the failures of infinity at type $e$ in such a model, the Axiom of Infinity and Possible Infinity each implying Potential Infinity.

*General argument `arguments/potential-infinity-one-individual`. It requires that There is exactly one individual, at every world. Here: There is a single individual at every object. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*


## Sources

- **Symmetric surjection products** — GPT-6 Astra at Daniel Kodsi's direction, 22 October 2026, extending Cian Dorr's symmetric all-surjections model. Claude Opus 5.5 checked and presented the symmetric surjection products on 28 October.
- **Codex via Kodsi, 27 Nov** — OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 27 November 2026, the entrance restricted to invariant traces, its external joins and power lifting.

<p class='cert'>Record: <code>topics/classicism/models/fixed-traces-before-symmetric-surjections.yaml</code></p>

## Paper references

- **Background: Boolean Completeness does not imply Rigid Comprehension.** Dorr, Cian. Boolean Completeness does not imply Rigid Comprehension. Unpublished draft in progress, 30 July 2026, 27 pages. All page, proposition and lemma locators for this source refer to that draft. Parts of the draft were drafted with AI assistance; its mathematical claims are attributed to the author. — Definitions 15–18 and Proposition 20. Symmetric action profiles in the old component.
