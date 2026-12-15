# Invariant traces before symmetric surjections [Σ true atom]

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
- **¬ McKinsey.** The McKinsey axiom: whatever is necessarily possible is possibly necessary.
- **¬ .2.** The Geach axiom, or .2: whatever is possibly necessary is necessarily possible.
- **¬ □Actuality.** Necessarily, there is a true proposition that entails every true proposition.
- **¬ BF (type t).** If every proposition necessarily has a property, then necessarily every proposition has it.
- **¬ Self-Atomicity (type t).** Every possible proposition is entailed by a self-atom: a possible proposition that necessarily, if true, is an atom, that is, one that entails that it is the actual world.
- **¬ Rigid Rigidity.** Being rigid is a rigid property of relations, including propositions.
- **¬ Weakly Rigid Weak Rigidity.** Being weakly rigid is a weakly rigid property of relations, including propositions.
- **¬ Axiom of Infinity (type e).** There are not finitely many individuals. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **¬ Infinity Schema (type e).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **¬ Possible Infinity (type e).** Possibly there are not finitely many individuals: the Axiom of Infinity at this type, under a diamond.
- **¬ Potential Infinity (type e).** For every natural number, there could be at least that many individuals: each number counted at type $e$ possibly holds of some property of individuals.
- **¬ Modal Freedom (signature Σ).** For pure formulas P and Q with free variables among the disjoint tuples x and y, and distinct constants c and d of matching types, if P is possible at c and Q is possible at d then P and Q are jointly possible there.
- **¬ No Contingency (signature Σ).** Each closed sentence of the language of the fixed signature Sigma, if true, is necessary. A sentence schema, standing to No Pure Contingency as Possibility Maximalism (signature Σ) stands to Possibility Maximalism (pure).
- **¬ Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.
- **¬ Separated Structure.** For each typed nonlogical constant c and closed same-typed terms F,G not containing c, equality after application to c implies equality of F and G.
- **¬ Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **¬ Maximalism (signature Σ).** The Maximalism schema for the fixed nonlogical signature Σ: every closed identity of its language not provable in C(Σ) is false.

## Definition

A symmetric ideally-full model with two objects and pinning sets of size at most $\kappa$: an isolated-identity [[roots-and-entrances|root]] $R$, whose only arrow to itself is its identity, with one [[roots-and-entrances|entrance]] $e$ into the one object $O$ of a κ-pinned surjection product (the frame surjection-product, with free words and all permutations), every arrow out of $R$ other than $1_R$ being $e$ followed by an arrow of $O$. $O$ keeps its points, pinning sets and symmetries $\{1_K\}\times\operatorname{Sym}(U)$; $R$ has only its identity as symmetry, $e$ acts on the points as the identity, and the pinning sets at $R$ contain no member of $U$. So a root entity's extension at $(k,s)\circ e$ depends only on the word $k$, and by symmetry is invariant under every permutation of $U$: its old value is an old entity fixed by every permutation.

Prepend an isolated-identity root to the symmetric surjection product with free words and singleton individuals. The coefficients are surjections on a set of size $\kappa^+$ and pins have size at most $\kappa$. All exits are the new entrance followed by an old arrow. Each root relation consists of an unrestricted actual extension and one old whole entity fixed by every permutation of the coefficient set. The old object is [[symmetric-surjections-free-words-glued]] with Σ top; compare the roots with a single entrance in [[coalesced-sums]], whose entities are not restricted to invariant traces.

Individuals, fixed for this record: there is a single individual at every object. The arrows still act on the base as the construction says, and the base still supplies the pinning sets and the symmetry groups.

Interpretation of Σ, fixed for this record: one designated relational constant $c$ of type $\tau=\bar\sigma t$ denotes $\lambda\bar x\, .\,a$, where $a$ is the unique true atom of the model, the actual-world proposition, the symmetry group; a second designated constant $d$ of the same type denotes $\lambda\bar x\, .\,\neg a$; every other constant of Σ, of which there is at least one, is relational and denotes the top element of its type.

*A member of the group Symmetric ideally-full models, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Fails McKinsey, .2.

A root proposition may take as its old value any proposition of $O$ fixed by every permutation, such as the arrows whose word ends in a letter $x$, or whose word has even length. The argument of [[symmetric-surjections-free-words-glued]] then applies to the worlds after the entrance: .2 and McKinsey fail.

*Address: `fixed-traces-before-symmetric-surjections-sigma-true-atom#visible-words`. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-09.*

### Holds □Truths are ND-necessary, □Transversal.

The source has a true identity-only atom and arbitrary actual extensions. At the old object every truth with pin P has the guard that the coefficient is injective on P and the word is empty. Any arrow that can reach this guard already agrees with a permutation on P and has empty word, so it satisfies the truth. The old component also has necessary coextension Transversal by the support-intersection argument. The source and its entire old cone therefore satisfy both principles.

*Write-up: [fixed-traces-before-symmetric-surjections](fixed-traces-before-symmetric-surjections.html). Address: `fixed-traces-before-symmetric-surjections-sigma-true-atom#old-cone-necessity-and-transversal`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-27.*

### Holds □Boolean Completeness, Atomicity, Well-Ordering, Truths are ND-necessary. Fails □Actuality, BF (type t), Self-Atomicity (type t).

Permuting a pin disjointly away gives a second pin of the same fixed entity. Surjections interpolate both prescriptions, so a fixed old profile is precisely a word-indexed list of invariant tuple sets. These admit all unions. The root algebra is the product with a free current power set and is atomic, with word-and-orbit atoms in its old factor. Its current-only true atom witnesses ND-necessity, and actual extensions admit well-orders. The old point is atomless. No self-atom can lie below a nonzero old-only proposition, since such a self-atom would be instantiated at an atomless old point. A tester for invariant old propositions excludes a noninvariant collision test.

*Write-up: [fixed-traces-before-symmetric-surjections](fixed-traces-before-symmetric-surjections.html). Address: `fixed-traces-before-symmetric-surjections-sigma-true-atom#complete-algebras`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 27 November 2026.*

### Holds Rigid Comprehension, □Tame Rigidity, □Rigid Power, □Weakly Rigid Power. Fails Rigid Rigidity, Weakly Rigid Weak Rigidity.

Each tuple projected from the root remains fixed and depends only on the word. Its arbitrary image sets give an admitted rigid relation. Weak rigidity forces exactly those images. Every weakly rigid or rigid future subrelation of a root bound lifts using the preimage of its extension inside that bound; the old component supplies both hereditary powers. The old haecceity of a noninvariant proposition is rigid and fails the tester for invariant entities which necessarily accepts all root inputs.

*Write-up: [fixed-traces-before-symmetric-surjections](fixed-traces-before-symmetric-surjections.html). Address: `fixed-traces-before-symmetric-surjections-sigma-true-atom#rigid-images`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 27 November 2026.*

### Holds Mathematical Possibilism.

Singleton individuals bound the ordinal benchmark by finitely many thresholds. Free actual extensions make every countably infinite subset power-closed, so only finite carriers are revised-small. A suitable finite union of word atoms supplies every finite Boolean interval.

*Write-up: [fixed-traces-before-symmetric-surjections](fixed-traces-before-symmetric-surjections.html). Address: `fixed-traces-before-symmetric-surjections-sigma-true-atom#mathematical-possibilism`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 27 November 2026.*

### Fails Axiom of Infinity (type e), Infinity Schema (type e), Possible Infinity (type e).

No two individuals are distinct, and the numeral $\operatorname{Suc}_e\mathbf{0}_e$ holds of the universal property at type $e$ at every world.

*General argument `arguments/one-individual`. It requires that There is exactly one individual, at every world. Here: There is a single individual at every object. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-02.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic.

### Fails Potential Infinity (type e).

The numeral $\operatorname{Suc}_e\operatorname{Suc}_e\mathbf{0}_e$, a finite cardinality, holds of no property at any world: a property it holds of has two distinct instances, and no two individuals are distinct. So Potential Infinity (type $e$) fails, at that number. This is the strongest of the failures of infinity at type $e$ in such a model, the Axiom of Infinity and Possible Infinity each implying Potential Infinity.

*General argument `arguments/potential-infinity-one-individual`. It requires that There is exactly one individual, at every world. Here: There is a single individual at every object. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*

### Fails Modal Freedom (signature Σ).

Let $P(X)$ be the pure formula $\forall\bar x\, .\,X\bar x$. Then $P(c)$ denotes $a$, which is true, so possible, and $P(d)$ denotes $\neg a$, which is possible because the actual world is contingent. But $P(c)\land P(d)$ denotes $a\land\neg a$, which is impossible. Since $c$ and $d$ are distinct constants, this is a failing instance of Modal Freedom (signature Σ). The second constant changes no other verdict: $d$ denotes what $\neg c$ does, so every sentence of the signature means what one without $d$ means.

*General argument `arguments/sigma-true-atom-modal-freedom`. It requires that Σ has a designated relational constant $c$ of type $\tau=\bar\sigma t$ denoting $\lambda\bar x\, .\,a$, where $a$ is the actual-world proposition, the unique true atom, and a second designated constant $d$ of the same type denoting $\lambda\bar x\, .\,\neg a$; every other constant, of which there is at least one, is relational and denotes the top element of its type. Here: This is the interpretation. It requires that The actual-world proposition $a$, the strongest truth, is in the domain; it is necessary at no world, and some arrow $k$ out of the evaluation object takes it to a proposition false at $k$'s target ($1\notin k\cdot a$). Here: The actual-world proposition $\{1_R\}$ is in the domain, actual extensions being unrestricted and its old value empty; it is necessary at no world, since the entrance carries it to $\bot$, and the entrance does not fix it. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-02.*

### Fails No Contingency (signature Σ), Witnessed Possibility, Separated Structure, Independence (signature Σ), Maximalism (signature Σ).

No Contingency (signature Σ) fails, since the Σ-sentence $\forall\bar x\, .\,c\bar x$ denotes $a$, true and contingent; Witnessed Possibility fails for the pure formula $x=\top_\tau$, witnessed by $\top_\tau$, since $\Diamond(c=\top_\tau)$ is $\Diamond\Box a$ and $a$ is necessary at no world; Separated Structure fails with it, being equivalent to Possibly Witnessed Possibility; Independence (signature Σ) and Distinctness Maximalism (signature Σ) fail through the other relational constants: such a constant $c'$ of type $\tau'$ denotes what the closed pure term $\top_{\tau'}$ denotes, and $c'=\top_{\tau'}$ is a true identity that C(Σ) does not prove. These two failures need only the other constants, not the designated ones.

*General argument `arguments/sigma-true-atom`. It requires that Σ has a designated relational constant $c$ of type $\tau=\bar\sigma t$ denoting $\lambda\bar x\, .\,a$, where $a$ is the actual-world proposition, the unique true atom, and a second designated constant $d$ of the same type denoting $\lambda\bar x\, .\,\neg a$; every other constant, of which there is at least one, is relational and denotes the top element of its type. Here: This is the interpretation. It requires that The actual-world proposition $a$, the strongest truth, is in the domain; it is necessary at no world, and some arrow $k$ out of the evaluation object takes it to a proposition false at $k$'s target ($1\notin k\cdot a$). Here: The actual-world proposition $\{1_R\}$ is in the domain, actual extensions being unrestricted and its old value empty; it is necessary at no world, since the entrance carries it to $\bot$, and the entrance does not fix it. By Claude Fable 5.1 (Anthropic), at Cian Dorr’s request, 2026-09-22.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* The verbatim copies in ten records (finite-support, symmetric and full action models) stated once for the topic. Its B clause is now sigma-true-atom-b, which needs an arrow from which the actual world is out of reach. "$a$ is fixed by no arrow but the identity" became "some arrow does not fix $a$": in a symmetric model the actual-world proposition is the symmetry group, which its members fix, and the conclusion needs only the weaker claim.

*Revised 2026-12-12 by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr:* Dropped the closing remark that no closed pure term denotes $\lambda\bar x\, .\,a$. It is false in some models meeting the conditions: in the full two-object chain $W_0\to W_1$ the closed pure sentence $\exists p\,(\Diamond p\wedge\Diamond\neg p)$ denotes the actual-world proposition. No verdict depended on it (found by the Lean work of 12 December 2026).


## Sources

- **Symmetric surjection products** — GPT-6 Astra at Daniel Kodsi's direction, 22 October 2026, extending Cian Dorr's symmetric all-surjections model. Claude Opus 5.5 checked and presented the symmetric surjection products on 28 October.
- **Codex via Kodsi, 27 Nov** — OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 27 November 2026, the entrance restricted to invariant traces, its external joins and power lifting.

<p class='cert'>Record: <code>topics/classicism/models/fixed-traces-before-symmetric-surjections.yaml</code></p>

## Paper references

- **Background: Boolean Completeness does not imply Rigid Comprehension.** Dorr, Cian. Boolean Completeness does not imply Rigid Comprehension. Unpublished draft in progress, 30 July 2026, 27 pages. All page, proposition and lemma locators for this source refer to that draft. Parts of the draft were drafted with AI assistance; its mathematical claims are attributed to the author. — Definitions 15–18 and Proposition 20. Symmetric action profiles in the old component.
