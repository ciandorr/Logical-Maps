# Injective entrances to old and new individuals [Σ independent pair]

<p class='cert'>Model — Source: Misc.; produced by OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 26 November 2026; recorded by OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 26 November 2026; checked by Independently reviewed by two further OpenAI Codex (GPT-6) agents, 26 November 2026.</p>

## Package

- **Strong Atomicity.** At each relational type, every possible entity (one distinct from bottom) is entailed by a strong atom: a possible entity that necessarily entails every entity of the type or its negation. The right-to-left direction is a theorem of C; the principle records the substantive direction.
- **□Atomicity.** Necessarily, every non-bottom entity of each relational type has an atom below it.
- **BF.** The Barcan Formula at every type. The predicate formulation closes the formula schema using lambda abstraction.
- **Well-Ordering.** Every type, including e, is well-ordered by some relation.
- **□Intensional Choice.** Necessarily, if a property is necessarily instantiated, then some property entailing it is necessarily uniquely instantiated.
- **Arithmetic Necessitism.** Given that necessarily zero is not a successor and successor is injective on numbers, the numbers at $\sigma$ form a rigid property. One sentence for each type $\sigma$.
- **Necessity of Arithmetic.** Every arithmetical sentence is either necessarily true or necessarily false, given that possibly zero is not a successor and successor is injective on numbers, where the numbers are the finite cardinalities of properties of a type $\sigma$. One sentence for each type $\sigma$ and each arithmetical sentence at $\sigma$.
- **Necessity of Second-Order Analysis.** Every second-order analytical sentence is either true in every real number structure in every possible world or false in every real number structure in every possible world. One sentence for each type $\sigma$ and each second-order analytical sentence.
- **□Axiom of Infinity (type e).** Necessarily, there are not finitely many individuals.
- **Axiom of Infinity (type t).** There are not finitely many propositions. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **Truths are ND-necessary.** Every truth is ND-necessary, that is, necessary under the distinctness-preserving modality.
- **□Truths are 5-necessary.** Necessarily, every truth is 5-necessary: necessary under every S5 operator. In C this is the identity $\Box_5=\lambda p\, .\,p$.
- **Axiom of Infinity (type e).** There are not finitely many individuals. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **¬ □Inextensible Comprehension.** Necessarily, every relation, including a proposition, is coextensive with an inextensible one.
- **¬ □BF (type t).** Necessarily, if every proposition necessarily has a property, then necessarily every proposition has it.
- **¬ Countable Boolean Completeness.** Every countable property of entities of a relational type has a least upper bound in that type, where a property is countable relative to a type $\sigma$ when it injects into the finite cardinalities of properties of type $\sigma$; one instance for each $\sigma$.
- **¬ Boolean Completeness (type t).** Every property of propositions has a greatest lower bound.
- **¬ Modalized Relational Choice.** Every necessarily serial relation is entailed by a necessarily functional relation.
- **¬ □Relational Choice.** Necessarily, every serial binary relation has a functional subrelation.
- **¬ Analytic Necessitism.** If there could be a real number structure, there is a rigid one that is necessarily a real number structure: rigid numbers and reals, necessarily distinct, with rigid successor and membership. One sentence for each type $\sigma$.
- **¬ □Potential Infinity (type t).** Necessarily, for every natural number there could be at least that many propositions.
- **¬ B for pure sentences.** The B instance for every closed sentence in the pure language.
- **¬ Mathematical Possibilism.** At each admitted carrier type, every complete Boolean algebra whose carrier contains no power-closed subcollection strictly larger than the inexact ordinal benchmark over individuals is relationally order-isomorphic to the propositions entailing some proposition.
- **¬ Self-atoms are atoms (type t).** Every self-atom is an atom.
- **¬ Modal Freedom (signature Σ).** For pure formulas P and Q with free variables among the disjoint tuples x and y, and distinct constants c and d of matching types, if P is possible at c and Q is possible at d then P and Q are jointly possible there.
- **¬ No Contingency (signature Σ).** Each closed sentence of the language of the fixed signature Sigma, if true, is necessary. A sentence schema, standing to No Pure Contingency as Possibility Maximalism (signature Σ) stands to Possibility Maximalism (pure).

## Definition

A symmetric ideally-full model in the sense of Dorr's draft (Definitions 15–18): each object $V$ carries a group $G_V$ of arrows $V\to V$, its [[symmetry-constraint|symmetries]], the arrows act on a base of points (usually the individuals), and the pinning sets at each object are its finite sets of base points. The relational domains hold exactly the symmetric intensions [[pinning|pinned down]] by a finite set.

A symmetric ideally-full intensional action model over three objects. $E$ and $O$ are those of [[one-new-individual-upper-point]]: individuals $E=\mathbb N$ and $O=\mathbb N\sqcup\{*\}$; from $E$ and $O$ to $E$ all injections, to $O$ the injections with range in $\mathbb N$ and, from $O$, the permutations fixing $*$. A root $R$ with countably infinitely many individuals has only its identity loop and admits every injection into $E$ and into $O$, including injections whose ranges contain $*$; there are no arrows back to $R$. The symmetry groups are $\operatorname{Sym}(E)$, the permutations of $O$ fixing $*$, and the trivial group at $R$; every object carries the ideal of finite sets, so the root's actual extension is unrestricted. The evaluation point is the identity arrow on $R$.

Individuals, fixed for this record: the individuals at each object are the base the construction describes, and the arrows act on them as on the base.

Interpretation of Σ, fixed for this record: Σ is two propositional constants $c, d$ denoting the propositions $p, q$ given for this record under the condition independent-pair.

*A member of the group Symmetric ideally-full models, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds Strong Atomicity, □Atomicity.

At any occupied upper extension, modify the entrance off its finite pin to cover the tuple's finite support and the unique new individual if the target has one. The orbit of that tuple with those preimages marked is an atom. At an unmarked target, finite partial bijections extend to permutations there; at the marked target, the marked preimage forces every further occupied extension to occur along a permutation. Its transports are atoms or bottom. At the upper objects the same finite marking within each arrow class gives ordinary atoms below all nonzero relations.

*Write-up: [injective-entrances-to-old-and-new-individuals](injective-entrances-to-old-and-new-individuals.html). Address: `injective-entrances-to-old-and-new-individuals-sigma-independent-pair#strong-atoms`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 26 November 2026.*

### Fails □Inextensible Comprehension.

At $E$, a coextension of the universal property has full extensions at every injection into $E$, by finite approximation with permutations. Weak inextensibility forces its extension at the old inclusion into $O$ to omit $*$. All these members remain different from $*$ by injectivity, but after returning to $E$ the extension contains the image of $*$. This contradicts inextensibility at the inclusion.

*Write-up: [injective-entrances-to-old-and-new-individuals](injective-entrances-to-old-and-new-individuals.html). Address: `injective-entrances-to-old-and-new-individuals-sigma-independent-pair#inextensibility`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 26 November 2026.*

### Holds BF. Fails □BF (type t).

A bijective entrance agreeing on the tester's pin lifts any target value by extending its extensions along the matching finite restrictions. At $E$ all old propositions identify the two kinds of endomorphism after entering $O$, while a target proposition distinguishes them. A root of this upper model therefore fails propositional BF.

*Write-up: [injective-entrances-to-old-and-new-individuals](injective-entrances-to-old-and-new-individuals.html). Address: `injective-entrances-to-old-and-new-individuals-sigma-independent-pair#barcan`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 26 November 2026.*

### Fails Countable Boolean Completeness, Boolean Completeness (type t).

For each old root individual the proposition that its image is the new point is admitted. The even-indexed family is countable. A join would separate fresh even and odd marked preimages, which no finite pin can do.

*Write-up: [injective-entrances-to-old-and-new-individuals](injective-entrances-to-old-and-new-individuals.html). Address: `injective-entrances-to-old-and-new-individuals-sigma-independent-pair#countable-completeness`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 26 November 2026.*

### Holds Well-Ordering, □Intensional Choice. Fails Modalized Relational Choice, □Relational Choice.

Free actual extensions admit well-orders and hence choices at the root. For Intensional Choice take one witness per orbit of the finite pin's images. A common finite list of additional source points supplies enough unmarked images to fix the support of the chosen witnesses. This gives an equivariant unique choice at every arrow. At the upper unmarked object, swapping two individuals outside a selector's finite pin prevents any choice of an element from each two-element individual property, even for a necessarily serial relation.

*Write-up: [injective-entrances-to-old-and-new-individuals](injective-entrances-to-old-and-new-individuals.html). Address: `injective-entrances-to-old-and-new-individuals-sigma-independent-pair#choice`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 26 November 2026.*

### Holds Arithmetic Necessitism, Necessity of Arithmetic, Necessity of Second-Order Analysis, □Axiom of Infinity (type e), Axiom of Infinity (type t). Fails Analytic Necessitism, □Potential Infinity (type t).

At upper points every present subset fixed by the stabilizer of a finite support is admitted. Thus the standard numeral cut is admitted. The structure data of any real structure admit all external subsets and relations of its numbers and reals, which are pointwise fixed by its stabilizer. The root supports a real structure on its continuum many individual properties; the upper unmarked object has only countably many individual properties and has no such structure. Upper proposition sorts are finite, the root proposition sort and all individual sorts infinite.

*Write-up: [injective-entrances-to-old-and-new-individuals](injective-entrances-to-old-and-new-individuals.html). Address: `injective-entrances-to-old-and-new-individuals-sigma-independent-pair#arithmetic-and-analysis`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 26 November 2026.*

### Fails B for pure sentences.

Only the root has a current well-order of individuals, since a fresh transposition preserves any proposed upper order having a finite pin. This pure truth cannot return from an upper object. Coupling it with the two requirements that the same name is respectively top and bottom prevents Witnessed Possibility.

*Write-up: [injective-entrances-to-old-and-new-individuals](injective-entrances-to-old-and-new-individuals.html). Address: `injective-entrances-to-old-and-new-individuals-sigma-independent-pair#modal-obstruction`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 26 November 2026.*

### Fails Mathematical Possibilism.

Finite ordinal thresholds and full actual extensions make the continuum-sized regular-open algebra of Cantor space revised-small. The root has enough individual properties to carry this algebra but all its propositional intervals are atomic.

*Write-up: [injective-entrances-to-old-and-new-individuals](injective-entrances-to-old-and-new-individuals.html). Address: `injective-entrances-to-old-and-new-individuals-sigma-independent-pair#mathematical-possibilism`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 26 November 2026.*

### Holds Truths are ND-necessary, □Truths are 5-necessary. Fails Self-atoms are atoms (type t).

A marked-preimage name moves under a permutation of root individuals fixing all pure denotations. The union of two distinct such events is a self-atom but splits at the root. The isolated root identity gives the ND guard for all root truths, and the upper model's two-hat and 5-necessity calculations for all upper truths hold with one distinguished new point.

*Write-up: [injective-entrances-to-old-and-new-individuals](injective-entrances-to-old-and-new-individuals.html). Address: `injective-entrances-to-old-and-new-individuals-sigma-independent-pair#marked-propositions`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 26 November 2026.*

### Holds Axiom of Infinity (type e).

There are infinitely many individuals, and identity at the identity arrow is literal, so no numeral counts them. The set of numerals at type $e$ is fixed by every arrow, hence symmetric and pinned down by the empty set, so finite cardinality is standard and no finite cardinality holds of the universal property.

*From the group *Symmetric ideally-full models*, shared argument `symmetric-ideally-full#axiom-of-infinity-e`. It requires that There are infinitely many individuals at the evaluation world. Here: The base is infinite. By Claude Fable 5.1 (Anthropic), at Cian Dorr's direction, 2026-09-20.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* The type-$e$ half of the members' argument, stated once; "the individuals are the natural numbers" became "there are infinitely many individuals", which also covers the qualitative links model. The type-$t$ half is axiom-of-infinity-t.

### Holds Arithmetic Necessitism.

As the argument arithmetic-necessitism-extensionally-full, with the property of being a numeral supplied by pinning. The intension $Z$ whose value at each arrow $k$ out of the evaluation object is the set of numerals $\mathbf 0_\sigma,\operatorname{Suc}_\sigma\mathbf 0_\sigma,\ldots$ at the target of $k$ is pinned down by the empty set, its value depending on the arrow only through its target, and is symmetric, transport along a permutation of the points carrying numerals to numerals, as transport along any arrow does, numerals being closed terms; so it is in the domain, and so is its transport $k\cdot Z$ to any reachable object, whose extension there is exactly the numerals. Hence at every reachable object the numbers at $\sigma$, the instances of the least inductive property, are exactly the numerals, which transport to numerals; persistence and, given $\Box I^*_\sigma$, necessary distinctness are theorems of C, and inextensibility follows as in that argument. So Arithmetic Necessitism holds at every type. No choice is used.

*General argument `arguments/arithmetic-necessitism-finitely-pinned`. It requires that Write an entity of relational type at the evaluation object as its intension $k\mapsto Y_k$ over the arrows $k$ out of it, so that $Y\bar a$ holds at $k$ iff $k\cdot\bar a\in Y_k$; $Y$ is pinned down by a finite set $N$ of the points the arrows act on when $Y_k=Y_{k^{\prime}}$ for any arrows $k,k^{\prime}$ agreeing on $N$. Every entity in a domain is pinned down by a finite set, in the sense that $k\cdot x=k^{\prime}\cdot x$ for arrows agreeing on it, and the domain of each relational type at the evaluation object holds every intension pinned down by a finite set (in a symmetric model, every symmetric one). Here: Every object carries the ideal of finite sets: the domains hold every symmetric intension pinned down by a finite set, and every entity in them is one. By Claude Fable 5.1 (Anthropic), prompted by Zachary Goodsell, 2026-10-23.*

### Holds Independence (signature Σ). Fails Modal Freedom (signature Σ), No Contingency (signature Σ).

Let $c,d$ denote $p,q$. A closed pure term denotes, relative to an arrow $h$, an entity depending only on $h$'s target (Classicism, §3.5, p. 58), and its denotation relative to $h$ is the transport along $h$ of its denotation at the evaluation point. So for a closed pure term $A$ and arrows $k,k'$ out of the evaluation object with a common target, $k\cdot A=k'\cdot A$; and transport commutes with application, $k\cdot(A\,x)=(k\cdot A)(k\cdot x)$. Hence two such arrows that agree on $x$ agree on $A$ and on $A\,x$. By (2), $k\cdot q\ne k'\cdot q$ while $k$ and $k'$ agree on $p$, so $q\ne A$ and $q\ne A\,p$ for every closed pure $A$; by (3), likewise $p\ne A$ and $p\ne A\,q$. With $\Sigma=\{c,d\}$ these are all the instances of Independence (signature Σ) ($n\le1$, the constants being distinct), so it holds. Modal Freedom (signature Σ) fails at $P(x):=x$, $Q(y):=y$: $\Diamond c$ and $\Diamond d$ hold since $p$ and $q$ are nonempty, and $\Diamond(c\land d)$ fails since $p\cap q=\varnothing$. No Contingency (signature Σ) fails: if $p$ is true, $c$ is true and not necessary, since $q$ is nonempty and disjoint from $p$; if $p$ is false, $\neg c$ is true and not necessary, since $p$ is nonempty.

*General argument `arguments/independent-pair`. It requires that There are propositions $p,q$ in the domain at the evaluation object such that (1) each is possible (nonempty) and they are jointly impossible ($p\cap q=\varnothing$ as sets of arrows); (2) some arrows $k,k'$ out of the evaluation object with a common target have $k\cdot p=k'\cdot p$ but $k\cdot q\ne k'\cdot q$; and (3) some arrows $l,l'$ out of the evaluation object with a common target have $l\cdot q=l'\cdot q$ but $l\cdot p\ne l'\cdot p$. Here $k\cdot p$ is transport, the proposition $\{j:j\circ k\in p\}$ at the target. Here: For points $x_0,x_1,x_2$ of the root's base (its individuals at the base setting), $p:=\{h:R\to O:hx_0=*\}$ and $q:=\{h:R\to O:hx_1=*\}$: symmetric (the symmetries of $O$ fix $*$), pinned down by $\{x_0\}$ and $\{x_1\}$, disjoint by injectivity. Out of $O$, an arrow into $E$ or into the old part never yields a member, and a permutation $j$ fixing $*$ has $j\circ h\in p$ iff $h\in p$; so the transport along $h:R\to O$ of either is the permutations fixing $*$ if $h$ is in it and $\varnothing$ otherwise. Take $k,k',l,l':R\to O$ sending $x_2,x_1,x_0,x_2$, respectively, to $*$: $k,k'$ agree on $p$ and differ on $q$, and $l,l'$ agree on $q$ and differ on $p$. It requires that Σ consists of exactly two propositional constants $c,d$ (type $t$), denoting propositions $p,q$ that meet the conditions of independent-pair. Here: This is the interpretation. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-02.*


## Sources

- **Dorr and Claude, 6 Oct** — Claude Fable 5.1 (Anthropic), prompted by Cian Dorr, 6 October 2026: the symmetric old-and-new model and obstruction to Inextensible Comprehension, with later verification by Claude Opus 5.5.
- **Codex via Kodsi, 26 Nov** — OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 26 November 2026, the single new individual and the independent root with unrestricted injective entrances.

<p class='cert'>Record: <code>topics/classicism/models/injective-entrances-to-old-and-new-individuals.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — Appendix D, symmetric intensional models
