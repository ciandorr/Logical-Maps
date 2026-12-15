# Full Boolean-valued model: one atom and a Cohen subset of ω₁ [built in L]

<p class='cert'>Model — Source: Misc.; produced by OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 27 November 2026; recorded by OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 27 November 2026; checked by Two further GPT-6 researchers independently checked the forcing, full analytical semantics and exclusion of all candidate represented powers..</p>

## Package

- **Analytic Necessitism.** If there could be a real number structure, there is a rigid one that is necessarily a real number structure: rigid numbers and reals, necessarily distinct, with rigid successor and membership. One sentence for each type $\sigma$.
- **Non-contingency of the Continuum Hypothesis.** Either necessarily every real number structure satisfies the continuum hypothesis, or necessarily every real number structure falsifies it: that every subproperty of the continuum either injects into the natural numbers or is in bijection with the continuum. One sentence for each type $\sigma$.
- **□Countable Boolean Completeness.** Necessarily, every countable property of entities of a relational type has a least upper bound in that type, with countability relative to a type $\sigma$ as in Countable Boolean Completeness; one instance for each $\sigma$.
- **Boolean Completeness.** Every property of entities of a relational type has a greatest lower bound in that type.
- **Functional Choice.** Every serial binary relation admits a selecting operation. Its output type is relational, as required by the type system.
- **Rigid Comprehension.** Every relation, including a proposition, is coextensive with a rigid one.
- **□Intensional Choice.** Necessarily, if a property is necessarily instantiated, then some property entailing it is necessarily uniquely instantiated.
- **Modal Well-Ordering.** Every type, including e, has a relation that is necessarily a well-order of it.
- **□ND.** Necessarily, distinct things of any type are necessarily distinct.
- **□BF.** Necessarily, the Barcan Formula holds at every type. The predicate formulation closes the formula schema using lambda abstraction.
- **Strong Actuality.** There is a true strong atom: a true proposition that necessarily entails every proposition or its negation.
- **□Axiom of Infinity (type t).** Necessarily, there are not finitely many propositions.
- **¬ Second-Order Analytic Necessitism.** If there could be a real number structure, there is a rigid one, necessarily a real number structure, together with represented powers of every arity up to $n$: rigid properties of rigid relations among the structure's numbers and reals that necessarily represent every relation on them. One sentence for each type $\sigma$ and each $n\ge1$.
- **¬ Necessity of Second-Order Analysis.** Every second-order analytical sentence is either true in every real number structure in every possible world or false in every real number structure in every possible world. One sentence for each type $\sigma$ and each second-order analytical sentence.
- **¬ □Boolean Completeness (type t).** Necessarily, every property of propositions has a greatest lower bound.
- **¬ Atomicity (type t).** Every non-bottom proposition has an atom below it.
- **¬ Mathematical Possibilism.** At each admitted carrier type, every complete Boolean algebra whose carrier contains no power-closed subcollection strictly larger than the inexact ordinal benchmark over individuals is relationally order-isomorphic to the propositions entailing some proposition.
- **¬ Infinity Schema (type e).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **¬ Axiom of Infinity (type e).** There are not finitely many individuals. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **¬ Possible Infinity (type e).** Possibly there are not finitely many individuals: the Axiom of Infinity at this type, under a diamond.
- **¬ Potential Infinity (type e).** For every natural number, there could be at least that many individuals: each number counted at type $e$ possibly holds of some property of individuals.
- **¬ Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.
- **¬ Separated Structure.** For each typed nonlogical constant c and closed same-typed terms F,G not containing c, equality after application to c implies equality of F and G.
- **¬ Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **¬ Maximalism (signature Σ).** The Maximalism schema for the fixed nonlogical signature Σ: every closed identity of its language not provable in C(Σ) is false.

## Definition

The construction of [[boolean-valued-collapse-without-new-reals]], with the algebra adding a Cohen subset of $\omega_1$: use the full Boolean-valued model on the product $B$ of the two-element algebra and the regular-open algebra $A$ of the countable partial binary functions on $\omega_1$. The individual carrier is a singleton. Evaluate at the two-element coordinate and interpret relational names by top.

Universe, fixed for this record: the construction is carried out inside Gödel's constructible universe $L$, which ZFC proves to be a model of ZFC + $V=L$. Read in the ambient universe, the result is still a Boolean-valued model of the same kind, with the same values: every element of the algebra lies in $L$, and every clause of the semantics takes the meet or join of a family that lies in $L$ (by induction on formulas), whose meet or join in $L$ is its meet or join outright, since every candidate bound is itself an element of the algebra, hence in $L$. Its domains are full in the sense of $L$, and every argument for the member, being a proof in ZFC about the model's values, holds of it. In particular $L\models\mathrm{CH}$, so an algebra chosen by cases on CH is the one for CH.

*A member of the group Full Boolean-valued models, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds Analytic Necessitism. Fails Second-Order Analytic Necessitism.

No new reals appear, so crisp ground labels and relations give a necessary rigid continuum at every relational type. A represented unary power of any proposed rigid continuum at propositional type would be crisp, with crisp ground members. The new subset of omega-one, placed on a ground family of real labels, agrees with no ground member on any positive condition.

*Write-up: [countably-closed-cohen-forcing-and-analysis](countably-closed-cohen-forcing-and-analysis.html). Address: `boolean-valued-cohen-with-fixed-analysis-universe-constructible#the-continuum-and-its-powers`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 27 November 2026.*

### Holds Non-contingency of the Continuum Hypothesis. Fails Necessity of Second-Order Analysis.

Both coordinates satisfy CH. Well-founded extensional binary relations on sets of real labels code every hereditarily size-at-most-continuum set. The second-order analytical translation of constructibility of every such set is true in the constructible ground and fails in the forcing extension at the new subset of omega-one.

*Write-up: [countably-closed-cohen-forcing-and-analysis](countably-closed-cohen-forcing-and-analysis.html). Address: `boolean-valued-cohen-with-fixed-analysis-universe-constructible#constructibility-and-ch`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 27 November 2026.*

*Revised 2026-12-01 by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr:* Moved, unchanged, from boolean-valued-cohen-over-the-constructible-universe, now this record's variant built in $L$; its other arguments were this record's own, word for word.

### Holds □Countable Boolean Completeness, Boolean Completeness. Fails □Boolean Completeness (type t).

Countable sequences of ground elements remain ground sequences, so their pointwise bounds are available in both coordinates. Any ground meet of complements of omega-one disjoint Boolean cells selected by the generic subset would determine that subset by ground comparisons.

*Write-up: [countably-closed-cohen-forcing-and-analysis](countably-closed-cohen-forcing-and-analysis.html). Address: `boolean-valued-cohen-with-fixed-analysis-universe-constructible#countable-bounds`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 27 November 2026.*

### Holds Functional Choice, Rigid Comprehension, □Intensional Choice, Modal Well-Ordering, □ND, □BF, Strong Actuality. Fails Atomicity (type t), Mathematical Possibilism, Infinity Schema (type e).

Crisp ground predicates rigidify actual extensions, and full ground functions admit choice at the designated atom. Disjoint refinement gives modal singleton choices and ground well-orders persist. Ground identity and constant domains give boxed ND and Barcan. There is one atom and an atomless factor, giving no interval representing the four-element algebra.

*Write-up: [countably-closed-cohen-forcing-and-analysis](countably-closed-cohen-forcing-and-analysis.html). Address: `boolean-valued-cohen-with-fixed-analysis-universe-constructible#designated-atom`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 27 November 2026.*

### Holds □Axiom of Infinity (type t).

As $\Box p$ is $p=\top$, it suffices that the Axiom of Infinity at type $t$ has value $\top$. Let $\Phi\in D_{(tt)t}$ send $X\in B^{B}$ to $\bigvee_F\bigwedge_{b\notin F}\neg X(b)$, the join over the finite sets $F\subseteq B$: the value of the claim that $X$ holds of only finitely many propositions. It is in the domain, which holds every function, and so is $W:=\lambda Y\, .\,\forall X\, .\,YX\to\Phi X$, whose value at $Y$ is $\bigwedge_X(Y(X)\to\Phi(X))$. $W\mathbf 0_t$ has value $\top$, since $\mathbf 0_t(X)=\bigwedge_b\neg X(b)\le\Phi(X)$, taking $F=\varnothing$. And $WY\le W(\operatorname{Suc}_tY)$: $\operatorname{Suc}_tY(X)=\bigvee_y X(y)\land Y(X_y)$, where $X_y$, the value of $\lambda u\, .\,Xu\land u\ne y$, agrees with $X$ except that $X_y(y)=0$, equality being crisp; so $\Phi(X_y)\le\Phi(X)$, each $F$ for $X_y$ giving $F\cup\{y\}$ for $X$. Hence the value of $\operatorname{FiniteCardinality}_t(Z)$ is at most that of $WZ$, and that of $\operatorname{FiniteCardinality}_t(Z)\land Z(\lambda u\, .\,\top)$ is at most $\Phi(\lambda u\, .\,\top)=\bigvee_F\bigwedge_{b\notin F}\bot=\bot$, $B$ being infinite, as $A$ is in every member. So the existential has value $\bot$ and the Axiom value $\top$.

*From the group *Full Boolean-valued models*, shared argument `full-boolean-valued#necessary-axiom-of-infinity-t`. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-31.*

### Holds □Countable Boolean Completeness.

$B=\mathbf 2\times A$ inherits the distributivity of $A$ (below the atom take the atom). Fix $\tau\ne e$, $\sigma$, $X\in D_{\tau t}$ and $R\in D_{\tau\nu_\sigma t}$, and let $e$ be the value that $R$ injects $X$ into $\mathbb N_\sigma$, which is crisply the set of numerals $\bar k$. Below $e$, for each $k$ the elements $X(y)\land R(y,\bar k)$ are pairwise disjoint in $y$, and $X(y)\le\bigvee_k R(y,\bar k)$. Given nonzero $d\le e$, these give countably many partitions $W_k$ of $d$; take a nonzero $d'\le d$ below one member of each, let $Y_0$ be the set of the $y_k$ with $d'\le X(y_k)\land R(y_k,\bar k)$, a countable ground set, and $p$ its pointwise supremum in $D_\tau$. Then $d'\le\neg X(r)$ for every $r\not\le p$, and for $q\not\ge p$ some $y_k\not\le q$ has $X(y_k)\ge d'$; as $\le_\tau$ is crisp, $d'$ is below the value of $\operatorname{LUB}_\tau(p,X)$. By density every instance has value $\top$, and so does its box.

*Write-up: [countable-completeness-in-full-boolean-valued-models](countable-completeness-in-full-boolean-valued-models.html). From the group *Full Boolean-valued models*, shared argument `full-boolean-valued#necessary-countable-boolean-completeness-no-new-sequences`. It requires that Forcing with $A$ adds no countable sequence of ground elements ($A$ is $(\omega,\infty)$-distributive): for every nonzero $d\in A$ and countably many partitions of $d$ there is a nonzero $d'\le d$ below one member of each. Here: Countable partial functions from $\omega_1$ to 2 form a countably closed forcing. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-12.*

### Fails Axiom of Infinity (type e), Infinity Schema (type e), Possible Infinity (type e).

No two individuals are distinct, and the numeral $\operatorname{Suc}_e\mathbf{0}_e$ holds of the universal property at type $e$ at every world.

*General argument `arguments/one-individual`. It requires that There is exactly one individual, at every world. Here: The individual carrier is a singleton. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-02.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic.

### Fails Potential Infinity (type e).

The numeral $\operatorname{Suc}_e\operatorname{Suc}_e\mathbf{0}_e$, a finite cardinality, holds of no property at any world: a property it holds of has two distinct instances, and no two individuals are distinct. So Potential Infinity (type $e$) fails, at that number. This is the strongest of the failures of infinity at type $e$ in such a model, the Axiom of Infinity and Possible Infinity each implying Potential Infinity.

*General argument `arguments/potential-infinity-one-individual`. It requires that There is exactly one individual, at every world. Here: The individual carrier is a singleton. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*

### Fails Witnessed Possibility, Separated Structure, Independence (signature Σ), Maximalism (signature Σ).

Let $c\in\Sigma$ have relational type $\tau$, so $c=\top_\tau$ necessarily. Witnessed Possibility fails for the pure formula $x\ne\top_\tau$, witnessed by $\bot_\tau$ but impossible of $c$; Separated Structure fails since $\lambda x\, .\,x$ and $\lambda x\, .\,\top_\tau$ agree on $c$ and differ; Independence (signature Σ) fails since $c$ denotes what the closed pure term $\top_\tau$ denotes; Distinctness Maximalism (signature Σ) fails since $c=\top_\tau$ is a true identity that C(Σ) does not prove.

*General argument `arguments/sigma-top`. It requires that Every constant of Σ is relational, and each denotes the top element of its type. Here: Relational names are interpreted by top. By Claude Fable 5.1 (Anthropic), at Cian Dorr’s request, 2026-09-22.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic; it uses nothing about the model.


## Sources

- **Bacon, Boolean-valued model** — Andrew Bacon, Could the truths of mathematics have been different?, online appendix §B.2, full Boolean-valued semantics.
- **Countably closed collapse** — The map's Boolean-valued collapse without new reals for the designated-atom calculation.
- **Codex via Kodsi, 27 Nov** — OpenAI Codex (GPT-6), prompted by Daniel Kodsi, countably closed Cohen forcing and analytical powers, 27 November 2026.

<p class='cert'>Record: <code>topics/classicism/models/boolean-valued-cohen-with-fixed-analysis.yaml</code></p>

## Paper references

- **Background: [Could the truths of mathematics have been different?](https://andrew-bacon.github.io/papers/Could%20mathematics%20have%20been%20different.pdf).** Bacon, Andrew (2025). Could the truths of mathematics have been different? Draft dated 9 October 2025, with online appendix; published in Philosophical Review 135(3), 2026, pp. 221–285, as cited by Barton and Goodsell. Locators refer to the draft. The full Boolean-valued construction is in appendix §B.2, pp. 7–9 of the separately paginated appendix (PDF pp. 41–43); Theorem 4.4 and its proof (Appendix C.1) and Lemma C.6 (Appendix C.2) were read directly on 19 October 2026. — Online appendix §B.2, Lemmas B.1–B.4
- **Formulation: Continuum Contingency.** Barton, Neil, and Zachary Goodsell. Continuum Contingency. Draft dated 14 October 2026, 47 pages. Stitches a ground model of set theory to the canonical model of a forcing extension to show that Classicism with □Rigid Comprehension, □Relational Choice and an axiom of infinity is consistent with first- and second-order continuum contingency, together with □Atomicity at type t (Theorem 21) or with Recombination (Theorem 22, which refutes Atomicity at type t, Corollary 23); formalizes the coin-toss argument (Theorem 9). Read directly on 19 October 2026; locators refer to this draft. — §§5.8–5.9
