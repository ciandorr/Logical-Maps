# Full Boolean-valued model: one atom and the countably closed collapse of the continuum [in ZFC]

<p class='cert'>Model — Source: Misc.; produced by OpenAI Codex (GPT-6), prompted by Daniel Kodsi; recorded by OpenAI Codex (GPT-6), prompted by Daniel Kodsi; checked by Two further OpenAI Codex (GPT-6) agents independently reviewed rigid real structures, both Boolean completeness verdicts and the forcing argument..</p>

## Package

- **Analytic Necessitism.** If there could be a real number structure, there is a rigid one that is necessarily a real number structure: rigid numbers and reals, necessarily distinct, with rigid successor and membership. One sentence for each type $\sigma$.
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

The construction of [[full-boolean-valued-atom-and-atomless]], with its algebra replaced: let $A$ be the regular-open algebra of the countably closed collapse $\operatorname{Col}(\omega_1,2^{\aleph_0})$ of the old continuum to $\omega_1$, whose conditions are the countable partial functions from $\omega_1$ to $2^{\aleph_0}$. Interpret all relational types in the full Boolean-valued model over $B=\mathbf 2\times A$, with crisp identity, one individual, and the two-element projection as designated truth (evaluation at the atom $(1,0_A)$). Take every signature constant relational and interpreted by top.

Universe, fixed for this record: the construction is carried out in an arbitrary model of ZFC.

*A member of the group Full Boolean-valued models, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds Analytic Necessitism.

A ground antichain supplies distinct labels for the numbers and all ground reals at every relational type by constant lifts. Their crisp characteristic functions and graphs are rigid. Countable closure prevents new sets of numbers, so this is a necessary real number structure. The individual type is too small.

*Write-up: [boolean-valued-collapse-without-new-reals](boolean-valued-collapse-without-new-reals.html). Address: `boolean-valued-collapse-without-new-reals-universe-zfc#no-new-reals`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-26.*

*Revised 2026-12-01 by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr:* Its last sentence, on CH, is now the argument ch-changed, which applies only over a ground where CH fails; this argument applies in every universe, countable closure not depending on CH.

### Holds □Countable Boolean Completeness, Boolean Completeness. Fails □Boolean Completeness (type t).

Every forcing-countable family is a ground family because the forcing adds no countable sequences of ground elements and the internal numbers lie in the standard numeral orbit. Its ground pointwise bounds work. For the uncountable antichain indexed by omega-one, any ground meet for complements selected by the generic subset of omega-one would recover that subset in the ground model.

*Write-up: [boolean-valued-collapse-without-new-reals](boolean-valued-collapse-without-new-reals.html). Address: `boolean-valued-collapse-without-new-reals-universe-zfc#countable-and-uncountable-meets`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-26.*

### Holds Functional Choice, Rigid Comprehension, □Intensional Choice, Modal Well-Ordering, □ND, □BF, Strong Actuality. Fails Atomicity (type t), Mathematical Possibilism, Infinity Schema (type e).

Crisp characteristic functions rigidify the designated extensions. Full function domains admit choice at the designated atom. Ground well-orders persist and disjoint refinements select Boolean singletons. Ground identity and constant domains give boxed ND and Barcan. The atomless factor has no nonzero finite interval, and the other factor has just one atom. No four-element interval exists.

*Write-up: [boolean-valued-collapse-without-new-reals](boolean-valued-collapse-without-new-reals.html). Address: `boolean-valued-collapse-without-new-reals-universe-zfc#rigid-coextensions-and-choice`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-26.*

### Holds □Axiom of Infinity (type t).

As $\Box p$ is $p=\top$, it suffices that the Axiom of Infinity at type $t$ has value $\top$. Let $\Phi\in D_{(tt)t}$ send $X\in B^{B}$ to $\bigvee_F\bigwedge_{b\notin F}\neg X(b)$, the join over the finite sets $F\subseteq B$: the value of the claim that $X$ holds of only finitely many propositions. It is in the domain, which holds every function, and so is $W:=\lambda Y\, .\,\forall X\, .\,YX\to\Phi X$, whose value at $Y$ is $\bigwedge_X(Y(X)\to\Phi(X))$. $W\mathbf 0_t$ has value $\top$, since $\mathbf 0_t(X)=\bigwedge_b\neg X(b)\le\Phi(X)$, taking $F=\varnothing$. And $WY\le W(\operatorname{Suc}_tY)$: $\operatorname{Suc}_tY(X)=\bigvee_y X(y)\land Y(X_y)$, where $X_y$, the value of $\lambda u\, .\,Xu\land u\ne y$, agrees with $X$ except that $X_y(y)=0$, equality being crisp; so $\Phi(X_y)\le\Phi(X)$, each $F$ for $X_y$ giving $F\cup\{y\}$ for $X$. Hence the value of $\operatorname{FiniteCardinality}_t(Z)$ is at most that of $WZ$, and that of $\operatorname{FiniteCardinality}_t(Z)\land Z(\lambda u\, .\,\top)$ is at most $\Phi(\lambda u\, .\,\top)=\bigvee_F\bigwedge_{b\notin F}\bot=\bot$, $B$ being infinite, as $A$ is in every member. So the existential has value $\bot$ and the Axiom value $\top$.

*From the group *Full Boolean-valued models*, shared argument `full-boolean-valued#necessary-axiom-of-infinity-t`. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-31.*

### Holds □Countable Boolean Completeness.

$B=\mathbf 2\times A$ inherits the distributivity of $A$ (below the atom take the atom). Fix $\tau\ne e$, $\sigma$, $X\in D_{\tau t}$ and $R\in D_{\tau\nu_\sigma t}$, and let $e$ be the value that $R$ injects $X$ into $\mathbb N_\sigma$, which is crisply the set of numerals $\bar k$. Below $e$, for each $k$ the elements $X(y)\land R(y,\bar k)$ are pairwise disjoint in $y$, and $X(y)\le\bigvee_k R(y,\bar k)$. Given nonzero $d\le e$, these give countably many partitions $W_k$ of $d$; take a nonzero $d'\le d$ below one member of each, let $Y_0$ be the set of the $y_k$ with $d'\le X(y_k)\land R(y_k,\bar k)$, a countable ground set, and $p$ its pointwise supremum in $D_\tau$. Then $d'\le\neg X(r)$ for every $r\not\le p$, and for $q\not\ge p$ some $y_k\not\le q$ has $X(y_k)\ge d'$; as $\le_\tau$ is crisp, $d'$ is below the value of $\operatorname{LUB}_\tau(p,X)$. By density every instance has value $\top$, and so does its box.

*Write-up: [countable-completeness-in-full-boolean-valued-models](countable-completeness-in-full-boolean-valued-models.html). From the group *Full Boolean-valued models*, shared argument `full-boolean-valued#necessary-countable-boolean-completeness-no-new-sequences`. It requires that Forcing with $A$ adds no countable sequence of ground elements ($A$ is $(\omega,\infty)$-distributive): for every nonzero $d\in A$ and countably many partitions of $d$ there is a nonzero $d'\le d$ below one member of each. Here: $\operatorname{Col}(\omega_1,2^{\aleph_0})$ is countably closed. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-12.*

### Fails Axiom of Infinity (type e), Infinity Schema (type e), Possible Infinity (type e).

No two individuals are distinct, and the numeral $\operatorname{Suc}_e\mathbf{0}_e$ holds of the universal property at type $e$ at every world.

*General argument `arguments/one-individual`. It requires that There is exactly one individual, at every world. Here: There is one individual. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-02.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic.

### Fails Potential Infinity (type e).

The numeral $\operatorname{Suc}_e\operatorname{Suc}_e\mathbf{0}_e$, a finite cardinality, holds of no property at any world: a property it holds of has two distinct instances, and no two individuals are distinct. So Potential Infinity (type $e$) fails, at that number. This is the strongest of the failures of infinity at type $e$ in such a model, the Axiom of Infinity and Possible Infinity each implying Potential Infinity.

*General argument `arguments/potential-infinity-one-individual`. It requires that There is exactly one individual, at every world. Here: There is one individual. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*

### Fails Witnessed Possibility, Separated Structure, Independence (signature Σ), Maximalism (signature Σ).

Let $c\in\Sigma$ have relational type $\tau$, so $c=\top_\tau$ necessarily. Witnessed Possibility fails for the pure formula $x\ne\top_\tau$, witnessed by $\bot_\tau$ but impossible of $c$; Separated Structure fails since $\lambda x\, .\,x$ and $\lambda x\, .\,\top_\tau$ agree on $c$ and differ; Independence (signature Σ) fails since $c$ denotes what the closed pure term $\top_\tau$ denotes; Distinctness Maximalism (signature Σ) fails since $c=\top_\tau$ is a true identity that C(Σ) does not prove.

*General argument `arguments/sigma-top`. It requires that Every constant of Σ is relational, and each denotes the top element of its type. Here: Every signature constant is relational and denotes top. By Claude Fable 5.1 (Anthropic), at Cian Dorr’s request, 2026-09-22.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic; it uses nothing about the model.


## Sources

- **Bacon, Boolean-valued model** — Andrew Bacon, Could the truths of mathematics have been different?, online appendix §B.2, full Boolean-valued semantics.
- **Barton and Goodsell, Theorem 20** — Neil Barton and Zachary Goodsell, Continuum Contingency, Theorem 20, for the continuum collapse.
- **Kodsi and Codex, 26 Nov** — OpenAI Codex (GPT-6), prompted by Daniel Kodsi, the no-new-reals specialization, its rigid real structures and the missing uncountable meet, 26 November 2026.

<p class='cert'>Record: <code>topics/classicism/models/boolean-valued-collapse-without-new-reals.yaml</code></p>

## Paper references

- **Proof: [Could the truths of mathematics have been different?](https://andrew-bacon.github.io/papers/Could%20mathematics%20have%20been%20different.pdf).** Bacon, Andrew (2025). Could the truths of mathematics have been different? Draft dated 9 October 2025, with online appendix; published in Philosophical Review 135(3), 2026, pp. 221–285, as cited by Barton and Goodsell. Locators refer to the draft. The full Boolean-valued construction is in appendix §B.2, pp. 7–9 of the separately paginated appendix (PDF pp. 41–43); Theorem 4.4 and its proof (Appendix C.1) and Lemma C.6 (Appendix C.2) were read directly on 19 October 2026. — Online appendix §B.2, Lemmas B.1–B.4
- **Background: Continuum Contingency.** Barton, Neil, and Zachary Goodsell. Continuum Contingency. Draft dated 14 October 2026, 47 pages. Stitches a ground model of set theory to the canonical model of a forcing extension to show that Classicism with □Rigid Comprehension, □Relational Choice and an axiom of infinity is consistent with first- and second-order continuum contingency, together with □Atomicity at type t (Theorem 21) or with Recombination (Theorem 22, which refutes Atomicity at type t, Corollary 23); formalizes the coin-toss argument (Theorem 9). Read directly on 19 October 2026; locators refer to this draft. — §§7–8, Theorem 20
