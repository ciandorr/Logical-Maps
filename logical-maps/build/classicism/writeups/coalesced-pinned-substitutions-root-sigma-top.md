# Coalesced sum: interpretation and substitution arrows, finitely pinned root [Σ top]

<p class='cert'>Model — Source: Misc.; produced by Cian Dorr, 19 October 2026 (the construction, a variant of coalesced-pinned-interpretations-root with substitutions of constants as further root arrows), with Claude Opus 5.5 (Anthropic), who wrote the verification; recorded by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 19 October 2026.</p>

## Package

- **Possibility+ (pure).** The strengthened Possibility Maximalism schema for pure C-consistent formulas whose only free variables are the displayed individual variables; include the empty tuple.
- **BF.** The Barcan Formula at every type. The predicate formulation closes the formula schema using lambda abstraction.
- **Atomlessness.** Atomlessness in the displayed closed propositional formulation.
- **Two-hat necessities are ND-necessary.** Whatever is two-hat necessary is ND-necessary: the distinctness-preserving modality agrees with its hat.
- **5-necessities are two-hat necessary.** Whatever is 5-necessary is two-hat necessary.
- **Transversal Choice.** Every equivalence relation, at any type including e, has a transversal, that is, a property with exactly one instance in each of its cells.
- **Arithmetic Necessitism.** Given that necessarily zero is not a successor and successor is injective on numbers, the numbers at $\sigma$ form a rigid property. One sentence for each type $\sigma$.
- **Axiom of Infinity (type e).** There are not finitely many individuals. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **¬ Self-atoms are atoms (type t).** Every self-atom is an atom.
- **¬ Self-atoms are strong atoms (type t).** Every self-atom is a strong atom.
- **¬ Actuality.** There is a true proposition that entails every true proposition.
- **¬ Truths are ND-necessary.** Every truth is ND-necessary, that is, necessary under the distinctness-preserving modality.
- **¬ Vicinity.** There is a true proposition that entails the possibility of each true proposition.
- **¬ Weakly Inextensible Comprehension.** Every relation, including a proposition, is coextensive with a weakly inextensible one.
- **¬ Boolean Completeness (type t).** Every property of propositions has a greatest lower bound.
- **¬ Truths are 5-necessary.** Every truth is 5-necessary: necessary under every S5 operator.
- **¬ □Vicinity.** Necessarily, there is a true proposition that entails the possibility of each true proposition.
- **¬ □Weakly Inextensible Comprehension.** Necessarily, every relation, including a proposition, is coextensive with a weakly inextensible one.
- **¬ □Transversal.** Necessarily, there is a property of properties that picks out exactly one property from each coextension class, that is, exactly one property coextensive with any given property.
- **¬ □Axiom of Infinity (type e).** Necessarily, there are not finitely many individuals.
- **¬ □Axiom of Infinity (type t).** Necessarily, there are not finitely many propositions.
- **¬ Necessity of Analysis.** Every first-order analytical sentence is either true in every real number structure in every possible world or false in every real number structure in every possible world. One sentence for each type $\sigma$ and each first-order analytical sentence.
- **¬ Countable Boolean Completeness (type t).** Every countable property of propositions has a least upper bound, where a property is countable relative to a type $\sigma$ when it injects into the finite cardinalities of properties of type $\sigma$; one instance for each $\sigma$.
- **¬ Finite Rigidity.** Every rigid relation, including a proposition, is finite.
- **¬ Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.
- **¬ Separated Structure.** For each typed nonlogical constant c and closed same-typed terms F,G not containing c, equality after application to c implies equality of F and G.
- **¬ Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **¬ Maximalism (signature Σ).** The Maximalism schema for the fixed nonlogical signature Σ: every closed identity of its language not provable in C(Σ) is false.

## Definition

As in [[coalesced-pinned-interpretations-root]], with further arrows from $W_0$ to itself: one for every type-preserving map $f$ of the constants of $\Sigma^+$ to themselves, the identity among them. $f$ acts on the individuals at $W_0$ as on constants; maps compose with each other as functions, and $\langle V,I\rangle\circ f=\langle V,I\circ f\rangle$. Evaluation point: $W_0$, at its identity arrow. Interpretation of Σ, fixed for this record: each constant $c$ of Σ denotes $\hat c$, with transport $I(c)$ along $\langle V,I\rangle$ and $\widehat{f(c)}$ along $f$, and empty extension at every map.

The components are those of the construction above.

As for interpretation arrows, and the root has besides an arrow to itself for every type-preserving map of the signature's constants to themselves, acting on the root's individuals and composing with the interpretation arrows by precomposition.

An entity at $W_0$ of a relational type is an intension over the arrows out of $W_0$ that is pinned down by a finite set $S$ of constants of $\Sigma^+$ (two arrows $\langle V,I\rangle$, $\langle V,I^{\prime}\rangle$ with $I{\restriction}S=I^{\prime}{\restriction}S$, or two maps of the constants agreeing on $S$, give it the same value) and whose transport along every arrow $\langle V,I\rangle$ is in the domain of $V$ in its component. Transport along a map $f$ keeps an entity in the domain: it is pinned down by $f(S)$, and its transports are transports of the original.

Interpretation of Σ, fixed for this record: every constant of Σ is relational, and each denotes the top element of its type. Where the construction above interprets Σ otherwise, this replaces that interpretation on the model's pure reduct, with the same category, arrow action, domains and evaluation point; a pure formula denotes what it did, by induction on terms.

*A member of the group Coalesced sums, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds Possibility+ (pure).

The interpretation and substitution arrows, supports and component interpretations all remain part of the underlying action. Its pure Possibility statements still use the same pure benchmark theory. The pure verdicts below are those of the source or consequences of its recorded verdicts over C. They transfer by the pure term induction in the group definition.

*Address: `coalesced-pinned-substitutions-root-sigma-top#pure-reduct`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-26.*

### Fails Self-atoms are atoms (type t), Self-atoms are strong atoms (type t).

Self-atoms are atoms (type t) fails at the root, and with it Self-atoms are strong atoms (type t). Some component has an object $V$ satisfying Actuality, with true atom $a_V$, since the components are complete and Actuality is consistent with C(Σ); and $a_V$ is a self-atom, so for an arrow $m$ out of $V$ its transport is $a_V$ exactly when $m\in a_V$ (then $a_V$ is the true atom at $m$’s target, the atom containing the identity there), and otherwise excludes the identity. Let $c$ be a propositional constant of $\Sigma^+$ and $P$ the root proposition false at the identity and at every map of the constants and true exactly at the arrows $\langle V,I\rangle$ with $I(c)=a_V$: pinned down by $\{c\}$, with transport along such an arrow the set of $m$ with $m\cdot a_V=a_V$, that is $a_V$, an atom at $V$. So $P$ is possible and a self-atom. It is not an atom: for another propositional constant $c^{\prime}$, the arrows with $I(c)=a_V$ and $I(c^{\prime})=\top$ form a proper nonempty part pinned down by $\{c,c^{\prime}\}$.

*By Claude Fable 5.1 (Anthropic), prompted by Cian Dorr, 25 October 2026.*

### Holds BF.

At every type, in the form $\Diamond\exists x\, .\,Fx\to\exists x\, .\,\Diamond Fx$, for $F$ pinned down by a finite $S$. A witness $y$ at an arrow $\langle V,I\rangle$ is handled as in coalesced-pinned-interpretations-root, by a fresh constant $c$ with $I^{\prime}(c)=y$. A witness $y$ at a map $f$ is an entity at $W_0$, pinned down by some finite $S_y$: let $g$ send $S_y$ to fresh constants outside $S$, and $f^{\prime}$ agree with $f$ on $S$ and send them back, so that $f^{\prime}\circ g$ fixes $S_y$. Then $F$ holds at $f^{\prime}$ of $y=f^{\prime}\cdot(g\cdot y)$, so $\Diamond F(g\cdot y)$.

*Write-up: [coalesced-pinned-substitutions-root](coalesced-pinned-substitutions-root.html). Address: `coalesced-pinned-substitutions-root-sigma-top#barcan`. By Cian Dorr, recorded by Claude Opus 5.5 (Anthropic), 2026-10-19.*

### Fails Actuality.

A true proposition pinned down by a finite $S$ contains every map of the constants fixing $S$ pointwise, since such a map agrees with the identity on $S$. For a constant $c\notin S$ the set of maps fixing $S\cup\{c\}$, together with no arrow into a component, is a truth not entailed by it: a map fixing $S$ and moving $c$ separates them. So no truth entails every truth, as in the all-maps finitely pinned model.

*Address: `coalesced-pinned-substitutions-root-sigma-top#actuality`. By Cian Dorr, recorded by Claude Opus 5.5 (Anthropic), 2026-10-19.*

### Fails Truths are ND-necessary, Vicinity, Weakly Inextensible Comprehension, Boolean Completeness (type t).

The arguments of finite-support-two-object-all-maps carry over, the maps of the constants playing the part of the maps of $\mathbb N$, with every proposition used containing no arrow into a component, so that its transports there are empty and land. Truths are ND-necessary: the transposition of two constants $c,d$ is invertible, so it sees every truth, while the true proposition that $c$ is fixed is false there. Vicinity: a truth pinned down by $S$ contains a map fixing $S$ that collapses two individual constants outside $S$; that they are distinct is true and possible at no world seen from there. Weakly Inextensible Comprehension at type $t\to t$: as there, for the propositions $p_c$ that the individual constant $c$ is fixed, the test property $X$ being defined at the maps as there and as the property of being $\bot$ at the arrows into components, which is definable and so lands. Boolean Completeness at type $t$: enumerate the individual constants and take the propositions $A_m$ that a map is constant on the first $2m$ of them and first changes value at the next, whose least pinned covers strictly shrink; the property with that family as its value at every map and empty at the components is in the domain.

*Address: `coalesced-pinned-substitutions-root-sigma-top#as-in-all-maps`. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-19.*

### Holds Atomlessness.

Let $p$ be possible, pinned down by a finite $S$. If $p$ contains a map $f$, the maps in $p$ agreeing with $f$ at a fresh individual constant $c$ form a possible proposition below $p$, pinned down by $S\cup\{c\}$ and landing (it has no arrow into a component), and a map agreeing with $f$ on $S$ and not at $c$ shows that it is not $p$. Otherwise $p$ contains some $\langle V,I\rangle$; for a fresh constant $c$ of type $t$, the members of $p$ whose interpretation sends $c$ to $\top$ form a proposition pinned down by $S\cup\{c\}$ whose transports are the conjunctions of those of $p$ with the propositions that the interpretation of $c$ is $\top$, so it lands; it is possible and below $p$, and an interpretation agreeing with $I$ on $S$ and sending $c$ to $\bot$ shows it is not $p$. The atom of finite-support-two-object-all-maps, at its singleton object, has no counterpart.

*Address: `coalesced-pinned-substitutions-root-sigma-top#atomlessness`. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-19.*

### Holds Two-hat necessities are ND-necessary, 5-necessities are two-hat necessary. Fails Truths are 5-necessary.

As in collapse-at-root of finite-support-two-object-all-maps. Write $\mathrm{fix}_S$ for the maps of the constants fixing the finite set $S$ pointwise, the least truth pinned down by $S$, and $\delta_S$ for the maps injective on $S$. $\Diamond\,\mathrm{fix}_S=\delta_S$: no composite with an arrow into a component is a map, and a map injective on $S$ is undone on $S$ by another. At a map $k$, $\Diamond_{\ne}$ of the transport of $\mathrm{fix}_S$ holds iff $k\in\delta_S$, and at an arrow into a component that transport is $\bot$; so $\hat\Diamond\,\mathrm{fix}_S=\delta_S$ too, and $\Box_{\ne}$ and $\hat{\hat\Box}$ coincide, each holding of exactly the propositions containing some $\delta_S$. BF at type $t$ holds for $\hat{\hat\Box}$: an arrow in $\delta_N$ agrees on any pinning set with a bijection $b$ of the constants, and an entity pinned down there has at it the value it has at $b$, which contains every transport along $b$, that is, everything. So by Proposition D8 of The Bounds of Possibility $\Box_5$ implies two-hat necessity. The truth $\mathrm{fix}_{\{c\}}$ is not two-hat necessary, every $\delta_S$ containing a bijection moving $c$, so not 5-necessary.

*Address: `coalesced-pinned-substitutions-root-sigma-top#collapse-at-root`. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-19.*

### Holds Transversal Choice.

At the root, by the general argument transversal-choice-extensionally-full, which uses extensional fullness at the evaluation point alone: any set of tuples at the identity is the extension there of the entity with that value at the identity and empty at every arrow into a component, pinned down by $\emptyset$. The components, any action models complete for C($\Sigma$), need not be extensionally full, so the model does not meet the condition extensionally-full, which asks for it at every object.

*By Claude Fable 5.1 (Anthropic), prompted by Zachary Goodsell, 2026-10-23.*

### Fails □Vicinity, □Weakly Inextensible Comprehension.

The components are complete for C and a closed pure sentence at the distinguished arrow into a component has its truth value at that component root, so every pure sentence consistent with C is possible at the root; the negation of Vicinity is consistent (the truncation model) and so is the negation of a closed instance of Weakly Inextensible Comprehension at type $t\to t$ (the permutation model). Since □Actuality fails here while Vicinity and Weakly Inextensible Comprehension hold, the boxed results show that at least one of the boxed principles had to fail.

*From the group *Coalesced sums*, shared argument `coalesced-sums#pure-sentences-possible`. It requires that The components are a family of action models complete for C: every sentence consistent with C is true at the root of some component. Here: The models in $A$ are complete for C($\Sigma$), so in particular for C. By Claude Opus 5.5 (Anthropic), at Cian Dorr's request, 2026-09-27.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* The three members' verbatim copies stated once.

### Fails □Transversal.

Every pure sentence consistent with C is possible at the root (pure-sentences-possible): the negation of the type-$e$ instance of Transversal is a pure sentence consistent with C, since it holds in symmetric-infinite-classes, so it is possible at the root.

*From the group *Coalesced sums*, shared argument `coalesced-sums#transversal-boxed`. It requires that The components are a family of action models complete for C: every sentence consistent with C is true at the root of some component. Here: The models in $A$ are complete for C($\Sigma$), so in particular for C. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-09-28.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* The three members' verbatim copies stated once; "By the same argument" became a reference to pure-sentences-possible.

### Holds Arithmetic Necessitism.

Vacuously, at every type $\sigma$. The negation of $I^*_\sigma$, that zero is a successor or successor is not injective on the numbers at $\sigma$, is a pure sentence consistent with C: it holds in the full model with one world, one individual and two propositions, where every type is finite and the finite cardinalities beyond the size of the type coincide. So it is possible at the root (pure-sentences-possible), the antecedent $\Box I^*_\sigma$ fails there, and the instance of Arithmetic Necessitism at $\sigma$ is true.

*From the group *Coalesced sums*, shared argument `coalesced-sums#arithmetic-necessitism-complete-components`. It requires that The components are a family of action models complete for C: every sentence consistent with C is true at the root of some component. Here: The models in $A$ are complete for C($\Sigma$), so in particular for C. By Claude Fable 5.1 (Anthropic), prompted by Zachary Goodsell, 2026-10-23.*

### Fails □Axiom of Infinity (type e), □Axiom of Infinity (type t).

The negations of the Axioms of Infinity at types $e$ and $t$ are closed pure sentences consistent with C: both hold in the full model with one world, one individual and two propositions, where a numeral holds of the universal property at each type. So they are possible at the root (pure-sentences-possible), and the boxed Axioms fail there.

*From the group *Coalesced sums*, shared argument `coalesced-sums#necessary-axiom-of-infinity-complete-components`. It requires that The components are a family of action models complete for C: every sentence consistent with C is true at the root of some component. Here: The models in $A$ are complete for C($\Sigma$), so in particular for C. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-31.*

### Fails Necessity of Analysis.

The negation of an instance of the Necessity of Analysis is a closed pure sentence consistent with C: at the root of coalesced-two-extensional-arithmetics-root, with $\sigma$ and $A$ as in that model's argument, both $\Diamond\exists\mathfrak R\,.\,(\operatorname{Real}_\sigma(\mathfrak R)\land A(\mathfrak R))$ and $\Diamond\exists\mathfrak R\,.\,(\operatorname{Real}_\sigma(\mathfrak R)\land\neg A(\mathfrak R))$ hold. So it is possible at the root (pure-sentences-possible), and since arrows compose, what is possibly possible is possible: both conjuncts hold at the root, and the instance fails.

*From the group *Coalesced sums*, shared argument `coalesced-sums#necessity-of-analysis-complete-components`. It requires that The components are a family of action models complete for C: every sentence consistent with C is true at the root of some component. Here: The models in $A$ are complete for C($\Sigma$), so in particular for C. By Claude Fable 5.1 (Anthropic), prompted by Zachary Goodsell, 2026-10-23.*

### Holds BF, Two-hat necessities are ND-necessary, 5-necessities are two-hat necessary. Fails Truths are ND-necessary, Vicinity, Weakly Inextensible Comprehension, Boolean Completeness (type t), Truths are 5-necessary.

The arguments barcan, as-in-all-maps and collapse-at-root of coalesced-pinned-substitutions-root, stated once for every member with substitution arrows, since none depends on which action models the components are. BF uses only fresh constants: a witness at an arrow $\langle V,I\rangle$ is moved onto a fresh constant by changing $I$ there, and one at a map by a map sending its pinning set to fresh constants. The others use the maps of the constants and propositions and properties containing no arrow into a component, whose transports along the arrows into a component are $\bot$ and so land in any component's domains, together with the fact that no composite of an arrow into a component with anything is a map. For Vicinity, the worlds seen from a map $f$ collapsing two individual constants $c,d$ are the maps $g\circ f$ and the arrows $\langle V,I\circ f\rangle$, all of which identify them.

*Write-up: [coalesced-pinned-substitutions-root](coalesced-pinned-substitutions-root.html). From the group *Coalesced sums*, shared argument `coalesced-sums#substitution-root`. It requires that The root is built as in coalesced-pinned-substitutions-root: its arrows are the interpretation arrows $\langle V,I\rangle$ into every object of every component and the maps of the constants of $\Sigma^+$; its entities are the intensions pinned down by a finite set of constants whose transports land in the component domains; and each constant $c$ of $\Sigma$ denotes $\hat c$, with transport $I(c)$ along $\langle V,I\rangle$ and empty extension at every map. Here: This is the model whose root the condition describes. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, in a trawl for cheaply settled verdicts, 2026-10-30.*

### Holds Transversal Choice.

By the general argument transversal-choice-extensionally-full applied at the root alone: any set of tuples at the identity is the extension there of the entity with that value at every map of the constants and empty at every arrow into a component, pinned down by $\emptyset$ and landing. Stated once for the members with substitution arrows, as in coalesced-pinned-substitutions-root.

*From the group *Coalesced sums*, shared argument `coalesced-sums#substitution-root-transversal-choice`. It requires that The root is built as in coalesced-pinned-substitutions-root: its arrows are the interpretation arrows $\langle V,I\rangle$ into every object of every component and the maps of the constants of $\Sigma^+$; its entities are the intensions pinned down by a finite set of constants whose transports land in the component domains; and each constant $c$ of $\Sigma$ denotes $\hat c$, with transport $I(c)$ along $\langle V,I\rangle$ and empty extension at every map. Here: This is the model whose root the condition describes. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, in a trawl for cheaply settled verdicts, 2026-10-30.*

### Holds Axiom of Infinity (type e). Fails Countable Boolean Completeness (type t).

The root is extensionally full at its identity: any set of tuples there is the extension of the entity with that value at every map of the constants and $\bot$ at every arrow into a component, pinned down by $\emptyset$ and landing; and quantifiers at the identity range over the root domains. So the argument infinitely-many-individuals applies at the root alone: the property of cardinalities true of $Z$ exactly when every property $Z$ holds of has a finite extension contains $\mathbf 0_e$ and is closed under successor, so every finite cardinality has it, and none holds of the universal property, the individuals being the infinitely many individual constants. For the same reason the numbers at $e$ at the root are the numerals. Countable Boolean Completeness fails at type $t$ by the argument parity-family of coalesced-pinned-interpretations-root, which uses only arrows $\langle V,I\rangle$ into one component object and interpretations differing at fresh propositional constants; the property $Y$ is now given the value $\{a_n:n\text{ even}\}$ at every map and $\emptyset$ at the arrows into components, pinned down by $\emptyset$. The family is countable at the root: the relation whose extension at the identity pairs $a_{2k}$ with the numeral $\mathbf k_e$ is in the domain, by extensional fullness at the identity, and is an injection into the numbers at $e$. So the countable property $Y$ has no least upper bound.

*From the group *Coalesced sums*, shared argument `coalesced-sums#substitution-root-infinity-and-countable-completeness`. It requires that The root is built as in coalesced-pinned-substitutions-root: its arrows are the interpretation arrows $\langle V,I\rangle$ into every object of every component and the maps of the constants of $\Sigma^+$; its entities are the intensions pinned down by a finite set of constants whose transports land in the component domains; and each constant $c$ of $\Sigma$ denotes $\hat c$, with transport $I(c)$ along $\langle V,I\rangle$ and empty extension at every map. Here: This is the model whose root the condition describes. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, in a trawl for cheaply settled verdicts, 2026-10-30.*

### Fails Finite Rigidity.

The root's individuals are the countably many individual constants of $\Sigma^+$. For each set $A$ of them let $x_A$ be the root property of individuals with value $A$ at every arrow into the root (the identity and every map of the constants) and, at every interpretation arrow into $V$, the value there of $\lambda y\, .\,\bot$. It is pinned down by $\varnothing$ and its transports are in the component domains, so it is a root entity in both the finitely pinned and the fullest domains; and every map $f$ fixes it, $f\cdot x_A=x_A$. Let $F$, of type $(et)t$, have value $\{x_A\}$ (for every $A$) at every arrow into the root and, at the interpretation arrows, the haecceity of the value of $\lambda y\, .\,\bot$; it is likewise a root entity, fixed by the maps. $F$ is persistent, its members being fixed by the maps and going to $\lambda y\, .\,\bot$ in the components. It is weakly inextensible at every world of the root: a tester necessarily true there of every member of $F$ contains every $x_A$ at every later arrow into the root and the value of $\lambda y\, .\,\bot$ at every later arrow into a component, which is all that $F$ holds of. In the components $F$ is a haecceity. So $F$ is rigid, and its actual extension is infinite. It is not [[finite-relations|finite]] at the root: the root entity pinned down by $\varnothing$ whose value at every arrow into the root is the set of cardinalities that hold, at the identity, only of relations with finite actual extension (with the old values of any closed term) holds of $\mathbf 0$ and is closed under successor. So Finite Rigidity fails at type $(et)t$.

*From the group *Coalesced sums*, shared argument `coalesced-sums#finite-rigidity-substitution-roots`. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-07.*

### Fails Witnessed Possibility, Separated Structure, Independence (signature Σ), Maximalism (signature Σ).

Let $c\in\Sigma$ have relational type $\tau$, so $c=\top_\tau$ necessarily. Witnessed Possibility fails for the pure formula $x\ne\top_\tau$, witnessed by $\bot_\tau$ but impossible of $c$; Separated Structure fails since $\lambda x\, .\,x$ and $\lambda x\, .\,\top_\tau$ agree on $c$ and differ; Independence (signature Σ) fails since $c$ denotes what the closed pure term $\top_\tau$ denotes; Distinctness Maximalism (signature Σ) fails since $c=\top_\tau$ is a true identity that C(Σ) does not prove.

*General argument `arguments/sigma-top`. It requires that Every constant of Σ is relational, and each denotes the top element of its type. Here: This is the interpretation. By Claude Fable 5.1 (Anthropic), at Cian Dorr’s request, 2026-09-22.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic; it uses nothing about the model.


## Notes

A variant of coalesced-pinned-interpretations-root, suggested by Cian Dorr on 19 October 2026: the substitutions of constants make Actuality fail, as in the finitely pinned model on all maps, while Maximalism and BF still hold. The argument that it is a model of C is that of the original with the maps added (see the write-up) and has not been checked by a second reader. No Lean verification is claimed.

## Sources

- **Dorr 19 Oct** — Cian Dorr, construction of 19 October 2026, with Claude Opus 5.5 (Anthropic); verification in the write-up.
- **Classicism** — Andrew Bacon and Cian Dorr, Classicism, draft of 16 May 2023, Appendix D, Definitions D.1–D.3 and Proposition D.4, pp. 73–74; Appendix E, Definition E.2, pp. 80–83.

<p class='cert'>Record: <code>topics/classicism/models/coalesced-pinned-substitutions-root.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — Appendix D, Definitions D.1–D.3, Proposition D.4, pp. 73–74; Appendix E, Definition E.2, pp. 80–83. The finitely pinned domains of Appendix D, with finite sets of constants in place of finite sets of individuals, over the components of a coalesced sum as in Appendix E.
