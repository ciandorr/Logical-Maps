# Symmetric integer stages of paired individuals [Σ top]

<p class='cert'>Model — Source: Misc.; produced by OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 26 November 2026; recorded by OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 26 November 2026; checked by OpenAI Codex (GPT-6), prompted by Daniel Kodsi, two independent reviews of the construction and its local verdicts, 26 November 2026.</p>

## Package

- **No Pure Contingency.** Each closed sentence of the pure language, if true, is necessary. This is a sentence schema, not a quantifier over propositions.
- **□Boolean Completeness.** Necessarily, every property of entities of a relational type has a greatest lower bound in that type.
- **□BF.** Necessarily, the Barcan Formula holds at every type. The predicate formulation closes the formula schema using lambda abstraction.
- **□Atomlessness.** Necessarily, every possible proposition has a possible proposition strictly below it.
- **□Inextensible Comprehension.** Necessarily, every relation, including a proposition, is coextensive with an inextensible one.
- **□Tame Rigidity.** Necessarily, every weakly rigid relation, including a proposition, is rigid.
- **□Rigid Power.** Necessarily, if a relation is rigid, so is the property of being a rigid relation that entails it.
- **□Weakly Rigid Power.** Necessarily, if a relation is weakly rigid, so is the property of being a weakly rigid relation that entails it.
- **Second-Order Analytic Necessitism.** If there could be a real number structure, there is a rigid one, necessarily a real number structure, together with represented powers of every arity up to $n$: rigid properties of rigid relations among the structure's numbers and reals that necessarily represent every relation on them. One sentence for each type $\sigma$ and each $n\ge1$.
- **□Axiom of Infinity (type e).** Necessarily, there are not finitely many individuals.
- **□Truths are 5-necessary.** Necessarily, every truth is 5-necessary: necessary under every S5 operator. In C this is the identity $\Box_5=\lambda p\, .\,p$.
- **□Transversal.** Necessarily, there is a property of properties that picks out exactly one property from each coextension class, that is, exactly one property coextensive with any given property.
- **□Axiom of Infinity (type t).** Necessarily, there are not finitely many propositions.
- **No Contingency (signature Σ).** Each closed sentence of the language of the fixed signature Sigma, if true, is necessary. A sentence schema, standing to No Pure Contingency as Possibility Maximalism (signature Σ) stands to Possibility Maximalism (pure).
- **B for sentences of Σ.** The B instance for every closed sentence of the language of the fixed signature Sigma.
- **¬ 5-necessities are two-hat necessary.** Whatever is 5-necessary is two-hat necessary.
- **¬ Two-hat necessities are ND-necessary.** Whatever is two-hat necessary is ND-necessary: the distinctness-preserving modality agrees with its hat.
- **¬ .3.** The axiom .3: of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.
- **¬ □.3.** Necessarily, of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.
- **¬ .2.** The Geach axiom, or .2: whatever is possibly necessary is necessarily possible.
- **¬ □.2.** Necessarily, whatever is possibly necessary is necessarily possible.
- **¬ Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.
- **¬ Separated Structure.** For each typed nonlogical constant c and closed same-typed terms F,G not containing c, equality after application to c implies equality of F and G.
- **¬ Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **¬ Maximalism (signature Σ).** The Maximalism schema for the fixed nonlogical signature Σ: every closed identity of its language not provable in C(Σ) is false.
- **¬ McKinsey.** The McKinsey axiom: whatever is necessarily possible is possibly necessary.
- **¬ □McKinsey.** Necessarily, whatever is necessarily possible is possibly necessary.

## Definition

The objects are [[core-and-stages|stages]] indexed by the integers. At stage $n$ there is a labelled coordinate for every $i\in\mathbb Z$; each coordinate has $\aleph_1$ ordinary pairs ([[markers-and-doublets|doublets]]) of points and, just when $i\le n$, also a singleton block. The points are the individuals, and the coefficient is the arrow's action on them. Every arrow carries a [[words-and-coefficients|coefficient]], relating the points of its source stage to those of its target as follows. The coefficients are all coordinate-preserving maps sending each block into a block. Each arrow is also decorated by a word of a free monoid ([[words-and-coefficients|free words]]) on an alphabet of $\max(\aleph_0,|\Sigma|)$ letters; composition composes coefficients and concatenates words. At a relational type an entity is a [[tagged-tuples|profile]] assigning to each arrow out of its stage an extension of argument tuples at the arrow's target. Among ordinary arrows with common target and word, the extension depends only on the images of a countable [[pins-and-supports|pin]] of source points, except as the coefficients above allow. In addition, postcomposing a map with a coordinate-preserving block automorphism must transport its extension by that automorphism. Transport is precomposition. Evaluate at the identity at stage 0.

Σ is one propositional name, denoting top.

*A member of the group Translation-homogeneous integer stages, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds No Pure Contingency.

The coordinate inclusion and partial returns separate 5-necessity from two-hat necessity, and two-hat necessity from ND-necessity. Simultaneous translation of stages and labels preserves pure truth. The pure verdicts below are those of the source or consequences of its recorded verdicts over C. They transfer by the pure term induction in the group definition.

*Address: `symmetric-integer-paired-stages-sigma-top#pure-reduct`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-26.*

### Holds □Boolean Completeness.

Pin a current family by a countable block-closed set $N$ containing all source singletons. At each target, word and map take the union of the members' extensions over maps agreeing there on $N$. The union is pinned and equivariant. For any upper bound, move the additional pin doublets of a chosen member off the upper bound's pin by an automorphism fixing $N$, then amalgamate the two prescribed restrictions on whole blocks. The moved member remains in the family and the upper bound contains the original contribution. The constructed union is least at each type.

*Write-up: [symmetric-integer-paired-stages](symmetric-integer-paired-stages.html). Address: `symmetric-integer-paired-stages-sigma-top#boolean-joins`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 26 November 2026.*

### Holds □BF.

On the pin of a property a possible witnessing map agrees with a block-respecting split epimorphism. For every target block reserve a fresh source doublet to supply its section. Transport along the section lifts any typed entity, and stripping a word suffix lifts the remaining word coordinate. This yields Barcan at every stage and all types.

*Write-up: [symmetric-integer-paired-stages](symmetric-integer-paired-stages.html). Address: `symmetric-integer-paired-stages-sigma-top#barcan`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 26 November 2026.*

### Holds □Atomlessness.

Keep a witnessing arrow fixed on the pin of a nonzero proposition. At a fresh ordinary doublet one may send the two inputs to distinct or coinciding values. Testing their distinctness is equivariant and splits the original proposition into two nonempty parts at every stage.

*Write-up: [symmetric-integer-paired-stages](symmetric-integer-paired-stages.html). Address: `symmetric-integer-paired-stages-sigma-top#atomlessness`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 26 November 2026.*

### Holds □Inextensible Comprehension.

Enlarge the pin of an actual extension to a union of blocks containing all source singletons. Use empty nonempty-word extensions; otherwise take images of current members under maps agreeing on that pin and embedding a countable block support of the member. At the identity each such partial embedding extends to a block automorphism fixing the pin, giving the original extension. To test inextensibility after any arrow, factor a witnessing map through fresh intermediate doublets outside the later tester's pin. The second map can then keep its tester extension and still send the intermediate member to the prescribed future tuple.

*Write-up: [symmetric-integer-paired-stages](symmetric-integer-paired-stages.html). Address: `symmetric-integer-paired-stages-sigma-top#inextensible-comprehension`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 26 November 2026.*

### Holds □Tame Rigidity.

A weakly rigid relation with block-closed pin $P$ containing all the source singletons equals the union of the typed images of its current members over maps agreeing on $P$: persistence gives inclusion in the relation, and weak inextensibility gives the reverse. Postcomposition proves persistence after each arrow. For future weak inextensibility factor an individual witnessing map through fresh intermediate doublets while keeping the tester's pin fixed. Thus every transport is weakly rigid.

*Write-up: [symmetric-integer-paired-stages](symmetric-integer-paired-stages.html). Address: `symmetric-integer-paired-stages-sigma-top#tame-rigidity`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 26 November 2026.*

### Holds □Rigid Power, □Weakly Rigid Power.

Replace a witnessing arrow, on the pins of the bound and tester, by a split epimorphism $j$ that is a block isomorphism off countable exception sets. A future rigid subrelation with actual extension $D$ lifts to the rigid relation formed by saturating $\{a\in F_{\rm current}:ja\in D\}$ under maps agreeing on the source exception set. Closure under endomaps fixing that set follows by factoring them across $j$ to endomaps fixing the target subrelation's pin. The lift lies below $F$ and its image under $j$ has exactly extension $D$. Rigid coextension makes it the desired subrelation as an entity, so it passes every power tester. Tame Rigidity identifies the two candidate power properties at each stage.

*Write-up: [symmetric-integer-paired-stages](symmetric-integer-paired-stages.html). Address: `symmetric-integer-paired-stages-sigma-top#both-rigid-powers`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 26 November 2026.*

### Holds Second-Order Analytic Necessitism.

At each relational type the profiles testing membership of the target stage in a subset of the integers give continuum-many labels preserved distinctly by every transport. Arbitrary sets of labelled tuples and all their powers have equivariant target-only extensions with empty pin, giving a rigid real number structure and its represented powers. At individual type a countable pin for any proposed structure, enlarged by partners and all singletons, contains every individual fixed by its pointwise block stabilizer. It contains the standard successor iterates, whose set is an admitted inductive property, so these are all the numbers. The stabilizer fixes every real by extensionality. Fullness would put a different individual in the countable pin for every subset of the numbers, since every such subset is an admitted actual extension.

*Write-up: [symmetric-integer-paired-stages](symmetric-integer-paired-stages.html). Address: `symmetric-integer-paired-stages-sigma-top#represented-powers-of-the-reals`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 26 November 2026.*

### Holds □Axiom of Infinity (type e).

At each target stage take the set of the denotations of the standard Frege numerals counting individuals. These target-only extensions have empty pin and are equivariant, since every target block automorphism fixes the denotation of every closed numeral. The resulting current inductive extension contains zero and all successors of its members, so every current finite cardinality belongs to that set. No standard numeral counts the universal property of the uncountable individual domain. This proves the Axiom of Infinity at $e$ at every accessible stage.

*Address: `symmetric-integer-paired-stages-sigma-top#necessary-individual-infinity`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi; independently reviewed by a second OpenAI Codex (GPT-6) agent, 2026-11-27.*

### Holds □Truths are 5-necessary.

At stage $n$, the two modal tests in the write-up give 5-necessity of both $m\le n$ and $m\ge n$. The former is 5-necessary by the Barcan argument, the latter two-hat necessary by the singleton-pair test. Hence the stage equality proposition $D$ is 5-necessary. For any true $p$ enlarge its countable pin to a union $N$ of blocks containing all source singletons. The true guard on empty-word endomorphisms injective on $N$ and fixing the singletons is target-equivariant. If it is ND-possible at an endomorphism $h$, a return witnesses injectivity on $N$. Every ordinary pair in $N$ maps bijectively to a distinct ordinary pair. Each singleton also stays fixed: if it went to an ordinary $b$, the true equivariant target test requiring the pair of $b$ to keep distinct images would defeat every return to the guard. Thus $h$ has empty word and agrees on $N$ with a block automorphism, by extending the countable partial bijections among the uncountably many pairs in each coordinate. Equivariance gives $p$ the same truth on that automorphism as on the identity, so $p$ holds at $h$. This proves two-hat and hence 5-necessity of $D\to p$, and therefore 5-necessity of $p$. The proof applies at every stage.

*Address: `symmetric-integer-paired-stages-sigma-top#all-truths-five`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-27.*

### Holds □Transversal.

Two pointwise supports for an actual extension have an intersection which still supports it, by extending permutations on spare blocks. Take the union of the images of the extension by all automorphisms agreeing with the coefficient on some support, using the identity monoid coordinate and the current target. Intersecting supports shows that each support pins this representative. Its assignment is equivariant and its current extension recovers the extension. The family of these representatives is thus an invariant actual extension selecting one entity per coextension class.

*Write-up: [transversals-from-intersecting-supports](transversals-from-intersecting-supports.html). Address: `symmetric-integer-paired-stages-sigma-top#canonical-transversal`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-27.*

### Fails 5-necessities are two-hat necessary, Two-hat necessities are ND-necessary.

The proposition that coordinate 1 still lacks a singleton fails after the inclusion from stage 0 to 1. Every current truth is distinctness-preservingly possible there: return by sending the new singleton to a fresh pair outside the next test's pin, then collapse that pair back. For 5-necessity use the property of admitting a pin that omits that singleton at targets where it exists. Its universal quantification is exactly the stage proposition. Each current proposition satisfies the property two-hat necessarily, for an arrow undoable on its pin together with the partners at coordinate 1 cannot send that part of the pin onto a singleton. The Barcan formula for 5-necessity gives the claim.
The proposition that coordinate 0 has a singleton is two-hat necessary. A loop test can demand that the singleton be fixed; at a target lacking it, test both members of the pair containing its image, which a return to the singleton must collapse. Distinctness-preserving necessity fails: send the singleton to a fresh pair outside any given pin and collapse that pair on return. The composite fixes the given pin. Translation repeats both separations at every stage.
The same returns are available in each setting. Fix-or-collapse coefficients may send a singleton anywhere in its coordinate and collapse a pair. With truncations, tail maps moving the new singleton to a sufficiently late pair and collapsing the tail back are nonexpansive and fix the two countable pins on return. With zero arrows, give both stage propositions and the pin-omission tester full extensions on the zero arrows; an ordinary empty-word guard can only be recovered by ordinary composition, and the 5-Barcan theorem applies to the universal pin-omission tester as an equality of whole proposition entities. With equivariance the pin-omission property is equivariant, a possible return is required to be injective on the original pin and its partners, and the reverse test asks for distinct images of the singleton's replacement doublet.

*Write-up: [integer-stages-paired-individuals-glued-constants](integer-stages-paired-individuals-glued-constants.html). From the group *Translation-homogeneous integer stages*, shared argument `integer-stages#modal-separations`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi; merged from the members' texts by Claude Opus 5.5, prompted by Cian Dorr, 1 December 2026, 2026-11-26.*

### Fails .3.

Let $h\in p\setminus q$ and $h^{\prime}\in q\setminus p$. Since $p$ is persistent, every world after $h$ is in $p$, so $\Box p\land\neg q$ holds at $h$; symmetrically $\Box q\land\neg p$ holds at $h^{\prime}$. So $\Diamond(\Box p\land\neg q)\land\Diamond(\Box q\land\neg p)$ holds at the evaluation point, against .3. This is incomparable-dot-three without fullness: in a full model the sets of worlds after two incomparable arrows are such propositions, and in a restricted model it is enough that some persistent propositions cross, such as the sets of arrows identifying two given points.

*General argument `arguments/crossing-persistent-dot-three`. It requires that Two propositions $p,q$ at the evaluation object are persistent, $h\in p$ implying $m\circ h\in p$ for every arrow $m$ out of the target of $h$ (and likewise for $q$), and neither includes the other. Here: The two propositions of disjoint-persistent-propositions. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails □.3.

The argument crossing-persistent-dot-three at the identity of that object refutes .3 there; an arrow into it is a world at which .3 fails.

*General argument `arguments/crossing-persistent-necessary-dot-three`. It requires that At some object reachable from the evaluation point, two persistent propositions neither of which includes the other, as in crossing-persistent-propositions. Here: At the evaluation object, as in crossing-persistent-propositions. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails .2.

At a world $h$ in $p$ every later world is in $p$, so $\Box p$ holds there; at a world $h^{\prime}$ in $q$ every later world is in $q$ and so outside $p$, so $\Box\neg p$ holds there. So $\Diamond\Box p\land\Diamond\Box\neg p$ holds at the evaluation point, against .2. This is undirected-dot-two without fullness: in a full model the sets of worlds after two arrows with no common later world are such propositions.

*General argument `arguments/disjoint-persistent-dot-two`. It requires that Two nonempty propositions $p,q$ at the evaluation object are disjoint and persistent: $h\in p$ implies $m\circ h\in p$ for every arrow $m$ out of the target of $h$, and likewise for $q$. Here: For distinct letters $a,b$, the profiles, admitted since they depend only on the word, true at the arrows whose word ends in $a$, and in $b$; a later arrow's word ends in the same letter. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails □.2.

The argument disjoint-persistent-dot-two at the identity of that object refutes .2 there; an arrow into it is a world at which .2 fails.

*General argument `arguments/disjoint-persistent-necessary-dot-two`. It requires that At some object reachable from the evaluation point, two nonempty disjoint persistent propositions, as in disjoint-persistent-propositions. Here: At the evaluation object, as in disjoint-persistent-propositions. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Holds □Axiom of Infinity (type e).

In an action model a closed sentence holds at an arrow out of the evaluation object exactly when it holds at the identity arrow of the arrow's target, closed terms denoting entities that every arrow carries to the corresponding denotations at its target (in a one-world or Kripke-style model, the reachable objects are the worlds the evaluation point sees); so it suffices that the Axiom of Infinity at type $e$ holds at the identity arrow of every reachable object $v$. Fix such a $v$, and let $\Phi$ be the entity of type $(et)t$ in the domain at $v$ that holds there of exactly the properties with finite extension. The domain is closed under the operations defined by closed terms, so it contains $W:=\lambda Y^{(et)t}\, .\,\forall X^{et}\, .\,YX\to\Phi X$, which holds at $1_v$ of exactly the cardinalities holding there only of properties with finite extension. $W$ holds of $\mathbf 0_e$, which holds only of properties with empty extension. It passes from $Y$ to $\operatorname{Suc}_e Y$: if $\operatorname{Suc}_e Y$ holds of $X$, then $Xy$ and $Y(\lambda u\, .\,Xu\land u\ne y)$ for some $y$, and since identity at $e$ is literal at $1_v$ the extension of $\lambda u\, .\,Xu\land u\ne y$ is that of $X$ less $y$, which is finite as $W$ holds of $Y$; so $X$ has finite extension. Hence every $Z$ that is a finite cardinality at $1_v$ falls under $W$, and does not hold of $\lambda u\, .\,\top$, whose extension, all the individuals at $v$, is infinite. The step from the domain's entity $\Phi$ is what rules out a nonstandard finite cardinality: without it the impredicative ancestral ranges only over the domain's properties of cardinalities, which need not include one that excludes the universal property. No choice is used: "finite" means in bijection with a natural number, and an infinite set need not be Dedekind infinite.

*General argument `arguments/necessary-axiom-of-infinity-individuals`. It requires that At every object $v$ reachable from the evaluation point, and for $\sigma=e$ and $\sigma=t$: identity at type $\sigma$ is literal at the identity arrow of $v$, and some entity of type $(\sigma t)t$ in the domain at $v$ holds, at the identity arrow of $v$, of exactly those entities of type $\sigma t$ in the domain there whose extension at that arrow is finite. Extensional fullness at every object gives this, and so does codomain-intensions, the intension with value $S_U$ at every arrow into $U$ being in the domain for any sets $S_U$. Here: For $\sigma=e,t$, use at an arrow to $v$ the extension of properties whose current extension at $v$ is finite. It depends only on $v$ and is preserved by target automorphisms, which act by bijections. This is an empty-pinned profile; equality at each identity is literal. Equivalently, the targetwise extension of the external standard closed Frege numerals is admitted and inductive. It requires that There are infinitely many individuals at every object reachable from the evaluation point. Here: Each stage contains infinitely many doublets in every coordinate. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-31.*

### Holds □Axiom of Infinity (type t).

As for individuals (necessary-axiom-of-infinity-individuals), at type $t$. At the identity arrow of each reachable object $v$, with $\Phi$ of type $(tt)t$ holding there of exactly the properties of propositions with finite extension, $\lambda Y^{(tt)t}\, .\,\forall X^{tt}\, .\,YX\to\Phi X$ is in the domain, holds of $\mathbf 0_t$, and passes to successors, identity at $t$ being literal at $1_v$; so every finite cardinality holds only of properties with finite extension, and none holds of the universal property of propositions, whose extension is the infinite set of propositions at $v$. So the Axiom of Infinity at type $t$ holds at every reachable object, and its necessitation at the evaluation point.

*General argument `arguments/necessary-axiom-of-infinity-propositions`. It requires that At every object $v$ reachable from the evaluation point, and for $\sigma=e$ and $\sigma=t$: identity at type $\sigma$ is literal at the identity arrow of $v$, and some entity of type $(\sigma t)t$ in the domain at $v$ holds, at the identity arrow of $v$, of exactly those entities of type $\sigma t$ in the domain there whose extension at that arrow is finite. Extensional fullness at every object gives this, and so does codomain-intensions, the intension with value $S_U$ at every arrow into $U$ being in the domain for any sets $S_U$. Here: For $\sigma=e,t$, use at an arrow to $v$ the extension of properties whose current extension at $v$ is finite. It depends only on $v$ and is preserved by target automorphisms, which act by bijections. This is an empty-pinned profile; equality at each identity is literal. Equivalently, the targetwise extension of the external standard closed Frege numerals is admitted and inductive. It requires that There are infinitely many propositions at every object reachable from the evaluation point. Here: For every word the proposition true at exactly the arrows bearing that word has empty pin; these propositions are all distinct. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-31.*

### Holds No Contingency (signature Σ), B for sentences of Σ.

Each constant of Σ denotes what the closed pure term $\top_\tau$ of its type denotes, so a closed sentence of the language of Σ denotes what the pure sentence with $\top_\tau$ in place of each constant denotes; if true it is necessary by No Pure Contingency, which holds here. So No Contingency (signature Σ) holds, and B for sentences of Σ with it: a true Σ-sentence is necessary, hence necessarily possible.

*General argument `arguments/sigma-top-npc`. It requires that Every constant of Σ is relational, and each denotes the top element of its type. Here: The sole constant is propositional and denotes top. By Cian Dorr (observation); recorded by Claude Opus 5.5 (Anthropic), 2026-10-02.*

*Revised 2026-10-03 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* The argument sigma-single-top, for Σ a single constant of type $t$ denoting $\top$, stated for every interpretation of Σ by top elements, now that such interpretations have no individual constants. It replaces that argument and nc-sigma-homogeneous, which reached the same verdicts through an individual constant when the model's automorphisms carry every individual to every other. With an individual constant and no such automorphisms the verdicts were unknown in 19 models, and nowhere did the individual constants settle a verdict differently.

### Fails Witnessed Possibility, Separated Structure, Independence (signature Σ), Maximalism (signature Σ).

Let $c\in\Sigma$ have relational type $\tau$, so $c=\top_\tau$ necessarily. Witnessed Possibility fails for the pure formula $x\ne\top_\tau$, witnessed by $\bot_\tau$ but impossible of $c$; Separated Structure fails since $\lambda x\, .\,x$ and $\lambda x\, .\,\top_\tau$ agree on $c$ and differ; Independence (signature Σ) fails since $c$ denotes what the closed pure term $\top_\tau$ denotes; Distinctness Maximalism (signature Σ) fails since $c=\top_\tau$ is a true identity that C(Σ) does not prove.

*General argument `arguments/sigma-top`. It requires that Every constant of Σ is relational, and each denotes the top element of its type. Here: The sole constant is propositional and denotes top. By Claude Fable 5.1 (Anthropic), at Cian Dorr’s request, 2026-09-22.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic; it uses nothing about the model.

### Fails McKinsey.

Every world sees a $p$-world and a $\neg p$-world, so $\Box\Diamond p\land\Box\Diamond\neg p$ holds, against McKinsey. This is split-by-a-point-mckinsey for a split proposition of any kind.

*General argument `arguments/split-proposition-mckinsey`. It requires that Some proposition $p$ at the evaluation object is split: after every arrow out of the evaluation object there are a later arrow in $p$ and a later arrow outside it. Here: The profiles, admitted since they depend only on the word, true at the arrows whose word has even length: a later arrow can add one letter or two. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails □McKinsey.

The argument split-proposition-mckinsey at the identity of that object refutes McKinsey there; an arrow into it is a world at which McKinsey fails.

*General argument `arguments/split-proposition-necessary-mckinsey`. It requires that At some object reachable from the evaluation point, some proposition is split, as in split-proposition. Here: At the evaluation object, as in split-proposition. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*


## Sources

- **Codex via Kodsi, 26 Nov** — OpenAI Codex (GPT-6), prompted by Daniel Kodsi, symmetric integer-stage construction, 26 November 2026.
- **Paired integer stages** — The stages, word gluing and doublet return arguments of integer-stages-paired-individuals-glued-constants, adapting the two-object model of Cian Dorr and Claude Fable 5.1.
- **Symmetric surjection products** — The Boolean join proof of symmetric-surjection-products, based on Cian Dorr's symmetric surjection model.

<p class='cert'>Record: <code>topics/classicism/models/symmetric-integer-paired-stages.yaml</code></p>

## Paper references

- **Background: The Bounds of Possibility.** Dorr, Cian, John Hawthorne, and Juhani Yli-Vakkuri (2021). The Bounds of Possibility. Oxford University Press. Appendix D, Narrower Modalities in Higher-Order S4, pp. 400–409; locators follow the OUP corrected proof dated 9 May 2024. Its background logic HS4 (a primitive S4 operator over higher-order logic) is read into C by interpreting the primitive box as $\lambda p\, .\,p=\top$, under which every theorem of HS4 is a theorem of C. — Appendix D, pp. 400–409. Two-hat necessity, 5-necessity and the Barcan formula for 5-necessity.
