# Symmetric two-object model with finite-image nonunits at the target [one individual; Σ independent pair]

<p class='cert'>Model — Source: Misc.; produced by OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 27 November 2026; recorded by OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 27 November 2026; checked by Two other OpenAI Codex (GPT-6) researchers independently reviewed the target monoid, the atom and hull arguments, and the failure of Tame Rigidity..</p>

## Package

- **□Grz.** Necessarily, every truth could be true and necessarily impossible if false.
- **□Self-atoms are strong atoms.** Necessarily, at each relational type, every self-atom is a strong atom: it necessarily entails every entity of the type or its negation.
- **□Strong Actuality.** Necessarily, there is a true strong atom: a true proposition that necessarily entails every proposition or its negation.
- **□Truths are ND-necessary.** Necessarily, every truth is ND-necessary. In C this is the identity $\Box_{\ne}=\lambda p\, .\,p$.
- **□Boolean Completeness.** Necessarily, every property of entities of a relational type has a greatest lower bound in that type.
- **□Weak Rigid Comprehension.** Necessarily, every relation, including a proposition, is coextensive with a weakly rigid one.
- **□Inextensible Comprehension.** Necessarily, every relation, including a proposition, is coextensive with an inextensible one.
- **□Rigid Power.** Necessarily, if a relation is rigid, so is the property of being a rigid relation that entails it.
- **Boolean Completeness.** Every property of entities of a relational type has a greatest lower bound in that type.
- **Grz.** The Grzegorczyk axiom: every truth could be true and necessarily impossible if false.
- **.2.** The Geach axiom, or .2: whatever is possibly necessary is necessarily possible.
- **□.2.** Necessarily, whatever is possibly necessary is necessarily possible.
- **Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **McKinsey.** The McKinsey axiom: whatever is necessarily possible is possibly necessary.
- **□McKinsey.** Necessarily, whatever is necessarily possible is possibly necessary.
- **¬ Tame Rigidity.** Every weakly rigid relation, including a proposition, is rigid.
- **¬ Rigid Comprehension.** Every relation, including a proposition, is coextensive with a rigid one.
- **¬ Mathematical Possibilism.** At each admitted carrier type, every complete Boolean algebra whose carrier contains no power-closed subcollection strictly larger than the inexact ordinal benchmark over individuals is relationally order-isomorphic to the propositions entailing some proposition.
- **¬ .3.** The axiom .3: of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.
- **¬ □.3.** Necessarily, of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.
- **¬ Modal Freedom (signature Σ).** For pure formulas P and Q with free variables among the disjoint tuples x and y, and distinct constants c and d of matching types, if P is possible at c and Q is possible at d then P and Q are jointly possible there.
- **¬ No Contingency (signature Σ).** Each closed sentence of the language of the fixed signature Sigma, if true, is necessary. A sentence schema, standing to No Pure Contingency as Possibility Maximalism (signature Σ) stands to Possibility Maximalism (pure).
- **¬ Axiom of Infinity (type e).** There are not finitely many individuals. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **¬ Infinity Schema (type e).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **¬ Possible Infinity (type e).** Possibly there are not finitely many individuals: the Axiom of Infinity at this type, under a diamond.
- **¬ Potential Infinity (type e).** For every natural number, there could be at least that many individuals: each number counted at type $e$ possibly holds of some property of individuals.

## Definition

A symmetric ideally-full model in the sense of Dorr's draft (Definitions 15–18): each object $V$ carries a group $G_V$ of arrows $V\to V$, its [[symmetry-constraint|symmetries]], the arrows act on a base of points (usually the individuals), and the pinning sets at each object are its finite sets of base points. The relational domains hold exactly the symmetric intensions [[pinning|pinned down]] by a finite set.

Two copies of the natural numbers. The loops at the first object are all permutations. Every function is an entrance to the second object, which has no arrows back. The loops at the second object are all permutations and all functions with finite image. Both symmetry groups are the permutations. Use finite pins at the first object and the improper ideal at the second. Evaluate at the identity of the first object. It changes only the target loops of [[symmetric-two-object-unpinned]], which allows every function there.

Individuals, fixed for this record: there is a single individual at every object. The arrows still act on the base as the construction says, and the base still supplies the pinning sets and the symmetry groups.

Interpretation of Σ, fixed for this record: Σ is two propositional constants $c, d$ denoting the propositions $p, q$ given for this record under the condition independent-pair.

*A member of the group Symmetric ideally-full models, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds □Grz.

Grz holds at the first object by bounded-rank-grz. At the second, every symmetric set of arrows is a proposition, and the arrows out of it are the permutations and the functions with finite image. Let $p$ be true there. If $p$ has a member of finite image, let $x$ be one with fewest values; otherwise let $x$ be the identity. A world after $x$ that is followed by a $p$-world has, in the first case, as many values as $x$ and so the same kernel, and in the second case is a permutation; either way it is the image of $x$ under a permutation, and so in $p$. So $p\land\Box(\neg p\to\Box\neg p)$ holds at $x$. A closed sentence holds at an arrow just when it holds at the identity of its target, so Grz is necessary.

*Address: `symmetric-finite-image-target-individuals-singleton-sigma-independent-pair#second-object-fewest-values-grz`. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Holds □Self-atoms are strong atoms, □Strong Actuality, □Truths are ND-necessary.

The permutation-only scalar is a true strong atom at either object. No nonunit has a continuation to a unit. At the upper object a finite-image arrow is fixed by a finite-image endomap of its target. At an entrance one can fix the image of the finite pin of the relation instead. Thus every relation with a tuple on one of those arrows has a transport instantiated on the actual extension and also on a nonunit extension. The permutation-only scalar splits that transport. A self-atom has support only over units, where transport is invertible, so it is strong.

*Write-up: [symmetric-finite-image-target](symmetric-finite-image-target.html). Address: `symmetric-finite-image-target-individuals-singleton-sigma-independent-pair#self-atoms`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 27 November 2026.*

### Holds □Boolean Completeness, □Weak Rigid Comprehension, □Inextensible Comprehension.

The lower object has Dorr's hull conditions. At the upper object arbitrary unions of symmetric profiles are symmetric. Thus both objects satisfy Boolean Completeness and Actuality, giving Weak Rigid Comprehension. At the lower object keep the given extension on permutations and put empty extensions at entrances for an inextensible coextension. At the upper object the exact direct image of the given extension gives even a rigid coextension.

*Write-up: [symmetric-finite-image-target](symmetric-finite-image-target.html). Address: `symmetric-finite-image-target-individuals-singleton-sigma-independent-pair#comprehension`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 27 November 2026.*

### Fails Tame Rigidity, Rigid Comprehension.

With individuals the base sites, the universal individual property is weakly rigid at the lower object since a function can hit any specified point off a tester's finite pin. At the upper object the range-of-arrow tester refutes its weak inextensibility along a constant. With singleton individuals the same computation applies to the property of equality tests of site images described in the write-up. A weakly rigid relation coextensive with a rigid one equals it, so Rigid Comprehension also fails.

*Write-up: [symmetric-finite-image-target](symmetric-finite-image-target.html). Address: `symmetric-finite-image-target-individuals-singleton-sigma-independent-pair#untamed`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 27 November 2026.*

### Holds □Rigid Power.

For a fully rigid lower bound, transport along a bijective entrance and then retract onto the image of its finite pin. The retraction fixes all images of current bound members. Interpolating arbitrary entrance maps on each member's pin by finite-image maps shows that one common finite pin controls all their entrance transports. Consequently every bounded rigid upper subrelation lifts by taking an inverse image on the lower extension. At the upper object the unrestricted symmetric domains admit all exact-image hulls.

*Write-up: [symmetric-finite-image-target](symmetric-finite-image-target.html). Address: `symmetric-finite-image-target-individuals-singleton-sigma-independent-pair#bounded-powers`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 27 November 2026.*

### Fails Mathematical Possibilism.

The permutation loops make one atom. The unrestricted entrance maps split on equality of two fresh images, regardless of subsequent target loops. Mathematical Possibilism would require arbitrarily many propositional atoms by representing the finite power algebras.

*Write-up: [finite-scalar-atoms-exclude-mathematical-possibilism](finite-scalar-atoms-exclude-mathematical-possibilism.html). Address: `symmetric-finite-image-target-individuals-singleton-sigma-independent-pair#finite-scalar-atom-obstruction`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-27.*

### Holds Boolean Completeness.

At every relational type: a property $F$ of type-$\tau$ entities has a least upper bound, the union of the hulls of its instances. Let $F$ be pinned down by $N\supseteq M_0$. For each instance $u$ of $F$ at the identity, its hull is the closure of $u$ under the arrows that $N$ does not separate from the identity, transported along the arrows agreeing with the identity on $N$; it is symmetric, pinned down by $N$ (by (B1), which splices an arrow agreeing with $h'$ on the instance's pinning set with $h$ on $N$), and an upper bound of $u$. Every upper bound $z$ of all the instances, pinned down by $N'$, contains every hull: given a member of a hull, (B2) supplies a symmetry fixing $N$ and moving the instance's pinning set off $N'$, whose image is again an instance (by the orbit lemma, Lemma 35), lying under $z$; and $z$, pinned down by $N'$, cannot tell the moved instance's tuple from the original. The union of the hulls is pinned down by $N$ and symmetric, so it is in the domain, and it is the least upper bound.

*Source: Boolean Completeness does not imply Rigid Comprehension, Theorem 36, p. 18; Corollary 37, p. 19. From the group *Symmetric ideally-full models*, shared argument `symmetric-ideally-full#boolean-completeness`. It requires that There is a finite set $M_0$ of individuals at the evaluation object such that: (B1) for every finite $M\supseteq M_0$ and every arrow $h$ from the evaluation object to itself that $M$ does not separate (some arrow $k\notin G$ agrees with $h$ on $M$, or $h\in G$), every arrow $h'$ agreeing with $h$ on $M$, and finite $P,Q$ with $P\cap Q\subseteq M$, some arrow agrees with $h'$ on $P$ and with $h$ on $Q$; and (B2) for finite $N\supseteq M_0$ and finite $P,Q$, some member of the symmetry group fixes $N$ pointwise and moves every member of $P$ outside $N$ off $Q$. The arrows in (B1) go from the evaluation object to any one object, and $M$ separates $h$ when every arrow agreeing with $h$ on $M$ is a member of the symmetry group of the evaluation object. These are the hypotheses of Dorr's main theorem (draft, Definitions 28–30, Theorem 36). Here: For an entrance arbitrary functions splice on compatible finite prescriptions. The permutation loops are separated by the empty pin. A permutation fixing any finite pin can move the remainder of any finite set away from another finite set. By Cian Dorr, 2026-09-19.*

*Revised 2026-10-06 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* The draft's main theorem, which the all-surjections and collapse-pair models each applied in an argument of their own, stated once; what each member does to meet its hypotheses is its reason for meeting hull-conditions. Proved in Lean (SymBase.lub_of_hull).

*Revised 2026-10-06 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* No longer requires one-object-action-model: as the draft notes (proof of Proposition 40), nothing in the theorem uses a single object, pinning, separation, amalgamability and hulls all quantifying over arrows with a fixed target; the condition hull-conditions now says so.

### Holds Grz.

Let $p$ be true, pinned down by the finite set $N$, and let $x$ be a $p$-world of greatest rank $r_N$, the identity being a $p$-world and the ranks bounded. If $y=m\circ x$ comes after $x$ and a $p$-world $z$ after $y$, then $r_N(z)\ge r_N(y)\ge r_N(x)\ge r_N(z)$, so $r_N(y)=r_N(x)$ and $y$ agrees on $N$ with some $g\circ x$, which is in $p$ by symmetry; by pinning $y$ is in $p$. So $p\land\Box(\neg p\to\Box\neg p)$ holds at $x$, and Grz holds. This generalizes non-increasing-grz: the ranks need only be bounded and change only when the arrow's behaviour on $N$, up to symmetry, changes.

*General argument `arguments/bounded-rank-grz`. It requires that Every proposition at the evaluation object is symmetric and pinned down by a finite set of points, and for every finite set $N$ of points the arrows $h$ out of the evaluation object have ranks $r_N(h)$ in some finite set of natural numbers, with $r_N(m\circ h)\ge r_N(h)$ for every arrow $m$ out of the target of $h$, and equality only if $m\circ h$ agrees on $N$ with $g\circ h$ for some symmetry $g$ at the target of $h$ (in a model without symmetries, with $h$ itself). Here: $r_N(h)$, the number of pairs from $N$ that $h$ identifies, plus one if $h$ leads to the second object: no arrow leads back, a later arrow identifies at least those pairs, and arrows into the same object identifying the same pairs from $N$ differ on $N$ by a permutation. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails .3.

Let $h\in p\setminus q$ and $h^{\prime}\in q\setminus p$. Since $p$ is persistent, every world after $h$ is in $p$, so $\Box p\land\neg q$ holds at $h$; symmetrically $\Box q\land\neg p$ holds at $h^{\prime}$. So $\Diamond(\Box p\land\neg q)\land\Diamond(\Box q\land\neg p)$ holds at the evaluation point, against .3. This is incomparable-dot-three without fullness: in a full model the sets of worlds after two incomparable arrows are such propositions, and in a restricted model it is enough that some persistent propositions cross, such as the sets of arrows identifying two given points.

*General argument `arguments/crossing-persistent-dot-three`. It requires that Two propositions $p,q$ at the evaluation object are persistent, $h\in p$ implying $m\circ h\in p$ for every arrow $m$ out of the target of $h$ (and likewise for $q$), and neither includes the other. Here: $p=\{k:k(0)=k(1)\}$ and $q=\{k:k(1)=k(2)\}$, symmetric, pinned down by finite sets, and persistent, since a later arrow keeps identified points identified; an entrance collapsing $0,1$ and nothing else is in $p\setminus q$, one collapsing $1,2$ and nothing else in $q\setminus p$. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails □.3.

The argument crossing-persistent-dot-three at the identity of that object refutes .3 there; an arrow into it is a world at which .3 fails.

*General argument `arguments/crossing-persistent-necessary-dot-three`. It requires that At some object reachable from the evaluation point, two persistent propositions neither of which includes the other, as in crossing-persistent-propositions. Here: At the first object, as in crossing-persistent-propositions. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Holds .2.

Suppose $\Box p$ holds at an arrow $h$, so $p$ holds at every $m\circ h$. Every arrow $h^{\prime}$ has a later world $m^{\prime}\circ h^{\prime}=m\circ h$ in common with $h$, at which $p$ holds; so $\Box\Diamond p$ holds at the evaluation point. This is .2, and no fullness is needed.

*General argument `arguments/directed-dot-two`. It requires that Any two arrows $h,h^{\prime}$ out of the evaluation object have a common later world: $m\circ h=m^{\prime}\circ h^{\prime}$ for some arrows $m,m^{\prime}$. Here: Every arrow leads to a constant map into the second object, constant maps having finite image. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-09.*

### Holds □.2.

The argument directed-dot-two at the identity of every reachable object gives .2 there, so .2 is necessary.

*General argument `arguments/directed-necessary-dot-two`. It requires that At every object reachable from the evaluation point, any two arrows $h,h^{\prime}$ out of it have a common later world, $m\circ h=m^{\prime}\circ h^{\prime}$ for some arrows $m,m^{\prime}$. Here: At both objects every arrow leads to a constant map into the second object. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-09.*

### Holds Independence (signature Σ). Fails Modal Freedom (signature Σ), No Contingency (signature Σ).

Let $c,d$ denote $p,q$. A closed pure term denotes, relative to an arrow $h$, an entity depending only on $h$'s target (Classicism, §3.5, p. 58), and its denotation relative to $h$ is the transport along $h$ of its denotation at the evaluation point. So for a closed pure term $A$ and arrows $k,k'$ out of the evaluation object with a common target, $k\cdot A=k'\cdot A$; and transport commutes with application, $k\cdot(A\,x)=(k\cdot A)(k\cdot x)$. Hence two such arrows that agree on $x$ agree on $A$ and on $A\,x$. By (2), $k\cdot q\ne k'\cdot q$ while $k$ and $k'$ agree on $p$, so $q\ne A$ and $q\ne A\,p$ for every closed pure $A$; by (3), likewise $p\ne A$ and $p\ne A\,q$. With $\Sigma=\{c,d\}$ these are all the instances of Independence (signature Σ) ($n\le1$, the constants being distinct), so it holds. Modal Freedom (signature Σ) fails at $P(x):=x$, $Q(y):=y$: $\Diamond c$ and $\Diamond d$ hold since $p$ and $q$ are nonempty, and $\Diamond(c\land d)$ fails since $p\cap q=\varnothing$. No Contingency (signature Σ) fails: if $p$ is true, $c$ is true and not necessary, since $q$ is nonempty and disjoint from $p$; if $p$ is false, $\neg c$ is true and not necessary, since $p$ is nonempty.

*General argument `arguments/independent-pair`. It requires that There are propositions $p,q$ in the domain at the evaluation object such that (1) each is possible (nonempty) and they are jointly impossible ($p\cap q=\varnothing$ as sets of arrows); (2) some arrows $k,k'$ out of the evaluation object with a common target have $k\cdot p=k'\cdot p$ but $k\cdot q\ne k'\cdot q$; and (3) some arrows $l,l'$ out of the evaluation object with a common target have $l\cdot q=l'\cdot q$ but $l\cdot p\ne l'\cdot p$. Here $k\cdot p$ is transport, the proposition $\{j:j\circ k\in p\}$ at the target. Here: For four points $a,b,c,d$: $p:=\{h:ha=hb=hc\ne hd\}$ and $q:=\{h:ha=hc=hd\ne hb\}$, among the arrows out of the evaluation object, are symmetric (a symmetry is injective), pinned down by $\{a,b,c,d\}$, and disjoint. With $k:=l:=1$, $k':=\sigma$ exchanging $a,b$ and $l':=\tau$ exchanging $c,d$: $j\circ\sigma\in p$ iff $j\in p$, so $\sigma\cdot p=p$, while $h\circ\sigma\notin q$ for $h\in q$, so $\sigma\cdot q\ne q$; likewise $\tau\cdot q=q$ and $\tau\cdot p\ne p$. $\sigma,\tau$ are permutations, loops at the first object, and functions with either pattern are entrances to the second object. It requires that Σ consists of exactly two propositional constants $c,d$ (type $t$), denoting propositions $p,q$ that meet the conditions of independent-pair. Here: This is the interpretation. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-02.*

### Fails Axiom of Infinity (type e), Infinity Schema (type e), Possible Infinity (type e).

No two individuals are distinct, and the numeral $\operatorname{Suc}_e\mathbf{0}_e$ holds of the universal property at type $e$ at every world.

*General argument `arguments/one-individual`. It requires that There is exactly one individual, at every world. Here: There is a single individual at every object. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-02.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic.

### Fails Potential Infinity (type e).

The numeral $\operatorname{Suc}_e\operatorname{Suc}_e\mathbf{0}_e$, a finite cardinality, holds of no property at any world: a property it holds of has two distinct instances, and no two individuals are distinct. So Potential Infinity (type $e$) fails, at that number. This is the strongest of the failures of infinity at type $e$ in such a model, the Axiom of Infinity and Possible Infinity each implying Potential Infinity.

*General argument `arguments/potential-infinity-one-individual`. It requires that There is exactly one individual, at every world. Here: There is a single individual at every object. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*

### Holds McKinsey.

The worlds after $h$ are its images $g\circ h$ under symmetries, and a symmetric proposition contains $g\circ h$ just when it contains $h$, the symmetries forming a group. So at $h$ every proposition is necessary or necessarily false, and McKinsey holds as at a dead end: the symmetry makes a cluster of worlds behave as a single world.

*General argument `arguments/symmetric-dead-end-mckinsey`. It requires that The propositions at the evaluation object are symmetric, $h\in p$ implying $g\circ h\in p$ for each symmetry $g$ at the target of $h$; and some arrow $h$ out of the evaluation object is a dead end up to symmetry: for every arrow $m$ out of its target, $m\circ h=g\circ h$ for some symmetry $g$ there. Here: A constant map into the second object: every later arrow is another, its image under a permutation. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-09.*

### Holds □McKinsey.

The argument symmetric-dead-end-mckinsey at the identity of every reachable object gives McKinsey there, so McKinsey is necessary.

*General argument `arguments/symmetric-dead-end-necessary-mckinsey`. It requires that At every object reachable from the evaluation point the propositions are symmetric and some arrow out of it is a dead end up to symmetry, as in symmetric-dead-end. Here: At both objects, a constant map into the second object. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-09.*


## Notes

The original [[symmetric-two-object-unpinned]] allows every target endomap and fails the necessary self-atom bridge. This model changes only that monoid. Both sites remain accessible and both satisfy the positive necessary claims.

## Sources

- **Dorr, BC does not imply RC** — Cian Dorr, Boolean Completeness does not imply Rigid Comprehension, Definition 39 and Propositions 40–41, for the two-object construction and the original separation.
- **Astra via Dorr, 11 Oct 2026** — GPT-6 Astra (OpenAI), prompted by Cian Dorr, 11 October 2026, propositional failure of Tame Rigidity in the singleton-individuals variant.
- **Codex via Kodsi, 27 Nov 2026** — OpenAI Codex (GPT-6), prompted by Daniel Kodsi, finite-image modification of the target and the necessary self-atom bridge, 27 November 2026.

<p class='cert'>Record: <code>topics/classicism/models/symmetric-finite-image-target.yaml</code></p>

## Paper references

- **Background: Boolean Completeness does not imply Rigid Comprehension.** Dorr, Cian. Boolean Completeness does not imply Rigid Comprehension. Unpublished draft in progress, 30 July 2026, 27 pages. All page, proposition and lemma locators for this source refer to that draft. Parts of the draft were drafted with AI assistance; its mathematical claims are attributed to the author. — Definition 39, p. 19, Propositions 40–41, p. 20, and Remark 42, p. 21
