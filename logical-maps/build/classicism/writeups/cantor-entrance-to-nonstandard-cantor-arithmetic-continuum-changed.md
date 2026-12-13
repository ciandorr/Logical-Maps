# Cantor entrance to nonstandard Cantor arithmetic [opposite CH]

<p class='cert'>Model — Source: Misc.; produced by OpenAI Codex (GPT-6), prompted by Daniel Kodsi; recorded by OpenAI Codex (GPT-6), prompted by Daniel Kodsi; checked by Two further OpenAI Codex (GPT-6) researchers independently checked the Cantor tables, standard and nonstandard arithmetic and the bounded subrelation lifts..</p>

## Package

- **□Irrecoverability.** Necessarily, every truth could be true in such a way that, once it has been given up, it can be regained only at worlds from which everything then true is still possible.
- **□BF.** Necessarily, the Barcan Formula holds at every type. The predicate formulation closes the formula schema using lambda abstraction.
- **□Rigid Power.** Necessarily, if a relation is rigid, so is the property of being a rigid relation that entails it.
- **□Weakly Rigid Power.** Necessarily, if a relation is weakly rigid, so is the property of being a weakly rigid relation that entails it.
- **□Tame Rigidity.** Necessarily, every weakly rigid relation, including a proposition, is rigid.
- **□Rigid Rigidity.** Necessarily, being rigid is a rigid property of relations, including propositions.
- **□Weakly Rigid Weak Rigidity.** Necessarily, being weakly rigid is a weakly rigid property of relations, including propositions.
- **□Axiom of Infinity (type t).** Necessarily, there are not finitely many propositions.
- **□Atomlessness.** Necessarily, every possible proposition has a possible proposition strictly below it.
- **Modal Well-Ordering.** Every type, including e, has a relation that is necessarily a well-order of it.
- **□Modalized Relational Choice.** Necessarily, every necessarily serial relation is entailed by a necessarily functional relation.
- **□Vicinity.** Necessarily, there is a true proposition that entails the possibility of each true proposition.
- **□5-necessities are ND-necessary.** Necessarily, whatever is 5-necessary is ND-necessary. In C this is the identity $\Box_5=\Box_{\ne}$.
- **Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **.3.** The axiom .3: of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.
- **□.3.** Necessarily, of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.
- **¬ McKinsey.** The McKinsey axiom: whatever is necessarily possible is possibly necessary.
- **¬ Necessity of Arithmetic.** Every arithmetical sentence is either necessarily true or necessarily false, given that possibly zero is not a successor and successor is injective on numbers, where the numbers are the finite cardinalities of properties of a type $\sigma$. One sentence for each type $\sigma$ and each arithmetical sentence at $\sigma$.
- **¬ Arithmetic Necessitism.** Given that necessarily zero is not a successor and successor is injective on numbers, the numbers at $\sigma$ form a rigid property. One sentence for each type $\sigma$.
- **¬ Necessity of Analysis.** Every first-order analytical sentence is either true in every real number structure in every possible world or false in every real number structure in every possible world. One sentence for each type $\sigma$ and each first-order analytical sentence.
- **¬ B for pure sentences.** The B instance for every closed sentence in the pure language.
- **¬ Mathematical Possibilism.** At each admitted carrier type, every complete Boolean algebra whose carrier contains no power-closed subcollection strictly larger than the inexact ordinal benchmark over individuals is relationally order-isomorphic to the propositions entailing some proposition.
- **¬ Weakly Inextensible Comprehension.** Every relation, including a proposition, is coextensive with a weakly inextensible one.
- **¬ Truths are 5-necessary.** Every truth is 5-necessary: necessary under every S5 operator.
- **¬ Countable Boolean Completeness (type t).** Every countable property of propositions has a least upper bound, where a property is countable relative to a type $\sigma$ when it injects into the finite cardinalities of properties of type $\sigma$; one instance for each $\sigma$.
- **¬ Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.
- **¬ Non-contingency of the Continuum Hypothesis.** Either necessarily every real number structure satisfies the continuum hypothesis, or necessarily every real number structure falsifies it: that every subproperty of the continuum either injects into the natural numbers or is in bijection with the continuum. One sentence for each type $\sigma$.
- **¬ Axiom of Infinity (type e).** There are not finitely many individuals. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **¬ Infinity Schema (type e).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **¬ Possible Infinity (type e).** Possibly there are not finitely many individuals: the Axiom of Infinity at this type, under a diamond.
- **¬ Potential Infinity (type e).** For every natural number, there could be at least that many individuals: each number counted at type $e$ possibly holds of some property of individuals.

## Definition

Work in ZFC. Take a countable model M of T + ¬Con(T), where T is Zermelo set theory with Choice and the specified sign of CH. Use one individual and the one-object model constructed inside M whose arrows are M's Cantor group $K=2^\omega$ under coordinatewise addition: an entity of relational type is a table on $K$ with values in the internal powerset of the tuple carrier, whose whole extension depends on an internally finite initial segment of the group argument, translation shifting the table. All composites of the entrance with group elements are distinct. The sole name is a proposition whose root table reports that bit zero is zero and whose old value is bottom. Choose the sign of CH opposite to the ambient sign. Adjoin a fresh root with one generating [[roots-and-entrances|entrance]] $h$ into the M-component. The [[loops-and-returns|loops]] at the root form the Cantor group $C=2^\omega$, and the entrance absorbs them: $hg=h$ for $g\in C$. Recursively, a root relation consists of a table on $C$ of actual extensions, the powerset of the tuple carrier taken as discrete, whose whole extension is determined by one finite initial segment of the group argument, together with one independent whole M-component entity. Root loops translate the table and fix the old entity; the entrance projects to the old entity. Individuals project identically. Evaluation point: the root.

The Cantor-loop version of [[entrance-to-one-nonstandard-group]], with the loop tables of [[stone-terminal-cantor]].

*A member of the group Roots over hierarchies built inside countable set models, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds □Irrecoverability. Fails McKinsey.

The worlds after the root are the loops $g\in C$, a cluster, and the composites $k\circ h$ with $k\in K$, a second cluster after the first, which does not see it. The root proposition with any table and whole value the internal proposition that bit zero of $k$ is zero splits the second cluster, and every world sees both of its parts, so McKinsey fails. Irrecoverability holds at the root: if $p$ holds somewhere in the second cluster, such a world witnesses it, every later world seeing it back; otherwise a $p$-loop does, since every later $p$-world is a loop and sees it back. In the component, a group model, every world sees every other, so Irrecoverability holds there too, and it is necessary.

*Address: `cantor-entrance-to-nonstandard-cantor-arithmetic-continuum-changed#clusters-after-root`. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Holds □BF, □Rigid Power, □Weakly Rigid Power, □Tame Rigidity, □Rigid Rigidity, □Weakly Rigid Weak Rigidity.

All maps are onto. A weakly rigid bound has hereditary persistence, hence exact images along invertible loops. If an extra old tuple occurs at the entrance, delete all its translates at their respective old loops using its internally finite prefix, with the source extensions full. This contradicts weak inextensibility. For an old rigid subbound with actual extension D, intersect the source extension and all its extensions at the loops with the inverse image of D. That intersection preserves the prefix bound and gives a rigid lift of the entire old relation. Taking the whole source inverse image also lifts arbitrary old rigid relations.

*Write-up: [cantor-entrance-to-nonstandard-cantor-arithmetic](cantor-entrance-to-nonstandard-cantor-arithmetic.html). Address: `cantor-entrance-to-nonstandard-cantor-arithmetic-continuum-changed#rigid-powers`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-27.*

### Holds □Axiom of Infinity (type t). Fails Necessity of Arithmetic, Arithmetic Necessitism, Necessity of Analysis, B for pure sentences.

Source actual extensions select the standard numeral orbit; the old group has full actual extensions internally and its scalar Frege numbers are precisely the naturals of its ambient nonstandard model. Both satisfy the Peano guard and Infinity at scalar type. Their arithmetic disagrees about the consistency of the old base theory. At tt both modes have a current real structure and the same disagreement in its number part.

*Write-up: [cantor-entrance-to-nonstandard-cantor-arithmetic](cantor-entrance-to-nonstandard-cantor-arithmetic.html). Address: `cantor-entrance-to-nonstandard-cantor-arithmetic-continuum-changed#disjoint-arithmetics`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-27.*

*Revised 2026-12-01 by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr:* Its last sentence, on CH, is now the argument structural-ch-agrees, which applies only when the component takes the ambient sign of CH (the group's shared argument of the same name gives the same verdict there).

### Holds □Atomlessness, Modal Well-Ordering, □Modalized Relational Choice, □Vicinity, □5-necessities are ND-necessary, Independence (signature Σ). Fails Mathematical Possibilism, Weakly Inextensible Comprehension, Truths are 5-necessary, Countable Boolean Completeness (type t), Witnessed Possibility.

Split any occupied extension by a fresh bit beyond its prefix, in the appropriate universe. Current well-orders and choices of functional subrows on finitely many cells give the modal choice conclusions. Inverse loops preserve the possibility of each actual truth; the represented S5 operator testing truth throughout each mode bounds 5-necessity. The coordinate halfspaces have no common open stabilizer and hence no weakly inextensible coextension. Alternate first-one cylinders give a countable family without a join. The name moves under a loop and never becomes top.

*Write-up: [cantor-entrance-to-nonstandard-cantor-arithmetic](cantor-entrance-to-nonstandard-cantor-arithmetic.html). Address: `cantor-entrance-to-nonstandard-cantor-arithmetic-continuum-changed#atomlessness-and-choice`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-27.*

### Fails Non-contingency of the Continuum Hypothesis.

At a common higher type the root has a copy of all ambient reals and the old component a copy of all its internal reals. These disagree on CH.

*Write-up: [one-nonstandard-arithmetic-terminal](one-nonstandard-arithmetic-terminal.html). From the group *Roots over hierarchies built inside countable set models*, shared argument `roots-over-internal-hierarchies#changed-continuum`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-27.*

### Holds .3.

Suppose $\Box p\land\neg q$ holds at an arrow $h$ and $\Box q\land\neg p$ at $h^{\prime}$. They are comparable; if $h^{\prime}=m\circ h$, then $\Box p$ at $h$ gives $p$ at $h^{\prime}$, and if $h=m\circ h^{\prime}$, then $\Box q$ at $h^{\prime}$ gives $q$ at $h$. Either way a contradiction, so the no-branching form of .3 holds. No fullness is needed.

*General argument `arguments/comparable-dot-three`. It requires that Any two arrows $h,h^{\prime}$ out of the evaluation object are comparable: $h^{\prime}=m\circ h$ or $h=m\circ h^{\prime}$ for some arrow $m$. Here: The arrows out of the root are the loops, with $g^{\prime}=(g^{\prime}-g)\circ g$, and the composites $k\circ h=k\circ h\circ g$, with $k^{\prime}\circ h=(k^{\prime}-k)\circ(k\circ h)$. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Holds □.3.

The argument comparable-dot-three at the identity of every reachable object gives .3 there, so .3 is necessary.

*General argument `arguments/comparable-necessary-dot-three`. It requires that At every object reachable from the evaluation point, any two arrows out of it are comparable, one a left multiple of the other. Here: Out of the root as in comparable-arrows; the component is a group. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails Axiom of Infinity (type e), Infinity Schema (type e), Possible Infinity (type e).

No two individuals are distinct, and the numeral $\operatorname{Suc}_e\mathbf{0}_e$ holds of the universal property at type $e$ at every world.

*General argument `arguments/one-individual`. It requires that There is exactly one individual, at every world. Here: Both individual carriers are singletons. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-02.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic.

### Fails Potential Infinity (type e).

The numeral $\operatorname{Suc}_e\operatorname{Suc}_e\mathbf{0}_e$, a finite cardinality, holds of no property at any world: a property it holds of has two distinct instances, and no two individuals are distinct. So Potential Infinity (type $e$) fails, at that number. This is the strongest of the failures of infinity at type $e$ in such a model, the Axiom of Infinity and Possible Infinity each implying Potential Infinity.

*General argument `arguments/potential-infinity-one-individual`. It requires that There is exactly one individual, at every world. Here: Both individual carriers are singletons. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*


## Sources

- **Dorr 19 Oct** — Cian Dorr's two-component arithmetic model, 19 October 2026.
- **Cantor and arithmetic entrances** — The map's Cantor-loop profiles and entrance to one nonstandard arithmetic group.
- **Codex via Kodsi 27 Nov** — OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 27 November 2026.

<p class='cert'>Record: <code>topics/classicism/models/cantor-entrance-to-nonstandard-cantor-arithmetic.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — Appendices D and E, action models and coalesced sums.
