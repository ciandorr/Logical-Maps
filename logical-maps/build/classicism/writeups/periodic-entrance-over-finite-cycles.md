# A periodic entrance over shared finite cycles

<p class='cert'>Model — Source: Misc.; produced by OpenAI Codex (GPT-6), prompted by Daniel Kodsi; recorded by OpenAI Codex (GPT-6), prompted by Daniel Kodsi; checked by An independent OpenAI Codex (GPT-6) researcher checked the shared-domain variant, the regular orbit of the zero-residue selector and the represented analytical powers..</p>

## Package

- **□Grz.** Necessarily, every truth could be true and necessarily impossible if false.
- **□McKinsey.** Necessarily, whatever is necessarily possible is possibly necessary.
- **□Atoms are strong atoms.** Necessarily, at each relational type, every atom is a strong atom: it necessarily entails every entity of the type or its negation.
- **□Self-atoms are strong atoms.** Necessarily, at each relational type, every self-atom is a strong atom: it necessarily entails every entity of the type or its negation.
- **□Strong Atomicity (type t).** Necessarily, every possible proposition is entailed by a strong atom, one that is possible and necessarily entails every proposition or its negation.
- **□Strong Actuality.** Necessarily, there is a true strong atom: a true proposition that necessarily entails every proposition or its negation.
- **□Truths are ND-necessary.** Necessarily, every truth is ND-necessary. In C this is the identity $\Box_{\ne}=\lambda p\, .\,p$.
- **□Boolean Completeness.** Necessarily, every property of entities of a relational type has a greatest lower bound in that type.
- **□Rigid Comprehension.** Necessarily, every relation, including a proposition, is coextensive with a rigid one.
- **□Tame Rigidity.** Necessarily, every weakly rigid relation, including a proposition, is rigid.
- **□BF (type t).** Necessarily, if every proposition necessarily has a property, then necessarily every proposition has it.
- **□Transversal.** Necessarily, there is a property of properties that picks out exactly one property from each coextension class, that is, exactly one property coextensive with any given property.
- **□Axiom of Infinity (type e).** Necessarily, there are not finitely many individuals.
- **Second-Order Analytic Necessitism.** If there could be a real number structure, there is a rigid one, necessarily a real number structure, together with represented powers of every arity up to $n$: rigid properties of rigid relations among the structure's numbers and reals that necessarily represent every relation on them. One sentence for each type $\sigma$ and each $n\ge1$.
- **Arithmetic Necessitism.** Given that necessarily zero is not a successor and successor is injective on numbers, the numbers at $\sigma$ form a rigid property. One sentence for each type $\sigma$.
- **Necessity of Arithmetic.** Every arithmetical sentence is either necessarily true or necessarily false, given that possibly zero is not a successor and successor is injective on numbers, where the numbers are the finite cardinalities of properties of a type $\sigma$. One sentence for each type $\sigma$ and each arithmetical sentence at $\sigma$.
- **.3.** The axiom .3: of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.
- **□.3.** Necessarily, of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.
- **¬ Self-Atomicity.** At each relational type, every possible entity (one distinct from bottom) is entailed by a self-atom: a possible entity that necessarily, if instantiated, is an atom.
- **¬ Atomicity.** Every non-bottom entity of each relational type has an atom below it.
- **¬ Rigid Power.** If a relation is rigid, so is the property of being a rigid relation that entails it.
- **¬ Weakly Rigid Power.** If a relation is weakly rigid, so is the property of being a weakly rigid relation that entails it.
- **¬ Rigid Rigidity.** Being rigid is a rigid property of relations, including propositions.
- **¬ Weakly Rigid Weak Rigidity.** Being weakly rigid is a weakly rigid property of relations, including propositions.
- **¬ BF (relational types).** The Barcan Formula at every relational type, that is, at every type other than e.
- **¬ Transversal Choice.** Every equivalence relation, at any type including e, has a transversal, that is, a property with exactly one instance in each of its cells.
- **¬ Relational Choice.** Every serial binary relation has a functional subrelation.
- **¬ Mathematical Possibilism.** At each admitted carrier type, every complete Boolean algebra whose carrier contains no power-closed subcollection strictly larger than the inexact ordinal benchmark over individuals is relationally order-isomorphic to the propositions entailing some proposition.

## Definition

There are two objects $r$ and $s$, with an [[roots-and-entrances|entrance]] $h:r\to s$ and no [[loops-and-returns|returns]], and an additive copy of $\mathbb Z$ as [[loops-and-returns|loops]] at each; $hn=nh$, and all translates of the entrance are arrows. Both objects have the countable individual domain $\{*\}\sqcup\bigsqcup_{n\ge2}\mathbb Z/n\mathbb Z$, the integers rotating each cycle and fixing $*$; the entrance is the identity on individuals. At $s$ take the full classical hierarchy on its individuals, the integers acting on sets and relations by direct image. A relation of type $\bar\sigma t$ at $r$ is a pair $(R,Y)$ of a [[tagged-tuples|actual extension]] $R\subseteq D_{\bar\sigma}(r)$ and an extension $Y\subseteq D_{\bar\sigma}(s)$, its [[roots-and-entrances|whole value]] at $s$, each fixed by a finite-index subgroup of $\mathbb Z$; integers translate both extensions and $h$ projects to $Y$. Names denote the fixed individual and top relations. Evaluate at $r$.

*A member of the group Periodic integer entrances, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds □Grz, □McKinsey.

A proposition at $r$ is a pair $(R,Y)$ of truth values, which translation leaves alone, so it is constant on each of the two clusters of worlds: the loops $n$, which see each other and the entrances $n\circ h$, and those entrances, which see only each other. At $s$ there is one cluster and so only the two trivial propositions. Given $p$ true at $r$, the entrance $h$ witnesses Grz if $p$ holds at the entrances; otherwise the identity does, since every $\neg p$-world is then an entrance, after which only entrances come. At $h$, $\Box p$ or $\Box\neg p$ holds, so McKinsey holds. Both hold trivially at $s$, so both are necessary.

*Address: `periodic-entrance-over-finite-cycles#two-clusters-grz-mckinsey`. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Holds □Atoms are strong atoms, □Self-atoms are strong atoms, □Strong Atomicity (type t), □Strong Actuality, □Truths are ND-necessary, □Boolean Completeness, □Rigid Comprehension, □Tame Rigidity, □BF (type t), □Transversal. Fails Self-Atomicity, Atomicity, Rigid Power, Weakly Rigid Power, Rigid Rigidity, Weakly Rigid Weak Rigidity, BF (relational types), Transversal Choice, Relational Choice.

Both extensions have finite orbit. Every nonsingleton orbit splits under a smaller finite-index subgroup, so the atoms remain strong. The subset choosing the zero element of every terminal cycle has an infinite orbit. That orbit admits no self-atom, and the subset itself is a new rigid subproperty of the transported universal individual property. Families have periodic unions and exact image extensions give rigid comprehension.

*Write-up: [periodic-integer-entrance](periodic-integer-entrance.html). Address: `periodic-entrance-over-finite-cycles#periodic-extensions`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-27.*

### Holds □Axiom of Infinity (type e), Second-Order Analytic Necessitism, Arithmetic Necessitism, Necessity of Arithmetic. Fails Mathematical Possibilism.

Unions of whole cycles give continuum many distinct fixed labels, which pass up the relational types. Their source copies project to the corresponding labels and every relation on them has exact rigid extensions. These provide an ordinary continuum with all its represented powers. Both countable individual domains are infinite and their current Frege numbers are standard. The finite scalar algebra still omits a small finite Boolean algebra.

*Write-up: [periodic-integer-entrance](periodic-integer-entrance.html). Address: `periodic-entrance-over-finite-cycles#fixed-labels`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-27.*

### Holds .3.

Suppose $\Box p\land\neg q$ holds at an arrow $h$ and $\Box q\land\neg p$ at $h^{\prime}$. They are comparable; if $h^{\prime}=m\circ h$, then $\Box p$ at $h$ gives $p$ at $h^{\prime}$, and if $h=m\circ h^{\prime}$, then $\Box q$ at $h^{\prime}$ gives $q$ at $h$. Either way a contradiction, so the no-branching form of .3 holds. No fullness is needed.

*General argument `arguments/comparable-dot-three`. It requires that Any two arrows $h,h^{\prime}$ out of the evaluation object are comparable: $h^{\prime}=m\circ h$ or $h=m\circ h^{\prime}$ for some arrow $m$. Here: Out of $r$, $m=(m-n)\circ n$ for loops, and $k\circ h=(k\circ h\circ(-n))\circ n$ for an entrance and a loop; two entrances differ by a loop at $s$. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Holds □.3.

The argument comparable-dot-three at the identity of every reachable object gives .3 there, so .3 is necessary.

*General argument `arguments/comparable-necessary-dot-three`. It requires that At every object reachable from the evaluation point, any two arrows out of it are comparable, one a left multiple of the other. Here: Out of $r$ as in comparable-arrows; out of $s$ the arrows are the loops, a group. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*


## Sources

- **Codex via Kodsi, 27 Nov** — OpenAI Codex (GPT-6), prompted by Daniel Kodsi, the periodic action on finite cycles of unbounded orders, 27 November 2026.

<p class='cert'>Record: <code>topics/classicism/models/periodic-entrance-over-finite-cycles.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — Appendix D, action models.
