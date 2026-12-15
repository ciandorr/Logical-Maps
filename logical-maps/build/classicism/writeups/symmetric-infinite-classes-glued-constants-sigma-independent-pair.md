# Symmetric surjections of infinite classes with glued constants [Σ independent pair]

<p class='cert'>Model — Source: Misc.; produced by OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 26 November 2026; recorded by OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 26 November 2026; checked by OpenAI Codex (GPT-6), prompted by Daniel Kodsi, two independent reviews of the coextension counterexample, 26 November 2026.</p>

## Package

- **□5-necessities are ND-necessary.** Necessarily, whatever is 5-necessary is ND-necessary. In C this is the identity $\Box_5=\Box_{\ne}$.
- **□BF.** Necessarily, the Barcan Formula holds at every type. The predicate formulation closes the formula schema using lambda abstraction.
- **□Boolean Completeness.** Necessarily, every property of entities of a relational type has a greatest lower bound in that type.
- **□Tame Rigidity.** Necessarily, every weakly rigid relation, including a proposition, is rigid.
- **□Rigid Power.** Necessarily, if a relation is rigid, so is the property of being a rigid relation that entails it.
- **□Weakly Rigid Power.** Necessarily, if a relation is weakly rigid, so is the property of being a weakly rigid relation that entails it.
- **□Atomlessness.** Necessarily, every possible proposition has a possible proposition strictly below it.
- **□Axiom of Infinity (type e).** Necessarily, there are not finitely many individuals.
- **□Axiom of Infinity (type t).** Necessarily, there are not finitely many propositions.
- **Atomlessness.** Atomlessness in the displayed closed propositional formulation.
- **Axiom of Infinity (type e).** There are not finitely many individuals. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **Axiom of Infinity (type t).** There are not finitely many propositions. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **Arithmetic Necessitism.** Given that necessarily zero is not a successor and successor is injective on numbers, the numbers at $\sigma$ form a rigid property. One sentence for each type $\sigma$.
- **Analytic Necessitism.** If there could be a real number structure, there is a rigid one that is necessarily a real number structure: rigid numbers and reals, necessarily distinct, with rigid successor and membership. One sentence for each type $\sigma$.
- **Second-Order Analytic Necessitism.** If there could be a real number structure, there is a rigid one, necessarily a real number structure, together with represented powers of every arity up to $n$: rigid properties of rigid relations among the structure's numbers and reals that necessarily represent every relation on them. One sentence for each type $\sigma$ and each $n\ge1$.
- **Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **□Self-atoms are atoms.** Necessarily, at each relational type, every self-atom is an atom.
- **□Self-atoms are strong atoms.** Necessarily, at each relational type, every self-atom is a strong atom: it necessarily entails every entity of the type or its negation.
- **No Pure Contingency.** Each closed sentence of the pure language, if true, is necessary. This is a sentence schema, not a quantifier over propositions.
- **Necessity of Second-Order Analysis.** Every second-order analytical sentence is either true in every real number structure in every possible world or false in every real number structure in every possible world. One sentence for each type $\sigma$ and each second-order analytical sentence.
- **¬ McKinsey.** The McKinsey axiom: whatever is necessarily possible is possibly necessary.
- **¬ .2.** The Geach axiom, or .2: whatever is possibly necessary is necessarily possible.
- **¬ Truths are 5-necessary.** Every truth is 5-necessary: necessary under every S5 operator.
- **¬ Transversal.** There is a property of properties that picks out exactly one property from each coextension class, that is, exactly one property coextensive with any given property.
- **¬ Relational Choice.** Every serial binary relation has a functional subrelation.
- **¬ Intensional Choice.** If a property is necessarily instantiated, then some property entailing it is necessarily uniquely instantiated.
- **¬ Vicinity.** There is a true proposition that entails the possibility of each true proposition.
- **¬ Finite Rigidity.** Every rigid relation, including a proposition, is finite.
- **¬ Modal Freedom (signature Σ).** For pure formulas P and Q with free variables among the disjoint tuples x and y, and distinct constants c and d of matching types, if P is possible at c and Q is possible at d then P and Q are jointly possible there.
- **¬ No Contingency (signature Σ).** Each closed sentence of the language of the fixed signature Sigma, if true, is necessary. A sentence schema, standing to No Pure Contingency as Possibility Maximalism (signature Σ) stands to Possibility Maximalism (pure).
- **¬ Self-Atomicity (type t).** Every possible proposition is entailed by a self-atom: a possible proposition that necessarily, if true, is an atom, that is, one that entails that it is the actual world.

## Definition

There is one object. Fix an infinite cardinal $\kappa\ge|\Sigma|$, a set $U$ of size $\kappa^+$, the monoid $S$ of surjections $U\to U$, a monoid $K$ and a group $G$ of permutations of $U$, the last two given below. The arrows are the pairs $(k,s)$ with $k\in K$ and $s\in S$, composed by $(k,s)(k',s'):=(kk',s\circ s')$; the evaluation point is $1:=(1_K,\mathrm{id})$, and the symmetry group is $\{1_K\}\times G$. A relational domain consists of the profiles $F$, assigning to each arrow a set of argument tuples, that are pinned down by a set $N\subseteq U$ of size at most $\kappa$ ($F_{(k,s)}$ depends only on $k$ and $s|_N$) and symmetric ($F_{(k,\pi s)}=\pi\cdot F_{(k,s)}$ for every $\pi\in G$). Transport is $(h\cdot F)_j:=F_{jh}$. This is a symmetric ideally-full model whose points are the members of $U$, moved by the surjections, and the elements of $K$, moved by left multiplication (so that every arrow is pinned down by $1_K$ as far as its $K$-coordinate goes), the pinning sets being those with at most $\kappa$ members of $U$.

$K$ is the free monoid $W$ of finite words on an alphabet of size $\kappa$, with empty word $\varepsilon$; $U$ is partitioned into $\kappa^+$ classes, each of size $\kappa^+$, and $G$ is the group of automorphisms of the partition, the permutations that map classes onto classes.

Individuals, fixed for this record: the individuals at each object are the base the construction describes, and the arrows act on them as on the base.

Interpretation of Σ, fixed for this record: Σ is two propositional constants $c, d$ denoting the propositions $p, q$ given for this record under the condition independent-pair.

[[symmetric-surjections-free-words-glued]] with individuals $U$, its symmetries cut down to the automorphisms of the class partition of Dorr's rich individual structure, as in [[symmetric-infinite-classes]].

*A member of the group Symmetric ideally-full models, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Fails McKinsey, .2.

A proposition may depend on the word $k$ of an arrow $(k,s)$ outright, since the symmetries leave it fixed. Let $p$ be the arrows whose word ends in a given letter $x$; worlds after $(x,s)$ all have words ending in $x$, those after $(y,s)$, $y\ne x$ another letter, none, so $\Diamond\Box p\land\Diamond\Box\neg p$ and .2 fails. Let $q$ be the arrows whose word has even length; every world sees words of both parities, so McKinsey fails.

*Address: `symmetric-infinite-classes-glued-constants-sigma-independent-pair#visible-words`. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-09.*

### Holds □5-necessities are ND-necessary. Fails Truths are 5-necessary.

Quantifying over the entire subgroup of permutation units gives an admitted S5 operator. The guard requiring a live injective restriction to the pin, the empty word and, when present, a sufficiently high tag ensures agreement on the pin with a permutation. This makes every 5-necessity ND-necessary. An invertible change of the class pattern of two outputs refutes 5-necessity of their original pattern.

*Write-up: [partial-embeddings-of-infinite-classes](partial-embeddings-of-infinite-classes.html). Address: `symmetric-infinite-classes-glued-constants-sigma-independent-pair#modal-comparison-on-permutation-units`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-27.*

### Fails Transversal.

A classifier with pin $P$ would uniquely select a property $Y$ with actual extension a class $C$ disjoint from $P$. Every automorphism fixing $P$ and preserving $C$ fixes $Y$. Use within-class transpositions to move a pin $T$ of $Y$ off itself outside $P$. The two pins intersect in another pin, since compatible small partial maps combine and extend to surjections. Thus $P$ pins $Y$, while a class swap fixing $P$ moves $C$.

*Write-up: [symmetric-infinite-classes-glued-constants](symmetric-infinite-classes-glued-constants.html). Address: `symmetric-infinite-classes-glued-constants-sigma-independent-pair#transversal`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 26 November 2026.*

### Holds □BF.

Each surjection lifts every target pin by distinct preimages. Word transport is onto by extending any profile on its suffix and using empty extensions elsewhere.

*Write-up: [symmetric-infinite-classes-glued-constants](symmetric-infinite-classes-glued-constants.html). Address: `symmetric-infinite-classes-glued-constants-sigma-independent-pair#ordinary-barcan`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 26 November 2026.*

### Holds □Boolean Completeness.

The union of family members over arrows of the same word agreeing on the family pin is its join. To compare with any upper bound, within-class permutations fixing the family pin move a member's remaining pin off the upper bound's pin.

*Write-up: [symmetric-infinite-classes-glued-constants](symmetric-infinite-classes-glued-constants.html). Address: `symmetric-infinite-classes-glued-constants-sigma-independent-pair#boolean-completeness-within-classes`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 26 November 2026.*

### Holds □Tame Rigidity, □Rigid Power, □Weakly Rigid Power.

The exact-image and power lifting arguments of symmetric-surjection-products §§6–7 use arbitrary surjections as arrows. Their union-of-images hulls are symmetric for the class-automorphism group. Every weakly rigid relation is its direct-image profile and every future rigid subrelation can be lifted at an arrow agreeing on the tester's pin.

*Write-up: [symmetric-infinite-classes-glued-constants](symmetric-infinite-classes-glued-constants.html). Address: `symmetric-infinite-classes-glued-constants-sigma-independent-pair#rigid-powers`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 26 November 2026.*

### Holds □Atomlessness, □Axiom of Infinity (type e), □Axiom of Infinity (type t).

Split any nonempty support cylinder by whether two fresh individuals are identified. The invariant empty-pinned predicate of standard numerals bounds all internal numbers. Both individual and proposition domains are infinite.

*Write-up: [symmetric-infinite-classes-glued-constants](symmetric-infinite-classes-glued-constants.html). Address: `symmetric-infinite-classes-glued-constants-sigma-independent-pair#atomless-infinite`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 26 November 2026.*

### Fails Relational Choice, Intensional Choice.

A within-class transposition away from a selector's pin exchanges the two possible answers on a two-member individual property. For Intensional Choice, a surjection collapsing the pin and a parameter $a$ to one point leaves no invariant singleton subrow of the transported property of differing from $a$.

*Write-up: [symmetric-infinite-classes-glued-constants](symmetric-infinite-classes-glued-constants.html). Address: `symmetric-infinite-classes-glued-constants-sigma-independent-pair#choices`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 26 November 2026.*

### Holds Atomlessness.

For distinct $a,b\in U$ let $q_{a,b}$ be the proposition that the arrow's surjection keeps $a$ and $b$ apart: symmetric, pinned down by $\{a,b\}$. Given $p\ne\bot$ pinned down by $N$, a member $(k,s)$ of $p$ and $a,b\notin N$, the restriction $s|_N$ extends to surjections that separate and that identify $a$ and $b$; so $p\land q_{a,b}$ and $p\land\neg q_{a,b}$ are both nonzero.

*Write-up: [symmetric-surjection-products](symmetric-surjection-products.html). From the group *Symmetric ideally-full models*, shared argument `symmetric-ideally-full#kappa-atomlessness`. By GPT-6 Astra (OpenAI), prompted by Daniel Kodsi, 22 October 2026; checked and recorded by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-28.*

### Fails Vicinity.

Let $p$ be true, pinned down by $N$, and $a,b\notin N$. A surjection $s$ fixing $N$ and identifying $a$ and $b$ gives an arrow $(1_K,s)$ at which $p$ holds, while the true $q_{a,b}$ is impossible there, as composition on the left keeps the collapse. So no truth entails the possibility of every truth.

*Write-up: [symmetric-surjection-products](symmetric-surjection-products.html). From the group *Symmetric ideally-full models*, shared argument `symmetric-ideally-full#kappa-vicinity`. By GPT-6 Astra (OpenAI), prompted by Daniel Kodsi, 22 October 2026; checked and recorded by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-28.*

### Fails Relational Choice.

At input type $tt$ and output type $t$. Let $U$ relate a property of propositions with exactly two actual instances to each of them, and any other to every proposition: a closed term, serial. A functional subrelation $R$, pinned down by $N$, has an actual extension invariant under every symmetry fixing $N$. For distinct $a,b,c\notin N$, with $a$ and $b$ in one class when the symmetries preserve classes, the property $A$ whose instances are the transports of $q_{c,a}$ and $q_{c,b}$ is in the domain, and the transposition of $a$ and $b$ fixes $N$ and $A$ and exchanges $q_{c,a}$ and $q_{c,b}$; so $R$ relates $A$ to both.

*Write-up: [symmetric-surjection-products](symmetric-surjection-products.html). From the group *Symmetric ideally-full models*, shared argument `symmetric-ideally-full#kappa-relational-choice`. By GPT-6 Astra (OpenAI), prompted by Daniel Kodsi, 22 October 2026; checked and recorded by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-28.*

### Holds □Boolean Completeness.

At every relational type, by the hull argument of Dorr's Theorem 36 with pinning sets of size at most $\kappa$. For $A$ pinned down by $N$ with actual instances $E$, let $J$ hold at $(k,s)$ of everything some $a\in E$ holds of at some $(k,t)$ with $t|_N=s|_N$: pinned down by $N$, symmetric, an upper bound. If $Z$, pinned down by $T$, bounds $E$ and $\bar b\in a_{(k,t)}$, take a symmetry $\pi$ fixing $N$ (within the classes, which are larger than $T$, when the symmetries preserve classes) and moving $a$'s pinning set off $T$ outside $N$, so that $\pi\cdot a\in E$, and a surjection $r$ agreeing with $s$ on $T$ with $r\pi=t$ on $a$'s pinning set; then $\bar b\in(\pi\cdot a)_{(k,r)}\subseteq Z_{(k,r)}=Z_{(k,s)}$. So $J$ is the least upper bound. The schema is closed and pure.

*Write-up: [symmetric-surjection-products](symmetric-surjection-products.html). From the group *Symmetric ideally-full models*, shared argument `symmetric-ideally-full#kappa-boolean-completeness`. By GPT-6 Astra (OpenAI), prompted by Daniel Kodsi, 22 October 2026; checked and recorded by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-28.*

### Holds □Tame Rigidity.

A weakly rigid $Y$ pinned down by $N$, with actual extension $E$, is the profile $h\mapsto h\cdot E$, by the argument of tame-rigidity-factorizable with pinning sets of size at most $\kappa$: given $\bar b=(k,t)\cdot\bar a$ with $\bar a\in E$ and $t|_N=s|_N$, a surjection $u$ fixing $N$ with $su=t$ on the pinning set of $\bar a$ gives $u\cdot\bar a\in E$ and $\bar b=(k,s)\cdot(u\cdot\bar a)$. Such profiles, and their transports, are rigid.

*Write-up: [symmetric-surjection-products](symmetric-surjection-products.html). From the group *Symmetric ideally-full models*, shared argument `symmetric-ideally-full#kappa-tame-rigidity`. By GPT-6 Astra (OpenAI), prompted by Daniel Kodsi, 22 October 2026; checked and recorded by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-28.*

### Holds □Weakly Rigid Power.

As rigid-power-surjections, with pinning sets of size at most $\kappa$ and the monoid coordinate held fixed. If $X\le h\cdot F$ is rigid at $h=(k,s)$, let $j_0$ agree with $s$ on a set $N$ pinning down $F$ and the test $Z$, and map the rest of $U$ bijectively onto the rest; then $j:=(k,j_0)$ has $j\cdot F=h\cdot F$, and the instances of $F$ that $j$ sends into $X$ form a set closed under the surjections fixing a set of size at most $\kappa$, whose exact image $Y$ is rigid, below $F$, with $j\cdot Y=X$. So the power property of $F$ is weakly inextensible, and rigid by Tame Rigidity.

*Write-up: [symmetric-surjection-products](symmetric-surjection-products.html). From the group *Symmetric ideally-full models*, shared argument `symmetric-ideally-full#kappa-rigid-power`. By GPT-6 Astra (OpenAI), prompted by Daniel Kodsi, 22 October 2026; checked and recorded by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-28.*

### Holds Axiom of Infinity (type e).

The numerals are closed pure terms, fixed by every arrow, so the constant profile with the numerals as instances is symmetric and pinned down by $\varnothing$; hence the finite cardinalities are the standard ones, each holding of exactly the properties with that many actual instances. The universal property of individuals has $\kappa^+$ instances.

*Write-up: [symmetric-surjection-products](symmetric-surjection-products.html). From the group *Symmetric ideally-full models*, shared argument `symmetric-ideally-full#kappa-axiom-of-infinity-e`. It requires that The individuals are the members of the set $U$ on which the surjections act, and every arrow acts on them by its surjection. Here: The individuals are the members of $U$, moved by the surjections. By GPT-6 Astra (OpenAI), prompted by Daniel Kodsi, 22 October 2026; checked and recorded by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-28.*

### Holds Axiom of Infinity (type t).

As kappa-axiom-of-infinity-e, the propositions $q_{a,b}$ being infinitely many.

*Write-up: [symmetric-surjection-products](symmetric-surjection-products.html). From the group *Symmetric ideally-full models*, shared argument `symmetric-ideally-full#kappa-axiom-of-infinity-t`. By GPT-6 Astra (OpenAI), prompted by Daniel Kodsi, 22 October 2026; checked and recorded by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-28.*

### Fails Intensional Choice.

At type $t$, as intensional-choice-collapse. Fix $c\in U$, write $q_{x,y}$ for the set of arrows whose surjection keeps $x$ and $y$ apart, and let $F$ hold at $(k,s)$ of the $q_{s(c),y}$ with $y\ne s(c)$: pinned down by $\{c\}$, symmetric, and necessarily instantiated. Let $G\le F$ be necessarily uniquely instantiated, pinned down by $N\ni c$, and $h=(1_K,s)$ with $s$ sending $N$ to a single point $p$. Then $G_h=\{q_{p,y}\}$ with $y\ne p$. A symmetry $\pi$ fixing $p$ (one within the class of $y$, when the symmetries preserve classes) has $\pi h$ agreeing with $h$ on $N$, so $G_{\pi h}=G_h$ by pinning, while symmetry gives $G_{\pi h}=\{q_{p,\pi y}\}$; but some such $\pi$ moves $y$.

*Write-up: [symmetric-surjection-products](symmetric-surjection-products.html). From the group *Symmetric ideally-full models*, shared argument `symmetric-ideally-full#kappa-intensional-choice`. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-28.*

### Holds Arithmetic Necessitism.

As arithmetic-necessitism-finitely-pinned: the profile whose value at every arrow is the set of numerals at $\sigma$ is pinned down by $\varnothing$ and symmetric, numerals being closed terms fixed by every arrow; so the numbers are the numerals, rigid and, given the Infinity axiom, necessarily distinct.

*Write-up: [symmetric-surjection-products](symmetric-surjection-products.html). From the group *Symmetric ideally-full models*, shared argument `symmetric-ideally-full#kappa-arithmetic-necessitism`. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-28.*

### Fails Analytic Necessitism.

*Withdrawn 2026-10-29 by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, after a trawl subagent's report: The step from the equality of transports to membership in the carrier by inextensibility does not follow: inextensibility bounds a rigid carrier from above, by the transports of its actual instances, and puts nothing new into its actual extension.*

As analytic-necessitism-exact-collapses-symmetric, at type $tt$, with the arrows $(1_K,s)$. For finite $N\subseteq U$ the arrows whose surjection is constant on $N$ form a symmetric proposition pinned down by $N$, and the orbits of these under the permutations, one for each size of $N$, give continuum many invariant sets of propositions, the values of constant intensions fixed by every arrow, which carry a real number structure. None is rigid: for $(1_K,s)$ with $s(a)=s(b)$, toggling $\top$ in an entity $x$ of type $tt$ at the arrows that keep $a$ and $b$ apart gives a distinct entity $y$ with the same transport along $(1_K,s)$, so persistence, inextensibility and necessary distinctness of a carrier conflict.

*Write-up: [symmetric-surjection-products](symmetric-surjection-products.html). From the group *Symmetric ideally-full models*, shared argument `symmetric-ideally-full#kappa-analytic-necessitism`. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-28.*

### Holds Analytic Necessitism, Second-Order Analytic Necessitism.

At type $tt$. For finite $N\subseteq U$ the arrows whose surjection is constant on $N$ form a symmetric proposition, and its orbit under the permutations depends only on $|N|$; for $A\subseteq\mathbb N$ the union $S_A$ of the orbits for sizes in $A$ is invariant under the permutations, so the constant intension $Y_A$ with value $S_A$ is symmetric, pinned down by $\varnothing$, in the domain, and fixed by every arrow, and distinct sets $A$ give distinct $Y_A$. Every set of tuples of the $Y_A$, and every set of such constant relations, is likewise invariant, so the value of a constant intension in the domain. With one object and all parameters fixed, a real number structure on the $Y_A$ by constant relations is one at every world, rigid with necessarily distinct instances, and the constant intensions of the sets of its constant relations are represented powers. So Analytic Necessitism and its second-order form hold.

*Write-up: [symmetric-surjection-products](symmetric-surjection-products.html). From the group *Symmetric ideally-full models*, shared argument `symmetric-ideally-full#kappa-analytic-necessitism-fixed-orbits`. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-29.*

### Holds Analytic Necessitism.

*Withdrawn 2026-12-12 by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, after the report of a subagent (M6): Analytic Necessitism and its second-order form are schemas, one sentence for each type $\sigma$, and hold only if every instance does. The argument builds a rigid real number structure at the type $\tau$ of the condition alone, so it proves only that instance. The instances at other types are not settled by it, and at the base types they can fail: in a one-object model the only propositions fixed by every arrow are $\bot$ and $\top$, so constant intensions cannot carry a rigid continuum at type $t$, and where arrows collapse individuals none is possible at type $e$ (as in the graded-maps models, whose own argument refutes the instance at $e$ and so conflicted with this one). The construction is kept: it still gives the instance at its type, and with it, by categoricity across types ([[real-structures-isomorphic]]), the necessity of every (second-order) analytical sentence at every type, which other arguments already record.*

Let $v$ be the evaluation object and $\tau$ and the $Y_A$ as in the condition: codomain-only intensions in the domain, continuum many and pairwise distinct at every reachable object, whose transport along an arrow into an object is the like intension there; and for any set $T$ of tuples of them the codomain- only intension with value $T$ at an object is in the domain. Carry the natural numbers and the sets of natural numbers onto the $Y_A$ at $v$ and take as numbers, successor, reals and membership the codomain-only intensions with the corresponding values at each object. Along every arrow the structure goes to an isomorphic one at the target, which is a real number structure there, every set of its numbers being the set of members of one of its reals. So the structure is rigid, with necessarily distinct numbers and reals, and necessarily a real number structure: the consequent of Analytic Necessitism holds, and so does the principle. (The withdrawn analytic- necessitism-exact-collapses-symmetric built such a structure for its antecedent.)

*General argument `arguments/analytic-necessitism-full-continuum`. It requires that At every object $v$ reachable from the evaluation point, either every type has finitely many entities at $v$, or there is a set $D$ of continuum many entities of one type at $v$ such that, for each $k\ge1$, every set of $k$-tuples from $D$ is the extension at $v$ of an entity in the domain there. Here: At a reachable object $v$, let $\tau$ be a type with infinitely many orbits there, and for a set $A$ of them let $Y_A$ be the intension of type $\tau t$ whose value at an arrow into $v$ is the union of the orbits in $A$ and at other arrows is empty: symmetric, the values being invariant, and pinned down by $\emptyset$, so in the domain; its transport along any arrow depends only on the arrow's codomain. The $Y_A$ are continuum many and pairwise distinct at $v$. For a set $T$ of $k$-tuples of them, the intension whose value at an arrow $h$ is the set of transports along $h$ of the tuples in $T$ depends only on $h$'s codomain, is symmetric, each such transport being fixed by the target's symmetries, and is pinned down by $\emptyset$; its extension at $v$ is $T$. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, auditing the withdrawn arguments for the failure of Analytic Necessitism, 2026-10-29.*

*Revised 2026-11-26 by Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell:* Reworded for real number structures as numbers and reals with a membership relation (Background, Analysis), in place of complete ordered fields. The verdict is unchanged.

### Fails Finite Rigidity.

The argument [[finite-rigidity-pinned-size-classes]] with propositions in place of individuals, which needs only infinitely many propositions and so applies with a single individual. Call an intension *codomain-constant* if its value at an arrow depends only on the arrow's codomain; transport keeps an entity codomain-constant with the same values, and a codomain-constant entity whose values are closed under the symmetries is in the domain. Let $V$ be the evaluation object. Transport by a symmetry $g$ of $V$ is a bijection of each domain at $V$, $g^{-1}$ undoing it. For a set $S$ of $n$ propositions at $V$, the disjunction $D_S$ of their haecceities has extension $S$ at $1_V$, identity being literal there; its transport by $g$ has extension $(D_S)_g$, which is the image of $S$ under transport by $g$ (a symmetric entity has $Y_{g}=g\cdot Y_{1}$), again of size $n$. So the $D_S$ with $|S|=n$, for different $n$, lie in different orbits of $G_V$ on entities of type $tt$, and since there are infinitely many propositions there are such $S$ of every finite size. For a set $A$ of positive integers let $Y_A$ be the codomain-constant intension of type $(tt)t$ whose value at an arrow into $V$ is the union of the $G_V$-orbits of the $D_S$ with $|S|\in A$, and $\varnothing$ at arrows into other objects: its values are closed under the symmetries, so it is in the domain, and the $Y_A$ are pairwise distinct. Let $C$ be the codomain-constant intension of type $((tt)t)t$ whose value at each arrow into $U$ is the set of codomain-constant entities of type $(tt)t$ in the domain at $U$; each of these is fixed by every transport, so $C$'s values are closed under the symmetries and $C$ is in the domain. $C$ is persistent, since transport keeps entities codomain-constant. It is inextensible: at a world $k$, every member $B$ of $C$ at a later world $mk$ is $(mk)\cdot Y$ for the codomain-constant $Y$ at $V$ with $B$'s values at the codomains reachable from $mk$'s codomain and $\varnothing$ elsewhere (in the domain, as $B$'s values are closed under the symmetries), and $k\cdot Y$ is a member of $C$ at $k$; so a tester necessarily true at $k$ of the members of $C$ there is true at $mk$ of $B$. So $C$ is rigid, with the infinitely many members $Y_A$ at $V$. It is not [[finite-relations|finite]] in the model: the codomain-constant intension true at each arrow of the cardinalities that hold, at the identity of its codomain, only of relations with finite extension there has values closed under the symmetries (transport by a symmetry carries a symmetric relation's extension at the identity bijectively onto that of its transport) and so is in the domain; it holds of $\mathbf 0$ and, identity being literal at $1_V$, is closed under successor there, so a finite cardinality holding of $C$ would give $C$ a finite extension. So Finite Rigidity fails at type $((tt)t)t$. No choice is used. In a model without symmetries this is [[finite-rigidity-codomain-constants-propositions]] one type higher; the point of the argument is that a symmetry requirement does not block it, since the symmetries preserve the sizes of finite extensions.

*General argument `arguments/finite-rigidity-invariant-proposition-classes`. It requires that Write $G_U$ for the symmetry group of an object $U$ (its identity alone in a model without symmetries), a group of arrows $U\to U$ acting on the domains at $U$ by transport. At every object reachable from the evaluation point the domain of each relational type holds every intension whose value at an arrow depends only on the arrow's codomain $U$ and is a set of tuples of entities at $U$ closed under transport by $G_U$; and identity at every type is literal at the identity arrow of the evaluation object. Here: Every pinning ideal contains $\varnothing$, and an intension whose value at an arrow depends only on the arrow's codomain is pinned down by $\varnothing$; if its value at each arrow into $U$ is closed under transport by $G_U$ it is symmetric, so it is in the domain at every object. The haecceity $j\mapsto\{j\cdot x\}$ of an entity of any type is symmetric and pinned down by the set pinning $x$, and two entities are identical at an identity arrow only if equal, so identity is literal there. It requires that There are infinitely many propositions at the evaluation world. Here: The propositions $q_{a,b}$ of the shared argument kappa-atomlessness are pairwise distinct for distinct pairs. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 12 December 2026.*

### Holds Independence (signature Σ). Fails Modal Freedom (signature Σ), No Contingency (signature Σ).

Let $c,d$ denote $p,q$. A closed pure term denotes, relative to an arrow $h$, an entity depending only on $h$'s target (Classicism, §3.5, p. 58), and its denotation relative to $h$ is the transport along $h$ of its denotation at the evaluation point. So for a closed pure term $A$ and arrows $k,k'$ out of the evaluation object with a common target, $k\cdot A=k'\cdot A$; and transport commutes with application, $k\cdot(A\,x)=(k\cdot A)(k\cdot x)$. Hence two such arrows that agree on $x$ agree on $A$ and on $A\,x$. By (2), $k\cdot q\ne k'\cdot q$ while $k$ and $k'$ agree on $p$, so $q\ne A$ and $q\ne A\,p$ for every closed pure $A$; by (3), likewise $p\ne A$ and $p\ne A\,q$. With $\Sigma=\{c,d\}$ these are all the instances of Independence (signature Σ) ($n\le1$, the constants being distinct), so it holds. Modal Freedom (signature Σ) fails at $P(x):=x$, $Q(y):=y$: $\Diamond c$ and $\Diamond d$ hold since $p$ and $q$ are nonempty, and $\Diamond(c\land d)$ fails since $p\cap q=\varnothing$. No Contingency (signature Σ) fails: if $p$ is true, $c$ is true and not necessary, since $q$ is nonempty and disjoint from $p$; if $p$ is false, $\neg c$ is true and not necessary, since $p$ is nonempty.

*General argument `arguments/independent-pair`. It requires that There are propositions $p,q$ in the domain at the evaluation object such that (1) each is possible (nonempty) and they are jointly impossible ($p\cap q=\varnothing$ as sets of arrows); (2) some arrows $k,k'$ out of the evaluation object with a common target have $k\cdot p=k'\cdot p$ but $k\cdot q\ne k'\cdot q$; and (3) some arrows $l,l'$ out of the evaluation object with a common target have $l\cdot q=l'\cdot q$ but $l\cdot p\ne l'\cdot p$. Here $k\cdot p$ is transport, the proposition $\{j:j\circ k\in p\}$ at the target. Here: For distinct letters $x,y,z$, let $p$ and $q$ be the propositions that the word coordinate $k$ of an arrow $(k,s)$ ends in $x$, resp. $y$: disjoint, nonempty, symmetric (the symmetries move only $s$), pinned down by $\varnothing$, and depending on that coordinate alone. A composite $j\circ k$ ends in the last letter of $k$'s word when that is nonempty, so along an arrow whose word is the one letter $u$ (other coordinates trivial) a proposition of this kind goes to everything if it asks for $u$ and to $\varnothing$ otherwise. So $k,k'$ with words $y,z$ agree on $p$ ($\varnothing$) and differ on $q$, and $l,l'$ with words $x,z$ agree on $q$ and differ on $p$. Take the surjection coordinates to be the identity. It requires that Σ consists of exactly two propositional constants $c,d$ (type $t$), denoting propositions $p,q$ that meet the conditions of independent-pair. Here: This is the interpretation. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-02.*

### Holds □Axiom of Infinity (type e).

In an action model a closed sentence holds at an arrow out of the evaluation object exactly when it holds at the identity arrow of the arrow's target, closed terms denoting entities that every arrow carries to the corresponding denotations at its target (in a one-world or Kripke-style model, the reachable objects are the worlds the evaluation point sees); so it suffices that the Axiom of Infinity at type $e$ holds at the identity arrow of every reachable object $v$. Fix such a $v$, and let $\Phi$ be the entity of type $(et)t$ in the domain at $v$ that holds there of exactly the properties with finite extension. The domain is closed under the operations defined by closed terms, so it contains $W:=\lambda Y^{(et)t}\, .\,\forall X^{et}\, .\,YX\to\Phi X$, which holds at $1_v$ of exactly the cardinalities holding there only of properties with finite extension. $W$ holds of $\mathbf 0_e$, which holds only of properties with empty extension. It passes from $Y$ to $\operatorname{Suc}_e Y$: if $\operatorname{Suc}_e Y$ holds of $X$, then $Xy$ and $Y(\lambda u\, .\,Xu\land u\ne y)$ for some $y$, and since identity at $e$ is literal at $1_v$ the extension of $\lambda u\, .\,Xu\land u\ne y$ is that of $X$ less $y$, which is finite as $W$ holds of $Y$; so $X$ has finite extension. Hence every $Z$ that is a finite cardinality at $1_v$ falls under $W$, and does not hold of $\lambda u\, .\,\top$, whose extension, all the individuals at $v$, is infinite. The step from the domain's entity $\Phi$ is what rules out a nonstandard finite cardinality: without it the impredicative ancestral ranges only over the domain's properties of cardinalities, which need not include one that excludes the universal property. No choice is used: "finite" means in bijection with a natural number, and an infinite set need not be Dedekind infinite.

*General argument `arguments/necessary-axiom-of-infinity-individuals`. It requires that At every object $v$ reachable from the evaluation point, and for $\sigma=e$ and $\sigma=t$: identity at type $\sigma$ is literal at the identity arrow of $v$, and some entity of type $(\sigma t)t$ in the domain at $v$ holds, at the identity arrow of $v$, of exactly those entities of type $\sigma t$ in the domain there whose extension at that arrow is finite. Extensional fullness at every object gives this, and so does codomain-intensions, the intension with value $S_U$ at every arrow into $U$ being in the domain for any sets $S_U$. Here: The evaluation object is the only object. The profile with constant value the set of entities of type $\sigma t$ whose extension at $1$ is finite is pinned down by $\varnothing$ and symmetric, since a permutation $\pi$ of $U$ preserves finiteness of extensions; the haecceity $j\mapsto\{j\cdot x\}$ of an entity is pinned down by the set pinning $x$ and symmetric, so identity is literal. It requires that There are infinitely many individuals at every object reachable from the evaluation point. Here: The evaluation object is the only object. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-31.*

### Holds □Self-atoms are atoms, □Self-atoms are strong atoms. Fails Self-Atomicity (type t).

A self-atom of any relational type at an object $W$ is instantiated at some arrow $k$ out of $W$, and its transport along $k$ is an atom at $k$’s target instantiated at the identity there. The existential projection of an atom $I$ of a relational type, the proposition $\exists\bar x\, .\,I\bar x$, is an atom of type $t$: it is in the domain, it is not bottom, and for any proposition $p$ the entity $I\land\lambda\bar x\, .\,p$ lies below the atom $I$, so is $I$ or bottom, which puts $p$ above the projection or disjoint from it. So the projection is a true atom at $k$’s target, which the condition excludes. Hence no reachable object has a self-atom, and Self-atoms are atoms and Self-atoms are strong atoms hold vacuously at every type and every reachable object, while Self-Atomicity (type t) fails at the evaluation point, the top proposition having no self-atom below it.

*General argument `arguments/no-actuality-no-self-atoms`. It requires that Actuality fails at the identity of every object reachable from the evaluation point: no atom of the domain of propositions there contains that identity. In a one-object model this is the failure of Actuality at the evaluation point, Actuality being a closed sentence. Here: One object, so Actuality, a closed pure sentence, holds at every world iff at the identity, where it fails (recorded in this frame's verdicts). By Claude Fable 5.1 (Anthropic), prompted by Cian Dorr, 25 October 2026.*

### Holds No Pure Contingency.

Closed pure terms denote entities fixed by every arrow (§3.5, p. 58). With a single object, a proposition fixed by every arrow contains every arrow if it contains the identity and no arrow otherwise, so a true closed pure sentence is necessary: the source's one-object No Pure Contingency observation (p. 79), applied to each closed instance.

*Source: Classicism, §3.5, p. 58; p. 79. General argument `arguments/no-pure-contingency-one-object`. It requires that The model is an action model (Classicism, Appendix D), or an intensional action model in the sense of Dorr's draft (Boolean Completeness does not imply Rigid Comprehension), with a single object. Here: One object, with the semantics of Dorr's intensional action models: a formula holds at an arrow iff it holds at $1$ with its parameters transported. By Andrew Bacon and Cian Dorr, 2026-09-17.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic, for every one-object action model; the reason the source's observation holds is spelled out in place of "Boxed positive flags use the source’s explicit one-object No Pure Contingency observation, applied separately to each closed instance."

### Holds Necessity of Second-Order Analysis.

Let $v$ be reachable from the evaluation point. If every type is finite at $v$ there is no real number structure there, a real number structure having the infinitely many distinct numbers $0$, its successor, and so on. Otherwise let $D$ be as in the condition. Carry the natural numbers and the sets of natural numbers into $D$ by an injection: the numbers, zero, successor, reals and membership are sets of tuples from $D$, so extensions at $v$ of entities there, which form a real number structure $\mathfrak R^*$ at $v$, its fullness and the leastness of its numbers being tested against properties whose extensions among its numbers are all the sets of them. Its second-order quantifiers, applied to tuples from $D$, range over all relations on $D$, so for each second-order analytical sentence $A$, $A(\mathfrak R^*)$ holds at $v$ iff $A$ is true of the natural numbers with all their sets under full semantics. Any real number structure $\mathfrak R$ at $v$, of any type, is isomorphic to $\mathfrak R^*$ by relations in the domain there (Background, [[real-structures-isomorphic]], a theorem of C), and $A(\mathfrak R)\leftrightarrow A(\mathfrak R^*)$ is a theorem of C given such an isomorphism, relations on the one structure being carried to the other by comprehension. So at every reachable object every real number structure satisfies exactly the second-order analytical sentences true of the natural numbers with all their sets, and each instance $\Box\forall\mathfrak R\,.\,\operatorname{Real}_\sigma(\mathfrak R) \to A(\mathfrak R)$ or $\Box\forall\mathfrak R\,.\,\operatorname{Real}_\sigma(\mathfrak R)\to\neg A(\mathfrak R)$ of the Necessity of Second-Order Analysis holds, with the Necessity of Analysis and the Non-contingency of the Continuum Hypothesis. The choice of the injection needs no choice principle, $D$ having the cardinality of the continuum.

*General argument `arguments/second-order-analysis-full-continuum`. It requires that At every object $v$ reachable from the evaluation point, either every type has finitely many entities at $v$, or there is a set $D$ of continuum many entities of one type at $v$ such that, for each $k\ge1$, every set of $k$-tuples from $D$ is the extension at $v$ of an entity in the domain there. Here: At a reachable object $v$, let $\tau$ be a type with infinitely many orbits there, and for a set $A$ of them let $Y_A$ be the intension of type $\tau t$ whose value at an arrow into $v$ is the union of the orbits in $A$ and at other arrows is empty: symmetric, the values being invariant, and pinned down by $\emptyset$, so in the domain; its transport along any arrow depends only on the arrow's codomain. The $Y_A$ are continuum many and pairwise distinct at $v$. For a set $T$ of $k$-tuples of them, the intension whose value at an arrow $h$ is the set of transports along $h$ of the tuples in $T$ depends only on $h$'s codomain, is symmetric, each such transport being fixed by the target's symmetries, and is pinned down by $\emptyset$; its extension at $v$ is $T$. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-25.*

*Revised 2026-11-26 by Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell:* Reworded for real number structures as numbers and reals with a membership relation (Background, Analysis), in place of complete ordered fields. The verdict is unchanged.


## Notes

The type-e failure concerns representatives for coextension classes of properties. The model accommodates an arbitrary set-sized signature, including individual names.

## Sources

- **Dorr 27 Sep** — Cian Dorr's rich individual structure construction, 27 September 2026; the equivalence classes selected by Claude Opus 5.5 (Anthropic) in the symmetric-infinite-classes model.
- **Symmetric surjection products** — GPT-6 Astra (OpenAI), symmetric surjection products with free-word gluing, 22 October 2026; independently checked and written up for the map by Claude Opus 5.5 (Anthropic).
- **Codex via Kodsi, 26 Nov** — OpenAI Codex (GPT-6), prompted by Daniel Kodsi, combined the constructions and supplied the two-pin argument for infinite supports on 26 November 2026.

<p class='cert'>Record: <code>topics/classicism/models/symmetric-infinite-classes-glued-constants.yaml</code></p>

## Paper references

- **Background: Boolean Completeness does not imply Rigid Comprehension.** Dorr, Cian. Boolean Completeness does not imply Rigid Comprehension. Unpublished draft in progress, 30 July 2026, 27 pages. All page, proposition and lemma locators for this source refer to that draft. Parts of the draft were drafted with AI assistance; its mathematical claims are attributed to the author. — §3, Lemma 21 and Theorem 36
- **Background: Logical Combinatorialism.** Bacon, Andrew (2020). Logical Combinatorialism. Philosophical Review 129(4), 537–589. As cited in Classicism, §§2.5 and 3.5. Read directly for the import of 22 September 2026; section, footnote and page locators refer to the published pagination. — Appendix A.3
