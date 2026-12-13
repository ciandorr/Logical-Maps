# Symmetric ideally-full model: two objects, the second unpinned [one individual; Σ true atom]

<p class='cert'>Model — Source: BC does not imply RC (draft); produced by Cian Dorr; recorded by Claude Opus 5 (Anthropic), prompted by Cian Dorr, 19 September 2026.</p>

## Package

- **Atoms are self-atoms.** At each relational type, every atom is a self-atom: necessarily, if it is instantiated, it is an atom.
- **Atoms are strong atoms.** At each relational type, every atom is a strong atom: it necessarily entails every entity of the type or its negation.
- **Self-atoms are strong atoms.** At each relational type, every self-atom is a strong atom: it necessarily entails every entity of the type or its negation.
- **□Actuality.** Necessarily, there is a true proposition that entails every true proposition.
- **□Boolean Completeness.** Necessarily, every property of entities of a relational type has a greatest lower bound in that type.
- **□Rigid Power.** Necessarily, if a relation is rigid, so is the property of being a rigid relation that entails it.
- **□Truths are 5-necessary.** Necessarily, every truth is 5-necessary: necessary under every S5 operator. In C this is the identity $\Box_5=\lambda p\, .\,p$.
- **Axiom of Infinity (type t).** There are not finitely many propositions. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **Boolean Completeness.** Every property of entities of a relational type has a greatest lower bound in that type.
- **Arithmetic Necessitism.** Given that necessarily zero is not a successor and successor is injective on numbers, the numbers at $\sigma$ form a rigid property. One sentence for each type $\sigma$.
- **Grz.** The Grzegorczyk axiom: every truth could be true and necessarily impossible if false.
- **.2.** The Geach axiom, or .2: whatever is possibly necessary is necessarily possible.
- **□.2.** Necessarily, whatever is possibly necessary is necessarily possible.
- **Truths are ND-necessary.** Every truth is ND-necessary, that is, necessary under the distinctness-preserving modality.
- **□Axiom of Infinity (type t).** Necessarily, there are not finitely many propositions.
- **Necessity of Second-Order Analysis.** Every second-order analytical sentence is either true in every real number structure in every possible world or false in every real number structure in every possible world. One sentence for each type $\sigma$ and each second-order analytical sentence.
- **McKinsey.** The McKinsey axiom: whatever is necessarily possible is possibly necessary.
- **□McKinsey.** Necessarily, whatever is necessarily possible is possibly necessary.
- **¬ □Atoms are self-atoms (type t).** Necessarily, every atom is a self-atom: necessarily, if it is true, it is an atom.
- **¬ □Atoms are strong atoms (type t).** Necessarily, every atom is a strong atom.
- **¬ □Self-atoms are atoms (type t).** Necessarily, every self-atom is an atom.
- **¬ □Self-atoms are strong atoms (type t).** Necessarily, every self-atom is a strong atom.
- **¬ Self-Atomicity (type t).** Every possible proposition is entailed by a self-atom: a possible proposition that necessarily, if true, is an atom, that is, one that entails that it is the actual world.
- **¬ Atomicity (type t).** Every non-bottom proposition has an atom below it.
- **¬ □Strong Actuality.** Necessarily, there is a true strong atom: a true proposition that necessarily entails every proposition or its negation.
- **¬ Tame Rigidity.** Every weakly rigid relation, including a proposition, is rigid.
- **¬ BF (type t).** If every proposition necessarily has a property, then necessarily every proposition has it.
- **¬ □Two-hat necessities are ND-necessary.** Necessarily, whatever is two-hat necessary is ND-necessary: the distinctness-preserving modality agrees with its hat. In C this is the identity $\hat{\hat\Box}=\Box_{\ne}$.
- **¬ Mathematical Possibilism.** At each admitted carrier type, every complete Boolean algebra whose carrier contains no power-closed subcollection strictly larger than the inexact ordinal benchmark over individuals is relationally order-isomorphic to the propositions entailing some proposition.
- **¬ Analytic Necessitism.** If there could be a real number structure, there is a rigid one that is necessarily a real number structure: rigid numbers and reals, necessarily distinct, with rigid successor and membership. One sentence for each type $\sigma$.
- **¬ .3.** The axiom .3: of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.
- **¬ □.3.** Necessarily, of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.
- **¬ Axiom of Infinity (type e).** There are not finitely many individuals. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **¬ Infinity Schema (type e).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **¬ Possible Infinity (type e).** Possibly there are not finitely many individuals: the Axiom of Infinity at this type, under a diamond.
- **¬ Potential Infinity (type e).** For every natural number, there could be at least that many individuals: each number counted at type $e$ possibly holds of some property of individuals.
- **¬ B for sentences of Σ.** The B instance for every closed sentence of the language of the fixed signature Sigma.
- **¬ Modal Freedom (signature Σ).** For pure formulas P and Q with free variables among the disjoint tuples x and y, and distinct constants c and d of matching types, if P is possible at c and Q is possible at d then P and Q are jointly possible there.
- **¬ No Contingency (signature Σ).** Each closed sentence of the language of the fixed signature Sigma, if true, is necessary. A sentence schema, standing to No Pure Contingency as Possibility Maximalism (signature Σ) stands to Possibility Maximalism (pure).
- **¬ Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.
- **¬ Separated Structure.** For each typed nonlogical constant c and closed same-typed terms F,G not containing c, equality after application to c implies equality of F and G.
- **¬ Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **¬ Maximalism (signature Σ).** The Maximalism schema for the fixed nonlogical signature Σ: every closed identity of its language not provable in C(Σ) is false.

## Definition

A symmetric ideally-full model in the sense of Dorr's draft (Definitions 15–18): each object $V$ carries a group $G_V$ of arrows $V\to V$, its [[symmetry-constraint|symmetries]], the arrows act on a base of points (usually the individuals), and the pinning sets at each object are its finite sets of base points. The relational domains hold exactly the symmetric intensions [[pinning|pinned down]] by a finite set.

A symmetric ideally-full intensional action model over two objects, each a copy of the natural numbers. The arrows from the first object to itself are the permutations; the arrows from the first to the second and from the second to itself are all the functions; there are none back. Both symmetry groups are all the permutations. The first object carries the ideal of finite sets, the second the improper ideal, so at the second object every symmetric intension belongs to the domain. The evaluation point is the identity arrow on the first object.

Individuals, fixed for this record: there is a single individual at every object. The arrows still act on the base as the construction says, and the base still supplies the pinning sets and the symmetry groups.

Interpretation of Σ, fixed for this record: one designated relational constant $c$ of type $\tau=\bar\sigma t$ denotes $\lambda\bar x\, .\,a$, where $a$ is the unique true atom of the model, the actual-world proposition, the symmetry group; a second designated constant $d$ of the same type denotes $\lambda\bar x\, .\,\neg a$; every other constant of Σ, of which there is at least one, is relational and denotes the top element of its type.

*A member of the group Symmetric ideally-full models, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds Atoms are self-atoms, Atoms are strong atoms, Self-atoms are strong atoms. Fails □Atoms are self-atoms (type t), □Atoms are strong atoms (type t), □Self-atoms are atoms (type t), □Self-atoms are strong atoms (type t), Self-Atomicity (type t).

At $W_0$ the actual orbit $G$ consists of the permutations. A relational intension with a tuple at an exit $f$ has a finite pin $N$. Two inputs outside $N$ may be made equal or unequal without changing the extension at the exit on its pin. The corresponding equality proposition splits the intension, so an atom can live only over $G$. Along permutations an atom stays an atom, and at exits it becomes empty, so it is strong. A self-atom cannot contain a tuple at an exit either. For any such tuple at $f$, choose a nonpermutation $m$ fixing $f[N]$ pointwise. The extensions at $f$ and $mf$ agree. The transport along $f$ is therefore instantiated and has nonempty extensions both on and off the permutation orbit, so it splits. A nonzero self-atom supported only over $G$ is instantiated after a permutation. Transport back along the inverse shows it is an atom and hence strong. The nonzero proposition of all exits has no self-atom below it, refuting Self-Atomicity at $t$. At $W_1$ all postpermutation-invariant sets of maps are admitted. Write $O(k)$ for the orbit of $k$ and $f(n)=n+1$. The atom $O(f)$ fails to be a self-atom. Its transport along $f$ is true both at the identity and at a nonpermutation fixing the image of $f$ pointwise, so $G$ splits this instantiated transport. Conversely, let $P$ be the transport of $G$ along $f$. Whenever $P$ is true at $h$, $hf$ is a permutation, so the transport of $P$ along $h$ equals the atom $G$. Thus $P$ is a self-atom. But $P$ contains the maps $m_0,m_1$ given by $m_i(n+1)=n$ and $m_i(0)=i$. Their postpermutation orbits differ since $m_0(0)=m_0(1)$ and $m_1(0)\ne m_1(1)$. One of these orbits splits $P$. This refutes Self-atoms are atoms at $t$ at $W_1$, and hence its boxed form at $W_0$. It also exhibits the nonzero nonatomic transport of $G$, so $G$ itself is an atom and self-atom that fails to be strong at $W_1$.

*By Claude Fable 5.1 (Anthropic), prompted by Cian Dorr, 25 October 2026.*

*Revised 2026-11-27 by OpenAI Codex, prompted by Daniel Kodsi:* Corrects the boxed Self-atoms are atoms verdict and the classification used for the second object in the 25 October argument. The transport of its permutation orbit along the successor injection is a self-atom with two distinct orbits below it. The local verdicts at the first object are preserved.

### Holds □Actuality.

At both objects, and hence necessarily: at each, the orbit of the identity under the symmetry group is the smallest symmetric set of arrows containing it, and it is in the domain, at the first object because it is pinned down by the empty set and at the second because nothing is required there.

*By Cian Dorr, 2026-09-19.*

### Holds □Boolean Completeness.

At both, and hence necessarily: at the first by the draft's main theorem with the empty distinguished set, since an arrow to the first object is automatically a permutation and so separated, while for arrows to the second splicing is unconstrained; at the second trivially, since its domains are closed under arbitrary unions.

*By Cian Dorr, 2026-09-19.*

*Revised 2026-10-06 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Boolean Completeness at the first object is now the group argument boolean-completeness, by hull-conditions; this argument still gives its necessitation, through the second object.

### Fails Atomicity (type t).

The symmetry group of $W_0$ is an atom, but no atom lies inside the nonempty proposition of the arrows into $W_1$, which is pinned down by the empty set since targets are: a nonempty symmetric $p$ of such arrows pinned down by $N$ and containing $h$ contains every arrow into $W_1$ whose restriction to $N$ has the same fibres as $h$’s, the symmetry group of $W_1$ being all permutations, and those agreeing in that sense on $N\cup\{m\}$ form a smaller nonempty symmetric proposition.

*By Claude Fable 5.1 (Anthropic), prompted by Cian Dorr, 2026-09-23.*

### Fails □Strong Actuality.

Strong Actuality fails at the second object, which an arrow from the first reaches. There a true proposition contains the identity and, being symmetric, every permutation. Let $s$ be the successor map, an arrow from the second object to itself, and $k_0,k_1$ its retractions sending $n+1$ to $n$ and $0$ to $0$ and to $1$ respectively. Under $s$ the true proposition becomes one containing $k_0$ and $k_1$. The proposition that the arrow sends $0$ and $1$ to the same individual is closed under composition with permutations, so in the domain at the second object, where every symmetric intension is; it contains $k_0$ and not $k_1$. So no true proposition at the second object is a strong atom. (Strong Actuality holds at the first object, by Actuality and Truths are ND-necessary.)

*By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-06.*

### Holds □Rigid Power.

Boxed Rigid Power, for either choice of individuals. At $W_1$ every symmetric intension is in the domain, so every $X_0(A)$ ($k\mapsto kA$) is, and a weakly rigid relation is $X_0$ of its extension; a rigid $X\le h\cdot F$ is $h\cdot X_0(A)$ for the inverse image $A$ of its extension, so Rigid Power holds there. At $W_0$ let $F$ be rigid, pinned down by a nonempty finite $S$, with extension $E_0$. For $h:W_0\to W_1$, $h\cdot F=X_0(F_h)$ is pinned down by $hS$; for an idempotent retraction $r$ onto $hS$, $F_h=F_{rh}=rF_h$, so $r$ fixes every tuple of $F_h$, and for $k,k^{\prime}$ agreeing on $hS$, $kz=krz=k^{\prime}rz=k^{\prime}z$. Through a bijection $W_0\to W_1$, every $h:W_0\to W_1$ acts on the tuples of $E_0$ through $h|_S$; with the invariance of $E_0$ under the permutations fixing $S$, $X_0(E_0)$ is in the domain, so $F=X_0(E_0)$. For a rigid $X\le h\cdot F$, $X=X_0(D)$ and $X=h\cdot X_0(A)$ with $A:=\{z\in E_0:hz\in D\}$, in the domain for the same reason; permutations are lifted by their inverses. So the power property is $X_0$ of its extension and rigid, at both objects.

*Address: `symmetric-two-object-unpinned-individuals-singleton-sigma-true-atom#rigid-power`. By GPT-6 Astra (OpenAI), at Cian Dorr's request; checked and recorded by Claude Opus 5.5 (Anthropic), 2026-10-11.*

### Fails Tame Rigidity.

At type $t\to t$. With $q_{uv}:=\{h:hu=hv\}$ on the points at each object, fix a point $a$ at $W_0$ and let $U$ have extension $gE_a$, $E_a:=\{q_{na}:n\}$, at a permutation $g$, and $\{q_{y,ha}:y\}$ at $h:W_0\to W_1$. It is symmetric, pinned down by $\{a\}$, and equal to its $B_N$ for every finite $N\ni a$ (a fresh $n$ can be sent to any $y$), so weakly rigid. At $W_1$, where every symmetric intension is in the domain, a weakly rigid relation is $X_0$ of its extension; but for $j$ constant with value $c$, $j(U_h)=\{\top\}$ while $U_{jh}=\{q_{y,c}:y\}$ has non-top members. So $h\cdot U$ is not weakly rigid, $U$ is not rigid, and Tame Rigidity fails, even with one individual.

*Address: `symmetric-two-object-unpinned-individuals-singleton-sigma-true-atom#tame-rigidity`. By GPT-6 Astra (OpenAI), at Cian Dorr's request; checked and recorded by Claude Opus 5.5 (Anthropic), 2026-10-11.*

### Fails BF (type t).

At the base world. Every transport of a proposition $p$ of the first object along an arrow $h$ into the second is pinned down by $h(N)$, for $N$ a finite set pinning $p$ down, since $k\circ h$ and $k^{\prime}\circ h$ agree on $N$ when $k,k^{\prime}$ agree on $h(N)$. Let $X$ hold, at an arrow into the first object, of every proposition, and at an arrow into the second, of the finitely pinned ones; it depends only on the codomain, so is pinned down by $\emptyset$, and it is symmetric, a permutation carrying finitely pinned propositions to finitely pinned ones. Then $\forall p\, .\,\Box Xp$ holds at the base world. But the second object's domain is unrestricted and contains $q:=\{k:k\text{ injective}\}$, symmetric and pinned down by no finite set, so after any arrow into the second object $X$ fails of $q$ and $\Box\forall p\, .\,Xp$ fails. This does not involve the individuals.

*Address: `symmetric-two-object-unpinned-individuals-singleton-sigma-true-atom#barcan-t`. By Claude Opus 5.5 (Anthropic), at Cian Dorr's request to settle BF at the relational types, 2026-10-11.*

### Holds □Truths are 5-necessary. Fails □Two-hat necessities are ND-necessary.

At the second object the domains are the symmetric intensions, so a proposition is a set of functions determined by their kernels, and the least true proposition is the set $B$ of bijections. $\Diamond B$ is the set of injections (an injection is completed to a bijection by a further map), so $\Box_{\ne}p$ holds there iff $p$ contains every injection; but $\hat\Diamond B=B$, since $v\circ u$ bijective with $v$ injective forces $u$ to be bijective, so $\hat{\hat\Box}$ is the identity operator at the second object. Hence $B$ is two-hat necessary but not ND-necessary there, and the identity $\Box_{\ne}=\hat{\hat\Box}$ fails; while every truth at either object is 5-necessary: at the second because $\hat{\hat\Box}$ is the identity, at the first because every truth there is ND-necessary (recorded).

*Address: `symmetric-two-object-unpinned-individuals-singleton-sigma-true-atom#collapse-split`. By Claude Fable 5.1 (Anthropic), at Cian Dorr's direction, 2026-10-14.*

### Fails Mathematical Possibilism.

The permutation loops make one atom. Every supported part of the entrance sector splits by choosing equal or unequal fresh images. Mathematical Possibilism would require arbitrarily many propositional atoms by representing the finite power algebras.

*Write-up: [finite-scalar-atoms-exclude-mathematical-possibilism](finite-scalar-atoms-exclude-mathematical-possibilism.html). Address: `symmetric-two-object-unpinned-individuals-singleton-sigma-true-atom#finite-scalar-atom-obstruction`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-27.*

### Holds Axiom of Infinity (type t).

The propositions $C_{n,m}:=\{h : hn=hm\}$, that an arrow collapses $n$ and $m$, are symmetric, since relabelling the individuals of a world by a member of the symmetry group keeps identities among them, and each is pinned down by $\{n,m\}$; by the condition infinitely many of them are pairwise distinct, so there are infinitely many propositions. The set of numerals at type $t$ is fixed by every arrow, hence symmetric and pinned down by the empty set, so finite cardinality is standard and no finite cardinality holds of the universal property.

*From the group *Symmetric ideally-full models*, shared argument `symmetric-ideally-full#axiom-of-infinity-t`. It requires that There are infinitely many pairs of individuals such that, for any two of these pairs, some arrow collapses the one and not the other. Here: The pairs $\{n,m\}$ of individuals of the first object: a function into the second object that collapses $n$ with $m$ and nothing else is an arrow, all functions being arrows there. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-02.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Replaces the members' argument of 20 September (Claude Fable 5.1), which used the propositions $\{h : hn=n\}$ that an arrow fixes a given individual. Those are not symmetric when the symmetry group moves $n$: symmetry asks that $h\in p$ imply $g\circ h\in p$, and $(g\circ h)n=gn$.

### Holds Boolean Completeness.

At every relational type: a property $F$ of type-$\tau$ entities has a least upper bound, the union of the hulls of its instances. Let $F$ be pinned down by $N\supseteq M_0$. For each instance $u$ of $F$ at the identity, its hull is the closure of $u$ under the arrows that $N$ does not separate from the identity, transported along the arrows agreeing with the identity on $N$; it is symmetric, pinned down by $N$ (by (B1), which splices an arrow agreeing with $h'$ on the instance's pinning set with $h$ on $N$), and an upper bound of $u$. Every upper bound $z$ of all the instances, pinned down by $N'$, contains every hull: given a member of a hull, (B2) supplies a symmetry fixing $N$ and moving the instance's pinning set off $N'$, whose image is again an instance (by the orbit lemma, Lemma 35), lying under $z$; and $z$, pinned down by $N'$, cannot tell the moved instance's tuple from the original. The union of the hulls is pinned down by $N$ and symmetric, so it is in the domain, and it is the least upper bound.

*Source: Boolean Completeness does not imply Rigid Comprehension, Theorem 36, p. 18; Corollary 37, p. 19. From the group *Symmetric ideally-full models*, shared argument `symmetric-ideally-full#boolean-completeness`. It requires that There is a finite set $M_0$ of individuals at the evaluation object such that: (B1) for every finite $M\supseteq M_0$ and every arrow $h$ from the evaluation object to itself that $M$ does not separate (some arrow $k\notin G$ agrees with $h$ on $M$, or $h\in G$), every arrow $h'$ agreeing with $h$ on $M$, and finite $P,Q$ with $P\cap Q\subseteq M$, some arrow agrees with $h'$ on $P$ and with $h$ on $Q$; and (B2) for finite $N\supseteq M_0$ and finite $P,Q$, some member of the symmetry group fixes $N$ pointwise and moves every member of $P$ outside $N$ off $Q$. The arrows in (B1) go from the evaluation object to any one object, and $M$ separates $h$ when every arrow agreeing with $h$ on $M$ is a member of the symmetry group of the evaluation object. These are the hypotheses of Dorr's main theorem (draft, Definitions 28–30, Theorem 36). Here: With $M_0=\emptyset$ (the draft's argument for this model, Proposition 40): an arrow to the first object is a permutation and so separated by any set, while for arrows to the second, splicing is unconstrained, every function being an arrow; points are moved off a finite set by a permutation of the first object. By Cian Dorr, 2026-09-19.*

*Revised 2026-10-06 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* The draft's main theorem, which the all-surjections and collapse-pair models each applied in an argument of their own, stated once; what each member does to meet its hypotheses is its reason for meeting hull-conditions. Proved in Lean (SymBase.lub_of_hull).

*Revised 2026-10-06 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* No longer requires one-object-action-model: as the draft notes (proof of Proposition 40), nothing in the theorem uses a single object, pinning, separation, amalgamability and hulls all quantifying over arrows with a fixed target; the condition hull-conditions now says so.

### Holds Analytic Necessitism.

*Withdrawn 2026-12-12 by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, after the report of a subagent (M6): Analytic Necessitism and its second-order form are schemas, one sentence for each type $\sigma$, and hold only if every instance does. The argument builds a rigid real number structure at the type $\tau$ of the condition alone, so it proves only that instance. The instances at other types are not settled by it, and at the base types they can fail: in a one-object model the only propositions fixed by every arrow are $\bot$ and $\top$, so constant intensions cannot carry a rigid continuum at type $t$, and where arrows collapse individuals none is possible at type $e$ (as in the graded-maps models, whose own argument refutes the instance at $e$ and so conflicted with this one). The construction is kept: it still gives the instance at its type, and with it, by categoricity across types ([[real-structures-isomorphic]]), the necessity of every (second-order) analytical sentence at every type, which other arguments already record.*

Let $v$ be the evaluation object and $\tau$ and the $Y_A$ as in the condition: codomain-only intensions in the domain, continuum many and pairwise distinct at every reachable object, whose transport along an arrow into an object is the like intension there; and for any set $T$ of tuples of them the codomain- only intension with value $T$ at an object is in the domain. Carry the natural numbers and the sets of natural numbers onto the $Y_A$ at $v$ and take as numbers, successor, reals and membership the codomain-only intensions with the corresponding values at each object. Along every arrow the structure goes to an isomorphic one at the target, which is a real number structure there, every set of its numbers being the set of members of one of its reals. So the structure is rigid, with necessarily distinct numbers and reals, and necessarily a real number structure: the consequent of Analytic Necessitism holds, and so does the principle. (The withdrawn analytic- necessitism-exact-collapses-symmetric built such a structure for its antecedent.)

*General argument `arguments/analytic-necessitism-full-continuum`. It requires that At every object $v$ reachable from the evaluation point, either every type has finitely many entities at $v$, or there is a set $D$ of continuum many entities of one type at $v$ such that, for each $k\ge1$, every set of $k$-tuples from $D$ is the extension at $v$ of an entity in the domain there. Here: At a reachable object $v$, let $\tau$ be a type with infinitely many orbits there, and for a set $A$ of them let $Y_A$ be the intension of type $\tau t$ whose value at an arrow into $v$ is the union of the orbits in $A$ and at other arrows is empty: symmetric, the values being invariant, and pinned down by $\emptyset$, so in the domain; its transport along any arrow depends only on the arrow's codomain. The $Y_A$ are continuum many and pairwise distinct at $v$. For a set $T$ of $k$-tuples of them, the intension whose value at an arrow $h$ is the set of transports along $h$ of the tuples in $T$ depends only on $h$'s codomain, is symmetric, each such transport being fixed by the target's symmetries, and is pinned down by $\emptyset$; its extension at $v$ is $T$. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, auditing the withdrawn arguments for the failure of Analytic Necessitism, 2026-10-29.*

*Revised 2026-11-26 by Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell:* Reworded for real number structures as numbers and reals with a membership relation (Background, Analysis), in place of complete ordered fields. The verdict is unchanged.

### Fails Analytic Necessitism.

The instance at type $t$ fails. Its antecedent holds by the first condition. Its consequent gives a structure that is necessarily, and so actually, a real number structure at type $t$, and by the second condition there is none at the evaluation object. The failure is informative where the propositions at the evaluation object are infinitely many: what is missing is a successor relation among them in the domain. No choice is used.

*Write-up: [analytic-necessitism-instance-by-instance](analytic-necessitism-instance-by-instance.html). General argument `arguments/analytic-necessitism-no-real-number-structure-of-propositions`. It requires that At some object reachable from the evaluation point there is a real number structure at type $t$ (Background, Analysis): as when the model is extensionally full there and the sets of natural numbers inject into the propositions at that object. Here: At the second object, where every symmetric intension is in the domain. For a set $A$ of positive integers let $q_A$ be the proposition that the arrow, a function from the second object to itself, has a finite range whose size is in $A$: symmetric, fixed by transport along every permutation, and different for different $A$. A set of tuples of such propositions tagged at the identity generates, under the symmetries, a symmetric intension with just those tuples as its extension at the identity (it adds the same tuples tagged at the permutations). So the relations copying the numbers and their sets onto the $q_{\{n\}}$ and the $q_A$ are in the domain, and they form a real number structure of propositions there: leastness holds by induction in the metatheory and fullness because every set of its numbers is the set of members of one of its reals. It requires that There is no real number structure at type $t$ at the evaluation object: as when it has finitely many propositions, or when its entities are symmetric and finitely pinned and only finitely many propositions are fixed by the symmetries fixing any given finite set of points pointwise (write-up analytic-necessitism-instance-by-instance, Lemma 6). Here: At the first object every entity is symmetric and pinned down by a finite set, and Lemma 6 of the write-up analytic-necessitism-instance-by-instance applies with $F_0=\varnothing$: let $F$ be finite and let a proposition $p$, pinned down by $N$, be fixed by the permutations of the first object fixing $F$ pointwise; it is then pinned down by $g(N)$ for each such $g$. Arrows $k,k^{\prime}$ with one target agreeing on $F$ are joined by an arrow agreeing with $k$ on $N$ and with $k^{\prime}$ on $g(N)$, for a suitable $g$ with $g(N)\cap N\subseteq F$: any function, when the target is the second object, and a permutation, when it is the first, taking $g$ with $k^{\prime}(g(N\setminus F))$ disjoint from $k(N)$. So $p$ is pinned down by $F$ and, being symmetric, is a set of classes of restrictions to $F$ under composition with permutations, of which there are finitely many. Only finitely many propositions being fixed by those permutations, no successor relation among infinitely many propositions is in the domain. By Claude Fable 5.2 (Anthropic), prompted by Cian Dorr, 2026-12-12.*

### Holds Arithmetic Necessitism.

As the argument arithmetic-necessitism-extensionally-full, with the property of being a numeral supplied by pinning. The intension $Z$ whose value at each arrow $k$ out of the evaluation object is the set of numerals $\mathbf 0_\sigma,\operatorname{Suc}_\sigma\mathbf 0_\sigma,\ldots$ at the target of $k$ is pinned down by the empty set, its value depending on the arrow only through its target, and is symmetric, transport along a permutation of the points carrying numerals to numerals, as transport along any arrow does, numerals being closed terms; so it is in the domain, and so is its transport $k\cdot Z$ to any reachable object, whose extension there is exactly the numerals. Hence at every reachable object the numbers at $\sigma$, the instances of the least inductive property, are exactly the numerals, which transport to numerals; persistence and, given $\Box I^*_\sigma$, necessary distinctness are theorems of C, and inextensibility follows as in that argument. So Arithmetic Necessitism holds at every type. No choice is used.

*General argument `arguments/arithmetic-necessitism-finitely-pinned`. It requires that Write an entity of relational type at the evaluation object as its intension $k\mapsto Y_k$ over the arrows $k$ out of it, so that $Y\bar a$ holds at $k$ iff $k\cdot\bar a\in Y_k$; $Y$ is pinned down by a finite set $N$ of the points the arrows act on when $Y_k=Y_{k^{\prime}}$ for any arrows $k,k^{\prime}$ agreeing on $N$. Every entity in a domain is pinned down by a finite set, in the sense that $k\cdot x=k^{\prime}\cdot x$ for arrows agreeing on it, and the domain of each relational type at the evaluation object holds every intension pinned down by a finite set (in a symmetric model, every symmetric one). Here: The first object, the evaluation point, carries the ideal of finite sets, so its domains hold every symmetric intension pinned down by a finite set, and every entity in them is one. By Claude Fable 5.1 (Anthropic), prompted by Zachary Goodsell, 2026-10-23.*

### Holds Grz.

Let $p$ be true, pinned down by the finite set $N$, and let $x$ be a $p$-world of greatest rank $r_N$, the identity being a $p$-world and the ranks bounded. If $y=m\circ x$ comes after $x$ and a $p$-world $z$ after $y$, then $r_N(z)\ge r_N(y)\ge r_N(x)\ge r_N(z)$, so $r_N(y)=r_N(x)$ and $y$ agrees on $N$ with some $g\circ x$, which is in $p$ by symmetry; by pinning $y$ is in $p$. So $p\land\Box(\neg p\to\Box\neg p)$ holds at $x$, and Grz holds. This generalizes non-increasing-grz: the ranks need only be bounded and change only when the arrow's behaviour on $N$, up to symmetry, changes.

*General argument `arguments/bounded-rank-grz`. It requires that Every proposition at the evaluation object is symmetric and pinned down by a finite set of points, and for every finite set $N$ of points the arrows $h$ out of the evaluation object have ranks $r_N(h)$ in some finite set of natural numbers, with $r_N(m\circ h)\ge r_N(h)$ for every arrow $m$ out of the target of $h$, and equality only if $m\circ h$ agrees on $N$ with $g\circ h$ for some symmetry $g$ at the target of $h$ (in a model without symmetries, with $h$ itself). Here: $r_N(h)$, the number of pairs from $N$ that $h$ identifies, plus one if $h$ leads to the second object: no arrow leads back, a later arrow identifies at least those pairs, and arrows into the same object identifying the same pairs from $N$ differ on $N$ by a permutation. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails .3.

Let $h\in p\setminus q$ and $h^{\prime}\in q\setminus p$. Since $p$ is persistent, every world after $h$ is in $p$, so $\Box p\land\neg q$ holds at $h$; symmetrically $\Box q\land\neg p$ holds at $h^{\prime}$. So $\Diamond(\Box p\land\neg q)\land\Diamond(\Box q\land\neg p)$ holds at the evaluation point, against .3. This is incomparable-dot-three without fullness: in a full model the sets of worlds after two incomparable arrows are such propositions, and in a restricted model it is enough that some persistent propositions cross, such as the sets of arrows identifying two given points.

*General argument `arguments/crossing-persistent-dot-three`. It requires that Two propositions $p,q$ at the evaluation object are persistent, $h\in p$ implying $m\circ h\in p$ for every arrow $m$ out of the target of $h$ (and likewise for $q$), and neither includes the other. Here: $p=\{k:k(0)=k(1)\}$ and $q=\{k:k(1)=k(2)\}$, symmetric, pinned down by finite sets, and persistent, since a later arrow keeps identified points identified; a function into the second object collapsing $0,1$ and nothing else is in $p\setminus q$, one collapsing $1,2$ and nothing else in $q\setminus p$. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails □.3.

The argument crossing-persistent-dot-three at the identity of that object refutes .3 there; an arrow into it is a world at which .3 fails.

*General argument `arguments/crossing-persistent-necessary-dot-three`. It requires that At some object reachable from the evaluation point, two persistent propositions neither of which includes the other, as in crossing-persistent-propositions. Here: At the first object, as in crossing-persistent-propositions. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Holds .2.

Suppose $\Box p$ holds at an arrow $h$, so $p$ holds at every $m\circ h$. Every arrow $h^{\prime}$ has a later world $m^{\prime}\circ h^{\prime}=m\circ h$ in common with $h$, at which $p$ holds; so $\Box\Diamond p$ holds at the evaluation point. This is .2, and no fullness is needed.

*General argument `arguments/directed-dot-two`. It requires that Any two arrows $h,h^{\prime}$ out of the evaluation object have a common later world: $m\circ h=m^{\prime}\circ h^{\prime}$ for some arrows $m,m^{\prime}$. Here: Every arrow leads to a constant map into the second object. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-09.*

### Holds □.2.

The argument directed-dot-two at the identity of every reachable object gives .2 there, so .2 is necessary.

*General argument `arguments/directed-necessary-dot-two`. It requires that At every object reachable from the evaluation point, any two arrows $h,h^{\prime}$ out of it have a common later world, $m\circ h=m^{\prime}\circ h^{\prime}$ for some arrows $m,m^{\prime}$. Here: At both objects every arrow leads to a constant map into the second object. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-09.*

### Holds Truths are ND-necessary.

For a true $p$, $a\le p$, since $a$ entails every truth. Take $q:=a$ in the definition of $\Box_{\ne}p$: at a world in $a$, $p$ holds; at a world outside $a$, $\Diamond a$ fails. So every truth is $\Box_{\ne}$-necessary.

*General argument `arguments/nd-necessity-isolated-actual-world`. It requires that The actual-world proposition $a$ is in the domain and entails every truth, and no world outside $a$ sees a world in $a$. Here: The actual-world proposition is the set of arrows from the first object to itself, all permutations, in the domain by the source argument for Actuality; no arrow from the second object returns to the first. By Claude Fable 5.1 (Anthropic), prompted by Cian Dorr, 2026-09-23.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* The finite-support, symmetric and full action models' copies (eight records) stated once for the topic; what varied, why no world outside the actual world sees back into it, is each record's reason for meeting actual-world-isolated.

### Holds □Axiom of Infinity (type t).

As for individuals (necessary-axiom-of-infinity-individuals), at type $t$. At the identity arrow of each reachable object $v$, with $\Phi$ of type $(tt)t$ holding there of exactly the properties of propositions with finite extension, $\lambda Y^{(tt)t}\, .\,\forall X^{tt}\, .\,YX\to\Phi X$ is in the domain, holds of $\mathbf 0_t$, and passes to successors, identity at $t$ being literal at $1_v$; so every finite cardinality holds only of properties with finite extension, and none holds of the universal property of propositions, whose extension is the infinite set of propositions at $v$. So the Axiom of Infinity at type $t$ holds at every reachable object, and its necessitation at the evaluation point.

*General argument `arguments/necessary-axiom-of-infinity-propositions`. It requires that At every object $v$ reachable from the evaluation point, and for $\sigma=e$ and $\sigma=t$: identity at type $\sigma$ is literal at the identity arrow of $v$, and some entity of type $(\sigma t)t$ in the domain at $v$ holds, at the identity arrow of $v$, of exactly those entities of type $\sigma t$ in the domain there whose extension at that arrow is finite. Extensional fullness at every object gives this, and so does codomain-intensions, the intension with value $S_U$ at every arrow into $U$ being in the domain for any sets $S_U$. Here: Each object's domains hold every symmetric intension pinned down by a set in its ideal (the finite sets at the first object, the improper ideal at the second). The intension holding at each arrow, into $U$, of exactly the entities of type $\sigma t$ at $U$ with finite extension at $1_U$ depends only on the codomain and is preserved by the symmetries, so it is symmetric and pinned down by $\emptyset$; haecceities are symmetric and pinned down by the sets pinning their entities, so identity is literal. It requires that There are infinitely many propositions at every object reachable from the evaluation point. Here: At the first object as recorded (separable-collapses and the shared argument axiom-of-infinity-t). At the second, which has the improper ideal, the sets of arrows $\{f:|f[\mathbb N]|=n\}$, one for each $n\ge1$, are closed under post-composition with permutations, so symmetric and in the domain, and pairwise distinct. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-31.*

### Fails Axiom of Infinity (type e), Infinity Schema (type e), Possible Infinity (type e).

No two individuals are distinct, and the numeral $\operatorname{Suc}_e\mathbf{0}_e$ holds of the universal property at type $e$ at every world.

*General argument `arguments/one-individual`. It requires that There is exactly one individual, at every world. Here: There is a single individual at every object. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-02.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic.

### Fails Potential Infinity (type e).

The numeral $\operatorname{Suc}_e\operatorname{Suc}_e\mathbf{0}_e$, a finite cardinality, holds of no property at any world: a property it holds of has two distinct instances, and no two individuals are distinct. So Potential Infinity (type $e$) fails, at that number. This is the strongest of the failures of infinity at type $e$ in such a model, the Axiom of Infinity and Possible Infinity each implying Potential Infinity.

*General argument `arguments/potential-infinity-one-individual`. It requires that There is exactly one individual, at every world. Here: There is a single individual at every object. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*

### Holds Necessity of Second-Order Analysis.

Let $v$ be reachable from the evaluation point. If every type is finite at $v$ there is no real number structure there, a real number structure having the infinitely many distinct numbers $0$, its successor, and so on. Otherwise let $D$ be as in the condition. Carry the natural numbers and the sets of natural numbers into $D$ by an injection: the numbers, zero, successor, reals and membership are sets of tuples from $D$, so extensions at $v$ of entities there, which form a real number structure $\mathfrak R^*$ at $v$, its fullness and the leastness of its numbers being tested against properties whose extensions among its numbers are all the sets of them. Its second-order quantifiers, applied to tuples from $D$, range over all relations on $D$, so for each second-order analytical sentence $A$, $A(\mathfrak R^*)$ holds at $v$ iff $A$ is true of the natural numbers with all their sets under full semantics. Any real number structure $\mathfrak R$ at $v$, of any type, is isomorphic to $\mathfrak R^*$ by relations in the domain there (Background, [[real-structures-isomorphic]], a theorem of C), and $A(\mathfrak R)\leftrightarrow A(\mathfrak R^*)$ is a theorem of C given such an isomorphism, relations on the one structure being carried to the other by comprehension. So at every reachable object every real number structure satisfies exactly the second-order analytical sentences true of the natural numbers with all their sets, and each instance $\Box\forall\mathfrak R\,.\,\operatorname{Real}_\sigma(\mathfrak R) \to A(\mathfrak R)$ or $\Box\forall\mathfrak R\,.\,\operatorname{Real}_\sigma(\mathfrak R)\to\neg A(\mathfrak R)$ of the Necessity of Second-Order Analysis holds, with the Necessity of Analysis and the Non-contingency of the Continuum Hypothesis. The choice of the injection needs no choice principle, $D$ having the cardinality of the continuum.

*General argument `arguments/second-order-analysis-full-continuum`. It requires that At every object $v$ reachable from the evaluation point, either every type has finitely many entities at $v$, or there is a set $D$ of continuum many entities of one type at $v$ such that, for each $k\ge1$, every set of $k$-tuples from $D$ is the extension at $v$ of an entity in the domain there. Here: At a reachable object $v$, let $\tau$ be a type with infinitely many orbits there, and for a set $A$ of them let $Y_A$ be the intension of type $\tau t$ whose value at an arrow into $v$ is the union of the orbits in $A$ and at other arrows is empty: symmetric, the values being invariant, and pinned down by $\emptyset$, so in the domain; its transport along any arrow depends only on the arrow's codomain. The $Y_A$ are continuum many and pairwise distinct at $v$. For a set $T$ of $k$-tuples of them, the intension whose value at an arrow $h$ is the set of transports along $h$ of the tuples in $T$ depends only on $h$'s codomain, is symmetric, each such transport being fixed by the target's symmetries, and is pinned down by $\emptyset$; its extension at $v$ is $T$. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-25.*

*Revised 2026-11-26 by Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell:* Reworded for real number structures as numbers and reals with a membership relation (Background, Analysis), in place of complete ordered fields. The verdict is unchanged.

### Holds Second-Order Analytic Necessitism.

*Withdrawn 2026-12-12 by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, after the report of a subagent (M6): Analytic Necessitism and its second-order form are schemas, one sentence for each type $\sigma$, and hold only if every instance does. The argument builds a rigid real number structure at the type $\tau$ of the condition alone, so it proves only that instance. The instances at other types are not settled by it, and at the base types they can fail: in a one-object model the only propositions fixed by every arrow are $\bot$ and $\top$, so constant intensions cannot carry a rigid continuum at type $t$, and where arrows collapse individuals none is possible at type $e$ (as in the graded-maps models, whose own argument refutes the instance at $e$ and so conflicted with this one). The construction is kept: it still gives the instance at its type, and with it, by categoricity across types ([[real-structures-isomorphic]]), the necessity of every (second-order) analytical sentence at every type, which other arguments already record.*

With the structure of analytic-necessitism-full-continuum: the intension whose value at each object is the set of codomain-only $k$-ary relations among the $Y_A$ there depends only on the codomain and consists of entities fixed by every symmetry, so it is symmetric and pinned down by $\varnothing$, and in the domain. It is rigid, its instances are rigid, and at every world each $k$-ary relation agrees on the numbers and reals with one of them, every set of tuples of the $Y_A$ there being the value of one. So it is a represented power of arity $k$, for every $k$, and Second-Order Analytic Necessitism holds.

*General argument `arguments/second-order-analytic-necessitism-full-continuum`. It requires that At every object $v$ reachable from the evaluation point, either every type has finitely many entities at $v$, or there is a set $D$ of continuum many entities of one type at $v$ such that, for each $k\ge1$, every set of $k$-tuples from $D$ is the extension at $v$ of an entity in the domain there. Here: At a reachable object $v$, let $\tau$ be a type with infinitely many orbits there, and for a set $A$ of them let $Y_A$ be the intension of type $\tau t$ whose value at an arrow into $v$ is the union of the orbits in $A$ and at other arrows is empty: symmetric, the values being invariant, and pinned down by $\emptyset$, so in the domain; its transport along any arrow depends only on the arrow's codomain. The $Y_A$ are continuum many and pairwise distinct at $v$. For a set $T$ of $k$-tuples of them, the intension whose value at an arrow $h$ is the set of transports along $h$ of the tuples in $T$ depends only on $h$'s codomain, is symmetric, each such transport being fixed by the target's symmetries, and is pinned down by $\emptyset$; its extension at $v$ is $T$. It requires that A group $G$ acts on the individuals at the evaluation object, and every element of a relational domain there is symmetric, meaning that $\langle\bar x,h\rangle\in D$ implies $\langle g\cdot\bar x,g\circ h\rangle\in D$ whenever $g\in G$ and $g\circ h$ is an arrow, and is pinned down by a finite set of individuals, its extension at an arrow depending only on the arrow's values there. Here: The relational domains hold exactly the symmetric intensions pinned down by a finite set (Dorr, draft, Definitions 15–18). By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, auditing the withdrawn arguments for the failure of Analytic Necessitism, 2026-10-29.*

*Revised 2026-11-26 by Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell:* Reworded for real number structures as numbers and reals with a membership relation (Background, Analysis), in place of complete ordered fields. The verdict is unchanged.

### Fails B for sentences of Σ.

B for sentences of Σ fails: the Σ-sentence $\forall\bar x\, .\,c\bar x$ denotes $a$, which is true, and under an arrow from which no world in $a$ is accessible $\Diamond a$ is false, so $\Box\Diamond a$ fails.

*General argument `arguments/sigma-true-atom-b`. It requires that Σ has a designated relational constant $c$ of type $\tau=\bar\sigma t$ denoting $\lambda\bar x\, .\,a$, where $a$ is the actual-world proposition, the unique true atom, and a second designated constant $d$ of the same type denoting $\lambda\bar x\, .\,\neg a$; every other constant, of which there is at least one, is relational and denotes the top element of its type. Here: This is the interpretation. It requires that The actual-world proposition $a$, the strongest truth, is in the domain; it is necessary at no world, and some arrow $k$ out of the evaluation object takes it to a proposition false at $k$'s target ($1\notin k\cdot a$). Here: The actual-world proposition, the arrows from the first object to itself, is in the domain; at every world an arrow into the second object leads outside it, and such an arrow carries it to the empty set. It requires that Some world sees no world at which the actual-world proposition is true. Here: An arrow into the second object: no arrow returns from there to the first. By Claude Fable 5.1 (Anthropic), at Cian Dorr’s request, 2026-09-22.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* The B clause of the records' Σ-as-true-atom argument, stated once for the topic.

### Fails Modal Freedom (signature Σ).

Let $P(X)$ be the pure formula $\forall\bar x\, .\,X\bar x$. Then $P(c)$ denotes $a$, which is true, so possible, and $P(d)$ denotes $\neg a$, which is possible because the actual world is contingent. But $P(c)\land P(d)$ denotes $a\land\neg a$, which is impossible. Since $c$ and $d$ are distinct constants, this is a failing instance of Modal Freedom (signature Σ). The second constant changes no other verdict: $d$ denotes what $\neg c$ does, so every sentence of the signature means what one without $d$ means.

*General argument `arguments/sigma-true-atom-modal-freedom`. It requires that Σ has a designated relational constant $c$ of type $\tau=\bar\sigma t$ denoting $\lambda\bar x\, .\,a$, where $a$ is the actual-world proposition, the unique true atom, and a second designated constant $d$ of the same type denoting $\lambda\bar x\, .\,\neg a$; every other constant, of which there is at least one, is relational and denotes the top element of its type. Here: This is the interpretation. It requires that The actual-world proposition $a$, the strongest truth, is in the domain; it is necessary at no world, and some arrow $k$ out of the evaluation object takes it to a proposition false at $k$'s target ($1\notin k\cdot a$). Here: The actual-world proposition, the arrows from the first object to itself, is in the domain; at every world an arrow into the second object leads outside it, and such an arrow carries it to the empty set. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-02.*

### Fails No Contingency (signature Σ), Witnessed Possibility, Separated Structure, Independence (signature Σ), Maximalism (signature Σ).

No Contingency (signature Σ) fails, since the Σ-sentence $\forall\bar x\, .\,c\bar x$ denotes $a$, true and contingent; Witnessed Possibility fails for the pure formula $x=\top_\tau$, witnessed by $\top_\tau$, since $\Diamond(c=\top_\tau)$ is $\Diamond\Box a$ and $a$ is necessary at no world; Separated Structure fails with it, being equivalent to Possibly Witnessed Possibility; Independence (signature Σ) and Distinctness Maximalism (signature Σ) fail through the other relational constants: such a constant $c'$ of type $\tau'$ denotes what the closed pure term $\top_{\tau'}$ denotes, and $c'=\top_{\tau'}$ is a true identity that C(Σ) does not prove. These two failures need only the other constants, not the designated ones.

*General argument `arguments/sigma-true-atom`. It requires that Σ has a designated relational constant $c$ of type $\tau=\bar\sigma t$ denoting $\lambda\bar x\, .\,a$, where $a$ is the actual-world proposition, the unique true atom, and a second designated constant $d$ of the same type denoting $\lambda\bar x\, .\,\neg a$; every other constant, of which there is at least one, is relational and denotes the top element of its type. Here: This is the interpretation. It requires that The actual-world proposition $a$, the strongest truth, is in the domain; it is necessary at no world, and some arrow $k$ out of the evaluation object takes it to a proposition false at $k$'s target ($1\notin k\cdot a$). Here: The actual-world proposition, the arrows from the first object to itself, is in the domain; at every world an arrow into the second object leads outside it, and such an arrow carries it to the empty set. By Claude Fable 5.1 (Anthropic), at Cian Dorr’s request, 2026-09-22.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* The verbatim copies in ten records (finite-support, symmetric and full action models) stated once for the topic. Its B clause is now sigma-true-atom-b, which needs an arrow from which the actual world is out of reach. "$a$ is fixed by no arrow but the identity" became "some arrow does not fix $a$": in a symmetric model the actual-world proposition is the symmetry group, which its members fix, and the conclusion needs only the weaker claim.

*Revised 2026-12-12 by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr:* Dropped the closing remark that no closed pure term denotes $\lambda\bar x\, .\,a$. It is false in some models meeting the conditions: in the full two-object chain $W_0\to W_1$ the closed pure sentence $\exists p\,(\Diamond p\wedge\Diamond\neg p)$ denotes the actual-world proposition. No verdict depended on it (found by the Lean work of 12 December 2026).

### Holds McKinsey.

The worlds after $h$ are its images $g\circ h$ under symmetries, and a symmetric proposition contains $g\circ h$ just when it contains $h$, the symmetries forming a group. So at $h$ every proposition is necessary or necessarily false, and McKinsey holds as at a dead end: the symmetry makes a cluster of worlds behave as a single world.

*General argument `arguments/symmetric-dead-end-mckinsey`. It requires that The propositions at the evaluation object are symmetric, $h\in p$ implying $g\circ h\in p$ for each symmetry $g$ at the target of $h$; and some arrow $h$ out of the evaluation object is a dead end up to symmetry: for every arrow $m$ out of its target, $m\circ h=g\circ h$ for some symmetry $g$ there. Here: A constant map into the second object: every later arrow is another, its image under a permutation. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-09.*

### Holds □McKinsey.

The argument symmetric-dead-end-mckinsey at the identity of every reachable object gives McKinsey there, so McKinsey is necessary.

*General argument `arguments/symmetric-dead-end-necessary-mckinsey`. It requires that At every object reachable from the evaluation point the propositions are symmetric and some arrow out of it is a dead end up to symmetry, as in symmetric-dead-end. Here: At both objects, a constant map into the second object. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-09.*


## Notes

The point of the model is that boxed Boolean Completeness and boxed Actuality, and so Weak Rigid Comprehension, do not yield Rigid Comprehension. The gap is exactly the leading box of the inextensibility conjunct. The status of the unboxed BF schema at the base world is left unknown here: the draft's working comments report that higher-type instances fail there, which would make the schema fail, but its text does not. The source is a work in progress. Everything that implies these fails with them.

## History

The record's revision log before it was written as arguments.

- **2026-09-25** (Claude Fable 5.1 (Anthropic), prompted by Cian Dorr) — Added the failure of B for pure sentences; see the notes. Now violates: B for pure sentences.
- **2026-09-23** (Claude Fable 5.1 (Anthropic), prompted by Cian Dorr) — Recorded Truths are ND-necessary; see the notes. Now satisfies: Truths are ND-necessary.
- **2026-09-23** (Claude Fable 5.1 (Anthropic), prompted by Cian Dorr) — Recorded the failure of Relational Choice, at types (e→t) and e: a functional subrelation of the serial relation pairing each property with its members would be symmetric and finitely pinned, and a symmetry fixing its pinning set would carry its choice for the property of lying outside that set to a second choice. Cian Dorr’s observation that a choice cannot be finitely pinned; argument in the notes. Now violates: Relational Choice.
- **2026-09-23** (Claude Fable 5.1 (Anthropic), prompted by Cian Dorr) — Recorded the failure of Atomicity (type t), and with it of Strong Atomicity; see the notes. Now violates: Atomicity (type t).
- **2026-09-22** (Claude Fable 5.1 (Anthropic), prompted by Cian Dorr) — Fixed an interpretation of Σ (relational constants as top, individual constants as one fixed individual) and recorded the signature schemata it refutes, at Cian Dorr’s request. Now violates: Witnessed Possibility, Separated Structure, Independence (signature Σ), Maximalism (signature Σ).
- **2026-09-20** (Claude Fable 5.1 (Anthropic), prompted by Cian Dorr) — Added both Axioms of Infinity at Cian Dorr's direction. The individuals are the natural numbers and identity at the identity arrow is literal, so no numeral counts them. The propositions that a given individual is fixed by the arrow, one for each individual, are pairwise distinct, symmetric and pinned by that individual, so there are infinitely many propositions. The set of numerals at each type is invariant under every arrow, hence symmetric and pinned by the empty set, so finite cardinality is standard and no finite cardinality holds of the universal property at either type. Now satisfies: Axiom of Infinity (type e), Axiom of Infinity (type t).

## Sources

- **BC does not imply RC** — Cian Dorr, Boolean Completeness does not imply Rigid Comprehension, draft of 30 July 2026, Definition 39, p. 19; Proposition 40 and Proposition 41, p. 20; Remark 42, p. 21.

<p class='cert'>Record: <code>topics/classicism/models/symmetric-two-object-unpinned.yaml</code></p>

## Paper references

- **Proof: Boolean Completeness does not imply Rigid Comprehension.** Dorr, Cian. Boolean Completeness does not imply Rigid Comprehension. Unpublished draft in progress, 30 July 2026, 27 pages. All page, proposition and lemma locators for this source refer to that draft. Parts of the draft were drafted with AI assistance; its mathematical claims are attributed to the author. — Definition 39, p. 19; Proposition 40 and Proposition 41, p. 20; Remark 42, p. 21
- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — Appendix D, pp. 73–79. The per-object ideals that this construction uses, and the two-object models built on them.
