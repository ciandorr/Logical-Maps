# Symmetric ideally-full model: collapsers of a fixed pair, and a point [one individual; Σ true atom]

<p class='cert'>Model — Source: Misc.; produced by Cian Dorr (the construction), 29 October 2026; Claude Opus 5.5 (Anthropic), prompted by Cian Dorr (the verification); recorded by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 29 October 2026.</p>

## Package

- **BF.** The Barcan Formula at every type. The predicate formulation closes the formula schema using lambda abstraction.
- **□Strong Actuality.** Necessarily, there is a true strong atom: a true proposition that necessarily entails every proposition or its negation.
- **□Boolean Completeness (type t).** Necessarily, every property of propositions has a greatest lower bound.
- **Axiom of Infinity (type t).** There are not finitely many propositions. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **Actuality.** There is a true proposition that entails every true proposition.
- **Boolean Completeness.** Every property of entities of a relational type has a greatest lower bound in that type.
- **Analytic Necessitism.** If there could be a real number structure, there is a rigid one that is necessarily a real number structure: rigid numbers and reals, necessarily distinct, with rigid successor and membership. One sentence for each type $\sigma$.
- **Second-Order Analytic Necessitism.** If there could be a real number structure, there is a rigid one, necessarily a real number structure, together with represented powers of every arity up to $n$: rigid properties of rigid relations among the structure's numbers and reals that necessarily represent every relation on them. One sentence for each type $\sigma$ and each $n\ge1$.
- **Arithmetic Necessitism.** Given that necessarily zero is not a successor and successor is injective on numbers, the numbers at $\sigma$ form a rigid property. One sentence for each type $\sigma$.
- **.2.** The Geach axiom, or .2: whatever is possibly necessary is necessarily possible.
- **□.2.** Necessarily, whatever is possibly necessary is necessarily possible.
- **Truths are ND-necessary.** Every truth is ND-necessary, that is, necessary under the distinctness-preserving modality.
- **□Potential Infinity (type t).** Necessarily, for every natural number there could be at least that many propositions.
- **¬ □BF (type t).** Necessarily, if every proposition necessarily has a property, then necessarily every proposition has it.
- **¬ Atomicity (type t).** Every non-bottom proposition has an atom below it.
- **¬ Mathematical Possibilism.** At each admitted carrier type, every complete Boolean algebra whose carrier contains no power-closed subcollection strictly larger than the inexact ordinal benchmark over individuals is relationally order-isomorphic to the propositions entailing some proposition.
- **¬ .3.** The axiom .3: of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.
- **¬ □.3.** Necessarily, of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.
- **¬ □Axiom of Infinity (type e).** Necessarily, there are not finitely many individuals.
- **¬ □Axiom of Infinity (type t).** Necessarily, there are not finitely many propositions.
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
- **¬ McKinsey.** The McKinsey axiom: whatever is necessarily possible is possibly necessary.

## Definition

A symmetric ideally-full model in the sense of Dorr's draft (Definitions 15–18): each object $V$ carries a group $G_V$ of arrows $V\to V$, its [[symmetry-constraint|symmetries]], the arrows act on a base of points (usually the individuals), and the pinning sets at each object are its finite sets of base points. The relational domains hold exactly the symmetric intensions [[pinning|pinned down]] by a finite set.

A symmetric ideally-full model on two objects. $W_0$ has base $\mathbb N$ with a fixed pair $\{0,1\}$, and $W_1$ has base $\{0\}$. The arrows $W_0\to W_0$ are the permutations preserving $\{0,1\}$ setwise, the surjections $h$ with $h0=h1$ (the collapsers), and the constant maps $k_n$; there is one arrow $!:W_0\to W_1$, an arrow $c_n:W_1\to W_0$ with value $n$ for each $n$, and the identity of $W_1$. These are closed under composition: $c_n\circ!=k_n$, $!\circ c_n=1_{W_1}$, $h\circ c_n=c_{hn}$, and a composite with a collapser or a constant collapses $\{0,1\}$ and is a surjection or a constant. The symmetry group is the permutations preserving $\{0,1\}$ at $W_0$ and trivial at $W_1$. Both objects carry the ideal of finite sets. Evaluation point: $1_{W_0}$. $W_0$ is the one-object model [[symmetric-collapse-pair]], with a point added as in [[symmetric-two-object-all-maps]].

Individuals, fixed for this record: there is a single individual at every object. The arrows still act on the base as the construction says, and the base still supplies the pinning sets and the symmetry groups.

Interpretation of Σ, fixed for this record: one designated relational constant $c$ of type $\tau=\bar\sigma t$ denotes $\lambda\bar x\, .\,a$, where $a$ is the unique true atom of the model, the actual-world proposition, the symmetry group; a second designated constant $d$ of the same type denotes $\lambda\bar x\, .\,\neg a$; every other constant of Σ, of which there is at least one, is relational and denotes the top element of its type.

*A member of the group Symmetric ideally-full models, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds BF.

At every type, at $W_0$. Every arrow out of $W_0$ agrees on any finite set $S$ with a surjective arrow: a symmetry, a collapser and $!$ are surjective, and $k_n$ agrees on $S$ with the collapser sending $S\cup\{0,1\}$ to $n$ and the remaining points onto $\mathbb N$. So the argument of symmetric-two-object-all-maps applies: if $\forall x\,\Box Fx$ with $F$ pinned down by $S$, and $y$ is an entity at the target of an arrow $h$, take a surjective $h^{\prime}$ agreeing with $h$ on $S$; by the section construction of the group's argument barcan-surjective, $y=h^{\prime}\cdot x$ for an entity $x$ at $W_0$, so $y$ is in $F_{h^{\prime}}$, which is $F_h$.

*Address: `symmetric-collapse-pair-and-point-individuals-singleton-sigma-true-atom#barcan-at-root`. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-29.*

### Fails □BF (type t).

At $W_1$ a proposition is a set $A$ of points closed under the symmetries of $W_0$ (a union of the orbits $\{0,1\}$ and $\mathbb N\setminus\{0,1\}$), given as the $c_n$ with $n\in A$, together with a bit for $1_{W_1}$: eight propositions $q$. Their transports along $c_n$ are $c_n\cdot q=\{h:W_0\to W_0 : hn\in A\}$, with $!$ added if the bit is set. The intension $F$ of type $t\to t$ with all eight at $1_{W_1}$ and the eight $c_n\cdot q$ at each $c_n$ is pinned down by $\{0\}$ and symmetric, since $g\cdot(c_n\cdot q)=c_{gn}\cdot q$; so every proposition at $W_1$ necessarily has it. But at $c_2$ the proposition $\{h:h2=h3\}$, symmetric and pinned down by $\{2,3\}$, does not: it contains every constant map, so it could only be a $c_2\cdot q$ with $A=\mathbb N$, which contains the identity. So BF at type $t$ fails at $W_1$, which $!$ reaches.

*Address: `symmetric-collapse-pair-and-point-individuals-singleton-sigma-true-atom#barcan-fails-at-point`. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-29.*

### Holds □Strong Actuality, □Boolean Completeness (type t).

At $W_0$ the symmetry group is a true strong atom: its transport along a symmetry is itself, an atom, and along a collapser, a constant or $!$ it is empty. At $W_1$, which has eight propositions, Boolean Completeness holds at type $t$, and $\{1_{W_1}\}$ is a true strong atom: its transport along $c_n$ is $\{!\}$, an atom at $W_0$. Every world is an arrow into $W_0$ or $W_1$, so Strong Actuality and, with the group's argument boolean-completeness at $W_0$, Boolean Completeness at type $t$ are necessary.

*Address: `symmetric-collapse-pair-and-point-individuals-singleton-sigma-true-atom#point-actuality`. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-29.*

### Fails Atomicity (type t).

As in symmetric-collapse-pair: the proposition $\{h:W_0\to W_0 : h0=h1\}$ has no atom below it. A proposition $q$ below it containing $h$ and pinned down by $S\supseteq\{0,1\}$ contains every arrow agreeing with $h$ on $S$; for $x\notin S$ two collapsers agreeing with $h$ on $S$ send $x$ to $h0$ and outside $h[S]$ respectively, and they are separated by $\{h\in q : hx=h0\}$, symmetric and pinned down by $S\cup\{x\}$.

*Address: `symmetric-collapse-pair-and-point-individuals-singleton-sigma-true-atom#atomicity`. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-29.*

### Fails Mathematical Possibilism.

The symmetry group and the unique exit to the point give two atoms. A finite restriction of any remaining map, including a constant, extends to collapsers differing on a fresh merge. Mathematical Possibilism would require arbitrarily many propositional atoms by representing the finite power algebras.

*Write-up: [finite-scalar-atoms-exclude-mathematical-possibilism](finite-scalar-atoms-exclude-mathematical-possibilism.html). Address: `symmetric-collapse-pair-and-point-individuals-singleton-sigma-true-atom#finite-scalar-atom-obstruction`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-27.*

### Holds Axiom of Infinity (type t).

The propositions $C_{n,m}:=\{h : hn=hm\}$, that an arrow collapses $n$ and $m$, are symmetric, since relabelling the individuals of a world by a member of the symmetry group keeps identities among them, and each is pinned down by $\{n,m\}$; by the condition infinitely many of them are pairwise distinct, so there are infinitely many propositions. The set of numerals at type $t$ is fixed by every arrow, hence symmetric and pinned down by the empty set, so finite cardinality is standard and no finite cardinality holds of the universal property.

*From the group *Symmetric ideally-full models*, shared argument `symmetric-ideally-full#axiom-of-infinity-t`. It requires that There are infinitely many pairs of individuals such that, for any two of these pairs, some arrow collapses the one and not the other. Here: The pairs $\{n,m\}$ with $n,m\ge2$: a surjection that collapses $0$ with $1$ and $n$ with $m$, and nothing else, is an arrow. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-02.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Replaces the members' argument of 20 September (Claude Fable 5.1), which used the propositions $\{h : hn=n\}$ that an arrow fixes a given individual. Those are not symmetric when the symmetry group moves $n$: symmetry asks that $h\in p$ imply $g\circ h\in p$, and $(g\circ h)n=gn$.

### Holds Actuality.

The symmetry group is the smallest symmetric set of arrows containing the identity, and by the condition it is pinned down by a finite set, so it is a proposition in the domain, and an atom entailing every truth.

*Source: Boolean Completeness does not imply Rigid Comprehension, Proposition 24, p. 13; §7.1, p. 21; §8, pp. 23–26. From the group *Symmetric ideally-full models*, shared argument `symmetric-ideally-full#actuality`. It requires that The symmetry group, the smallest symmetric set of arrows containing the identity, is pinned down by a finite set. Here: Pinned down by $\{0,1\}$: an arrow into $W_0$ that does not collapse $0$ and $1$ is in the symmetry group, and every composite with an arrow that does collapses them; there is one arrow into $W_1$. By Cian Dorr, 2026-09-19.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* The three members' versions stated once; what pins the group down is each member's reason for meeting symmetry-group-pinned.

### Holds Boolean Completeness.

At every relational type: a property $F$ of type-$\tau$ entities has a least upper bound, the union of the hulls of its instances. Let $F$ be pinned down by $N\supseteq M_0$. For each instance $u$ of $F$ at the identity, its hull is the closure of $u$ under the arrows that $N$ does not separate from the identity, transported along the arrows agreeing with the identity on $N$; it is symmetric, pinned down by $N$ (by (B1), which splices an arrow agreeing with $h'$ on the instance's pinning set with $h$ on $N$), and an upper bound of $u$. Every upper bound $z$ of all the instances, pinned down by $N'$, contains every hull: given a member of a hull, (B2) supplies a symmetry fixing $N$ and moving the instance's pinning set off $N'$, whose image is again an instance (by the orbit lemma, Lemma 35), lying under $z$; and $z$, pinned down by $N'$, cannot tell the moved instance's tuple from the original. The union of the hulls is pinned down by $N$ and symmetric, so it is in the domain, and it is the least upper bound.

*Source: Boolean Completeness does not imply Rigid Comprehension, Theorem 36, p. 18; Corollary 37, p. 19. From the group *Symmetric ideally-full models*, shared argument `symmetric-ideally-full#boolean-completeness`. It requires that There is a finite set $M_0$ of individuals at the evaluation object such that: (B1) for every finite $M\supseteq M_0$ and every arrow $h$ from the evaluation object to itself that $M$ does not separate (some arrow $k\notin G$ agrees with $h$ on $M$, or $h\in G$), every arrow $h'$ agreeing with $h$ on $M$, and finite $P,Q$ with $P\cap Q\subseteq M$, some arrow agrees with $h'$ on $P$ and with $h$ on $Q$; and (B2) for finite $N\supseteq M_0$ and finite $P,Q$, some member of the symmetry group fixes $N$ pointwise and moves every member of $P$ outside $N$ off $Q$. The arrows in (B1) go from the evaluation object to any one object, and $M$ separates $h$ when every arrow agreeing with $h$ on $M$ is a member of the symmetry group of the evaluation object. These are the hypotheses of Dorr's main theorem (draft, Definitions 28–30, Theorem 36). Here: With $M_0=\{0,1\}$. (B1) For $M\supseteq\{0,1\}$, an arrow into $W_0$ agreeing with a symmetry on $M$ does not collapse the pair, so is a symmetry: the symmetries are separated, and an arrow $h$ that is not collapses the pair, as does any $h^{\prime}$ agreeing with it on $M$. For $P\cap Q\subseteq M$, prescribe $h^{\prime}$ on $P$, $h$ on $Q$ and $h0=h1$ on the pair (consistent, the pair lying in $M$), and extend to a surjection: it is a collapser. There is one arrow into $W_1$. (B2) As for symmetric-collapse-pair: a permutation fixing $N\supseteq\{0,1\}$ pointwise preserves the pair and moves the finitely many points of $P\setminus N$ off $Q$. By Cian Dorr, 2026-09-19.*

*Revised 2026-10-06 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* The draft's main theorem, which the all-surjections and collapse-pair models each applied in an argument of their own, stated once; what each member does to meet its hypotheses is its reason for meeting hull-conditions. Proved in Lean (SymBase.lub_of_hull).

*Revised 2026-10-06 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* No longer requires one-object-action-model: as the draft notes (proof of Proposition 40), nothing in the theorem uses a single object, pinning, separation, amalgamability and hulls all quantifying over arrows with a fixed target; the condition hull-conditions now says so.

### Holds Analytic Necessitism, Second-Order Analytic Necessitism.

Every instance; the several-object form of analytic-necessitism-symmetric-few-fixed-entities (write-up, §§1, 4 and 6). At types $e$, $t$ and $e^mt$ the instances are vacuous by the second condition. Every other type is $\bar\sigma t$ with an argument type $\sigma_i$ that is $t$ or relational. At an object $U$ with a sequence $p^U_n$ as in the third condition, the entities $\lambda\bar x\,.\,p^U_n$ of type $\sigma_i$ lie in pairwise distinct orbits $O^U_n$ under transport by $G_U$; let $S^U_A$ be the set of $\bar\sigma$-tuples at $U$ whose $i$th entry lies in $O^U_n$ for some $n\in A$, and at the other objects let $S^U_A$ be empty. Each $S^U_A$ is closed under transport by $G_U$, so the intension $d_A$ whose extension at every arrow into $U$ is $S^U_A$ is in the domain. Its transport along an arrow into $U'$ is the like intension at $U'$; these are pairwise distinct for distinct $A$, an object with a sequence being reachable from $U'$. The relations whose extension at an arrow into $U$ is a set of tuples of the $d_A$ of $U$, and the properties of those relations, depend only on the codomain, with values closed under $G_U$ (a member of $G_U$ carries the $d_A$ of $U$ to itself), so they are in the domain. The $d_A$ thus carry a structure that is at every arrow an isomorphic copy of the numbers and their sets, a real number structure there, rigid, with necessarily distinct numbers and reals and with represented powers of every arity. So Analytic Necessitism and its second-order form hold. No choice is used.

*Write-up: [analytic-necessitism-instance-by-instance](analytic-necessitism-instance-by-instance.html). General argument `arguments/analytic-necessitism-invariant-codomain-intensions`. It requires that Write $G_U$ for the symmetry group of an object $U$ (its identity alone in a model without symmetries), a group of arrows $U\to U$ acting on the domains at $U$ by transport. At every object reachable from the evaluation point the domain of each relational type holds every intension whose value at an arrow depends only on the arrow's codomain $U$ and is a set of tuples of entities at $U$ closed under transport by $G_U$; and identity at every type is literal at the identity arrow of the evaluation object. Here: Every pinning ideal contains $\varnothing$, and an intension whose value at an arrow depends only on the arrow's codomain is pinned down by $\varnothing$; if its value at each arrow into $U$ is closed under transport by $G_U$ it is symmetric, so it is in the domain at every object. The haecceity $j\mapsto\{j\cdot x\}$ of an entity of any type is symmetric and pinned down by the set pinning $x$, and two entities are identical at an identity arrow only if equal, so identity is literal there. It requires that At no object reachable from the evaluation point is there a real number structure at type $e$, at type $t$, or at a type $e^mt$ with $m\ge1$: as at an object with finitely many entities of these types, or at one whose entities are symmetric and finitely pinned and where only finitely many entities of each of these types are fixed by the symmetries fixing any given finite set of points (including some fixed finite set) pointwise (write-up analytic-necessitism-instance-by-instance, Lemma 6). Here: At $W_1$ these types have finitely many entities: the arrows out of it are its identity and the $c_n$, a symmetric proposition contains $c_n$ together with every $c_{g(n)}$, $g$ a symmetry of $W_0$, there is one individual, and an entity of type $e^mt$ is determined by whether it contains the one tuple tagged at the identity and by a set of orbits, under the symmetries of $W_0$, of tuples $(\bar x,n)$ tagged at $c_n$, of which there are finitely many. At $W_0$ every entity is symmetric and pinned down by a finite set, and Lemma 6 of the write-up analytic-necessitism- instance-by-instance applies with $F_0=\{0,1\}$: let $F\supseteq\{0,1\}$ be finite and let a proposition $p$, pinned down by $N$, be fixed by the symmetries fixing $F$ pointwise; it is then pinned down by $g(N)$ for each such $g$. Arrows $k,k^{\prime}:W_0\to W_0$ agreeing on $F$ are both permutations preserving the pair or both identify $0$ and $1$. Take $g$ with $g(N)\cap N\subseteq F$ and, in the first case, with $k^{\prime}(g(N\setminus F))$ disjoint from $k(N)$: in the first case the two restrictions are jointly injective and extend to a permutation preserving the pair, in the second a surjection agreeing with $k$ on $N$ and with $k^{\prime}$ on $g(N)$ is a collapser. So $p$ is pinned down by $F$ and, being symmetric, is one of finitely many. Likewise an entity of type $e^mt$ fixed by them is pinned down by $F$, with its extension at $k$ invariant under the symmetries fixing $k(F)$ pointwise; and the individuals fixed by them are the members of $F$. It requires that Write $G_U$ for the symmetry group of an object $U$. At some of the objects $U$ reachable from the evaluation point a sequence $p^U_1,p^U_2,\dots$ of propositions is given no two of which are carried to one another by transport along a member of $G_U$, and from every reachable object such an object is reachable. Here: At $W_0$, which is reachable from $W_1$: the propositions $E_n$ ($n\ge1$) that the arrow is constant on $\{0,\dots,n\}$, a set including the pair, symmetric and pinned down by that set. Transport along a symmetry $g$ carries being constant on $N$ to being constant on $g(N)$, and these differ for sets $N\ne N^{\prime}$ including the pair, a collapser constant on $N$ and injective off it with other values there being constant on no set not included in $N$. So $E_n$ and $E_m$ are in different orbits for $n\ne m$. By Claude Fable 5.2 (Anthropic), prompted by Cian Dorr; the codomain-intension construction at the relational types with rich argument tuples was suggested by Cian Dorr, 2026-12-12.*

### Holds Arithmetic Necessitism.

As the argument arithmetic-necessitism-extensionally-full, with the property of being a numeral supplied by pinning. The intension $Z$ whose value at each arrow $k$ out of the evaluation object is the set of numerals $\mathbf 0_\sigma,\operatorname{Suc}_\sigma\mathbf 0_\sigma,\ldots$ at the target of $k$ is pinned down by the empty set, its value depending on the arrow only through its target, and is symmetric, transport along a permutation of the points carrying numerals to numerals, as transport along any arrow does, numerals being closed terms; so it is in the domain, and so is its transport $k\cdot Z$ to any reachable object, whose extension there is exactly the numerals. Hence at every reachable object the numbers at $\sigma$, the instances of the least inductive property, are exactly the numerals, which transport to numerals; persistence and, given $\Box I^*_\sigma$, necessary distinctness are theorems of C, and inextensibility follows as in that argument. So Arithmetic Necessitism holds at every type. No choice is used.

*General argument `arguments/arithmetic-necessitism-finitely-pinned`. It requires that Write an entity of relational type at the evaluation object as its intension $k\mapsto Y_k$ over the arrows $k$ out of it, so that $Y\bar a$ holds at $k$ iff $k\cdot\bar a\in Y_k$; $Y$ is pinned down by a finite set $N$ of the points the arrows act on when $Y_k=Y_{k^{\prime}}$ for any arrows $k,k^{\prime}$ agreeing on $N$. Every entity in a domain is pinned down by a finite set, in the sense that $k\cdot x=k^{\prime}\cdot x$ for arrows agreeing on it, and the domain of each relational type at the evaluation object holds every intension pinned down by a finite set (in a symmetric model, every symmetric one). Here: The domains hold every symmetric intension pinned down by a finite set, and every entity in them is one. By Claude Fable 5.1 (Anthropic), prompted by Zachary Goodsell, 2026-10-23.*

### Fails .3.

Let $h\in p\setminus q$ and $h^{\prime}\in q\setminus p$. Since $p$ is persistent, every world after $h$ is in $p$, so $\Box p\land\neg q$ holds at $h$; symmetrically $\Box q\land\neg p$ holds at $h^{\prime}$. So $\Diamond(\Box p\land\neg q)\land\Diamond(\Box q\land\neg p)$ holds at the evaluation point, against .3. This is incomparable-dot-three without fullness: in a full model the sets of worlds after two incomparable arrows are such propositions, and in a restricted model it is enough that some persistent propositions cross, such as the sets of arrows identifying two given points.

*General argument `arguments/crossing-persistent-dot-three`. It requires that Two propositions $p,q$ at the evaluation object are persistent, $h\in p$ implying $m\circ h\in p$ for every arrow $m$ out of the target of $h$ (and likewise for $q$), and neither includes the other. Here: $p=\{k:k(1)=k(2)\}$ and $q=\{k:k(2)=k(3)\}$, symmetric, pinned down by finite sets, and persistent, since a later arrow keeps identified points identified; a surjection collapsing $\{0,1,2\}$ and nothing else is in $p\setminus q$, one collapsing $\{0,1\}$ and $\{2,3\}$ in $q\setminus p$. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails □.3.

The argument crossing-persistent-dot-three at the identity of that object refutes .3 there; an arrow into it is a world at which .3 fails.

*General argument `arguments/crossing-persistent-necessary-dot-three`. It requires that At some object reachable from the evaluation point, two persistent propositions neither of which includes the other, as in crossing-persistent-propositions. Here: At $W_0$, as in crossing-persistent-propositions. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Holds .2.

Suppose $\Box p$ holds at an arrow $h$, so $p$ holds at every $m\circ h$. Every arrow $h^{\prime}$ has a later world $m^{\prime}\circ h^{\prime}=m\circ h$ in common with $h$, at which $p$ holds; so $\Box\Diamond p$ holds at the evaluation point. This is .2, and no fullness is needed.

*General argument `arguments/directed-dot-two`. It requires that Any two arrows $h,h^{\prime}$ out of the evaluation object have a common later world: $m\circ h=m^{\prime}\circ h^{\prime}$ for some arrows $m,m^{\prime}$. Here: Every arrow out of $W_0$ leads to $k_0$. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-09.*

### Holds □.2.

The argument directed-dot-two at the identity of every reachable object gives .2 there, so .2 is necessary.

*General argument `arguments/directed-necessary-dot-two`. It requires that At every object reachable from the evaluation point, any two arrows $h,h^{\prime}$ out of it have a common later world, $m\circ h=m^{\prime}\circ h^{\prime}$ for some arrows $m,m^{\prime}$. Here: Out of $W_0$ every arrow leads to $k_0$; out of $W_1$ every arrow leads back to its identity, $!\circ c_n=1_{W_1}$. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-09.*

### Fails □Axiom of Infinity (type e).

At the identity arrow of a reachable object $v$ with $n$ individuals there are not $n+1$ individuals any two of which are distinct, distinctness implying literal distinctness, identity being reflexive. So the Infinity schema at type $e$ fails there, and with it the Axiom of Infinity at type $e$, which implies it in C (axiom-of-infinity-e-implies-infinity-e). A closed sentence holds at an arrow out of the evaluation object exactly when it holds at the identity arrow of the arrow's target (at the world seen, in a Kripke-style model), so the arrow into $v$ is a world at which the Axiom fails, and its necessitation fails at the evaluation point.

*General argument `arguments/finitely-many-individuals-somewhere`. It requires that Some object reachable from the evaluation point has finitely many individuals. Here: The object $W_1$, reached by $!$, has the single individual $0$ (with either choice of individuals). By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-31.*

### Fails □Axiom of Infinity (type t).

As for individuals (finitely-many-individuals-somewhere), at type $t$: at the identity arrow of a reachable object with $n$ propositions the Infinity schema at type $t$ fails, and so does the Axiom of Infinity at type $t$, which implies it in C (axiom-of-infinity-t-implies-infinity-t); so its necessitation fails at the evaluation point.

*General argument `arguments/finitely-many-propositions-somewhere`. It requires that Some object reachable from the evaluation point has finitely many propositions. Here: At $W_1$, reached by $!$, every set of arrows is pinned down by the base $\{0\}$, and a symmetric one is a union of the orbits $\{1_{W_1}\}$, $\{c_0,c_1\}$ and $\{c_n:n\ge2\}$ under post-composition with the permutations preserving $\{0,1\}$: there are eight propositions. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-31.*

### Holds Truths are ND-necessary.

For a true $p$, $a\le p$, since $a$ entails every truth. Take $q:=a$ in the definition of $\Box_{\ne}p$: at a world in $a$, $p$ holds; at a world outside $a$, $\Diamond a$ fails. So every truth is $\Box_{\ne}$-necessary.

*General argument `arguments/nd-necessity-isolated-actual-world`. It requires that The actual-world proposition $a$ is in the domain and entails every truth, and no world outside $a$ sees a world in $a$. Here: The actual-world proposition is the symmetry group, pinned down by $\{0,1\}$; every world outside it is a collapser, a constant or $!$, and every composite with one of these collapses $\{0,1\}$ or lands in $W_1$. By Claude Fable 5.1 (Anthropic), prompted by Cian Dorr, 2026-09-23.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* The finite-support, symmetric and full action models' copies (eight records) stated once for the topic; what varied, why no world outside the actual world sees back into it, is each record's reason for meeting actual-world-isolated.

### Holds □Potential Infinity (type t).

As for individuals (the argument necessary-potential-infinity-individuals), at type $t$. Let $v$ be an object reachable from the evaluation point, and $u$ an object with infinitely many propositions to which $v$ has an arrow. The Axiom of Infinity at type $t$ holds at the identity arrow of $u$, by the argument necessary-axiom-of-infinity-propositions at the reachable object $u$; so it holds at the arrow from $v$ to $u$, and Possible Infinity (type $t$) holds at the identity arrow of $v$. Potential Infinity (type $t$) follows from it in C ([[possible-infinity-t-implies-potential-infinity-t]]), and the model is a model of C. So Potential Infinity holds at the identity arrow of every reachable object, and its necessitation at the evaluation point. No choice is used.

*General argument `arguments/necessary-potential-infinity-propositions`. It requires that At every object $v$ reachable from the evaluation point, and for $\sigma=e$ and $\sigma=t$: identity at type $\sigma$ is literal at the identity arrow of $v$, and some entity of type $(\sigma t)t$ in the domain at $v$ holds, at the identity arrow of $v$, of exactly those entities of type $\sigma t$ in the domain there whose extension at that arrow is finite. Extensional fullness at every object gives this, and so does codomain-intensions, the intension with value $S_U$ at every arrow into $U$ being in the domain for any sets $S_U$. Here: Every object's domains hold the symmetric intensions pinned down by a finite set. The intension holding at each arrow, into $U$, of exactly the entities of type $\sigma t$ at $U$ with finite extension at $1_U$ depends only on the codomain and is preserved by the symmetries, which preserve finiteness, so it is symmetric and pinned down by $\emptyset$; the haecceity of an entity is symmetric and pinned down by the set pinning the entity, so identity is literal. It requires that Every object reachable from the evaluation point has an arrow to an object with infinitely many propositions. Here: $W_0$ has infinitely many propositions, the $C_{n,m}$ of the shared argument axiom-of-infinity-t, and $W_1$ has the arrows $c_n$ to $W_0$. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*

### Fails Axiom of Infinity (type e), Infinity Schema (type e), Possible Infinity (type e).

No two individuals are distinct, and the numeral $\operatorname{Suc}_e\mathbf{0}_e$ holds of the universal property at type $e$ at every world.

*General argument `arguments/one-individual`. It requires that There is exactly one individual, at every world. Here: There is a single individual at every object. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-02.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic.

### Fails Potential Infinity (type e).

The numeral $\operatorname{Suc}_e\operatorname{Suc}_e\mathbf{0}_e$, a finite cardinality, holds of no property at any world: a property it holds of has two distinct instances, and no two individuals are distinct. So Potential Infinity (type $e$) fails, at that number. This is the strongest of the failures of infinity at type $e$ in such a model, the Axiom of Infinity and Possible Infinity each implying Potential Infinity.

*General argument `arguments/potential-infinity-one-individual`. It requires that There is exactly one individual, at every world. Here: There is a single individual at every object. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*

### Fails B for sentences of Σ.

B for sentences of Σ fails: the Σ-sentence $\forall\bar x\, .\,c\bar x$ denotes $a$, which is true, and under an arrow from which no world in $a$ is accessible $\Diamond a$ is false, so $\Box\Diamond a$ fails.

*General argument `arguments/sigma-true-atom-b`. It requires that Σ has a designated relational constant $c$ of type $\tau=\bar\sigma t$ denoting $\lambda\bar x\, .\,a$, where $a$ is the actual-world proposition, the unique true atom, and a second designated constant $d$ of the same type denoting $\lambda\bar x\, .\,\neg a$; every other constant, of which there is at least one, is relational and denotes the top element of its type. Here: This is the interpretation. It requires that The actual-world proposition $a$, the strongest truth, is in the domain; it is necessary at no world, and some arrow $k$ out of the evaluation object takes it to a proposition false at $k$'s target ($1\notin k\cdot a$). Here: The symmetry group is in the domain; from every world a collapser leads outside it, and a collapser carries it to the empty proposition. It requires that Some world sees no world at which the actual-world proposition is true. Here: A collapser, or $!$; no composite with either is in the symmetry group. By Claude Fable 5.1 (Anthropic), at Cian Dorr’s request, 2026-09-22.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* The B clause of the records' Σ-as-true-atom argument, stated once for the topic.

### Fails Modal Freedom (signature Σ).

Let $P(X)$ be the pure formula $\forall\bar x\, .\,X\bar x$. Then $P(c)$ denotes $a$, which is true, so possible, and $P(d)$ denotes $\neg a$, which is possible because the actual world is contingent. But $P(c)\land P(d)$ denotes $a\land\neg a$, which is impossible. Since $c$ and $d$ are distinct constants, this is a failing instance of Modal Freedom (signature Σ). The second constant changes no other verdict: $d$ denotes what $\neg c$ does, so every sentence of the signature means what one without $d$ means.

*General argument `arguments/sigma-true-atom-modal-freedom`. It requires that Σ has a designated relational constant $c$ of type $\tau=\bar\sigma t$ denoting $\lambda\bar x\, .\,a$, where $a$ is the actual-world proposition, the unique true atom, and a second designated constant $d$ of the same type denoting $\lambda\bar x\, .\,\neg a$; every other constant, of which there is at least one, is relational and denotes the top element of its type. Here: This is the interpretation. It requires that The actual-world proposition $a$, the strongest truth, is in the domain; it is necessary at no world, and some arrow $k$ out of the evaluation object takes it to a proposition false at $k$'s target ($1\notin k\cdot a$). Here: The symmetry group is in the domain; from every world a collapser leads outside it, and a collapser carries it to the empty proposition. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-02.*

### Fails No Contingency (signature Σ), Witnessed Possibility, Separated Structure, Independence (signature Σ), Maximalism (signature Σ).

No Contingency (signature Σ) fails, since the Σ-sentence $\forall\bar x\, .\,c\bar x$ denotes $a$, true and contingent; Witnessed Possibility fails for the pure formula $x=\top_\tau$, witnessed by $\top_\tau$, since $\Diamond(c=\top_\tau)$ is $\Diamond\Box a$ and $a$ is necessary at no world; Separated Structure fails with it, being equivalent to Possibly Witnessed Possibility; Independence (signature Σ) and Distinctness Maximalism (signature Σ) fail through the other relational constants: such a constant $c'$ of type $\tau'$ denotes what the closed pure term $\top_{\tau'}$ denotes, and $c'=\top_{\tau'}$ is a true identity that C(Σ) does not prove. These two failures need only the other constants, not the designated ones.

*General argument `arguments/sigma-true-atom`. It requires that Σ has a designated relational constant $c$ of type $\tau=\bar\sigma t$ denoting $\lambda\bar x\, .\,a$, where $a$ is the actual-world proposition, the unique true atom, and a second designated constant $d$ of the same type denoting $\lambda\bar x\, .\,\neg a$; every other constant, of which there is at least one, is relational and denotes the top element of its type. Here: This is the interpretation. It requires that The actual-world proposition $a$, the strongest truth, is in the domain; it is necessary at no world, and some arrow $k$ out of the evaluation object takes it to a proposition false at $k$'s target ($1\notin k\cdot a$). Here: The symmetry group is in the domain; from every world a collapser leads outside it, and a collapser carries it to the empty proposition. By Claude Fable 5.1 (Anthropic), at Cian Dorr’s request, 2026-09-22.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* The verbatim copies in ten records (finite-support, symmetric and full action models) stated once for the topic. Its B clause is now sigma-true-atom-b, which needs an arrow from which the actual world is out of reach. "$a$ is fixed by no arrow but the identity" became "some arrow does not fix $a$": in a symmetric model the actual-world proposition is the symmetry group, which its members fix, and the conclusion needs only the weaker claim.

*Revised 2026-12-12 by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr:* Dropped the closing remark that no closed pure term denotes $\lambda\bar x\, .\,a$. It is false in some models meeting the conditions: in the full two-object chain $W_0\to W_1$ the closed pure sentence $\exists p\,(\Diamond p\wedge\Diamond\neg p)$ denotes the actual-world proposition. No verdict depended on it (found by the Lean work of 12 December 2026).

### Fails McKinsey.

Every world sees a $p$-world and a $\neg p$-world, so $\Box\Diamond p\land\Box\Diamond\neg p$, against McKinsey.

*General argument `arguments/split-by-a-point-mckinsey`. It requires that For some point $a$ and set $E$ of points, the set $p$ of arrows $h$ out of the evaluation object with $h(a)\in E$ is in the domain, and after every arrow there are a later arrow in $p$ and a later arrow outside it. Here: $a$ any point, $E$ the fixed pair: every world sees $k_0$, with value in the pair, and $k_2$, with value outside it. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-09.*


## Notes

Cian Dorr's suggestion of 29 October 2026: the one-object model symmetric-collapse-pair as $W_0$, with a point $W_1$ added as in symmetric-two-object-all-maps. The constant maps forced by composition do not spoil BF at $W_0$, since each agrees on any finite set with a surjective collapser. BF, Boolean Completeness, and necessarily Strong Actuality and Boolean Completeness at type $t$, hold at $W_0$; BF at type $t$ fails at $W_1$.

## Sources

- **Dorr 29 Oct** — Cian Dorr, construction of 29 October 2026, in conversation with Claude Opus 5.5 (Anthropic).
- **BC does not imply RC** — Cian Dorr, Boolean Completeness does not imply Rigid Comprehension, draft of 30 July 2026, §3.1, p. 9 (Base 2); Definitions 15–18, p. 8; Theorem 36, p. 18.

<p class='cert'>Record: <code>topics/classicism/models/symmetric-collapse-pair-and-point.yaml</code></p>

## Paper references

- **Background: Boolean Completeness does not imply Rigid Comprehension.** Dorr, Cian. Boolean Completeness does not imply Rigid Comprehension. Unpublished draft in progress, 30 July 2026, 27 pages. All page, proposition and lemma locators for this source refer to that draft. Parts of the draft were drafted with AI assistance; its mathematical claims are attributed to the author. — §3.1, p. 9; Definitions 15–18, p. 8; Theorem 36, p. 18. Base 2, which is the object $W_0$ here, and the hull theorem.
