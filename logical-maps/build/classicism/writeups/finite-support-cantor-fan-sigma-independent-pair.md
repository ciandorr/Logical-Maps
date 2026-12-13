# Finitely pinned action model: Cantor fan of terminal worlds [Σ independent pair]

<p class='cert'>Model — Source: Misc.; produced by Claude Fable 5.1 (Anthropic), prompted by Cian Dorr, 25 October 2026 (the construction, as a model of Self-Atomicity without Atomicity); recorded by Claude Fable 5.1 (Anthropic), prompted by Cian Dorr, 25 October 2026.</p>

## Package

- **□Self-Atomicity.** Necessarily, at each relational type, every possible entity (one distinct from bottom) is entailed by a self-atom: a possible entity that necessarily, if instantiated, is an atom.
- **□Atoms are self-atoms.** Necessarily, at each relational type, every atom is a self-atom: necessarily, if it is instantiated, it is an atom.
- **□Atoms are strong atoms.** Necessarily, at each relational type, every atom is a strong atom: it necessarily entails every entity of the type or its negation.
- **BF (type t).** If every proposition necessarily has a property, then necessarily every proposition has it.
- **Necessity of Arithmetic.** Every arithmetical sentence is either necessarily true or necessarily false, given that possibly zero is not a successor and successor is injective on numbers, where the numbers are the finite cardinalities of properties of a type $\sigma$. One sentence for each type $\sigma$ and each arithmetical sentence at $\sigma$.
- **□Well-Ordering.** Necessarily, every type, including e, is well-ordered by some relation.
- **Arithmetic Necessitism.** Given that necessarily zero is not a successor and successor is injective on numbers, the numbers at $\sigma$ form a rigid property. One sentence for each type $\sigma$.
- **McKinsey.** The McKinsey axiom: whatever is necessarily possible is possibly necessary.
- **□McKinsey.** Necessarily, whatever is necessarily possible is possibly necessary.
- **Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **Axiom of Infinity (type e).** There are not finitely many individuals. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **Infinity Schema (type e).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **Axiom of Infinity (type t).** There are not finitely many propositions. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **Infinity Schema (type t).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **□Intensional Choice.** Necessarily, if a property is necessarily instantiated, then some property entailing it is necessarily uniquely instantiated.
- **Grz.** The Grzegorczyk axiom: every truth could be true and necessarily impossible if false.
- **□Grz.** Necessarily, every truth could be true and necessarily impossible if false.
- **Truths are ND-necessary.** Every truth is ND-necessary, that is, necessary under the distinctness-preserving modality.
- **□Relational Choice.** Necessarily, every serial binary relation has a functional subrelation.
- **□Transversal Choice.** Necessarily, every equivalence relation, at any type including e, has a transversal, that is, a property with exactly one instance in each of its cells.
- **Necessity of Second-Order Analysis.** Every second-order analytical sentence is either true in every real number structure in every possible world or false in every real number structure in every possible world. One sentence for each type $\sigma$ and each second-order analytical sentence.
- **Strong Actuality.** There is a true strong atom: a true proposition that necessarily entails every proposition or its negation.
- **□Strong Actuality.** Necessarily, there is a true strong atom: a true proposition that necessarily entails every proposition or its negation.
- **Transversal Choice.** Every equivalence relation, at any type including e, has a transversal, that is, a property with exactly one instance in each of its cells.
- **¬ Atomicity (type t).** Every non-bottom proposition has an atom below it.
- **¬ Self-atoms are atoms (type t).** Every self-atom is an atom.
- **¬ ND (type t).** Distinct propositions are necessarily distinct.
- **¬ 5.** Every possible proposition is necessarily possible.
- **¬ Boolean Completeness (type t).** Every property of propositions has a greatest lower bound.
- **¬ Countable Boolean Completeness (type t).** Every countable property of propositions has a least upper bound, where a property is countable relative to a type $\sigma$ when it injects into the finite cardinalities of properties of type $\sigma$; one instance for each $\sigma$.
- **¬ Mathematical Possibilism.** At each admitted carrier type, every complete Boolean algebra whose carrier contains no power-closed subcollection strictly larger than the inexact ordinal benchmark over individuals is relationally order-isomorphic to the propositions entailing some proposition.
- **¬ B for pure sentences.** The B instance for every closed sentence in the pure language.
- **¬ □Potential Infinity (type e).** Necessarily, for every natural number there could be at least that many individuals.
- **¬ □Potential Infinity (type t).** Necessarily, for every natural number there could be at least that many propositions.
- **¬ Finite Rigidity.** Every rigid relation, including a proposition, is finite.
- **¬ □Axiom of Infinity (type e).** Necessarily, there are not finitely many individuals.
- **¬ □Axiom of Infinity (type t).** Necessarily, there are not finitely many propositions.
- **¬ Modal Freedom (signature Σ).** For pure formulas P and Q with free variables among the disjoint tuples x and y, and distinct constants c and d of matching types, if P is possible at c and Q is possible at d then P and Q are jointly possible there.
- **¬ No Contingency (signature Σ).** Each closed sentence of the language of the fixed signature Sigma, if true, is necessary. A sentence schema, standing to No Pure Contingency as Possibility Maximalism (signature Σ) stands to Possibility Maximalism (pure).
- **¬ .2.** The Geach axiom, or .2: whatever is possibly necessary is necessarily possible.

## Definition

An ideally full action model in the sense of Classicism, Appendix D (Definitions D.1–D.3): the arrows out of each object act on a set of points, each object carries an ideal of pinning sets of points, and an entity at an object is in the domain just when it is [[pinning|pinned down]] by a set in the ideal. A proposition is thus a set of arrows whose membership depends only on the arrows’ values on some pinning set, and an entity of a higher type is an applicative behaviour profile pinned down by one in the same sense. By Proposition D.4 it is a model of C. The category, its objects and its evaluation point are the member's. Its arrows are functions between the objects' sets of points, which are the individuals there unless the member says otherwise, and the pinning sets at each object are its finite sets of points.

The category has two objects $W_0$ and $V$; its non-identity arrows are $k_u:W_0\to V$, one for each $u\in2^{\mathbb N}$, so $V$ is terminal and every composite is an identity or some $k_u$. The individuals are $\mathbb N$ at $W_0$ and $\{0,1\}$ at $V$, and $k_u$ acts on them as $u$. The domain of propositions at $W_0$ therefore consists of the sets of arrows pinned down by a finite $N\subseteq\mathbb N$: the sets $p$ such that $k_u\in p$ and $u^{\prime}|_N=u|_N$ imply $k_{u^{\prime}}\in p$, that is, $\{1\}$ or not together with a clopen subset of Cantor space; at $V$ the domain is $\{\varnothing,\{1_V\}\}$. Evaluation point: $1_{W_0}$. The individuals at each object are its points, moved by the arrows as described.

Interpretation of Σ, fixed for this record: Σ is two propositional constants $c, d$ denoting the propositions $p, q$ given for this record under the condition independent-pair.

*A member of the group Ideally full (pinned) action models, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds □Self-Atomicity, □Atoms are self-atoms, □Atoms are strong atoms.

At $W_0$ an entity of a relational type is a pinned intension $I$, a set of pairs $\langle k,\bar a\rangle$. Its pairs at $1_{W_0}$ form singletons $\{\langle1,\bar a\rangle\}$, each pinned down by $\varnothing$ (its transport along every $k_u$ is empty), which are atoms, self-atoms and strong atoms, the transport being empty. Its pairs at arrows $k_u$ form sets $\{\langle k_u,b_u\rangle : u\in C\}$ with $C$ clopen and $b_u$ depending on finitely many coordinates of $u$; such a set is pinned, and it is a self-atom, since at each $k_u$ it becomes $\{\langle1_V,b_u\rangle\}$, an atom of the full domain at $V$. So every possible entity at $W_0$ has a self-atom below it. No atom lies over the $k_u$: a nonempty pinned set over a cylinder splits by a further coordinate. So at $W_0$ the atoms are the singletons at $1_{W_0}$, which are self-atoms and strong atoms. At $V$ the domain is full with one arrow, so all three principles hold there; hence all three are necessary.

*By Claude Fable 5.1 (Anthropic), prompted by Cian Dorr, 25 October 2026.*

### Fails Atomicity (type t), Self-atoms are atoms (type t).

The proposition $\neg\{1_{W_0}\}$, the set of all $k_u$, is possible and pinned down by $\varnothing$, and no atom lies below it: a nonempty pinned subset contains a cylinder, which splits into two nonempty cylinders. So Atomicity (type t) fails. The same set is a self-atom that is not an atom, so Self-atoms are atoms (type t) fails.

*By Claude Fable 5.1 (Anthropic), prompted by Cian Dorr, 25 October 2026.*

### Holds BF (type t).

Each $k_u$ acts surjectively at type $t$, the two propositions at $V$ being the transports of $\varnothing$ and of the set of all arrows; so BF (type t) holds at $W_0$ (Classicism, Proposition 3.24(ii)).

*By Claude Fable 5.1 (Anthropic), prompted by Cian Dorr, 25 October 2026.*

### Fails ND (type t), 5.

$k_u$ sends both $\varnothing$ and $\{1_{W_0}\}$ to $\varnothing$, so it is not injective at type $t$ and ND (type t) fails (Proposition 3.24(i)). And $\Diamond\{1_{W_0}\}$ is true while $\Box\Diamond\{1_{W_0}\}$ is false, every $k_u$ transporting $\{1_{W_0}\}$ to $\varnothing$; so 5 fails.

*By Claude Fable 5.1 (Anthropic), prompted by Cian Dorr, 25 October 2026.*

### Holds Necessity of Arithmetic.

$V$ is a one-world full model with finitely many entities of every type, so $I_\sigma$ fails at the worlds into $V$; $W_0$ is extensionally full with infinitely many individuals and propositions, so arithmetic is standard there.

*Address: `finite-support-cantor-fan-sigma-independent-pair#necessity-of-arithmetic`. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, in a trawl for cheaply settled verdicts; checked by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-29.*

### Holds □Well-Ordering.

At $W_0$ extensional fullness makes a well-order of the domain at the identity an extension there; $V$ is finite and full.

*Address: `finite-support-cantor-fan-sigma-independent-pair#well-ordering`. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, in a trawl for cheaply settled verdicts; checked by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-29.*

### Fails Boolean Completeness (type t), Countable Boolean Completeness (type t), Mathematical Possibilism, B for pure sentences.

The propositions at $W_0$ are $\{1_{W_0}\}$ or not with a clopen subset of Cantor space, so the family $a_{2m}$ of finite-support-sections-and-projection has no least upper bound; it is countable relative to $e$, the numerals at $e$ being standard and distinct, and the relation pairing $a_{2m}$ with the $m$th numeral being an extension. $\{1_{W_0}\}$ is the only atom, so no proposition has exactly four below it, though $\bot$, $\{1_{W_0}\}$, its negation and $\top$ form a complete algebra. And there are at least three individuals at $W_0$ and not at $V$, which every $k_u$ sees alone.

*Address: `finite-support-cantor-fan-sigma-independent-pair#boolean-completeness-t`. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, in a trawl for cheaply settled verdicts; checked by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-29.*

### Holds Arithmetic Necessitism.

The numbers at a type $\sigma$ are the instances of $\mathbb N_\sigma$, the least property containing $\mathbf 0_\sigma$ and closed under $\operatorname{Suc}_\sigma$ (Background); the numerals $\mathbf 0_\sigma$, $\operatorname{Suc}_\sigma\mathbf 0_\sigma,\ldots$ are closed terms, so each denotes at every object, and transport along an arrow carries its denotation at the source to its denotation at the target. At any object $v$ reachable from the evaluation point, extensional fullness gives a property whose extension at $v$ is exactly the numerals there; it contains $\mathbf 0_\sigma$ and is closed under successor, so the numbers at $v$ are exactly the numerals, every numeral being an instance of every inductive property. Persistence of $\mathbb N_\sigma$ and, given $\Box I^*_\sigma$, the necessary distinctness of the numbers are theorems of C (the proof of necessary-rigid-comprehension-implies-arithmetic-necessitism). Inextensibility, $\Box\forall X\,.\,(\forall n\,.\,\mathbb N_\sigma n\to\Box Xn)\to\mathbb N_\sigma\le X$: at a reachable $v$ and for an arrow $j$ from $v$ to $u$, the numbers at $u$ are the numerals there, which are the transports along $j$ of the numbers at $v$, so any $X$ that necessarily holds of the numbers at $v$ holds at $u$ of the numbers there. So $\mathbb N_\sigma$ is rigid, and Arithmetic Necessitism holds at every type. No choice is used.

*General argument `arguments/arithmetic-necessitism-extensionally-full`. It requires that The model is extensionally full at every object: every set of tuples from the domains at an object is the extension, at the identity arrow, of an element of the domain of the matching relational type there. Here: At $W_0$ the identity is the only arrow into $W_0$, so an intension with any value at the identity and $\varnothing$ at the $k_u$ is pinned down by $\varnothing$; at $V$ the domain is full. By Claude Fable 5.1 (Anthropic), prompted by Zachary Goodsell, 2026-10-23.*

### Fails □Potential Infinity (type e).

Let $v$ and $n$ be as the condition says. By the argument boundedly-many-individuals, with $v$ in place of the evaluation object, Potential Infinity (type $e$) fails at the identity arrow of $v$: the numeral $\operatorname{Suc}^{n+1}_e\mathbf 0_e$ is a finite cardinality there and holds of no property at the identity arrow of any object reachable from $v$. A closed sentence holds at an arrow out of the evaluation object exactly when it holds at the identity arrow of the arrow's target (at the world seen, in a Kripke-style model), so the arrow into $v$ is a world at which Potential Infinity fails, and its necessitation fails at the evaluation point. No choice is used.

*General argument `arguments/boundedly-many-individuals-somewhere`. It requires that There are an object $v$ reachable from the evaluation point and a natural number $n$ such that every object reachable from $v$ has at most $n$ individuals. Here: The terminal object $V$, reached by every $k_u$, has the two individuals $0$ and $1$, and only its identity leaves it. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*

### Fails □Potential Infinity (type t).

As for individuals (the argument boundedly-many-individuals-somewhere), at type $t$. With $v$ and $n$ as the condition says, the numeral $\operatorname{Suc}^{n+1}_t\mathbf 0_t$ is a finite cardinality at $v$ and holds of no property of propositions at the identity arrow of any object reachable from $v$, so Potential Infinity (type $t$) fails at the identity arrow of $v$, and at the arrow into $v$; its necessitation fails at the evaluation point. No choice is used.

*General argument `arguments/boundedly-many-propositions-somewhere`. It requires that There are an object $v$ reachable from the evaluation point and a natural number $n$ such that every object reachable from $v$ has at most $n$ propositions. Here: The terminal object $V$, reached by every $k_u$, has the two propositions $\varnothing$ and $\{1_V\}$, and only its identity leaves it. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*

### Holds McKinsey.

At a dead end $h$ the only world seen is $h$ itself, so for every proposition $p$ at the evaluation object, $\Box p$ holds at $h$ if $p$ does and $\Box\neg p$ if not. So $\Diamond(\Box p\lor\Box\neg p)$ holds at the evaluation point for every $p$: the settled form of McKinsey. No fullness is needed.

*General argument `arguments/dead-end-mckinsey`. It requires that Some arrow $h$ out of the evaluation object is a dead end, a world that sees only itself: $m\circ h=h$ for every arrow $m$ out of its target. Here: Each $k_u$, since $V$ has only its identity. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-09.*

### Holds □McKinsey.

The argument dead-end-mckinsey at the identity of every reachable object gives McKinsey there; a closed sentence holds at an arrow out of the evaluation object just when it holds at the identity of the arrow's target, so McKinsey is necessary.

*General argument `arguments/dead-end-necessary-mckinsey`. It requires that Out of every object reachable from the evaluation point there is a dead-end arrow $h$, with $m\circ h=h$ for every arrow $m$ out of its target. Here: Each $k_u$ out of $W_0$; the identity of $V$. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-09.*

### Fails Finite Rigidity.

Call an intension *codomain-constant* if its value at an arrow depends only on the arrow's codomain. Transport keeps such an entity codomain-constant, with the same value at each codomain. Let $C$ be the codomain-constant entity of type $(et)t$ whose value at each arrow is the set of codomain-constant properties of individuals at the arrow's codomain. $C$ is rigid. It is persistent, since transport keeps a property codomain-constant. For inextensibility at a world $k$ into $U$: every codomain-constant property $B$ at $U$ is $k\cdot Y$ for the codomain-constant $Y$ at the evaluation object whose value at an arrow is $B$'s value at that arrow's codomain (empty at codomains not reachable from $U$), and $Y$ is a current member of $C$; so a tester necessarily true of the members of $C$ is true at $k$ of every member of $C$ there, and likewise at every world. The actual extension of $C$ is infinite, since each set of the infinitely many individuals is the value at the identity of a codomain-constant property. Nor is $C$ [[finite-relations|finite]] in the model: the codomain-constant property of cardinalities true, at each arrow, of those that hold at the identity of its codomain only of relations with finite extension there holds of $\mathbf 0$ and is closed under successor, so a finite cardinality holding of $C$ would give it a finite extension. So Finite Rigidity fails at type $(et)t$.

*General argument `arguments/finite-rigidity-codomain-constants-individuals`. It requires that At every object reachable from the evaluation point, the domain contains every intension whose value at an arrow depends only on the arrow's codomain. Here: An intension depending only on the codomain is pinned down by $\varnothing$, and the model is ideally full. It requires that There are infinitely many individuals at the evaluation world. Here: The individuals at $W_0$ are the natural numbers. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-07.*

### Fails Finite Rigidity.

As in [[finite-rigidity-codomain-constants-individuals]], with propositions in place of individuals: the codomain-constant entity $C$ of type $(tt)t$ whose value at each arrow is the set of codomain-constant properties of propositions at the arrow's codomain is rigid, its actual extension is infinite since each set of the infinitely many propositions is the value at the identity of such a property, and it is not [[finite-relations|finite]] in the model. So Finite Rigidity fails at type $(tt)t$.

*General argument `arguments/finite-rigidity-codomain-constants-propositions`. It requires that At every object reachable from the evaluation point, the domain contains every intension whose value at an arrow depends only on the arrow's codomain. Here: An intension depending only on the codomain is pinned down by $\varnothing$, and the model is ideally full. It requires that There are infinitely many propositions at the evaluation world. Here: The clopen subsets of Cantor space. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-07.*

### Fails □Axiom of Infinity (type e).

At the identity arrow of a reachable object $v$ with $n$ individuals there are not $n+1$ individuals any two of which are distinct, distinctness implying literal distinctness, identity being reflexive. So the Infinity schema at type $e$ fails there, and with it the Axiom of Infinity at type $e$, which implies it in C (axiom-of-infinity-e-implies-infinity-e). A closed sentence holds at an arrow out of the evaluation object exactly when it holds at the identity arrow of the arrow's target (at the world seen, in a Kripke-style model), so the arrow into $v$ is a world at which the Axiom fails, and its necessitation fails at the evaluation point.

*General argument `arguments/finitely-many-individuals-somewhere`. It requires that Some object reachable from the evaluation point has finitely many individuals. Here: The terminal object $V$, reached by every $k_u$, has the two individuals $0$ and $1$. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-31.*

### Fails □Axiom of Infinity (type t).

As for individuals (finitely-many-individuals-somewhere), at type $t$: at the identity arrow of a reachable object with $n$ propositions the Infinity schema at type $t$ fails, and so does the Axiom of Infinity at type $t$, which implies it in C (axiom-of-infinity-t-implies-infinity-t); so its necessitation fails at the evaluation point.

*General argument `arguments/finitely-many-propositions-somewhere`. It requires that Some object reachable from the evaluation point has finitely many propositions. Here: The terminal object $V$, reached by every $k_u$, has the two propositions $\varnothing$ and $\{1_V\}$. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-31.*

### Holds Independence (signature Σ). Fails Modal Freedom (signature Σ), No Contingency (signature Σ).

Let $c,d$ denote $p,q$. A closed pure term denotes, relative to an arrow $h$, an entity depending only on $h$'s target (Classicism, §3.5, p. 58), and its denotation relative to $h$ is the transport along $h$ of its denotation at the evaluation point. So for a closed pure term $A$ and arrows $k,k'$ out of the evaluation object with a common target, $k\cdot A=k'\cdot A$; and transport commutes with application, $k\cdot(A\,x)=(k\cdot A)(k\cdot x)$. Hence two such arrows that agree on $x$ agree on $A$ and on $A\,x$. By (2), $k\cdot q\ne k'\cdot q$ while $k$ and $k'$ agree on $p$, so $q\ne A$ and $q\ne A\,p$ for every closed pure $A$; by (3), likewise $p\ne A$ and $p\ne A\,q$. With $\Sigma=\{c,d\}$ these are all the instances of Independence (signature Σ) ($n\le1$, the constants being distinct), so it holds. Modal Freedom (signature Σ) fails at $P(x):=x$, $Q(y):=y$: $\Diamond c$ and $\Diamond d$ hold since $p$ and $q$ are nonempty, and $\Diamond(c\land d)$ fails since $p\cap q=\varnothing$. No Contingency (signature Σ) fails: if $p$ is true, $c$ is true and not necessary, since $q$ is nonempty and disjoint from $p$; if $p$ is false, $\neg c$ is true and not necessary, since $p$ is nonempty.

*General argument `arguments/independent-pair`. It requires that There are propositions $p,q$ in the domain at the evaluation object such that (1) each is possible (nonempty) and they are jointly impossible ($p\cap q=\varnothing$ as sets of arrows); (2) some arrows $k,k'$ out of the evaluation object with a common target have $k\cdot p=k'\cdot p$ but $k\cdot q\ne k'\cdot q$; and (3) some arrows $l,l'$ out of the evaluation object with a common target have $l\cdot q=l'\cdot q$ but $l\cdot p\ne l'\cdot p$. Here $k\cdot p$ is transport, the proposition $\{j:j\circ k\in p\}$ at the target. Here: $p:=\{k_u:u0=u1=0\}$ and $q:=\{k_u:u0=0,\ u1=1\}$, pinned down by $\{0,1\}$, disjoint. Along $k_u$ a proposition goes to $\{1_V\}$ or $\varnothing$ as it contains $k_u$ or not. With $u:=0,1,0,0,\ldots$, $u':=1,0,0,\ldots$ and $u'':=0,0,0,\ldots$: $k,k':=k_u,k_{u'}$ (neither in $p$, only $k_u$ in $q$) and $l,l':=k_{u''},k_{u'}$ (neither in $q$, only $k_{u''}$ in $p$). It requires that Σ consists of exactly two propositional constants $c,d$ (type $t$), denoting propositions $p,q$ that meet the conditions of independent-pair. Here: This is the interpretation. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-02.*

### Holds Axiom of Infinity (type e), Infinity Schema (type e).

The Infinity schema holds, there being $n$ distinct individuals for every $n$. For the Axiom: by extensional fullness the domain has a property of cardinalities true of $Z$ exactly when every property $Z$ holds of has a finite extension. It holds of $\mathbf{0}_e$, which holds only of empty properties, and passes from $Y$ to $\operatorname{Suc}_e Y$, which holds of $F$ only if $Y$ holds of $F$ less one of its instances. So every finite cardinality has it, and none holds of the universal property, whose extension is infinite.

*General argument `arguments/infinitely-many-individuals`. It requires that The model is extensionally full at every object: every set of tuples from the domains at an object is the extension, at the identity arrow, of an element of the domain of the matching relational type there. Here: At $W_0$ the identity is the only arrow into $W_0$, so an intension with any value at the identity and $\varnothing$ at the $k_u$ is pinned down by $\varnothing$; at $V$ the domain is full. It requires that There are infinitely many individuals at the evaluation world. Here: The individuals at $W_0$ are the natural numbers. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-06.*

### Holds Axiom of Infinity (type t), Infinity Schema (type t).

As for individuals (the argument infinitely-many-individuals), at type $t$: the Infinity schema holds, and by extensional fullness the property of cardinalities that hold only of properties with finite extensions is in the domain, has every finite cardinality, and excludes those holding of the universal property of propositions, whose extension is infinite.

*General argument `arguments/infinitely-many-propositions`. It requires that The model is extensionally full at every object: every set of tuples from the domains at an object is the extension, at the identity arrow, of an element of the domain of the matching relational type there. Here: At $W_0$ the identity is the only arrow into $W_0$, so an intension with any value at the identity and $\varnothing$ at the $k_u$ is pinned down by $\varnothing$; at $V$ the domain is full. It requires that There are infinitely many propositions at the evaluation world. Here: The clopen subsets of Cantor space. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-06.*

### Holds □Intensional Choice.

For each object $U$ and type $\sigma$ fix a well-ordering $<_U$ of the domain $D^\sigma_U$, and let $W$ be the intension of type $\sigma\to\sigma\to t$ with $W(h):={<_{\operatorname{cod}h}}$. Its value depends only on the arrow's codomain, so by the condition it is in the domain, and at every world its extension well-orders that world's type-$\sigma$ domain. Given $F$ with $\Box\exists x\, .\,Fx$, put $G:=\lambda x\, .\,Fx\land\forall y\, .\,(Fy\to\neg Wyx)$, the $W$-least $F$. It is definable from $F$ and $W$, so in the domain; $G\le F$, and its extension at every arrow is the singleton of the least element of $F$'s. So Intensional Choice holds, and the same at every reachable object gives $\Box$Intensional Choice. Cian Dorr's observation that such models are qualitatively full, made precise.

*General argument `arguments/intensional-choice-well-ordering`. It requires that At every object reachable from the evaluation point, the domain contains every intension whose value at an arrow depends only on the arrow's codomain. Here: An intension depending only on the codomain is pinned down by $\varnothing$, and the model is ideally full. By Claude Fable 5.1 (Anthropic), prompted by Cian Dorr, at Cian Dorr's suggestion, 2026-10-03.*

### Holds Grz.

Let $p$ be a proposition true at the evaluation point, and $x$ a maximal member of the set of worlds where $p$ holds. If a world $y$ after $x$ had $\neg p$ and a world $z$ after $y$ had $p$, then $z$ would be after $x$ and in the set, so $z=x$ by maximality; then $x$ and $y$ are each after the other, so $y=x$ by antisymmetry, against $\neg p$ at $y$. So $p\land\Box(\neg p\to\Box\neg p)$ holds at $x$, and Grz holds. Grz is valid on such a frame, so no fullness is needed: it holds whatever propositions the domain contains. Maximal members are taken outright, so no choice is used.

*General argument `arguments/maximal-partial-order-grz`. It requires that The arrows out of the evaluation object, each seeing its later arrows $m\circ h$, form a partial order in which every nonempty set of arrows has a maximal member: no two distinct arrows are each later than the other, and every nonempty set contains an arrow after which no other member of the set comes. Here: The arrows out of $W_0$ are its identity and the dead ends $k_u$, each after the identity: a set containing some $k_u$ has it as a maximal member, and otherwise it is the identity alone. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-09.*

### Holds □Grz.

The argument maximal-partial-order-grz at the identity of every reachable object gives Grz there, so Grz is necessary.

*General argument `arguments/maximal-partial-order-necessary-grz`. It requires that At every object reachable from the evaluation point, the arrows out of it form a partial order in which every nonempty set has a maximal member, as in maximal-partial-order. Here: At $W_0$ as stated; $V$ has only its identity. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-09.*

### Holds Truths are ND-necessary.

For a true $p$, $a\le p$, since $a$ entails every truth. Take $q:=a$ in the definition of $\Box_{\ne}p$: at a world in $a$, $p$ holds; at a world outside $a$, $\Diamond a$ fails. So every truth is $\Box_{\ne}$-necessary.

*General argument `arguments/nd-necessity-isolated-actual-world`. It requires that The actual-world proposition $a$ is in the domain and entails every truth, and no world outside $a$ sees a world in $a$. Here: $\{1_{W_0}\}$ is pinned down by $\varnothing$, since its transport along every $k_u$ is empty, and it entails every truth; no arrow leads back to $W_0$. By Claude Fable 5.1 (Anthropic), prompted by Cian Dorr, 2026-09-23.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* The finite-support, symmetric and full action models' copies (eight records) stated once for the topic; what varied, why no world outside the actual world sees back into it, is each record's reason for meeting actual-world-isolated.

### Holds □Relational Choice, □Transversal Choice.

At any reachable object $W$, let $U$ be a serial relation in the domain there. Using the axiom of choice, pick for each $x$ a $y$ with $(x,y)$ in the extension of $U$ at the identity, and let $S$ be the intension whose value at every arrow $W\to W$ is the graph of this choice and whose value at arrows with any other codomain is empty; it depends only on the codomain, so the condition puts it in the domain, and at the identity it is a functional subrelation of $U$. Likewise a set of representatives of an equivalence relation at $W$, made into such an intension, is a transversal. Since $W$ was any reachable object, both principles hold at every world.

*General argument `arguments/necessary-relational-choice-codomain-intensions`. It requires that At every object reachable from the evaluation point, the domain contains every intension whose value at an arrow depends only on the arrow's codomain. Here: An intension depending only on the codomain is pinned down by $\varnothing$, and the model is ideally full. By Claude Fable 5.1 (Anthropic), at Cian Dorr's direction, 2026-10-14.*

### Holds Necessity of Arithmetic.

At each type $\sigma$. At any object $v$ reachable from the evaluation point the numbers at $\sigma$ are the numerals there, as in the argument arithmetic-necessitism-extensionally-full. If the numerals are pairwise distinct at $v$, as they are when $\sigma$ has infinitely many entities there, the $n$th being the cardinality of the properties with $n$ instances, then $\operatorname{Sum}_\sigma$ and $\operatorname{Prod}_\sigma$ are the least relations closed under their clauses, and by extensional fullness the relations whose extensions are the graphs of addition and multiplication on the numerals are present and closed under them, so the two are standard. So an arithmetical sentence $A$ at $\sigma$ has at $v$ its truth value in the standard model. If two numerals coincide at $v$, then $I^*_\sigma$ fails at $v$, since zero is a numeral other than every successor and successor is injective on the numerals only when they are pairwise distinct; and then $I_\sigma=\Diamond I^*_\sigma$ is false at $v$ too, $I^*_\sigma$ being true if possible (Background, [[potential-infinity-forms]]). So $\Box(I_\sigma\to A)$ holds when $A$ is true in the standard model and $\Box(I_\sigma\to\neg A)$ when it is false. No choice is used.

*General argument `arguments/necessity-of-arithmetic-extensionally-full`. It requires that The model is extensionally full at every object: every set of tuples from the domains at an object is the extension, at the identity arrow, of an element of the domain of the matching relational type there. Here: At $W_0$ the identity is the only arrow into $W_0$, so an intension with any value at the identity and $\varnothing$ at the $k_u$ is pinned down by $\varnothing$; at $V$ the domain is full. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-30.*

*Revised 2026-11-24 by Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell:* The case of a type with finitely many entities at $v$ had argued that two numerals then coincide at every object $v$ sees, the type being finite at each by the condition finite-types-stay-finite. That needs a finite bound on those objects, not only that each is finite: in [[full-omega-chain-new-individuals]] every object has finitely many individuals and the numerals at type $e$ are pairwise distinct at each. The cases are now divided by whether the numerals are pairwise distinct at $v$, and the condition is no longer required: where they coincide $I^*_\sigma$ fails, and with it $I_\sigma$, which is Potential Infinity at $\sigma$.

### Holds Necessity of Second-Order Analysis.

Let $v$ be any object reachable from the evaluation point and $\mathfrak R$ a real number structure at $v$ (Background, Analysis). Its clauses are tested against the properties present at $v$, and by extensional fullness every set of entities of its type there is the extension at the identity of one of them. So the extension of $N$, the least property containing $0$ and closed under $S$, is the closure of $0$ under successor, that set being the extension of a property, and the numbers with $0$ and $S$ are a copy of the natural numbers. Every set of numbers is the set of members of exactly one real, each such set being the extension of a property, so the reals with membership are a copy of the sets of natural numbers. The structure's sum and product are those of the natural numbers, the relations that define them being all the relations on the numbers. A second-order analytical sentence $A(\mathfrak R)$ quantifies over the relations among entities of the structure's type at $v$, applied to the structure's numbers and reals, and their extensions at the identity are all the relations on these, again by extensional fullness. So $A(\mathfrak R)$ holds at $v$ exactly when $A$ holds of the natural numbers with all their sets under full semantics, which depends neither on $v$ nor on $\mathfrak R$. Hence $\Box\forall\mathfrak R\,.\,\operatorname{Real}_\sigma(\mathfrak R)\to A(\mathfrak R)$ holds when $A$ is true of them and $\Box\forall\mathfrak R\,.\,\operatorname{Real}_\sigma(\mathfrak R)\to\neg A(\mathfrak R)$ when it is false: every instance of the Necessity of Second-Order Analysis holds, and with it the Necessity of Analysis and the Non-contingency of the Continuum Hypothesis, as recorded. No choice is used.

*General argument `arguments/second-order-analysis-extensionally-full`. It requires that The model is extensionally full at every object: every set of tuples from the domains at an object is the extension, at the identity arrow, of an element of the domain of the matching relational type there. Here: At $W_0$ the identity is the only arrow into $W_0$, so an intension with any value at the identity and $\varnothing$ at the $k_u$ is pinned down by $\varnothing$; at $V$ the domain is full. By Claude Fable 5.1 (Anthropic), prompted by Zachary Goodsell, 2026-10-23.*

*Revised 2026-11-26 by Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell:* Reworded for real number structures as numbers and reals with a membership relation (Background, Analysis), in place of complete ordered fields. The verdict is unchanged. Huntington's theorem is no longer used: the structure is standard because its numbers are the closure of zero under successor and its reals correspond to all the sets of them.

### Fails .2.

$\Diamond\Box p\land\Diamond\Box\neg p$ holds at the evaluation point, against .2.

*General argument `arguments/separated-by-a-point-dot-two`. It requires that For some point $a$ and set $E$ of points, the set $p$ of arrows $h$ out of the evaluation object with $h(a)\in E$ is in the domain, some arrow has all its later arrows in $p$, and some arrow has all its later arrows outside $p$. Here: $a=0$, $E=\{0\}$: $k_u$ with $u(0)=0$ is a dead end inside $p$, $k_u$ with $u(0)=1$ one outside it. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-09.*

### Holds Strong Actuality, □Strong Actuality.

Let $V$ be the evaluation object or the target of an arrow out of it, and $w:=\{1_V\}$, in the domain at $V$. It is true at $1_V$. Under an arrow $f$ out of $V$ it becomes $\{k : k\circ f=1_V\}$, the set of retractions of $f$, which has at most one member and so lies below $q$ or below $\neg q$ for every proposition $q$ at $f$'s target. So Strong Actuality holds at $1_V$. A closed sentence holds at an arrow iff it holds at the identity of the arrow's target, so Strong Actuality holds at every world after the evaluation point, and □Strong Actuality holds there.

*General argument `arguments/strong-actuality-unique-retractions`. It requires that At the evaluation object, and at the target of every arrow out of it, the singleton of the identity arrow is in the domain. Here: $\{1_{W_0}\}$ is pinned down by $\varnothing$, and at $V$ the domain is full. It requires that At the evaluation object, and at the target of every arrow out of it, every arrow out of that object has at most one retraction. Here: No arrow leads into $W_0$, and $V$ has only its identity. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-06.*

### Holds Transversal Choice.

For an equivalence relation at the evaluation point, a transversal of its extension there, chosen in the metatheory, is by extensional fullness the extension of an element of the domain; the equivalence and transversal conditions are unboxed.

*General argument `arguments/transversal-choice-extensionally-full`. It requires that The model is extensionally full at every object: every set of tuples from the domains at an object is the extension, at the identity arrow, of an element of the domain of the matching relational type there. Here: At $W_0$ the identity is the only arrow into $W_0$, so an intension with any value at the identity and $\varnothing$ at the $k_u$ is pinned down by $\varnothing$; at $V$ the domain is full. By Cian Dorr (observation); recorded by Claude Fable 5.1 (Anthropic), on a question of Zachary Goodsell, after an observation of Christopher Sun, 2026-09-25.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* The Relational Choice and Transversal Choice arguments merged into one, stated for every extensionally full model.

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic. Its first sentence, deriving extensional fullness from ideal fullness, is now the group's reason for meeting extensionally-full.


## Notes

Built to show that Self-Atomicity does not imply Atomicity, even with Actuality, Strong Actuality and BF (type t): a root whose propositions are the clopen sets of Cantor space, each point of which is a terminal world. Every nonempty clopen set is a self-atom, becoming the actual-world proposition at each of its points, but none is an atom. Strong Atomicity (type t) fails with Atomicity.

## Sources

- **Fable 25 Oct** — Claude Fable 5.1 (Anthropic), prompted by Cian Dorr, survey of Strong Atomicity results under Self-Atomicity, 25 October 2026 (session transcript).
- **Classicism** — Andrew Bacon and Cian Dorr, Classicism, draft of 16 May 2023, Appendix D, Definitions D.1–D.3 and Proposition D.4, pp. 73–74.

<p class='cert'>Record: <code>topics/classicism/models/finite-support-cantor-fan.yaml</code></p>

## Paper references

- **Proof: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — Appendix D, Definitions D.1–D.3 and Proposition D.4, pp. 73–74. Ideally full action models with the ideal of finite sets are models of C.
