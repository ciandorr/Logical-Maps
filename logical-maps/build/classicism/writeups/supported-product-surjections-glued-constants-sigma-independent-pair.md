# Supported-product action model: free-monoid coordinates and surjections of the individuals, glued constants [Σ independent pair]

<p class='cert'>Model — Source: Misc.; produced by GPT-6 Astra (OpenAI), prompted by Daniel Kodsi, 22 October 2026; further verdicts by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 28 October 2026; recorded by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 28 October 2026.</p>

## Package

- **Axiom of Infinity (type e).** There are not finitely many individuals. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **□Two-hat necessities are ND-necessary.** Necessarily, whatever is two-hat necessary is ND-necessary: the distinctness-preserving modality agrees with its hat. In C this is the identity $\hat{\hat\Box}=\Box_{\ne}$.
- **□5-necessities are ND-necessary.** Necessarily, whatever is 5-necessary is ND-necessary. In C this is the identity $\Box_5=\Box_{\ne}$.
- **□5-necessities are two-hat necessary.** Necessarily, whatever is 5-necessary is two-hat necessary. In C this is the identity $\Box_5=\hat{\hat\Box}$.
- **Atomlessness.** Atomlessness in the displayed closed propositional formulation.
- **□Countable Boolean Completeness.** Necessarily, every countable property of entities of a relational type has a least upper bound in that type, with countability relative to a type $\sigma$ as in Countable Boolean Completeness; one instance for each $\sigma$.
- **□Tame Rigidity.** Necessarily, every weakly rigid relation, including a proposition, is rigid.
- **□Transversal Choice.** Necessarily, every equivalence relation, at any type including e, has a transversal, that is, a property with exactly one instance in each of its cells.
- **Modal Well-Ordering.** Every type, including e, has a relation that is necessarily a well-order of it.
- **□Intensional Choice.** Necessarily, if a property is necessarily instantiated, then some property entailing it is necessarily uniquely instantiated.
- **□Modalized Relational Choice.** Necessarily, every necessarily serial relation is entailed by a necessarily functional relation.
- **Arithmetic Necessitism.** Given that necessarily zero is not a successor and successor is injective on numbers, the numbers at $\sigma$ form a rigid property. One sentence for each type $\sigma$.
- **□Rigid Rigidity.** Necessarily, being rigid is a rigid property of relations, including propositions.
- **Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **□Axiom of Infinity (type e).** Necessarily, there are not finitely many individuals.
- **Necessity of Arithmetic.** Every arithmetical sentence is either necessarily true or necessarily false, given that possibly zero is not a successor and successor is injective on numbers, where the numbers are the finite cardinalities of properties of a type $\sigma$. One sentence for each type $\sigma$ and each arithmetical sentence at $\sigma$.
- **□Self-atoms are atoms.** Necessarily, at each relational type, every self-atom is an atom.
- **□Self-atoms are strong atoms.** Necessarily, at each relational type, every self-atom is a strong atom: it necessarily entails every entity of the type or its negation.
- **No Pure Contingency.** Each closed sentence of the pure language, if true, is necessary. This is a sentence schema, not a quantifier over propositions.
- **Necessity of Second-Order Analysis.** Every second-order analytical sentence is either true in every real number structure in every possible world or false in every real number structure in every possible world. One sentence for each type $\sigma$ and each second-order analytical sentence.
- **Transversal Choice.** Every equivalence relation, at any type including e, has a transversal, that is, a property with exactly one instance in each of its cells.
- **¬ Analytic Necessitism.** If there could be a real number structure, there is a rigid one that is necessarily a real number structure: rigid numbers and reals, necessarily distinct, with rigid successor and membership. One sentence for each type $\sigma$.
- **¬ Truths are ND-necessary.** Every truth is ND-necessary, that is, necessary under the distinctness-preserving modality.
- **¬ Vicinity.** There is a true proposition that entails the possibility of each true proposition.
- **¬ Weakly Inextensible Comprehension.** Every relation, including a proposition, is coextensive with a weakly inextensible one.
- **¬ Rigid Power.** If a relation is rigid, so is the property of being a rigid relation that entails it.
- **¬ □Boolean Completeness (type t).** Necessarily, every property of propositions has a greatest lower bound.
- **¬ Boolean Completeness (type t).** Every property of propositions has a greatest lower bound.
- **¬ Modal Freedom (signature Σ).** For pure formulas P and Q with free variables among the disjoint tuples x and y, and distinct constants c and d of matching types, if P is possible at c and Q is possible at d then P and Q are jointly possible there.
- **¬ No Contingency (signature Σ).** Each closed sentence of the language of the fixed signature Sigma, if true, is necessary. A sentence schema, standing to No Pure Contingency as Possibility Maximalism (signature Σ) stands to Possibility Maximalism (pure).
- **¬ Self-Atomicity (type t).** Every possible proposition is entailed by a self-atom: a possible proposition that necessarily, if true, is an atom, that is, one that entails that it is the actual world.

## Definition

An ideally full action model in the sense of Classicism, Appendix D (Definitions D.1–D.3): the arrows out of each object act on a set of points, each object carries an ideal of pinning sets of points, and an entity at an object is in the domain just when it is [[pinning|pinned down]] by a set in the ideal. A proposition is thus a set of arrows whose membership depends only on the arrows’ values on some pinning set, and an entity of a higher type is an applicative behaviour profile pinned down by one in the same sense. By Proposition D.4 it is a model of C. There is one object, and the evaluation point is its identity. Fix an infinite cardinal $\kappa$, a set $I$ of size $\kappa^+$ of index points, and the free monoid $L$ of finite words on an alphabet of size $\kappa$. Each arrow has a coordinate $m\in L^I$, and arrows compose coordinatewise by concatenation; write $m$ for an arrow's $L^I$-coordinate. Among the points are the pairs $(i,w)\in I\times L$, on which an arrow acts by $(i,w)\mapsto(i,m_iw)$, so that two arrows agree on $\{i\}\times L$ just when their coordinates agree at $i$; the pinning sets are those meeting at most $\kappa$ of the sets $\{i\}\times L$. So the domain at a relational type consists of the profiles $F$ on the arrows with a support: a set $S\subseteq I$ of size at most $\kappa$ such that $F$ takes the same value at arrows whose $L^I$-coordinates agree on $S$ (and whose other coordinates, if any, agree). Transport is $(h\cdot F)_k:=F_{kh}$, with the usual action-model semantics.

This is [[supported-product-free-monoids-glued-constants]] with infinitely many individuals, moved by surjections (Astra's note, §11). Here $\kappa\ge\max(|\Sigma|,2^{\aleph_0})$, and $U$ is a set of size $\kappa^+$. The arrows are the pairs $(m,s)$ with $m\in L^I$ and $s$ a surjection $U\to U$, composed by $(m,s)(m^{\prime},s^{\prime}):=(mm^{\prime},s\circ s^{\prime})$, with identity $(\varepsilon,\mathrm{id})$. The members of $U$ are points too, on which $(m,s)$ acts by $s$, and every set of them may be added to a pinning set: a profile may depend arbitrarily on $s$. The individuals are the members of $U$, with $(m,s)\cdot a:=s(a)$.

Interpretation of Σ, fixed for this record: Σ is two propositional constants $c, d$ denoting the propositions $p, q$ given for this record under the condition independent-pair.

*A member of the group Ideally full (pinned) action models, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds Axiom of Infinity (type e).

The finite cardinalities are the standard numerals, and each holds exactly of the properties with that many actual instances. The universal property of individuals has $\kappa^+$ of them, so it has no finite cardinality. The axiom is closed and pure, so it holds necessarily.

*Write-up: [supported-product-surjections-glued-constants](supported-product-surjections-glued-constants.html). By GPT-6 Astra (OpenAI), prompted by Daniel Kodsi, 22 October 2026; further verdicts by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 28 October 2026.*

### Fails Analytic Necessitism.

At type $e$. Every set of tuples of individuals is the extension of a constant profile, and $|U|>2^{\aleph_0}$, so a real number structure on individuals exists. None is rigid: two distinct numbers $a,b$ of it are identified at the arrow $(\varepsilon,s)$ for a surjection $s$ with $s(a)=s(b)$, so they are not necessarily distinct. At every other type both principles hold, by the base model's arguments (see the write-up).

*Write-up: [supported-product-surjections-glued-constants](supported-product-surjections-glued-constants.html). By GPT-6 Astra (OpenAI), prompted by Daniel Kodsi, 22 October 2026; further verdicts by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 28 October 2026.*

*Revised 2026-11-26 by Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell:* Reworded for real number structures as numbers and reals with a membership relation (Background, Analysis), in place of complete ordered fields. The verdict is unchanged.

### Holds □Two-hat necessities are ND-necessary, □5-necessities are ND-necessary, □5-necessities are two-hat necessary.

For $S\subseteq I$ of size at most $\kappa$, let $V_S$ be the set of arrows $(m,s)$ with $m$ empty on $S$ and $s$ a bijection. A truth $q$ with support $S$ has $V_S\le\Diamond q$, with equality for the truth $\{(m,s):m|_S=\varepsilon,\ s=\mathrm{id}\}$, so $\Box_{\ne}p$ iff $V_S\le p$ for some $S$. Hence $\Diamond_{\ne}q$ holds at $(m,s)$ iff $(m,\pi\circ s)\in q$ for some permutation $\pi$, and again some truth $q$ has $\Box(\Diamond_{\ne}q\to p)$ iff $V_S\le p$ for some $S$. So $\Box_{\ne}$ is identical to its hat, and therefore to $\Box_5$ (Background, Hats). The principles are closed and pure.

*Write-up: [supported-product-surjections-glued-constants](supported-product-surjections-glued-constants.html). By GPT-6 Astra (OpenAI), prompted by Daniel Kodsi, 22 October 2026; further verdicts by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 28 October 2026.*

### Fails Truths are ND-necessary.

$p:=\{(m,s):s=\mathrm{id}\}$ is true. Any true $q$ is possible at $(\varepsilon,\pi)$ for a permutation $\pi\ne\mathrm{id}$, since $(\varepsilon,\pi^{-1})(\varepsilon,\pi)=1$, while $p$ is false there; so no truth $q$ has $\Box(\Diamond q\to p)$. In the base model every truth is ND-necessary, but that relied on the free monoid having no inverses.

*Write-up: [supported-product-surjections-glued-constants](supported-product-surjections-glued-constants.html). By GPT-6 Astra (OpenAI), prompted by Daniel Kodsi, 22 October 2026; further verdicts by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 28 October 2026.*

### Holds Atomlessness.

With $q_j$ the arrows whose $L^I$-coordinate is empty at $j$, for $j$ outside the support of $p\ne\bot$, $\bot\ne p\land q_j<p$.

*Write-up: [supported-product-free-monoids-glued-constants](supported-product-free-monoids-glued-constants.html). From the group *Ideally full (pinned) action models*, shared argument `finite-support-one-object#kappa-atomlessness`. By GPT-6 Astra (OpenAI), prompted by Daniel Kodsi; checked and recorded by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-24.*

### Holds □Countable Boolean Completeness.

The finite cardinalities at each type are exactly the standard numerals, so a countable property has countably many actual instances; their pointwise union is supported by the union of their supports and is their least upper bound. The schema is closed and pure, so it holds necessarily.

*Write-up: [supported-product-free-monoids-glued-constants](supported-product-free-monoids-glued-constants.html). From the group *Ideally full (pinned) action models*, shared argument `finite-support-one-object#kappa-countable-boolean-completeness`. By GPT-6 Astra (OpenAI), prompted by Daniel Kodsi; checked and recorded by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-24.*

### Fails Vicinity.

$\Diamond q_j=q_j$, the free monoid having no inverses. For a truth $p$ with support $S$ and $j\notin S$, the arrow with one letter at $j$ (and identity in any other coordinate) satisfies $p$ and not $\Diamond q_j$, though $q_j$ is true.

*Write-up: [supported-product-free-monoids-glued-constants](supported-product-free-monoids-glued-constants.html). From the group *Ideally full (pinned) action models*, shared argument `finite-support-one-object#kappa-vicinity`. By GPT-6 Astra (OpenAI), prompted by Daniel Kodsi; checked and recorded by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-24.*

### Fails Weakly Inextensible Comprehension.

At $tt$, for the constant property $\{q_i:i\in I\}$: a coextensive $Y$ with support $S$, $j\notin S$, keeps $q_j$ at the arrow $h$ with one letter at $j$, while $Z$, all propositions where $m_j=\varepsilon$ and all but $q_j$ elsewhere, necessarily holds of each actual instance and omits $q_j$ at $h$. The $q_i$ ignore any other coordinate.

*Write-up: [supported-product-free-monoids-glued-constants](supported-product-free-monoids-glued-constants.html). From the group *Ideally full (pinned) action models*, shared argument `finite-support-one-object#kappa-weakly-inextensible-comprehension`. By GPT-6 Astra (OpenAI), prompted by Daniel Kodsi; checked and recorded by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-24.*

### Fails Rigid Power.

At type $(tt)t$. Weakly rigid relations are exactly the exact images $h\mapsto h\cdot E$ of their actual extensions (the exact-image lemma, adapted to moving individuals in that variant's write-up); a family $e_{z,j}$ of properties of propositions, shifted in $z$ by the $j$th coordinate and marked by the squares, has a supported exact image $F$, but the rigid relation $X\le a\cdot F$ formed from the $y_j$ lifts to no rigid $Y\le F$, so the power property of $F$ is not weakly rigid.

*Write-up: [supported-product-free-monoids-glued-constants](supported-product-free-monoids-glued-constants.html). From the group *Ideally full (pinned) action models*, shared argument `finite-support-one-object#kappa-rigid-power`. By GPT-6 Astra (OpenAI), prompted by Daniel Kodsi; checked and recorded by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-24.*

### Holds □Tame Rigidity.

By the exact-image lemma (with the auxiliary profiles taken with the surjection fixed, for moving individuals), a weakly rigid relation is the profile $h\mapsto h\cdot E$ of its actual extension $E$, and such a relation, with all its transports, is rigid. The schema is closed and pure.

*Write-up: [supported-product-free-monoids-glued-constants](supported-product-free-monoids-glued-constants.html). From the group *Ideally full (pinned) action models*, shared argument `finite-support-one-object#kappa-tame-rigidity`. By GPT-6 Astra (OpenAI), prompted by Daniel Kodsi; checked and recorded by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-25.*

### Holds □Transversal Choice, Modal Well-Ordering.

The constant profile of any set of tuples has empty support and is fixed by every arrow. So a transversal of an actual equivalence relation, chosen in the metatheory, is the extension of an entity; and the constant profile of a well-order of a type's domain, chosen in the metatheory, well-orders the type at every arrow, every property's extension at an arrow being a subset of that domain. Transversal Choice is closed and pure, so it holds necessarily.

*Write-up: [supported-product-free-monoids-glued-constants](supported-product-free-monoids-glued-constants.html). From the group *Ideally full (pinned) action models*, shared argument `finite-support-one-object#kappa-transversal-choice`. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-25.*

### Holds □Intensional Choice, □Modalized Relational Choice.

If $\Box\exists x\, .\,Fx$ and $F$ has support $S$, choose for each arrow $h$ an element $g(h)\in F_h$ depending only on the restriction of its $L^I$-coordinate to $S$ (and on its other coordinates); then $G_h:=\{g(h)\}$ has support $S$, $G\le F$, and $G$ has exactly one instance at every arrow. Likewise, for $R$ necessarily serial with support $S$, a functional graph chosen inside each $R_h$. Both principles are closed and pure, so they hold necessarily.

*Write-up: [supported-product-free-monoids-glued-constants](supported-product-free-monoids-glued-constants.html). From the group *Ideally full (pinned) action models*, shared argument `finite-support-one-object#kappa-intensional-choice`. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-25.*

### Holds Arithmetic Necessitism.

$\mathbb N_\sigma$ and the numerals are closed pure terms, so their profiles are constant and fixed by every arrow: $\mathbb N_\sigma$ is rigid with necessarily distinct instances.

*Write-up: [supported-product-free-monoids-glued-constants](supported-product-free-monoids-glued-constants.html). From the group *Ideally full (pinned) action models*, shared argument `finite-support-one-object#kappa-arithmetic-necessitism`. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-25.*

### Fails □Boolean Completeness (type t), Boolean Completeness (type t).

Fix $C\subseteq I$ of size $\kappa$, a set $P$ of $\kappa^+$ maps $x:C\to L$, and distinct coordinates $j_x\notin C$, and let $p_x$ be the arrows whose $L^I$-coordinate $n$ has $n|_C\ne x$ or $n_{j_x}=\varepsilon$, with support $C\cup\{j_x\}$. A greatest lower bound of the constant property $\{p_x:x\in P\}$ would be the union of the supported subsets of $\bigcap_xp_x$, the arrows with $m|_C\notin P$ or with $m|_C=x\in P$ and $m_{j_x}=\varepsilon$, which depends on every coordinate $j_x$, so has no support.

*Write-up: [supported-product-free-monoids-glued-constants](supported-product-free-monoids-glued-constants.html). From the group *Ideally full (pinned) action models*, shared argument `finite-support-one-object#kappa-boolean-completeness-t`. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-25.*

### Holds □Rigid Rigidity.

Every rigid $Y$ is, for every arrow $k$, the transport along $k$ of a rigid relation: with $Y$ the exact image of $D$ with support $S$, the members of $D$ lifted along $k$, by stripping $k$'s suffixes on $S$ (and, with moving individuals, peeling $k$'s surjection off and replacing each individual by a preimage chosen by a fixed section of it), have a supported exact image. So the constant property of being rigid, which is persistent, is weakly inextensible: a test necessarily holding of every rigid $X$ holds at $k$ of every $k\cdot X$, that is, of every rigid relation. The principle is closed and pure.

*Write-up: [supported-product-free-monoids-glued-constants](supported-product-free-monoids-glued-constants.html). From the group *Ideally full (pinned) action models*, shared argument `finite-support-one-object#kappa-rigid-rigidity`. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-25.*

### Holds Arithmetic Necessitism.

The numbers at a type $\sigma$ are the instances of $\mathbb N_\sigma$, the least property containing $\mathbf 0_\sigma$ and closed under $\operatorname{Suc}_\sigma$ (Background); the numerals $\mathbf 0_\sigma$, $\operatorname{Suc}_\sigma\mathbf 0_\sigma,\ldots$ are closed terms, so each denotes at every object, and transport along an arrow carries its denotation at the source to its denotation at the target. At any object $v$ reachable from the evaluation point, extensional fullness gives a property whose extension at $v$ is exactly the numerals there; it contains $\mathbf 0_\sigma$ and is closed under successor, so the numbers at $v$ are exactly the numerals, every numeral being an instance of every inductive property. Persistence of $\mathbb N_\sigma$ and, given $\Box I^*_\sigma$, the necessary distinctness of the numbers are theorems of C (the proof of necessary-rigid-comprehension-implies-arithmetic-necessitism). Inextensibility, $\Box\forall X\,.\,(\forall n\,.\,\mathbb N_\sigma n\to\Box Xn)\to\mathbb N_\sigma\le X$: at a reachable $v$ and for an arrow $j$ from $v$ to $u$, the numbers at $u$ are the numerals there, which are the transports along $j$ of the numbers at $v$, so any $X$ that necessarily holds of the numbers at $v$ holds at $u$ of the numbers there. So $\mathbb N_\sigma$ is rigid, and Arithmetic Necessitism holds at every type. No choice is used.

*General argument `arguments/arithmetic-necessitism-extensionally-full`. It requires that The model is extensionally full at every object: every set of tuples from the domains at an object is the extension, at the identity arrow, of an element of the domain of the matching relational type there. Here: The model is ideally full, hence extensionally full at every object (Appendix D, the remark after Definition D.3): for any set $R$ of tuples from the domains at an object $V$, the intension that assigns to every arrow out of $V$ into an object $U$ a fixed set $R_U$ of tuples from $U$’s domains, with $R_V=R$, is pinned down by $\emptyset$, so it is the intension of an element of $V^{\bar\sigma\to t}$ with extension $R$ at $1_V$. By Claude Fable 5.1 (Anthropic), prompted by Zachary Goodsell, 2026-10-23.*

### Holds Independence (signature Σ). Fails Modal Freedom (signature Σ), No Contingency (signature Σ).

Let $c,d$ denote $p,q$. A closed pure term denotes, relative to an arrow $h$, an entity depending only on $h$'s target (Classicism, §3.5, p. 58), and its denotation relative to $h$ is the transport along $h$ of its denotation at the evaluation point. So for a closed pure term $A$ and arrows $k,k'$ out of the evaluation object with a common target, $k\cdot A=k'\cdot A$; and transport commutes with application, $k\cdot(A\,x)=(k\cdot A)(k\cdot x)$. Hence two such arrows that agree on $x$ agree on $A$ and on $A\,x$. By (2), $k\cdot q\ne k'\cdot q$ while $k$ and $k'$ agree on $p$, so $q\ne A$ and $q\ne A\,p$ for every closed pure $A$; by (3), likewise $p\ne A$ and $p\ne A\,q$. With $\Sigma=\{c,d\}$ these are all the instances of Independence (signature Σ) ($n\le1$, the constants being distinct), so it holds. Modal Freedom (signature Σ) fails at $P(x):=x$, $Q(y):=y$: $\Diamond c$ and $\Diamond d$ hold since $p$ and $q$ are nonempty, and $\Diamond(c\land d)$ fails since $p\cap q=\varnothing$. No Contingency (signature Σ) fails: if $p$ is true, $c$ is true and not necessary, since $q$ is nonempty and disjoint from $p$; if $p$ is false, $\neg c$ is true and not necessary, since $p$ is nonempty.

*General argument `arguments/independent-pair`. It requires that There are propositions $p,q$ in the domain at the evaluation object such that (1) each is possible (nonempty) and they are jointly impossible ($p\cap q=\varnothing$ as sets of arrows); (2) some arrows $k,k'$ out of the evaluation object with a common target have $k\cdot p=k'\cdot p$ but $k\cdot q\ne k'\cdot q$; and (3) some arrows $l,l'$ out of the evaluation object with a common target have $l\cdot q=l'\cdot q$ but $l\cdot p\ne l'\cdot p$. Here $k\cdot p$ is transport, the proposition $\{j:j\circ k\in p\}$ at the target. Here: For distinct letters $x,y,z$, let $p$ and $q$ be the propositions that the word coordinate at a fixed index point $i$ ends in $x$, resp. $y$: disjoint, nonempty, supported by $\{i\}$ and depending on that coordinate alone. A composite $j\circ k$ ends in the last letter of $k$'s word when that is nonempty, so along an arrow whose word is the one letter $u$ (other coordinates trivial) a proposition of this kind goes to everything if it asks for $u$ and to $\varnothing$ otherwise. So $k,k'$ with words $y,z$ agree on $p$ ($\varnothing$) and differ on $q$, and $l,l'$ with words $x,z$ agree on $q$ and differ on $p$. Take the surjection coordinates to be the identity. It requires that Σ consists of exactly two propositional constants $c,d$ (type $t$), denoting propositions $p,q$ that meet the conditions of independent-pair. Here: This is the interpretation. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-02.*

### Holds □Axiom of Infinity (type e).

In an action model a closed sentence holds at an arrow out of the evaluation object exactly when it holds at the identity arrow of the arrow's target, closed terms denoting entities that every arrow carries to the corresponding denotations at its target (in a one-world or Kripke-style model, the reachable objects are the worlds the evaluation point sees); so it suffices that the Axiom of Infinity at type $e$ holds at the identity arrow of every reachable object $v$. Fix such a $v$, and let $\Phi$ be the entity of type $(et)t$ in the domain at $v$ that holds there of exactly the properties with finite extension. The domain is closed under the operations defined by closed terms, so it contains $W:=\lambda Y^{(et)t}\, .\,\forall X^{et}\, .\,YX\to\Phi X$, which holds at $1_v$ of exactly the cardinalities holding there only of properties with finite extension. $W$ holds of $\mathbf 0_e$, which holds only of properties with empty extension. It passes from $Y$ to $\operatorname{Suc}_e Y$: if $\operatorname{Suc}_e Y$ holds of $X$, then $Xy$ and $Y(\lambda u\, .\,Xu\land u\ne y)$ for some $y$, and since identity at $e$ is literal at $1_v$ the extension of $\lambda u\, .\,Xu\land u\ne y$ is that of $X$ less $y$, which is finite as $W$ holds of $Y$; so $X$ has finite extension. Hence every $Z$ that is a finite cardinality at $1_v$ falls under $W$, and does not hold of $\lambda u\, .\,\top$, whose extension, all the individuals at $v$, is infinite. The step from the domain's entity $\Phi$ is what rules out a nonstandard finite cardinality: without it the impredicative ancestral ranges only over the domain's properties of cardinalities, which need not include one that excludes the universal property. No choice is used: "finite" means in bijection with a natural number, and an infinite set need not be Dedekind infinite.

*General argument `arguments/necessary-axiom-of-infinity-individuals`. It requires that At every object $v$ reachable from the evaluation point, and for $\sigma=e$ and $\sigma=t$: identity at type $\sigma$ is literal at the identity arrow of $v$, and some entity of type $(\sigma t)t$ in the domain at $v$ holds, at the identity arrow of $v$, of exactly those entities of type $\sigma t$ in the domain there whose extension at that arrow is finite. Extensional fullness at every object gives this, and so does codomain-intensions, the intension with value $S_U$ at every arrow into $U$ being in the domain for any sets $S_U$. Here: There is one object. The constant profile whose value is the set of entities of type $\sigma t$ with finite extension at the identity has support $\varnothing$, so it is in the domain; the haecceity $k\mapsto\{k\cdot x\}$ of an entity $x$ has the support of $x$, so identity is literal. It requires that There are infinitely many individuals at every object reachable from the evaluation point. Here: There is one object, whose individuals are the $\kappa^+$ members of $U$. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-31.*

### Holds Necessity of Arithmetic.

At each type $\sigma$. At any object $v$ reachable from the evaluation point the numbers at $\sigma$ are the numerals there, as in the argument arithmetic-necessitism-extensionally-full. If the numerals are pairwise distinct at $v$, as they are when $\sigma$ has infinitely many entities there, the $n$th being the cardinality of the properties with $n$ instances, then $\operatorname{Sum}_\sigma$ and $\operatorname{Prod}_\sigma$ are the least relations closed under their clauses, and by extensional fullness the relations whose extensions are the graphs of addition and multiplication on the numerals are present and closed under them, so the two are standard. So an arithmetical sentence $A$ at $\sigma$ has at $v$ its truth value in the standard model. If two numerals coincide at $v$, then $I^*_\sigma$ fails at $v$, since zero is a numeral other than every successor and successor is injective on the numerals only when they are pairwise distinct; and then $I_\sigma=\Diamond I^*_\sigma$ is false at $v$ too, $I^*_\sigma$ being true if possible (Background, [[potential-infinity-forms]]). So $\Box(I_\sigma\to A)$ holds when $A$ is true in the standard model and $\Box(I_\sigma\to\neg A)$ when it is false. No choice is used.

*General argument `arguments/necessity-of-arithmetic-extensionally-full`. It requires that The model is extensionally full at every object: every set of tuples from the domains at an object is the extension, at the identity arrow, of an element of the domain of the matching relational type there. Here: The model is ideally full, hence extensionally full at every object (Appendix D, the remark after Definition D.3): for any set $R$ of tuples from the domains at an object $V$, the intension that assigns to every arrow out of $V$ into an object $U$ a fixed set $R_U$ of tuples from $U$’s domains, with $R_V=R$, is pinned down by $\emptyset$, so it is the intension of an element of $V^{\bar\sigma\to t}$ with extension $R$ at $1_V$. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-30.*

*Revised 2026-11-24 by Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell:* The case of a type with finitely many entities at $v$ had argued that two numerals then coincide at every object $v$ sees, the type being finite at each by the condition finite-types-stay-finite. That needs a finite bound on those objects, not only that each is finite: in [[full-omega-chain-new-individuals]] every object has finitely many individuals and the numerals at type $e$ are pairwise distinct at each. The cases are now divided by whether the numerals are pairwise distinct at $v$, and the condition is no longer required: where they coincide $I^*_\sigma$ fails, and with it $I_\sigma$, which is Potential Infinity at $\sigma$.

### Holds □Self-atoms are atoms, □Self-atoms are strong atoms. Fails Self-Atomicity (type t).

A self-atom of any relational type at an object $W$ is instantiated at some arrow $k$ out of $W$, and its transport along $k$ is an atom at $k$’s target instantiated at the identity there. The existential projection of an atom $I$ of a relational type, the proposition $\exists\bar x\, .\,I\bar x$, is an atom of type $t$: it is in the domain, it is not bottom, and for any proposition $p$ the entity $I\land\lambda\bar x\, .\,p$ lies below the atom $I$, so is $I$ or bottom, which puts $p$ above the projection or disjoint from it. So the projection is a true atom at $k$’s target, which the condition excludes. Hence no reachable object has a self-atom, and Self-atoms are atoms and Self-atoms are strong atoms hold vacuously at every type and every reachable object, while Self-Atomicity (type t) fails at the evaluation point, the top proposition having no self-atom below it.

*General argument `arguments/no-actuality-no-self-atoms`. It requires that Actuality fails at the identity of every object reachable from the evaluation point: no atom of the domain of propositions there contains that identity. In a one-object model this is the failure of Actuality at the evaluation point, Actuality being a closed sentence. Here: One object, so Actuality, a closed pure sentence, holds at every world iff at the identity, where it fails (recorded in the members' verdicts). By Claude Fable 5.1 (Anthropic), prompted by Cian Dorr, 25 October 2026.*

### Holds No Pure Contingency.

Closed pure terms denote entities fixed by every arrow (§3.5, p. 58). With a single object, a proposition fixed by every arrow contains every arrow if it contains the identity and no arrow otherwise, so a true closed pure sentence is necessary: the source's one-object No Pure Contingency observation (p. 79), applied to each closed instance.

*Source: Classicism, §3.5, p. 58; p. 79. General argument `arguments/no-pure-contingency-one-object`. It requires that The model is an action model (Classicism, Appendix D), or an intensional action model in the sense of Dorr's draft (Boolean Completeness does not imply Rigid Comprehension), with a single object. Here: There is one object. By Andrew Bacon and Cian Dorr, 2026-09-17.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic, for every one-object action model; the reason the source's observation holds is spelled out in place of "Boxed positive flags use the source’s explicit one-object No Pure Contingency observation, applied separately to each closed instance."

### Holds Necessity of Second-Order Analysis.

Let $v$ be any object reachable from the evaluation point and $\mathfrak R$ a real number structure at $v$ (Background, Analysis). Its clauses are tested against the properties present at $v$, and by extensional fullness every set of entities of its type there is the extension at the identity of one of them. So the extension of $N$, the least property containing $0$ and closed under $S$, is the closure of $0$ under successor, that set being the extension of a property, and the numbers with $0$ and $S$ are a copy of the natural numbers. Every set of numbers is the set of members of exactly one real, each such set being the extension of a property, so the reals with membership are a copy of the sets of natural numbers. The structure's sum and product are those of the natural numbers, the relations that define them being all the relations on the numbers. A second-order analytical sentence $A(\mathfrak R)$ quantifies over the relations among entities of the structure's type at $v$, applied to the structure's numbers and reals, and their extensions at the identity are all the relations on these, again by extensional fullness. So $A(\mathfrak R)$ holds at $v$ exactly when $A$ holds of the natural numbers with all their sets under full semantics, which depends neither on $v$ nor on $\mathfrak R$. Hence $\Box\forall\mathfrak R\,.\,\operatorname{Real}_\sigma(\mathfrak R)\to A(\mathfrak R)$ holds when $A$ is true of them and $\Box\forall\mathfrak R\,.\,\operatorname{Real}_\sigma(\mathfrak R)\to\neg A(\mathfrak R)$ when it is false: every instance of the Necessity of Second-Order Analysis holds, and with it the Necessity of Analysis and the Non-contingency of the Continuum Hypothesis, as recorded. No choice is used.

*General argument `arguments/second-order-analysis-extensionally-full`. It requires that The model is extensionally full at every object: every set of tuples from the domains at an object is the extension, at the identity arrow, of an element of the domain of the matching relational type there. Here: The model is ideally full, hence extensionally full at every object (Appendix D, the remark after Definition D.3): for any set $R$ of tuples from the domains at an object $V$, the intension that assigns to every arrow out of $V$ into an object $U$ a fixed set $R_U$ of tuples from $U$’s domains, with $R_V=R$, is pinned down by $\emptyset$, so it is the intension of an element of $V^{\bar\sigma\to t}$ with extension $R$ at $1_V$. By Claude Fable 5.1 (Anthropic), prompted by Zachary Goodsell, 2026-10-23.*

*Revised 2026-11-26 by Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell:* Reworded for real number structures as numbers and reals with a membership relation (Background, Analysis), in place of complete ordered fields. The verdict is unchanged. Huntington's theorem is no longer used: the structure is standard because its numbers are the closure of zero under successor and its reals correspond to all the sets of them.

### Holds Transversal Choice.

For an equivalence relation at the evaluation point, a transversal of its extension there, chosen in the metatheory, is by extensional fullness the extension of an element of the domain; the equivalence and transversal conditions are unboxed.

*General argument `arguments/transversal-choice-extensionally-full`. It requires that The model is extensionally full at every object: every set of tuples from the domains at an object is the extension, at the identity arrow, of an element of the domain of the matching relational type there. Here: The model is ideally full, hence extensionally full at every object (Appendix D, the remark after Definition D.3): for any set $R$ of tuples from the domains at an object $V$, the intension that assigns to every arrow out of $V$ into an object $U$ a fixed set $R_U$ of tuples from $U$’s domains, with $R_V=R$, is pinned down by $\emptyset$, so it is the intension of an element of $V^{\bar\sigma\to t}$ with extension $R$ at $1_V$. By Cian Dorr (observation); recorded by Claude Fable 5.1 (Anthropic), on a question of Zachary Goodsell, after an observation of Christopher Sun, 2026-09-25.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* The Relational Choice and Transversal Choice arguments merged into one, stated for every extensionally full model.

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic. Its first sentence, deriving extensional fullness from ideal fullness, is now the group's reason for meeting extensionally-full.


## Notes

The variant of supported-product-free-monoids-glued-constants with infinitely many individuals. It adds the Axioms of Infinity at $e$ and $t$ to Logical Necessity, □BF, □Relational Choice, □Countable Boolean Completeness and the choice principles, without Actuality, Vicinity, the comprehension principles or Rigid Power. Unlike the base model it fails Truths are ND-necessary. Analytic Necessitism, in both forms, holds at every type but $e$, and fails at $e$ because $\kappa$ is taken at least $2^{\aleph_0}$ (Astra's note needs only $\kappa\ge|\Sigma|$). For countable $\Sigma$, the construction also works with $\kappa=\aleph_0$ and $U$ countable. Then no real number structure on individuals is possible, so both forms hold at $e$ trivially.

## Sources

- **Astra via Kodsi 22 Oct** — GPT-6 Astra (OpenAI), prompted by Daniel Kodsi, Logical Necessity without Actuality, research note of 22 October 2026, §11 (unpaginated), in Daniel Kodsi's submission of 24 October 2026 (branch classicism-results-2026-10-24 of github.com/dkodsi/Logical-Maps), listed in his pull request #18 of 26 October 2026.

<p class='cert'>Record: <code>topics/classicism/models/supported-product-surjections-glued-constants.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §§3.4–3.5, pp. 55–61. One-object action models and their semantics.
- **Background: Logical Combinatorialism.** Bacon, Andrew (2020). Logical Combinatorialism. Philosophical Review 129(4), 537–589. As cited in Classicism, §§2.5 and 3.5. Read directly for the import of 22 September 2026; section, footnote and page locators refer to the published pagination. — Appendix A.3. Gluing the interpretations of Σ at fresh arrows, as in the glued free-monoid models.
