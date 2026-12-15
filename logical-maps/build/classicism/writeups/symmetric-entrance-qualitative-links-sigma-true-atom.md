# Symmetric ideally-full model: a one-point entrance to the qualitative-links tail [Σ true atom]

<p class='cert'>Model — Source: Misc.; produced by GPT-6 Astra (OpenAI), prompted by Daniel Kodsi, 22 October 2026; recorded by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 24 October 2026.</p>

## Package

- **Self-atoms are atoms.** At each relational type, every self-atom is an atom.
- **Self-atoms are strong atoms.** At each relational type, every self-atom is a strong atom: it necessarily entails every entity of the type or its negation.
- **Rigid Comprehension.** Every relation, including a proposition, is coextensive with a rigid one.
- **Atomicity.** Every non-bottom entity of each relational type has an atom below it.
- **Relational Choice.** Every serial binary relation has a functional subrelation.
- **Weakly Rigid Power.** If a relation is weakly rigid, so is the property of being a weakly rigid relation that entails it.
- **□Strong Actuality.** Necessarily, there is a true strong atom: a true proposition that necessarily entails every proposition or its negation.
- **□Truths are ND-necessary.** Necessarily, every truth is ND-necessary. In C this is the identity $\Box_{\ne}=\lambda p\, .\,p$.
- **□Weak Rigid Comprehension.** Necessarily, every relation, including a proposition, is coextensive with a weakly rigid one.
- **Possible Infinity (type t).** Possibly there are not finitely many propositions: the Axiom of Infinity at this type, under a diamond.
- **Actuality.** There is a true proposition that entails every true proposition.
- **Arithmetic Necessitism.** Given that necessarily zero is not a successor and successor is injective on numbers, the numbers at $\sigma$ form a rigid property. One sentence for each type $\sigma$.
- **Truths are ND-necessary.** Every truth is ND-necessary, that is, necessary under the distinctness-preserving modality.
- **□Potential Infinity (type t).** Necessarily, for every natural number there could be at least that many propositions.
- **¬ Atoms are self-atoms (type t).** Every atom is a self-atom: necessarily, if it is true, it is an atom.
- **¬ Self-Atomicity (type t).** Every possible proposition is entailed by a self-atom: a possible proposition that necessarily, if true, is an atom, that is, one that entails that it is the actual world.
- **¬ □Self-atoms are atoms (type t).** Necessarily, every self-atom is an atom.
- **¬ □Self-atoms are strong atoms (type t).** Necessarily, every self-atom is a strong atom.
- **¬ □Tame Rigidity.** Necessarily, every weakly rigid relation, including a proposition, is rigid.
- **¬ BF (type t).** If every proposition necessarily has a property, then necessarily every proposition has it.
- **¬ ND (type t).** Distinct propositions are necessarily distinct.
- **¬ Strong Atomicity (type t).** Every possible proposition is entailed by a strong atom, one that is possible and necessarily entails every proposition or its negation.
- **¬ □Atomicity (type t).** Necessarily, every non-bottom proposition has an atom below it.
- **¬ □Rigid Power.** Necessarily, if a relation is rigid, so is the property of being a rigid relation that entails it.
- **¬ Infinity Schema (type t).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **¬ B for pure sentences.** The B instance for every closed sentence in the pure language.
- **¬ Axiom of Infinity (type e).** There are not finitely many individuals. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **¬ Infinity Schema (type e).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **¬ Possible Infinity (type e).** Possibly there are not finitely many individuals: the Axiom of Infinity at this type, under a diamond.
- **¬ Potential Infinity (type e).** For every natural number, there could be at least that many individuals: each number counted at type $e$ possibly holds of some property of individuals.
- **¬ Modal Freedom (signature Σ).** For pure formulas P and Q with free variables among the disjoint tuples x and y, and distinct constants c and d of matching types, if P is possible at c and Q is possible at d then P and Q are jointly possible there.
- **¬ No Contingency (signature Σ).** Each closed sentence of the language of the fixed signature Sigma, if true, is necessary. A sentence schema, standing to No Pure Contingency as Possibility Maximalism (signature Σ) stands to Possibility Maximalism (pure).
- **¬ Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.
- **¬ Separated Structure.** For each typed nonlogical constant c and closed same-typed terms F,G not containing c, equality after application to c implies equality of F and G.
- **¬ Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **¬ Maximalism (signature Σ).** The Maximalism schema for the fixed nonlogical signature Σ: every closed identity of its language not provable in C(Σ) is false.

## Definition

A symmetric ideally-full model in the sense of Dorr's draft (Definitions 15–18): each object $V$ carries a group $G_V$ of arrows $V\to V$, its [[symmetry-constraint|symmetries]], the arrows act on a base of points (usually the individuals), and the pinning sets at each object are its finite sets of base points. The relational domains hold exactly the symmetric intensions [[pinning|pinned down]] by a finite set.

A symmetric ideally-full model on two objects. The tail $B$ has the pinning base, arrows and symmetry group of [[symmetric-qualitative-links]], together with one further point $d$, fixed by every arrow and every symmetry and in the image of no other point. The entrance $A$ has pinning base $\{*\}$, trivial symmetry group and the ideal of finite sets, and one arrow $i:A\to B$, sending $*$ to $d$, so that $m\circ i=i$ for every arrow $m$ out of $B$; there are no arrows from $B$ to $A$. Evaluation point: $1_A$.

Individuals, fixed for this record: there is a single individual at every object. The arrows still act on the base as the construction says, and the base still supplies the pinning sets and the symmetry groups.

Interpretation of Σ, fixed for this record: one designated relational constant $c$ of type $\tau=\bar\sigma t$ denotes $\lambda\bar x\, .\,a$, where $a$ is the unique true atom of the model, the actual-world proposition, the symmetry group; a second designated constant $d$ of the same type denotes $\lambda\bar x\, .\,\neg a$; every other constant of Σ, of which there is at least one, is relational and denotes the top element of its type.

*A member of the group Symmetric ideally-full models, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds Self-atoms are atoms, Self-atoms are strong atoms. Fails Atoms are self-atoms (type t), Self-Atomicity (type t), □Self-atoms are atoms (type t), □Self-atoms are strong atoms (type t).

At $A$ the propositions are the four subsets of $\{1_A,i\}$. The atom $\{i\}$ is not a self-atom: its transport along $i$ is the set of all arrows out of $B$, since $m\circ i=i$ for every $m$, which is not an atom at $B$. So Atoms are self-atoms (type t) fails, and Self-Atomicity (type t) fails, $\{i\}$ being possible with no self-atom below it. No self-atom at $A$ has a pair at $i$, for the same reason: its transport along $i$ would be the constant intension of a set of tuples at $B$ over all arrows out of $B$, which has a proper nonzero part over any nonzero proper proposition of $B$. So the self-atoms at $A$ sit over $1_A$ with one tuple, are atoms, and are strong atoms, their transport along $i$ being empty: Self-atoms are atoms and Self-atoms are strong atoms hold at $A$, at every type. At $B$, the tail of symmetric-qualitative-links with the fixed point $d$, the self-atom of that model built from a collapsing arrow $k$ and a finite $N$ with $k(N)\supseteq\{0,1\}$ is again a self-atom that is not an atom, $d$ being fixed by every arrow and every symmetry; so Self-atoms are atoms (type t) and Self-atoms are strong atoms (type t) fail at $B$, which $i$ reaches, and their boxed forms fail at $A$.

*By Claude Fable 5.1 (Anthropic), prompted by Cian Dorr, 25 October 2026.*

### Holds Rigid Comprehension.

The entities at $A$ are the pairs $(E,S)$ of an extension $E$ at $1_A$ and a $G$-invariant extension $S$ at $i$, and transport along $i$ gives the constant intension $S$, fixed by every arrow. So $(E,i\cdot E)$ is persistent and weakly inextensible at $A$ and at $B$: a rigid coextension of any relation with extension $E$.

*Write-up: [symmetric-entrance-qualitative-links](symmetric-entrance-qualitative-links.html). By GPT-6 Astra (OpenAI), prompted by Daniel Kodsi, 22 October 2026, 2026-10-24.*

### Holds Atomicity.

The entities at $A$ of each relational type form the complete atomic algebra of pairs of a set of tuples at $A$ and a union of $G$-orbits of tuples at $B$.

*Write-up: [symmetric-entrance-qualitative-links](symmetric-entrance-qualitative-links.html). By GPT-6 Astra (OpenAI), prompted by Daniel Kodsi, 22 October 2026, 2026-10-24.*

### Holds Relational Choice.

A graph chosen in the metatheory, paired with the empty set, is an entity at $A$.

*Write-up: [symmetric-entrance-qualitative-links](symmetric-entrance-qualitative-links.html). By GPT-6 Astra (OpenAI), prompted by Daniel Kodsi, 22 October 2026, 2026-10-24.*

### Holds Weakly Rigid Power.

For weakly rigid $F=(E,i\cdot E)$, a weakly rigid relation below its transport at $B$ is the constant intension of a set $D$ of transported tuples, which is the transport of $(E_D,i\cdot E_D)$ for $E_D:=\{\bar x\in E:i\cdot\bar x\in D\}$. So the weak power property of $F$ is the pair of its extension and that extension's transport, and is rigid.

*Write-up: [symmetric-entrance-qualitative-links](symmetric-entrance-qualitative-links.html). By GPT-6 Astra (OpenAI), prompted by Daniel Kodsi, 22 October 2026, 2026-10-24.*

### Holds □Strong Actuality.

The proposition true at $A$ only is a strong true atom there, its transport being $\bot$; at $B$ the tail's strong true atom serves.

*Write-up: [symmetric-entrance-qualitative-links](symmetric-entrance-qualitative-links.html). By GPT-6 Astra (OpenAI), prompted by Daniel Kodsi, 22 October 2026, 2026-10-24.*

### Fails □Tame Rigidity.

With one individual, $d$ is a pinning point only, so the domains at $B$ are those of symmetric-qualitative-links-individuals-singleton, which fails Tame Rigidity at $(t\to t)\to t$ (the argument tame-rigidity of symmetric-qualitative-links), and $B$ is reachable from $A$.

*Write-up: [symmetric-entrance-qualitative-links](symmetric-entrance-qualitative-links.html). By GPT-6 Astra (OpenAI), prompted by Daniel Kodsi, 22 October 2026, 2026-10-24.*

### Fails BF (type t), ND (type t), Strong Atomicity (type t).

With $r$ the proposition true at $A$ only: every proposition $p$ at $A$ necessarily satisfies $r\lor p=\top\lor p=\bot$, its transport being $\top$ or $\bot$, but a contingent proposition of the tail does not, so BF at $t$ fails; $r\ne\bot$ while their transports agree; and $\neg r$ is an atom whose transport $\top$ is split at $B$, so no strong atom lies below it.

*Write-up: [symmetric-entrance-qualitative-links](symmetric-entrance-qualitative-links.html). By GPT-6 Astra (OpenAI), prompted by Daniel Kodsi, 22 October 2026, 2026-10-24.*

### Holds □Truths are ND-necessary, □Weak Rigid Comprehension, Possible Infinity (type t). Fails □Atomicity (type t), □Rigid Power, Infinity Schema (type t), B for pure sentences.

The arrows out of $A$ are $1_A$ and $i$, with $m\circ i=i$ for every $m$, so $i$ sees only itself and a closed sentence holds at $i$ iff at $1_B$; so a boxed sentence holds at $1_A$ iff it holds there and at $1_B$, where the tail, as the notes say, has the verdicts of the qualitative-links model with one individual: Truths are ND-necessary and Weak Rigid Comprehension hold, Atomicity at $t$ and Rigid Power fail, and there are infinitely many propositions. At $A$ there are exactly four propositions, so Infinity at $t$ fails there, and the pure sentence saying so is true at $1_A$ and false at $1_B$, impossible at $i$.

*Address: `symmetric-entrance-qualitative-links-sigma-true-atom#transfer`. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, in a trawl for cheaply settled verdicts; checked by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-29.*

### Holds Actuality.

The symmetry group is the smallest symmetric set of arrows containing the identity, and by the condition it is pinned down by a finite set, so it is a proposition in the domain, and an atom entailing every truth.

*Source: Boolean Completeness does not imply Rigid Comprehension, Proposition 24, p. 13; §7.1, p. 21; §8, pp. 23–26. From the group *Symmetric ideally-full models*, shared argument `symmetric-ideally-full#actuality`. It requires that The symmetry group, the smallest symmetric set of arrows containing the identity, is pinned down by a finite set. Here: The symmetry group at $A$ is its identity alone, pinned down by $\varnothing$. By Cian Dorr, 2026-09-19.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* The three members' versions stated once; what pins the group down is each member's reason for meeting symmetry-group-pinned.

### Holds Arithmetic Necessitism.

As the argument arithmetic-necessitism-extensionally-full, with the property of being a numeral supplied by pinning. The intension $Z$ whose value at each arrow $k$ out of the evaluation object is the set of numerals $\mathbf 0_\sigma,\operatorname{Suc}_\sigma\mathbf 0_\sigma,\ldots$ at the target of $k$ is pinned down by the empty set, its value depending on the arrow only through its target, and is symmetric, transport along a permutation of the points carrying numerals to numerals, as transport along any arrow does, numerals being closed terms; so it is in the domain, and so is its transport $k\cdot Z$ to any reachable object, whose extension there is exactly the numerals. Hence at every reachable object the numbers at $\sigma$, the instances of the least inductive property, are exactly the numerals, which transport to numerals; persistence and, given $\Box I^*_\sigma$, necessary distinctness are theorems of C, and inextensibility follows as in that argument. So Arithmetic Necessitism holds at every type. No choice is used.

*General argument `arguments/arithmetic-necessitism-finitely-pinned`. It requires that Write an entity of relational type at the evaluation object as its intension $k\mapsto Y_k$ over the arrows $k$ out of it, so that $Y\bar a$ holds at $k$ iff $k\cdot\bar a\in Y_k$; $Y$ is pinned down by a finite set $N$ of the points the arrows act on when $Y_k=Y_{k^{\prime}}$ for any arrows $k,k^{\prime}$ agreeing on $N$. Every entity in a domain is pinned down by a finite set, in the sense that $k\cdot x=k^{\prime}\cdot x$ for arrows agreeing on it, and the domain of each relational type at the evaluation object holds every intension pinned down by a finite set (in a symmetric model, every symmetric one). Here: Both objects carry the ideal of finite sets, and the domains hold every symmetric intension pinned down by a finite set. By Claude Fable 5.1 (Anthropic), prompted by Zachary Goodsell, 2026-10-23.*

### Holds Truths are ND-necessary.

For a true $p$, $a\le p$, since $a$ entails every truth. Take $q:=a$ in the definition of $\Box_{\ne}p$: at a world in $a$, $p$ holds; at a world outside $a$, $\Diamond a$ fails. So every truth is $\Box_{\ne}$-necessary.

*General argument `arguments/nd-necessity-isolated-actual-world`. It requires that The actual-world proposition $a$ is in the domain and entails every truth, and no world outside $a$ sees a world in $a$. Here: $\{1_A\}$ is in the domain and entails every truth, and the only other world, $i$, sees only itself. By Claude Fable 5.1 (Anthropic), prompted by Cian Dorr, 2026-09-23.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* The finite-support, symmetric and full action models' copies (eight records) stated once for the topic; what varied, why no world outside the actual world sees back into it, is each record's reason for meeting actual-world-isolated.

### Holds □Potential Infinity (type t).

As for individuals (the argument necessary-potential-infinity-individuals), at type $t$. Let $v$ be an object reachable from the evaluation point, and $u$ an object with infinitely many propositions to which $v$ has an arrow. The Axiom of Infinity at type $t$ holds at the identity arrow of $u$, by the argument necessary-axiom-of-infinity-propositions at the reachable object $u$; so it holds at the arrow from $v$ to $u$, and Possible Infinity (type $t$) holds at the identity arrow of $v$. Potential Infinity (type $t$) follows from it in C ([[possible-infinity-t-implies-potential-infinity-t]]), and the model is a model of C. So Potential Infinity holds at the identity arrow of every reachable object, and its necessitation at the evaluation point. No choice is used.

*General argument `arguments/necessary-potential-infinity-propositions`. It requires that At every object $v$ reachable from the evaluation point, and for $\sigma=e$ and $\sigma=t$: identity at type $\sigma$ is literal at the identity arrow of $v$, and some entity of type $(\sigma t)t$ in the domain at $v$ holds, at the identity arrow of $v$, of exactly those entities of type $\sigma t$ in the domain there whose extension at that arrow is finite. Extensional fullness at every object gives this, and so does codomain-intensions, the intension with value $S_U$ at every arrow into $U$ being in the domain for any sets $S_U$. Here: Every object's domains hold the symmetric intensions pinned down by a finite set. The intension holding at each arrow, into $U$, of exactly the entities of type $\sigma t$ at $U$ with finite extension at $1_U$ depends only on the codomain and is preserved by the symmetries, which preserve finiteness, so it is symmetric and pinned down by $\emptyset$; the haecceity of an entity is symmetric and pinned down by the set pinning the entity, so identity is literal. It requires that Every object reachable from the evaluation point has an arrow to an object with infinitely many propositions. Here: The tail $B$ has infinitely many propositions, as in the argument for Possible Infinity (type $t$), and the entrance $A$ has the arrow $i$ to it. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*

### Fails Axiom of Infinity (type e), Infinity Schema (type e), Possible Infinity (type e).

No two individuals are distinct, and the numeral $\operatorname{Suc}_e\mathbf{0}_e$ holds of the universal property at type $e$ at every world.

*General argument `arguments/one-individual`. It requires that There is exactly one individual, at every world. Here: There is a single individual at every object. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-02.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic.

### Fails Potential Infinity (type e).

The numeral $\operatorname{Suc}_e\operatorname{Suc}_e\mathbf{0}_e$, a finite cardinality, holds of no property at any world: a property it holds of has two distinct instances, and no two individuals are distinct. So Potential Infinity (type $e$) fails, at that number. This is the strongest of the failures of infinity at type $e$ in such a model, the Axiom of Infinity and Possible Infinity each implying Potential Infinity.

*General argument `arguments/potential-infinity-one-individual`. It requires that There is exactly one individual, at every world. Here: There is a single individual at every object. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*

### Fails Modal Freedom (signature Σ).

Let $P(X)$ be the pure formula $\forall\bar x\, .\,X\bar x$. Then $P(c)$ denotes $a$, which is true, so possible, and $P(d)$ denotes $\neg a$, which is possible because the actual world is contingent. But $P(c)\land P(d)$ denotes $a\land\neg a$, which is impossible. Since $c$ and $d$ are distinct constants, this is a failing instance of Modal Freedom (signature Σ). The second constant changes no other verdict: $d$ denotes what $\neg c$ does, so every sentence of the signature means what one without $d$ means.

*General argument `arguments/sigma-true-atom-modal-freedom`. It requires that Σ has a designated relational constant $c$ of type $\tau=\bar\sigma t$ denoting $\lambda\bar x\, .\,a$, where $a$ is the actual-world proposition, the unique true atom, and a second designated constant $d$ of the same type denoting $\lambda\bar x\, .\,\neg a$; every other constant, of which there is at least one, is relational and denotes the top element of its type. Here: This is the interpretation. It requires that The actual-world proposition $a$, the strongest truth, is in the domain; it is necessary at no world, and some arrow $k$ out of the evaluation object takes it to a proposition false at $k$'s target ($1\notin k\cdot a$). Here: The proposition true at $A$ only is the strongest truth; its transport along $i$ is $\bot$, so it is necessary at no world and $i$ does not fix it. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-02.*

### Fails No Contingency (signature Σ), Witnessed Possibility, Separated Structure, Independence (signature Σ), Maximalism (signature Σ).

No Contingency (signature Σ) fails, since the Σ-sentence $\forall\bar x\, .\,c\bar x$ denotes $a$, true and contingent; Witnessed Possibility fails for the pure formula $x=\top_\tau$, witnessed by $\top_\tau$, since $\Diamond(c=\top_\tau)$ is $\Diamond\Box a$ and $a$ is necessary at no world; Separated Structure fails with it, being equivalent to Possibly Witnessed Possibility; Independence (signature Σ) and Distinctness Maximalism (signature Σ) fail through the other relational constants: such a constant $c'$ of type $\tau'$ denotes what the closed pure term $\top_{\tau'}$ denotes, and $c'=\top_{\tau'}$ is a true identity that C(Σ) does not prove. These two failures need only the other constants, not the designated ones.

*General argument `arguments/sigma-true-atom`. It requires that Σ has a designated relational constant $c$ of type $\tau=\bar\sigma t$ denoting $\lambda\bar x\, .\,a$, where $a$ is the actual-world proposition, the unique true atom, and a second designated constant $d$ of the same type denoting $\lambda\bar x\, .\,\neg a$; every other constant, of which there is at least one, is relational and denotes the top element of its type. Here: This is the interpretation. It requires that The actual-world proposition $a$, the strongest truth, is in the domain; it is necessary at no world, and some arrow $k$ out of the evaluation object takes it to a proposition false at $k$'s target ($1\notin k\cdot a$). Here: The proposition true at $A$ only is the strongest truth; its transport along $i$ is $\bot$, so it is necessary at no world and $i$ does not fix it. By Claude Fable 5.1 (Anthropic), at Cian Dorr’s request, 2026-09-22.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* The verbatim copies in ten records (finite-support, symmetric and full action models) stated once for the topic. Its B clause is now sigma-true-atom-b, which needs an arrow from which the actual world is out of reach. "$a$ is fixed by no arrow but the identity" became "some arrow does not fix $a$": in a symmetric model the actual-world proposition is the symmetry group, which its members fix, and the conclusion needs only the weaker claim.

*Revised 2026-12-12 by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr:* Dropped the closing remark that no closed pure term denotes $\lambda\bar x\, .\,a$. It is false in some models meeting the conditions: in the full two-object chain $W_0\to W_1$ the closed pure sentence $\exists p\,(\Diamond p\wedge\Diamond\neg p)$ denotes the actual-world proposition. No verdict depended on it (found by the Lean work of 12 December 2026).


## Notes

Rigid Comprehension, Weakly Rigid Power, Atomicity, Relational Choice and □Strong Actuality do not make Tame Rigidity necessary. Recorded with one individual, as built; the base at $A$ being the single point $*$, the group's variant with the base as individuals is not generated. The construction works for any one-object symmetric ideally-full tail with one individual: the entrance has these principles and fails the necessitation of whatever fails in the tail. Lean certificates of Relational Choice and of the failures of BF at $t$ and at the relational types are Astra's (Classicism.Meta.Intensional.FixedPointEntrance.Qualitative), ported from the submission; the rigidity verdicts are not formalized there.

## Sources

- **Astra (Kodsi) 22 Oct** — GPT-6 Astra (OpenAI), prompted by Daniel Kodsi, A fixed-point entrance model, Tame Rigidity without □Tame Rigidity, research note of 22 October 2026, §§1–6 (unpaginated), in Daniel Kodsi's submission of 24 October 2026 (branch classicism-results-2026-10-24 of github.com/dkodsi/Logical-Maps).
- **BC does not imply RC** — Cian Dorr, Boolean Completeness does not imply Rigid Comprehension, draft of 30 July 2026, Definitions 15–18, p. 8; Proposition 20.

<p class='cert'>Record: <code>topics/classicism/models/symmetric-entrance-qualitative-links.yaml</code></p>

## Paper references

- **Background: Boolean Completeness does not imply Rigid Comprehension.** Dorr, Cian. Boolean Completeness does not imply Rigid Comprehension. Unpublished draft in progress, 30 July 2026, 27 pages. All page, proposition and lemma locators for this source refer to that draft. Parts of the draft were drafted with AI assistance; its mathematical claims are attributed to the author. — Definitions 15–18, p. 8; Proposition 20. Symmetric ideally-full models, of which this is one.
