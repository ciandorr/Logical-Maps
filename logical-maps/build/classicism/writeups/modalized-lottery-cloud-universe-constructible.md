# Modalized domains: lottery cloud [built in L]

<p class='cert'>Model — Source: Modalized Domains (2026); produced by Andrew Bacon and Claude Opus 5.5 (Anthropic); recorded by OpenAI Codex, prompted by Andrew Bacon, 21 October 2026.</p>

## Package

- **Axiom of Infinity (type t).** There are not finitely many propositions. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **Relational Choice.** Every serial binary relation has a functional subrelation.
- **□Self-Atomicity.** Necessarily, at each relational type, every possible entity (one distinct from bottom) is entailed by a self-atom: a possible entity that necessarily, if instantiated, is an atom.
- **□Rigid Comprehension.** Necessarily, every relation, including a proposition, is coextensive with a rigid one.
- **□Intensional Choice.** Necessarily, if a property is necessarily instantiated, then some property entailing it is necessarily uniquely instantiated.
- **□BF.** Necessarily, the Barcan Formula holds at every type. The predicate formulation closes the formula schema using lambda abstraction.
- **Axiom of Infinity (type e).** There are not finitely many individuals. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **□Truths are ND-necessary.** Necessarily, every truth is ND-necessary. In C this is the identity $\Box_{\ne}=\lambda p\, .\,p$.
- **¬ Mathematical Possibilism.** At each admitted carrier type, every complete Boolean algebra whose carrier contains no power-closed subcollection strictly larger than the inexact ordinal benchmark over individuals is relationally order-isomorphic to the propositions entailing some proposition.
- **¬ Non-contingency of the Continuum Hypothesis.** Either necessarily every real number structure satisfies the continuum hypothesis, or necessarily every real number structure falsifies it: that every subproperty of the continuum either injects into the natural numbers or is in bijection with the continuum. One sentence for each type $\sigma$.
- **¬ Self-atoms are atoms (type t).** Every self-atom is an atom.
- **¬ Atomicity (type t).** Every non-bottom proposition has an atom below it.
- **¬ ND (type t).** Distinct propositions are necessarily distinct.
- **¬ Rigid Rigidity.** Being rigid is a rigid property of relations, including propositions.
- **¬ Rigid Power.** If a relation is rigid, so is the property of being a rigid relation that entails it.
- **¬ □Axiom of Infinity (type t).** Necessarily, there are not finitely many propositions.
- **¬ □Potential Infinity (type t).** Necessarily, for every natural number there could be at least that many propositions.
- **¬ B for pure sentences.** The B instance for every closed sentence in the pure language.
- **¬ Analytic Necessitism.** If there could be a real number structure, there is a rigid one that is necessarily a real number structure: rigid numbers and reals, necessarily distinct, with rigid successor and membership. One sentence for each type $\sigma$.
- **¬ Second-Order Analytic Necessitism.** If there could be a real number structure, there is a rigid one, necessarily a real number structure, together with represented powers of every arity up to $n$: rigid properties of rigid relations among the structure's numbers and reals that necessarily represent every relation on them. One sentence for each type $\sigma$ and each $n\ge1$.
- **¬ Necessity of Analysis.** Every first-order analytical sentence is either true in every real number structure in every possible world or false in every real number structure in every possible world. One sentence for each type $\sigma$ and each first-order analytical sentence.

## Definition

Carry out the entire construction inside Gödel's constructible universe L. The algebras, domains and evaluations are those formed in L. In place of the Cohen algebra of [[modalized-cohen-cloud]], fix a strong limit cardinal μ>ω with cf(μ)=ω. Use one representative of every nontrivial complete Boolean algebra of cardinality <μ (Definition 6.4). Take the disjoint union of the nonzero parts of these complete Boolean algebras, with refinement given by their Boolean orders, and adjoin a refinement-isolated root r. The root sees every point and each cloud point sees its refinements. Use the full modalized-domain model of Definitions 2.1–2.10 and 4.1, with constant individual domain ω and literal individual identity. At t use all regular-open propositions; at function types use the full underlying function sets with the partial equivalence relations of Definition 2.2. Quantification uses existing entities at all refinements, as in §2.3. Evaluate at r. Interpret any relational signature constants as top; no signature verdict is recorded.

*A member of the group Modalized domains on possibility frames, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds Mathematical Possibilism. Conjectured.

*Withdrawn 2026-11-26 by OpenAI Codex (GPT-6), prompted by Daniel Kodsi: The ordinal thresholds below give the reverse cardinal bound. The conjecture that the model satisfies revised Mathematical Possibilism (Andrew Bacon and Claude Opus 5.5, 21 October 2026, recorded as a separate conjectured model) is thereby refuted; that record was removed on 1 December 2026.*

The lottery represents all complete Boolean algebras of size below μ. To obtain the revised verdict it suffices to prove that the root inexact ordinal carrier has size below μ. Then any carrier of size at least μ contains a subset of size μ, strictly larger than H and power-closed by strong limit and full actual extensions. The strict-propositional-smallness calculation alone does not give the ordinal bound.

*Address: `modalized-lottery-cloud-universe-constructible#mathematical-possibilism`. By OpenAI Codex (GPT-6), prompted by Andrew Bacon, 2026-11-16.*

### Fails Mathematical Possibilism.

Rigid check-closures generate a distinct inexact ordinal threshold for each ordinal below μ. Small collapse factors distinguish them, so the root ordinal carrier has at least μ members. Root fullness now supplies a revised-small complete algebra at type t with every nonzero interval of size $2^\mu$, whereas each nonzero proposition has a nonzero subinterval of size below μ. A second witness is the powerset of the root proposition carrier.

*Write-up: [singular-lottery-ordinal-thresholds](singular-lottery-ordinal-thresholds.html). Address: `modalized-lottery-cloud-universe-constructible#revised-small-unrepresentable`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-11-26.*

### Fails Non-contingency of the Continuum Hypothesis.

The family contains $\mathrm{RO}(\mathrm{Add}(\omega,\omega_2))$ and $\mathrm{RO}(\mathrm{Col}(\omega_1,2^{\aleph_0}))$, each of cardinality below the strong limit $\mu$. At a point of a component with algebra $B$ the model is the full $B$-valued model over $\omega$, whose type hierarchy is that of $V^B$, so a formula about real number structures holds there iff the point forces it. The points of the first component force a real number structure of sets of naturals satisfying $\neg\mathrm{CH}$, those of the second one satisfying CH; the root sees both, so neither disjunct of Non-contingency of CH holds at type $e\to t$.

*Address: `modalized-lottery-cloud-universe-constructible#ch-contingent`. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, in a trawl for cheaply settled verdicts; checked by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-29.*

### Holds Axiom of Infinity (type t).

As in [[modalized-cohen-cloud]]'s argument infinity-t, with the $2^\mu$ propositions at the root, whose identity there is literal.

*Address: `modalized-lottery-cloud-universe-constructible#infinity-t`. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, checking a proposal made in a survey of filling-in verdicts the same day, 2026-12-03.*

### Holds Relational Choice.

At the root $r$, quantifiers range over the entities existing at $r$ and identity is $\sim_r$ (Lemma 2.13), and every set of tuples of such entities closed under $\sim_r$ is the extension at $r$ of a relation existing at $r$ (Lemma 6.7: the relation with value $\{r\}$ on the tuples in the set and $\emptyset$ elsewhere, which respects identity at every cloud point because it is empty there). Given a relation $U$ serial at $r$, choose in the metatheory, for each $\sim_r$-class of inputs, one $\sim_r$-class of outputs to which its members bear $U$ at $r$. The set of pairs from chosen classes is closed under $\sim_r$, so it is the extension at $r$ of some $S$ existing at $r$; $S$ is functional at $r$ and its pairs bear $U$. This holds whatever the output type, $e$ included.

*Source: Modalized Domains on Possibility Frames, Lemma 6.7, p. 31 (numbered so in the draft of 23 October 2026). [Paper](https://andrew-bacon.github.io/techdoc/modalized-domains.pdf) From the group *Modalized domains on possibility frames*, shared argument `modalized-atomless-cloud#relational-choice`. By GPT-6 Astra (OpenAI), prompted by Daniel Kodsi, 25 October 2026; checked and recorded by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-28.*

### Holds □Self-Atomicity. Fails Self-atoms are atoms (type t).

At a cloud point $t$ every proposition is identical to $\top$ or to $\bot$ (Remark 4.6(iv)), and Atom $q$ holds at $t$ exactly when $q$ holds at $t$: if $t\in q$, then at every refinement $t^{\prime}$ a $z\le q$ is distinct from $q$ there iff $z$ is bottom there; if $t\notin q$, some refinement has $q=\bot$, where Atom $q$ fails, and holding persists. So a proposition not containing the root is a self-atom at the root whenever it is nonzero, and $\{r\}$ is an atom; every possible proposition has one of these below it, and Self-Atomicity (type t) holds at the root. At relational types, a possible $X$ at any point has, by no new entities (Lemma 4.3), an actual tuple $\bar x$ with $X\bar x$ possible; $Y:=\lambda\bar y\, .\,\bar y=\bar x\land X\bar x$ lies below $X$, is possible, and has at most one instance at every point, which at a cloud point where it is instantiated makes it an atom there (its parts are $\{\bar x\}$ cut down by propositions, and such a part differs from $Y$ at a refinement exactly when it is bottom there); so $Y$ is a self-atom. At cloud points every possible $X$ likewise has such a $Y$ below it, so Self-Atomicity holds at every point and every type. Self-atoms are atoms (type t) fails at the root: the set of points of an atomless component is a self-atom, and by Theorem 4.4(d) no atom lies below it.

*From the group *Modalized domains on possibility frames*, shared argument `modalized-atomless-cloud#self-atoms`. By Claude Fable 5.1 (Anthropic), prompted by Cian Dorr, 25 October 2026.*

### Holds □Rigid Comprehension.

The frame is a world–cloud frame. At transparent cloud points every relation is rigid. At the isolated root, the check-closure of an actual extension is a coextensive rigid relation (Definition 3.11 and Theorem 3.12). Thus RC holds at every point, and each boxed instance is valid.

*Source: Modalized Domains on Possibility Frames, Theorem 3.12, pp. 17–18; Theorem 4.4(b), p. 21. [Paper](https://andrew-bacon.github.io/techdoc/modalized-domains.pdf) From the group *Modalized domains on possibility frames*, shared argument `modalized-atomless-cloud#rigid-comprehension`. By Andrew Bacon and Claude Opus 5.5 (Anthropic), 2026-10-21.*

### Holds □Intensional Choice.

Theorem 3.14 selects witnesses on a maximal antichain of decided cloud pieces and mixes their identity profiles. At a world, choose one actual witness; the world part and the cloud mixture together form a necessarily uniquely instantiated subrelation of the given necessarily instantiated relation. Hence IC and its necessitation are valid. The proof uses ZFC.

*Source: Modalized Domains on Possibility Frames, Theorem 3.14, pp. 18–19; Theorem 4.4(b), p. 21. [Paper](https://andrew-bacon.github.io/techdoc/modalized-domains.pdf) From the group *Modalized domains on possibility frames*, shared argument `modalized-atomless-cloud#intensional-choice`. By Andrew Bacon and Claude Opus 5.5 (Anthropic), 2026-10-21.*

### Holds □BF.

Lemma 4.3 proves no new entities at any type: at a cloud point x a relation can be cut down to the regular-open closure of the principal downset of x, yielding an entity existing at the root and identical to the original at x. Proposition 3.16 therefore gives BF and □BF at every type. This uses the paper’s variable-domain quantifiers, not a fixed-domain meet calculation.

*Source: Modalized Domains on Possibility Frames, Lemma 4.3 and Theorem 4.4(b), pp. 20–21. [Paper](https://andrew-bacon.github.io/techdoc/modalized-domains.pdf) From the group *Modalized domains on possibility frames*, shared argument `modalized-atomless-cloud#barcan`. By Andrew Bacon and Claude Opus 5.5 (Anthropic), 2026-10-21.*

### Fails Atomicity (type t).

The component proposition for an atomless factor is nonzero. At the root, propositional identity is literal and entailment is inclusion, so its lower interval is the atomless factor algebra. It therefore has no propositional atom below it.

*Source: Modalized Domains on Possibility Frames, Theorem 4.4(d), p. 21. [Paper](https://andrew-bacon.github.io/techdoc/modalized-domains.pdf) From the group *Modalized domains on possibility frames*, shared argument `modalized-atomless-cloud#non-atomicity`. By Andrew Bacon and Claude Opus 5.5 (Anthropic), 2026-10-21.*

### Fails ND (type t).

The top proposition S and the cloud S minus {r} are distinct at the root, but identical at every cloud point. They witness failure of ND at type t.

*Source: Modalized Domains on Possibility Frames, Theorem 4.4(c), p. 21. [Paper](https://andrew-bacon.github.io/techdoc/modalized-domains.pdf) From the group *Modalized domains on possibility frames*, shared argument `modalized-atomless-cloud#distinctness`. By Andrew Bacon and Claude Opus 5.5 (Anthropic), 2026-10-21.*

### Holds Axiom of Infinity (type e).

At the root identity of individuals is literal and every $\sim_r$-closed set of tuples is the root extension of a relation existing there (Lemma 6.7). So the property of cardinalities false at the root of every property with an infinite root extension exists at the root; it holds of $\mathbf 0_e$ and is closed under successor, so contains every finite cardinality, none of which holds of $\lambda u\,.\,\top$, whose root extension is $\omega$.

*From the group *Modalized domains on possibility frames*, shared argument `modalized-atomless-cloud#axiom-of-infinity-e`. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, in a trawl for cheaply settled verdicts; checked by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-29.*

### Holds □Truths are ND-necessary.

At the root, $\{r\}$ is a true proposition (Proposition 1.12) possible only at $r$, which no cloud point sees, so every truth $p$ has $\Box(\Diamond\{r\}\to p)$. At a cloud point the box is idle (Lemma 3.9(c)), so with $q:=\top$ the condition is $p$ itself.

*From the group *Modalized domains on possibility frames*, shared argument `modalized-atomless-cloud#truth-implies-nd-necessity`. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, in a trawl for cheaply settled verdicts; checked by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-29.*

### Fails Rigid Rigidity, Rigid Power.

Each member has the Cohen algebra as a component (the lottery's family includes it, of cardinality $2^{\aleph_0}<\mu$). At type $e\to t$ let $c$ send $n$ to the Cohen bit $\{p:p(n)=1\}$ on that component and to $\varnothing$ elsewhere; it is rigid at every Cohen point (Lemma 3.10). A relation rigid at the root with root extension $D$ agrees on the Cohen component with the check-closure $\check D$ (persistence, and inextensibility against $\check D$), which decides every $n$; so its identity with $c$ holds at no Cohen point. If $\lambda X\,.\,\operatorname{Rigid}(X)$ were rigid at the root, inextensibility against the check-closure of its root extension would make it entail, at every Cohen point, a join of such identities, none containing a Cohen point; but it holds of $c$ on the whole Cohen component. The same refutes Rigid Power at $\lambda x\,.\,\top$.

*From the group *Modalized domains on possibility frames*, shared argument `modalized-atomless-cloud#rigid-rigidity`. It requires that The family contains the Cohen algebra $\mathrm{RO}(\mathrm{Fn}(\omega,2))$. Here: The family contains the Cohen algebra, of cardinality $2^{\aleph_0}<\mu$. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, in a trawl for cheaply settled verdicts; checked by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-29.*

### Fails □Axiom of Infinity (type t).

At a cloud point every proposition is identical to $\top$ or to $\bot$ (Remark 4.6(iv), as in self-atoms), so no three propositions are pairwise distinct there, and the Infinity schema at type $t$ fails; so does the Axiom of Infinity at type $t$, which implies it in C (axiom-of-infinity-t-implies-infinity-t), the model being a model of C (Theorem 4.4). The root sees every cloud point, so the boxed Axiom fails at the root.

*From the group *Modalized domains on possibility frames*, shared argument `modalized-atomless-cloud#necessary-axiom-of-infinity-t`. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-31.*

### Fails □Potential Infinity (type t).

At a cloud point every proposition is identical to $\top$ or to $\bot$ (Remark 4.6(iv), as in self-atoms), and a cloud point sees only cloud points. So at no point that a cloud point sees are three propositions pairwise distinct, and the numeral $\operatorname{Suc}_t\operatorname{Suc}_t\operatorname{Suc}_t\mathbf 0_t$, a finite cardinality, holds there of no property of propositions: Potential Infinity (type $t$) fails at every cloud point, the model being a model of C (Theorem 4.4). The root sees every cloud point, so its necessitation fails at the root.

*From the group *Modalized domains on possibility frames*, shared argument `modalized-atomless-cloud#necessary-potential-infinity-t`. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*

### Fails B for pure sentences.

Extensionality at $t$ fails at the root (Theorem 4.4(c)) and holds at every cloud point (Remark 4.6(iv)), which sees only cloud points; so its negation is true at the root and not possible at any cloud point.

*From the group *Modalized domains on possibility frames*, shared argument `modalized-atomless-cloud#pure-b`. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, in a trawl for cheaply settled verdicts; checked by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-29.*

### Fails Analytic Necessitism, Second-Order Analytic Necessitism.

The atomless factor has a countable disjoint family of nonzero elements, whose joins give at least continuum many root propositions. All actual extensions on their identity classes are available at the root. At type $t$ these present the usual numbers, reals, successor and membership, giving an actual real number structure. At every cloud point propositions are internally limited to top and bottom (Remark 4.6(iv)), so no real number structure of this type exists there. Hence none is necessarily a real number structure. This refutes both principles.

*Write-up: [modalized-cloud-analysis](modalized-cloud-analysis.html). From the group *Modalized domains on possibility frames*, shared argument `modalized-atomless-cloud#analytic-necessitism-finite-cloud-propositions`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, independently checked by a second GPT-6 agent, 2026-11-26.*

### Fails Necessity of Analysis.

The Cohen algebra occurs as a factor (in the lottery it has size below the strong limit $\mu$). The parameter-free analytical sentence that every real is constructible holds at the isolated root built in $L$. The Cohen factor forces a nonconstructible real. At type $et$ there is a real number structure at the root and a forced one in that factor, so neither necessity disjunct holds. In an arbitrary ground universe the verdict depends on its analytical theory.

*Write-up: [modalized-cloud-analysis](modalized-cloud-analysis.html). From the group *Modalized domains on possibility frames*, shared argument `modalized-atomless-cloud#necessity-of-analysis-constructible`. It requires that The family contains the Cohen algebra $\mathrm{RO}(\mathrm{Fn}(\omega,2))$. Here: The family contains the Cohen algebra, of cardinality $2^{\aleph_0}<\mu$. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, independently checked by a second GPT-6 agent, 2026-11-26.*

*Revised 2026-12-01 by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr:* Merged from the members' own arguments of the same id, whose texts differed only in their first sentence ("Its one factor is the Cohen algebra." for modalized-cohen-cloud; "The Cohen algebra has size below the strong limit $\mu$ and occurs as a factor." for modalized-lottery-cloud).

*Revised 2026-12-02 by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr:* Now also applies to the variant of modalized-cohen-idempotent-sum built in $L$: its Cohen component is the full modalized-domain model on the Cohen algebra, and its refinement-isolated root has every $\sim_r$-closed set of root tuples as a root extension (its argument infinity), so the same two real number structures exist and the same sentence separates them. Text unchanged.


## Notes

There are 2^μ propositions at the root and 2^ℵ₀ rigid properties of individuals up to root identity. Choosing μ above any prescribed cardinal gives the unbounded-size assertion of Corollary 6.9. The original source uses strict propositional smallness. This model implements the paper’s full modalized-domain semantics. Bacon’s handout of 19 October 2026 presents the same frame, proposition algebra and individuals with constant domains, the functions self-related at every point, and quantifiers as meets and joins over them; it was recorded until 23 October 2026 as the separate model lottery-algebra-actual-point, with the same verdicts, and was folded into this record by Zachary Goodsell’s decision. The two are believed elementarily equivalent, since the handout’s domains are the root-existing entities of this model, every entity existing at a cloud point is identical there to a root-existing one (Lemma 4.3), and both models’ root-existing relations are, up to identity, the pairs of an actual extension and an extensional cloud profile, so every formula denotes the same proposition in both (argument by Claude Fable 5.1, prompted by Zachary Goodsell, 23 October 2026, not independently checked).

## Sources

- **Modalized Domains (2026)** — Andrew Bacon and Claude Opus 5.5 (Anthropic), Modalized Domains on Possibility Frames, draft of 20 October 2026, Theorem C; Theorem 6.8 and Corollary 6.9, p. 29.
- **Large models handout** — Andrew Bacon, Arbitrarily Large Models of Classicism with □Rigid Comprehension, Intensional Choice and Mathematical Possibilism, handout supplied 19 October 2026, §§2–8, the same frame and proposition algebra with constant domains, recorded until 23 October 2026 as lottery-algebra-actual-point.

<p class='cert'>Record: <code>topics/classicism/models/modalized-lottery-cloud.yaml</code></p>

## Paper references

- **Proof: [Modalized Domains on Possibility Frames](https://andrew-bacon.github.io/techdoc/modalized-domains.pdf).** Andrew Bacon and Claude Opus 5.5 (Anthropic), Modalized Domains on Possibility Frames, draft of 20 October 2026. — Theorem C; Theorem 6.8 and Corollary 6.9, p. 29
