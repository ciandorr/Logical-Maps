# Strong Possibility (signature Σ) ⇒ ⊥

For every signature $\Sigma$, [[strong-possibility-signature-r|Strong Possibility (signature Σ)]]
is inconsistent with $\operatorname{Max}(\mathsf C(\Sigma))$ ([[maximalization]]); with $\Sigma$
empty this is the inconsistency of [[strong-possibility-r|Strong Possibility (pure)]]. Write
$$
\Box_{\ne}p:=\exists q\,.\,q\land\Box(\Diamond q\to p),\qquad
\Diamond_{\ne}p:=\neg\Box_{\ne}\neg p\;\leftrightarrow\;\forall q\,.\,q\to\Diamond(p\land\Diamond q).
$$
So $p$ is $\Diamond_{\ne}$-possible when, whatever truth $q$ you pick, you can go to a $p$-world
and come back to a $q$-world from there. Call $q$ the *guard*. Strong Possibility asks this of
every closed sentence consistent with $\operatorname{Max}(\mathsf C(\Sigma))$; Maximalism alone
gives only $\Diamond P$. An explicit model of $\operatorname{Max}(\mathsf C(\Sigma))$ would satisfy
it ([[explicit-model-initial-and-strong-possibility]]), and there is none
([[separation-rules-out-explicit-models]]); but the inconsistency of Strong Possibility is the
stronger result.

This needs more than [[separation-rules-out-explicit-models]] did, since Strong Possibility has no infinitary rule to call on. In place of the rule it uses models of Maximalism in which every entity is *described* by a closed term everywhere except at one world. We give the argument for Classicism, and say at the end what an extension of Classicism would have to supply.

## The shape of the argument

Let $Q$ be a closed pure term of type $(tt)t$ with the [[separation-property|separation property]] for Classicism in every signature, such as the term of [[parameter-free-separation]]. Its Russell–Myhill property $R_Q$ and the theorem (RM) are those of [[russell-myhill-theorem]].

The plan is to find a closed sentence $J$ and two closed sentences $\Psi_J$ and $\Psi_{\neg J}$, all pure, with two properties:

1. **Each of $\Psi_J$, $\Psi_{\neg J}$ is consistent with $\operatorname{Max}(\mathsf C(\Sigma))$.** Then Strong Possibility gives both $\Diamond_{\ne}\Psi_J$ and $\Diamond_{\ne}\Psi_{\neg J}$.
2. **$\vdash\Diamond_{\ne}\Psi_J\to\neg J$, and likewise $\vdash\Diamond_{\ne}\Psi_{\neg J}\to J$.** Together with the first property, these give $\neg J$ and $J$.

Ordinary possibility could never do this, since $\Diamond\Psi_J\land\Diamond\Psi_{\neg J}$ is harmless. The contradiction uses the guard: we pick, as the truth to be restored, one that $\Psi_J$ makes it impossible to restore.

For a closed sentence $J$, put
$$
\Psi_J\coloneqq\forall F^{tt}\,.\,QF=QR_Q\to\Box\bigl(J\to F(QR_Q)\bigr).
$$

There is a great deal of freedom in the choice of $J$. The guard lemma below works for every $J$, and the consistency step asks only that $J$ be false at one model of a certain kind and true at another. Two examples are given below, one of which works for every $\Sigma$. Nothing about $J$ interacts with $Q$.

## The guard lemma

**Guard Lemma.** *$\vdash\Diamond_{\ne}\Psi_J\to\neg J$, for every closed sentence $J$.*

*Proof.* Suppose for contradiction that $J$ and $\Diamond_{\ne}\Psi_J$. Take $F$ as in (RM), and use $q:=J\land\neg F(QR_Q)$ as the guard; it is true. Then $\Diamond_{\ne}\Psi_J$ implies that $\Diamond(\Psi_J \wedge \Diamond(J\land\neg F(QR_Q)))$. But by the necessity of identity, $\Box(QF=QR_Q)$ and thus $\Box(\Psi_J \to \Box(J\to F(QR_Q)))$: contradiction. $\square$

## Consistency: descriptive coalesced sums and the choice of $J$

It remains to choose $J$ and show that $\Psi_J$ and $\Psi_{\neg J}$ are each consistent with $\operatorname{Max}(\mathsf C(\Sigma))$. Given the Russell–Myhill argument and the guard lemma, this is initially surprising. The first says that some $F$ with $QF=QR_Q$ is false of the diagonal. $\Psi_J$ says that every such $F$ is necessarily true of it wherever $J$ holds. The tension is resolved by the difference between what is true of *arbitrary* properties and what is *provable* about *definable* ones. A [[descriptive-coalesced-sum|descriptive coalesced sum]] is an action model of $\operatorname{Max}(\mathsf C(\Sigma))$ in which every entity $\mathbf h$ in the domain of the root object $W_0$ corresponds to a closed term $\overline{\mathbf h}$ such that $\mathbf h$ becomes identical to the denotation of $\overline{\mathbf h}$ when transported to any object other than the root. In it, if $Q\mathbf h=QR_Q$ at the root, then  $\vdash Q\overline{\mathbf h}=QR_Q$. By (S), $\mathbf h$ is then true of the diagonal everywhere except perhaps at the root itself. So if $J$ is false at the root, then $\Box(J\to\mathbf h(QR_Q))$ holds there  and $\Psi_J$ is true there. A suitable $J$ is one that is false at the root of some descriptive coalesced sum and true at the root of another.

A descriptive coalesced sum is built over $\Sigma^+$, which is $\Sigma$ with any fresh individual constants we like added (at least one if $\Sigma$ has none). Sentences are evaluated at its root $W_0$, which has the following features. The construction is given on the Background page ([[descriptive-coalesced-sum]]); with one copy of each constant it is the model [[coalesced-definable-root-signature]].

- **Maximalism holds at $W_0$.** Every closed sentence of $\Sigma$ consistent with $\mathsf C(\Sigma)$ is true at some world possible from $W_0$.
- **The worlds possible from $W_0$ are as varied as theories allow.** If a sentence of $\Sigma^+$ is consistent with Classicism, it holds at some world $w\ne W_0$ possible from $W_0$. Conversely, every theorem holds at every such $w$. This gives Maximalism.
- **Every individual at $W_0$ is a copy of an individual constant.** Each individual constant $c$ of $\Sigma^+$ has one or more *copies* at $W_0$, and $c$ denotes one of them. Distinct constants have distinct copies. At every world beyond $W_0$, every copy of $c$ behaves exactly as $c$ does.
- **Away from $W_0$, everything is described by a term.** For every entity $\mathbf x$ at $W_0$ of relational type there is a closed term $\overline{\mathbf x}$ of $\Sigma^+$, its *description*, such that at every world $w\ne W_0$ possible from $W_0$, $\mathbf x$ behaves exactly as $\overline{\mathbf x}$ does. The description of a copy of $c$ is $c$. So a formula with parameters $\mathbf x_1,\ldots,\mathbf x_k$ holds at $w$ iff the formula with $\overline{\mathbf x}_1,\ldots,\overline{\mathbf x}_k$ substituted holds there. At $W_0$ itself an entity may be arbitrary: this is the one world where its behaviour is not fixed by its description. And $W_0$ is possible from no other world.
- **Identity of relational entities at $W_0$ is provable identity of descriptions.** If $\mathbf x=\mathbf y$ holds at $W_0$, for $\mathbf x,\mathbf y$ of relational type, then $\vdash\overline{\mathbf x}=\overline{\mathbf y}$. (This fails for individuals when a constant has two copies.)

We cannot require the  descriptions to be closed terms of $\Sigma$, because the individual domain cannot be empty, and there might not be any individual constants in $\Sigma$; that is why we add individual constants to get $\Sigma^+$.  We place no constraints on what these extra constants denote at worlds other than $W_0$. So Maximalism holds at $W_0$ for $\mathsf C(\Sigma^+)$ and not only for $\mathsf C(\Sigma)$, which is what the fifth feature uses.

Earlier versions of this proof gave a special role to individuals, but this version mentions them only here, in the make-up of the root, and in the two guards below. The proof of the separation property ([[parameter-free-separation]]) does not give any special role to type $e$.

**Descriptive Sum Lemma.** *If $J$ is false at the root $W_0$ of a descriptive coalesced sum, then $\Psi_J$ is true there, so $\Psi_J$ is consistent with $\operatorname{Max}(\mathsf C(\Sigma))$.*

*Proof.* Let $\mathbf h$ be an entity of type $tt$ at $W_0$ with $Q\mathbf h=QR_Q$ there. Then:
- $Q\mathbf h$ and $QR_Q$ are relational entities with descriptions $Q\overline{\mathbf h}$ and $QR_Q$, so $\vdash Q\overline{\mathbf h}=QR_Q$;
- by (S), applied in the signature $\Sigma^+$, $\vdash\overline{\mathbf h}(QR_Q)$;
- so $\mathbf h(QR_Q)$ holds at every world $w\ne W_0$ possible from $W_0$, since there it behaves as $\overline{\mathbf h}(QR_Q)$ does, and such worlds satisfy every theorem;
- at $W_0$ itself $J$ is false.

So $\Box(J\to\mathbf h(QR_Q))$ holds at $W_0$. This holds for every such $\mathbf h$, so $\Psi_J$ is true at $W_0$. $\square$

So the requirement on $J$ is exactly this: **$J$ is false at the root of some descriptive coalesced sum, and true at the root of another.** The second gives $\Psi_{\neg J}$ by the same lemma. Consistency of $J$ and $\neg J$ with Maximalism is necessary but not sufficient for this. Actuality, for example, holds at the root of every descriptive coalesced sum (the proposition with description $\bot$ and true at $W_0$ is a true atom), although its negation is consistent with Maximalist Classicism. But the definition of a descriptive coalesced sum leaves a good deal open: how many individual constants $\Sigma^+$ adds, how many copies each constant has, and which further components the worlds beyond $W_0$ include. Any $J$ whose truth value at $W_0$ turns on these choices will do. Two examples:

- **$J:=\exists x\,y\,.\,x\ne y$ ("at least two individuals"), when $\Sigma$ has at most one individual constant.** Add a constant if $\Sigma$ has none, and give it one copy: then $W_0$ has exactly one individual and $J$ is false. Add constants until there are two, or give the one constant two copies: then $J$ is true. If $\Sigma$ has two individual constants, the root of every descriptive coalesced sum has at least two individuals, and this $J$ fails the requirement.
- **$K:=\forall x^e\,y^e\,.\,x\ne y\to\Diamond\Box(x\ne y)$ ("every distinction between individuals can become necessary"), for every $\Sigma$.** With one copy of each constant, $K$ is true at $W_0$: distinct individuals there are distinct constants $c,c'$, and since $\Box(c\ne c')$ is consistent with $\mathsf C$, it holds at some world beyond $W_0$. With two copies of some constant, $K$ is false at $W_0$: the copies are distinct at $W_0$ but identical everywhere beyond it.

It's nice that $K$ works irrespective of the signature, but nothing in the rest of the proof depends on which $J$ we choose.

**What an extension has to supply.** For a theory $T$ in place of Classicism, the argument of this section needs three things.

- **The necessitated separation property ($\Box$S) for $T$**, and also for the theories like $T$ in signatures extended with further nonlogical constants (the same axioms and schemas, in the larger language). The Descriptive Sum Lemma applies it in the signature $\Sigma^+$ of the descriptive coalesced sum. If $T$ is not closed under necessitation, plain (S) is not enough. Since $\operatorname{Max}(T)$ is $T+\operatorname{Max}(T^\Box)$, the worlds beyond $W_0$ have to realize every sentence consistent with $T^\Box$, so they cannot all satisfy $T$. The Descriptive Sum Lemma uses $\overline{\mathbf h}(QR_Q)$ at *every* world beyond $W_0$, so it needs $\vdash_T\Box\,\overline{\mathbf h}(QR_Q)$.
- **Descriptive coalesced sums for $T$**: descriptive coalesced sums for $T^\Box$ (models with the features listed above, read with $\vdash_{T^\Box}$) at whose root $W_0$ every sentence of $T$ is true as well. When $T$ is not closed under necessitation, whether its other axioms can be made true at $W_0$ has to be checked case by case.
- **A guard** that is false at the root of one descriptive coalesced sum and true at the root of another.

The Background page [[maximalization]] summarizes which extensions are known to supply them.

## Reducing to finite signatures

A descriptive coalesced sum needs a family of models complete for $\mathsf C(\Sigma^+)$. Completeness for [[modal-model|modal models]] in countable signatures, supplies one when $\Sigma$ is countable, and $\Sigma$ may even be taken finite. $\Psi_J$ is consistent with $\operatorname{Max}(\mathsf C(\Sigma))$ iff it is consistent with each finite subset. A finite subset mentions only the constants of a finite $\Sigma_0\subseteq\Sigma$, and each axiom $\Diamond P$ of $\operatorname{Max}(\mathsf C(\Sigma))$ in it has $P$ consistent with $\mathsf C(\Sigma)$, hence with $\mathsf C(\Sigma_0)$ by conservativity, so it is an axiom of $\operatorname{Max}(\mathsf C(\Sigma_0))$. So it suffices to show $\Psi_J$ consistent with $\operatorname{Max}(\mathsf C(\Sigma_0))$ for every finite $\Sigma_0$. A finite $\Sigma_0\subseteq\Sigma$ has no more individual constants than $\Sigma$, so the guard "at least two individuals" survives the reduction when it applies to $\Sigma$.

## The two guards, in the construction

The freedom used by the two guards is in $\Sigma^+$ and in the sets $I_c$ of [[descriptive-coalesced-sum]].

- **"At least two individuals."** If $\Sigma$ has at most one individual constant, let $\Sigma^+$ have exactly one, with $I_c=\{0\}$: $W_0$ has one individual, and $J$ is false. Let $\Sigma^+$ have two, each with one copy, or one with $I_c=\{0,1\}$: $W_0$ has two, and $J$ is true.
- **$K$.** Let $\Sigma^+$ be $\Sigma$, with one individual constant added if $\Sigma$ has none.
  - With every $I_c=\{0\}$, $K$ is true at $W_0$. Distinct individuals at $W_0$ are $c$ and $c'$ for distinct constants. The sentence $\Box(c\ne c')$ is consistent with $\mathsf C$ (it holds in a one-world model interpreting $c$ and $c'$ differently), so it holds at some $W_i$, and the exit into $\mathfrak A_i$ witnesses $\Diamond\Box(c\ne c')$.
  - With some $I_c=\{0,1\}$, $K$ is false at $W_0$. The copies $(c,0)$ and $(c,1)$ are distinct at $W_0$, and identical at every world beyond $W_0$. So $\Box((c,0)\ne(c,1))$ holds at no world possible from $W_0$: not at $W_0$, since it fails beyond, and not beyond $W_0$.

By the Descriptive Sum Lemma, $\Psi_J$ and $\Psi_{\neg J}$ are consistent with $\operatorname{Max}(\mathsf C(\Sigma))$ for $J$ either guard where it applies. With the guard lemma and (S), Strong Possibility (signature Σ) is inconsistent for every $\Sigma$, and in particular, with $\Sigma$ empty, [[strong-possibility-r|Strong Possibility (pure)]] is.

## A guard that does not mention individuals (sketch)

Both guards above are about individuals, and they are now the only part of the proof that is. In a type system without $e$ a different guard would be needed. Here is a candidate. It is a sketch: the model it uses is not on the map and has not been checked in the detail of the rest.

Take $J:=\mathrm{NoReturn}$ (defined below).

- *True at the root of a descriptive coalesced sum.* The proposition with description $\bot$ that is true at $W_0$ is an actual-world proposition there, and no world beyond $W_0$ sees $W_0$.
- *False at a doubled root.* Give the root two worlds $W_0$ and $W_0'$, each possible from the other, with the same exits. An entity is a description together with an arbitrary extension at each of $W_0$ and $W_0'$. The proposition with description $\bot$ that is true at $W_0$ and false at $W_0'$ is a truth at $W_0$, so an actual-world proposition at $W_0$ must be that very proposition. But $W_0'$ sees $W_0$ and is not in it. So $\mathrm{NoReturn}$ fails at $W_0$, and likewise at $W_0'$.

The Descriptive Sum Lemma goes through at a doubled root provided $J$ is false at both $W_0$ and $W_0'$, since both are possible from $W_0$.

## Lean verification

The map's Lean proof follows the same plan with an earlier term in place of $Q$: the unary
diagonal of type $e\to((e\to t)\to t)\to e\to t$, found by OpenAI Codex (GPT-6), prompted by Daniel
Kodsi, whose separation property is read off a layer of upper worlds in which two individuals
are distinct and below which they merge. The guards are the same, realized at the root with one
copy of each name and at the doubled-names root. [Permanence and reflection](../lean/Classicism/StrongPossibility/Permanent.lean) · [First licence](../lean/Classicism/StrongPossibility/UnaryUniformPositive.lean) · [Second licence](../lean/Classicism/StrongPossibility/UnaryUniformNegative.lean) · [Diagonal reading](../lean/Classicism/StrongPossibility/UnarySeparation.lean) · [Uniform signature theorem](../lean/Classicism/StrongPossibility/UnaryArbitrarySignature.lean)

The exports `Classicism.Map.strong_possibility_signature_r_inconsistent` and
`Classicism.Map.strong_possibility_r_inconsistent` are verified, each using exactly `propext`,
`Classical.choice` and `Quot.sound`. From `topics/classicism/lean/`, `lake env lean
scripts/StrongPossibility.lean` traces both proof bodies to the unary reading theorem. A Lean
proof through the parameter-free term of [[parameter-free-separation]] is planned.

## History

Strong Possibility was introduced in *Classicism* (§2.6), whose authors did not know whether it
was consistent (p. 42). Cian Dorr conjectured on 22 November 2026 that it is inconsistent in every
signature. Cian Dorr and Claude Fable 5.2 (Anthropic), prompted by Cian Dorr, proved it on
21–22 November for signatures with a constant one of whose argument types itself takes an
argument of a type other than $e$, using a closed term injective on closed terms. Zachary Goodsell
recorded the pure case as a conjecture on 26 November. OpenAI Codex (GPT-6), prompted by Daniel
Kodsi, proved both on 27 November: first with a six-place diagonal, and then with the unary
diagonal, the guard lemma, and descriptive coalesced sums with doubled names, all formalized in
Lean. On 28 November Claude Fable 5.2, prompted by Cian Dorr, isolated the separation property,
replaced the unary term by the parameter-free one, and wrote the exposition this write-up is
adapted from.

The three proofs share their shape: a term with the separation property, a guard lemma, and
descriptive coalesced sums. They differ in the term and in the model that proves its separation
property.

| | Six-place proof | Unary proof | Parameter-free proof |
| --- | --- | --- | --- |
| Output of $Q$ | a six-place relation | a property of individuals, given an individual | a proposition |
| Flag | six arguments, for four kinds of world | the pair $a,b$, supplied as arguments | a proposition, found by a quantifier |
| Record at an old world | classes of sizes one to eight at a test world | one copy of an individual, or two | one recorder above it, or two |
| How a record is compared | a definable root reaching the old worlds by many routes | eagerness | the actual-world proposition of a no-return world |
| Relies on | coherence between the routes | individuals distinct at one world and identical at a later one | one-way accessibility only |

## Paper references

- **Origin: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §2.5, pp. 37–39; §2.6, pp. 41–42. Strong Possibility and the distinctness-preserving modality; its consistency is left open there, among the main questions the paper raises. Credited to Classicism as the source of the question, per Cian Dorr, 4 December 2026.
