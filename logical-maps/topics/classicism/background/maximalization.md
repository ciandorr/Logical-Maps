# Maximalization and the Completeness Rule

Throughout this page and the next, a *theory extending Classicism* is a set $T$ of
sentences of some signature $\Sigma$ that contains every theorem of Classicism in that
signature and is closed under modus ponens. It need not be closed under necessitation.
$\vdash_T P$ means that $P\in T$, and $\vdash P$, with no subscript, that $P$ is a theorem
of Classicism in whatever signature contains the constants of $P$. Note that Classicism in a
larger signature is conservative over Classicism in a smaller one, since its axioms are
schemata. The *necessitated part* of $T$ is $T^\Box\coloneqq\{P:\ \vdash_T\Box P\}$, the largest
theory included in $T$ that is closed under necessitation. By the necessity of identity, $T$ and
$T^\Box$ prove the same identities between closed terms.

## Maximalization

::: definition {#maximalization-of-a-theory}
title: the maximalization of a theory
sources: Classicism (Bacon and Dorr), §2.6 and pp. 36, 62; A Philosophical Introduction to Higher-order Logics (Bacon), Definition 18.11
---
The *maximalization* of a theory $T$ extending Classicism is

$$
\operatorname{Max}(T)\coloneqq T\cup\{\Diamond P:\ P\text{ a closed sentence consistent with }T\}.
$$
:::

When $T$ is closed under necessitation, $\operatorname{Max}(T)$ says that whatever $T$ does
not rule out is possible: $\Box$ behaves, on the sentences of the language, like
"provable in $T$".

::: lemma {#maximalization-necessitated-part}
title: Max(T) is T together with Max of its necessitated part
credit: Claude Fable 5.2 (Anthropic), prompted by Cian Dorr, 28 November 2026
---
$\operatorname{Max}(T)$ is the same theory as $T+\operatorname{Max}(T^\Box)$. It contains
$A\ne B$ for all closed terms $A,B$ with $\nvdash_T A=B$, and $\Diamond\neg A$ for every
axiom $A$ of $T$ with $\nvdash_T\Box A$.

*Proof.* A sentence consistent with $T$ is consistent with $T^\Box$, which gives one
inclusion. For the other, let $P$ be consistent with $T^\Box$. Then $\nvdash_T\Box\neg P$, so
$\Diamond P$ is consistent with $T$, so $\Diamond\Diamond P$ is an axiom of
$\operatorname{Max}(T)$, and $\Diamond P$ follows by 4. For the distinctnesses: if
$\nvdash_T A=B$ then $A\ne B$ is consistent with $T$, so $\Diamond(A\ne B)$ is an axiom, and
$A\ne B$ follows by the necessity of identity. $\square$
:::

So when $T$ is not closed under necessitation, $\operatorname{Max}(T)$ asserts the contingency of
everything $T$ asserts without asserting its necessity.

::: remark {#maximalism-is-max-c}
title: the map's Maximalism principles
---
The map's two Maximalism principles, [[distinctness-schema-r|Maximalism (pure)]] and
[[distinctness-signature-r|Maximalism (signature Σ)]], are $\operatorname{Max}(C)$ and
$\operatorname{Max}(C(\Sigma))$ for Classicism $C$ in the empty signature and in a signature
$\Sigma$. Their official form is the distinctness form, $A\ne B$ whenever $C\nvdash A=B$; the
possibility form, $\Diamond P$ whenever $P$ is consistent with $C$, is the variant
`possibility`. For a theory closed under necessitation the two forms are equivalent: $P$ is
consistent with $T$ iff $\nvdash_T P=\bot$, and $P\ne\bot$ is $\Diamond P$.
:::

$\operatorname{Max}(C)$ is consistent (*Classicism*, Theorem 3.26 and §3.5; on the map,
[[coalesced-maximalist-root]]). Bacon proves the consistency of $\operatorname{Max}(T)$ for a
wide range of theories $T$ extending $C$ by the same construction, the coalesced sum
([[coalesced-sum]]): a new base object that sees a copy of each of many models, one for each
sentence consistent with the theory.

::: theorem {#maximalization-by-coalesced-sums}
title: maximalizations consistent by coalesced sums
credit: Andrew Bacon
sources: A Philosophical Introduction to Higher-order Logics, Theorem 18.5, Corollaries 18.1–18.4 and Proposition 18.8, pp. 408–410
---
Let $T$ be a theory extending Classicism in a countable signature, closed under necessitation.
If $T$ is the theory of a class of models closed under countable coalesced sums, then
$\operatorname{Max}(T)$ is consistent (and indeed has a model in that class).

Consequently $\operatorname{Max}(T)$ is consistent when $T$ is any of:

- Classicism (Corollary 18.1);
- Classicism plus any combination of [[atomicity-r|Atomicity]], [[actuality|Actuality]] and
  the [[barcan-r|Barcan Formula]], each with or without its necessitation (Corollary 18.2);
- Classicism plus any combination of the McKinsey and [[grz|Grzegorczyk]] axioms and their
  necessitations (Proposition 18.8);
- the theory of all intensionally full models (Corollary 18.3);
- the theory of all extensionally full models, with or without Boolean Completeness (Corollary
  18.4).
:::

These theories are generally incompatible with one another and with $\operatorname{Max}(C)$.
There are too many of them for them all to be included as principles on the map.

Coalesced sums have a new world that no other world sees, so the method does not apply when
$T$ includes the [[modal-b|B axiom]]. There, $\operatorname{Max}(T)$ is often inconsistent: if
$T$ contains B and both $\Box A$ and $\Box\neg A$ are consistent with $T$, then $\Diamond\Box A$
and $\Diamond\Box\neg A$ are both in $\operatorname{Max}(T)$, and B turns them into $A$ and
$\neg A$ (Proposition 18.9, p. 410).

## The Completeness rule

::: definition {#completeness-rule}
title: the Completeness rule for a signature
sources: A Philosophical Introduction to Higher-order Logics, §13.2, pp. 276–278 ("(Π ∪ Σ)-Completeness")
---
The *Completeness rule* for a signature $\Sigma$ is the infinitary rule

$$
\frac{F d_1\qquad F d_2\qquad F d_3\qquad\cdots}{\forall_\sigma F}
$$

where $F$ is a closed term of type $\sigma\to t$ and $d_1,d_2,\ldots$ are all the closed terms of
type $\sigma$ in the language of $\Sigma$.
:::

A model is *explicit* if every entity in every domain of its distinguished world is the
denotation there of a closed term. The rule is sound for the theory of an explicit model,
the set of sentences true at its distinguished world: if $F$ is true of every denotation of a
closed term, it is true of everything. So a theory whose closure under the Completeness rule
is inconsistent has no explicit model.

::: fact {#completeness-rule-basic-facts}
title: when the Completeness rule can and cannot be added
credit: Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 4 December 2026; 2 is Cian Dorr's observation
---
1. *Without a closed term of type $e$ the rule is inconsistent.* If the signature has no
   closed term of some type $\sigma$ (at type $e$, none unless some constant's type ends in
   $e$), the rule has no premises at $\sigma$ and gives $\forall x^\sigma\,\bot$, which
   contradicts the nonemptiness of the domains. Every relational type has closed terms, such as
   $\lambda\bar x\,.\,\top$. So in the pure language, and in any signature without a constant
   whose type ends in $e$, the closure of every theory extending Classicism under the rule is
   inconsistent. (In the weaker theory [[classicism-minus|C⁻]], which allows the domain of
   individuals to be empty, the rule at type $e$ only says that there are no individuals.) The
   interesting cases have a closed term of type $e$.
2. *A purely axiomatized theory in a rich enough signature can be closed under the rule.* Suppose
   $\Sigma$ has countably infinitely many constants of every type, and $T$ is axiomatized by pure
   sentences. If $T$ is consistent, take a model of it whose domains at the distinguished world are
   countable (completeness in a countable language gives one) and interpret the constants of each
   type so that their denotations exhaust that type's domain there. The pure axioms do not mention
   the constants, so the result is still a model of $T$, and it is explicit; so the closure of $T$
   under the rule is consistent. ($\operatorname{Max}(T)$ is not purely axiomatized, since its
   axioms $\Diamond P$ range over sentences with constants.)
3. *The theory of an explicit model is closed under the rule.* For instance, take one
   individual, named by a constant $c$ of type $e$, and the intensionally full model with two
   propositions over it, in which the Fregean Axiom holds: every entity of every type is a
   finite combination of definable ones, hence denoted by a closed term.
4. *A complete theory is its own maximalization.* If $T$ is the theory of the distinguished world
   of a model, every sentence consistent with $T$ is in $T$, so $\operatorname{Max}(T)=T$. Hence
   $\operatorname{Max}(T)$ closed under the rule is consistent whenever $T$ is the theory of the
   distinguished world of an explicit model, as in 3.
:::

These are the degenerate cases. The interesting theories leave something open. A particularly
interesting question is whether $\operatorname{Max}(T)$ can consistently be closed under the rule.

::: proposition {#explicit-model-initial-and-strong-possibility}
title: what an explicit model of a maximalized theory would give
credit: Claude Fable 5.2 (Anthropic), prompted by Cian Dorr, 28 November 2026
---
Let $\mathfrak M$ be an explicit model of $\operatorname{Max}(T)$. Then

1. two closed terms denote the same entity (at the distinguished world) iff $T$ proves them
   identical, so the domains there can be identified with the equivalence classes of closed
   terms under $T$-provable identity;
2. $\mathfrak M$ satisfies [[strong-possibility-signature-r|Strong Possibility]] for $T$:
   $\Diamond_{\ne}P$ for every closed $P$ consistent with $\operatorname{Max}(T)$, where
   $\Diamond_{\ne}p$ is $\forall q\,.\,q\to\Diamond(p\land\Diamond q)$.

*Proof.* 1 is [[maximalization-necessitated-part]]: what $T$ does not prove identical,
$\operatorname{Max}(T)$ makes distinct. For 2, let $P$ be consistent with
$\operatorname{Max}(T)$ and $q$ a true proposition of $\mathfrak M$. It is denoted by a closed
sentence $A$, which is true, so consistent with $T$, so $\Diamond A$ is an axiom of
$\operatorname{Max}(T)$. Hence $P\land\Diamond A$ is consistent with $\operatorname{Max}(T)$,
so with $T$, and $\Diamond(P\land\Diamond A)$ is an axiom too. So
$\Diamond(P\land\Diamond q)$ is true. $\square$
:::

By 1, an explicit model of $\operatorname{Max}(T)$ would be an *initial object* in the category
of models of $T$: a homomorphism has to send each closed term's denotation to its denotation,
and Maximalism makes that well defined. *Classicism* ends §3.5 (p. 64) by asking whether such
initial objects exist, and notes that one would suffice for the consistency of Strong
Possibility, introduced in its §2.6 with the remark "We do not know whether Strong Possibility
is consistent" (p. 42). There is no obvious reason why a model of Strong Possibility, or an
initial model, would have to be explicit, so the inconsistency of Strong Possibility is the
stronger result.

Bacon (§13.2) considers theories that take two closed terms to denote the same entity just when
a given theory $L$ proves them identical, and close under the Completeness rule. When $L$
extends Classicism, such a theory is the closure of $\operatorname{Max}(L^\Box)$ under the rule:
it contains the identities $L$ proves and the distinctnesses
[[maximalization-necessitated-part]] gives, from which the rest of $\operatorname{Max}(L^\Box)$
follows (Bacon's Proposition 13.3). Whatever of $L$ is not necessitated drops out. Bacon shows
that the corresponding theory for βη-equivalence alone is inconsistent (Theorem 13.1, p. 282):
the quantifier $\forall_t$ is injective on closed terms modulo βη, and the Completeness rule
turns the Russell–Myhill argument ([[russell-myhill-theorem]]) into a contradiction. For theories
extending Classicism he leaves the question open:

> **Conjecture 13.1** (p. 284, in the terms of this page). For some theory $L$ extending Classicism,
> closed under necessitation, in some signature, the closure of $\operatorname{Max}(L)$ under the
> Completeness rule is consistent.

## What is now known

New results obtained in November 2026 establish that many of these theories are inconsistent:

::: theorem {#maximalized-classicism-inconsistent-results}
title: the known inconsistencies
credit: "Separation argument and parameter-free term, Claude Fable 5.2 (Anthropic), prompted by Cian Dorr, 28 November 2026; Strong Possibility argument, OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 27 November 2026"
---
1. For every signature $\Sigma$, the closure of $\operatorname{Max}(C(\Sigma))$ under the
   Completeness rule is inconsistent. So $\operatorname{Max}(C(\Sigma))$ has no explicit model,
   and Conjecture 13.1 fails for $L=C(\Sigma)$, in every signature
   ([[separation-rules-out-explicit-models]] and [[parameter-free-separation]]).
2. For every signature $\Sigma$, [[strong-possibility-signature-r|Strong Possibility (signature Σ)]]
   is inconsistent with $\operatorname{Max}(C(\Sigma))$, and in particular
   [[strong-possibility-r|Strong Possibility (pure)]] is inconsistent
   ([[strong-possibility-signature-r-inconsistent]]).
:::

(Status: 1 rests on a paper proof that a particular pure term has the *separation property*
([[parameter-free-separation]]), not yet independently read or formalized; an earlier version of
the construction was checked by brute force on small finite models. 2 is formalized in Lean through an earlier term of the same
kind, with an individual parameter; the proof given on the map uses the parameter-free one.)

The same argument seems to extend to further theories: Classicism plus the necessitation of
Actuality, of McKinsey's axiom, or of [[atomicity-t|Atomicity]] at type $t$, and the theory of all
intensionally full models, give a term with the separation property, so their maximalizations
have no explicit models and their closures under the Completeness rule are inconsistent. (This
has not yet been thoroughly explored.) For the first two, Strong Possibility is inconsistent too.
Adding to any of these an axiom that can be made true at a world placed beneath any of their
models, such as Actuality itself, changes nothing. Classicism plus the
[[necessary-barcan-r|necessitated Barcan Formula]] should follow the same way, given a
completeness theorem (not yet written out or checked) for models in which all transports are
surjective. The plain [[barcan-r|Barcan Formula]] is open. The argument does not reach theories
that forbid clusters of worlds (such as [[grz|Grzegorczyk's axiom]]) or rule out an actual-world
proposition (such as [[atomlessness|Atomlessness]]); theories with B are covered by Bacon's
Proposition 18.9 above.

Conjecture 13.1 itself remains true in the degenerate way of [[completeness-rule-basic-facts]]:
for $L$ the theory of a one-world explicit model, such as the one in 3 there.
