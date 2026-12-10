# Russell–Myhill and the separation property

This page proves the inconsistency results stated at the end of [[maximalization]] for the
Completeness rule, and supplies the property of a closed term on which the inconsistency of
[[strong-possibility-signature-r|Strong Possibility]] also turns. The conventions are those of
[[maximalization]].

## The Russell–Myhill theorem

::: theorem {#russell-myhill-theorem}
title: the Russell–Myhill theorem
sources: Russell, The Principles of Mathematics (1903), Appendix B; Myhill (1958); A Philosophical Introduction to Higher-order Logics (Bacon), §13.2, Theorem 13.1 and §13.3
---
Let $\sigma$ be a type and $Q$ a term of type $(\sigma\to t)\to\sigma$. Put

$$
R_Q\coloneqq\lambda x^\sigma\,.\,\exists F^{\sigma t}\,.\,x=QF\land\neg Fx,
$$

the *Russell–Myhill property* of $Q$, and call $QR_Q$ the *diagonal* of $Q$. Then Classicism
proves $R_Q(QR_Q)$, or equivalently

$$
\exists F^{\sigma t}\,.\,QF=QR_Q\land\neg F(QR_Q). \tag{RM}
$$

*Proof.* Suppose $R_Q(QR_Q)$ is false. Then $F\coloneqq R_Q$ witnesses
$QR_Q=QF\land\neg F(QR_Q)$, which is $R_Q(QR_Q)$. So $R_Q(QR_Q)$. $\square$
:::

A corollary is a form of Cantor's theorem: no operator from properties of type $\sigma\to t$ to entities of type $\sigma$ is injective, even up to coextensiveness.  But the theorem strengthens this by identifying a specific witness (namely $QR_Q$) to the non-coextensiveness of $R_Q$ with the $F$ whose existence it asserts.

The argument uses nothing but logic (indeed it goes through even in higher-order logics much weaker than Classicism), so (RM) and its necessitation hold in every theory considered here. The lowest type at which it can be run is $\sigma=t$, with $Q$ of type
$(t\to t)\to t$, taking properties of propositions to propositions. That is the case used below.

## The separation property

The Russell–Myhill theorem says that some $F$ with $QF=QR_Q$ is false of the diagonal $R_Q$, unlike
$R_Q$ itself, which is true of it. For many terms $Q$, one find specific closed term $G$ that provably witness this generalization, in Classicism or some extension of it.  And even when this is not the case, one can often find a closed $G$ such that $QG = QR_Q$ is provable in the theory, although the theory leaves it open that $G$ might be false of $QR_Q$.  The *separation property* says that $Q$ allows nothing of the kind.

::: definition {#separation-property}
title: the separation property
credit: OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 27 November 2026 (in the unary proof); named by Claude Fable 5.2 (Anthropic), prompted by Cian Dorr, 28 November 2026
---
Let $T$ extend Classicism and let $Q$ be a closed term of type $(t\to t)\to t$ in its language.
$Q$ has the *separation property for $T$* if for every closed term $G$ of type $t\to t$ in the
language of $T$,

$$
\text{if }\vdash_T QG=QR_Q,\ \text{then }\vdash_T G(QR_Q), \tag{S}
$$

and the *necessitated separation property for $T$* if moreover

$$
\text{if }\vdash_T QG=QR_Q,\ \text{then }\vdash_T\Box\,G(QR_Q). \tag{S$^\Box$}
$$
:::

(S) and (S$^\Box$) coincide when $T$ is closed under necessitation.  In general
(S$^\Box$) for $T$ is (S) for $T^\Box$, since $T$ and $T^\Box$ prove the same identities.

One way for (S) and (S$^\Box$) to hold is for $Q$ to be *injective on closed terms*: whenever
$\vdash_T QG=QG'$, also $\vdash_T G=G'$. Then $\vdash_T QG=QR_Q$ gives $\vdash_T G=R_Q$, and
(RM) does the rest. If $\Sigma$ has a constant of type $(t\to t)\to t$, that constant is injective
on closed terms for $C(\Sigma)$, and there are such terms whenever $\Sigma$ has a constant one of
whose argument types itself takes an argument of a type other than $e$; this was how Strong
Possibility was first refuted for those signatures. Whether any *pure* term is injective on
closed terms is not known. The weaker separation property is all the arguments need, and it is now known that a pure term
has it, for Classicism and many of its  extensions ([[parameter-free-separation]]).

## No explicit models

::: theorem {#separation-rules-out-explicit-models}
title: the separation property rules out explicit models
credit: Claude Fable 5.2 (Anthropic), prompted by Cian Dorr, 28 November 2026, after the proof of Bacon's Theorem 13.1
---
Let $T$ extend Classicism, and let some closed term $Q$ of its language have the separation
property for $T$. Then the closure of $\operatorname{Max}(T)$ under the
[[completeness-rule|Completeness rule]] is inconsistent, and so $\operatorname{Max}(T)$ has no
explicit model.

*Proof.* Work in the closure. By (RM), $\exists F\,.\,QF=QR_Q\land\neg F(QR_Q)$. Now let $G$ be
any closed term of type $t\to t$.

- If $\nvdash_T QG=QR_Q$, then $QG\ne QR_Q$ is in $\operatorname{Max}(T)$
  ([[maximalization-necessitated-part]]).
- If $\vdash_T QG=QR_Q$, then $\vdash_T G(QR_Q)$ by (S).

Either way $QG=QR_Q\to G(QR_Q)$ is in $\operatorname{Max}(T)$. This holds for every closed $G$,
so the Completeness rule gives $\forall F\,.\,QF=QR_Q\to F(QR_Q)$, contradicting (RM). $\square$
:::

The proof has the shape of Bacon's proof (his Theorem 13.1) that a theory taking closed terms to
be identical just when they are βη-equivalent cannot be closed under the Completeness rule, where $\forall_t$ plays the part of $Q$ and its injectivity on closed terms modulo
βη the part of (S). It builds no model: the model theory all goes into showing that a term has
the separation property. It does not use necessitation, so it applies as stated to theories
that are not closed under it. For Bacon's Conjecture 13.1 ([[maximalization]]), which concerns the
closure of $\operatorname{Max}(L^\Box)$ under the rule, it is to be applied to $L^\Box$: that closure
is inconsistent whenever some term has (S$^\Box$) for $L$.

## A pure term with the separation property

So, the existence of a closed pure term $Q:(tt)t$ with the separation property for $T$ has momentous consequences.  We can build such a term by finding a term $C:ttt$ with the *coding property*, defined as follows:

::: definition {#coding-property}
title: the coding property
---
Let $T$ extend Classicism. A closed term $C$ of type $t\to t\to t$ has the *coding property* for
$T$ if, whenever $A$ and $B$ are closed sentences such that $\vdash_T\Box(A\to\exists pq.\,C(p,q))$ and
$B$ is consistent with $T$, the conjunction of
$$
\exists q\,.\,C(A,q)\land\Diamond(q\land B) \tag{$\Phi$}
$$
and
$$
\forall pq.\,C(p,q)\to\Box(q\to p=A) \tag{$\Psi$}
$$
is also consistent with $T$.
:::

Read $C(p,q)$ as "$p$ is a *code* under the *flag* $q$". $(\Phi)$ says that $A$ itself is a code,
under a flag $q$ compatible with $B$. $(\Psi)$ says that every code agrees with $A$ at every world of its flag. 

If we have managed to find a term $C$ with the coding property for $T$, we can use it to define a $Q$ with the separation property, as follows:
$$
Q\coloneqq\lambda F^{tt}\,.\,\exists pq.
\operatorname{C}(p,q)\land\Diamond(q\land\neg Fp)
$$

**Q has the separation property if C has the coding property.** For an arbitrary closed $G$ such that $\nvdash_T G(QR_Q)$, we need to show that $\nvdash_T QG = QR_Q$.  By  β-conversion,
$$
   \begin{aligned} 
    QG &= \exists pq.\,C(p,q) \wedge \Diamond(q \wedge \neg Gp) \\
    QR_Q &= \exists pq.\,C(p,q) \wedge \Diamond(q \wedge \neg R_Qp)
   \end{aligned}
$$

Since $\Box(QR_Q\to\exists pq\,.\,C(p,q))$ is a theorem of Classicism and hence of $T$, we can use the fact that $C$ has the coding property, setting  $A\coloneqq QR_Q$ and $B\coloneqq\neg G(QR_Q)$, to infer the joint consistency in $T$ of 
$$ 
\exists q\,.\,C(QR_Q,q)\land\Diamond(q\land \neg G(QR_Q)) \tag{$\Phi$} 
$$
 $$ 
\forall pq.\,C(p,q)\to\Box(q\to p=QR_Q) \tag{$\Psi$} 
$$
($\Phi$) immediately entails $QG$, by existential generalization on the term $QR_Q$.  And $(\Psi)$ entails $\neg QR_Q$. For suppose $(\Psi)$ and $QR_Q$ are both true; then $\exists pq.\,\Diamond(q \wedge \neg R_Qp) \wedge \Box(q\to p=QR_Q)$, hence $\exists q.\Diamond(q \wedge \neg R_Q(QR_Q))$, hence $\Diamond\neg R_Q(QR_Q)$.  But this is inconsistent with Classicism, which proves $R_Q(QR_Q)$ ([[russell-myhill-theorem]]) and is closed under necessitation.

So, $T$ is consistent with $QG \wedge \neg QR_Q$, and a fortiori with $QG\ne QR_Q$.

::: theorem {#parameter-free-separation}
title: a pure term with the separation property for Classicism
credit: Claude Fable 5.2 (Anthropic), prompted by Cian Dorr, 28 November 2026
writeup: parameter-free-separation
---
There is a closed pure term $C$ of type $t\to t\to t$, given in the write-up, with the coding
property for Classicism in every signature. So the closed pure term
$Q\coloneqq\lambda F^{tt}\,.\,\exists pq.\,C(p,q)\land\Diamond(q\land\neg Fp)$ has the separation
property for Classicism in every signature: if $\vdash QG=QR_Q$ then $\vdash G(QR_Q)$, for every
closed term $G$ of type $t\to t$. Since Classicism is closed under necessitation, it has the
necessitated separation property too.
:::

**Finding a term with the coding property for Classicism. (sketch)** 
The strategy is to describe a recipe that takes a modal model $\mathfrak O$ and a closed sentence $A$ and builds a new model $\mathfrak O\langle A\rangle$ which contains a copy of $\mathfrak O$ as well as some new worlds, including a new root world, which may see the worlds of $\mathfrak O$ and one another, but are not seen by the old worlds.  The model and the term $C$ will be built so that $C$ holds of propositions $\mathbf p$ and $\mathbf q$ at the new root iff $\mathbf q$ is the set of all old worlds and $\mathbf p$ is a proposition that agrees with $A$ on old worlds, provided that $A$ entails $\exists pq.\,C(p,q)$.  This ensures that $C$ will have the coding property: if $B$ is consistent with $T$, we can choose $\mathfrak O$ to be a model where $B$ is true, and then at the new root world, $\exists q.\,C(A,q) \wedge \Diamond(q\wedge B)$ will be true (witnessed by the proposition true at old worlds), along with $\forall pq.\,C(p,q)\to\Box(q\to p=A)$. 

To find such a $C$, we add, in addition to the new root world (which sees everything), a new "recorder" world for each old $A$-world which sees that world, all the old worlds it sees, and nothing else; and a pair of new "anchor"-worlds which see one another, all the old worlds, and nothing else.  

The role of the anchor-worlds is to provide a way of picking out which are the old worlds: we can define a predicate '$\operatorname{Old}(q)$' (called $\operatorname{Flag}(q)$ in the write-up) that says, intuitively, '$q$ is the weakest proposition such that every world in it is seen from a pair of mutually visible worlds not in it', which at the root world of $\mathfrak O\langle A\rangle$ holds uniquely of the proposition true at exactly the old worlds.  (We need a pair of anchor-worlds to make sure that we can tell them apart from recorder-worlds.)

The role of the recorder-worlds is to record the proposition expressed by $A$ in the old model in the structure of the new model, in a way that can be read off by a pure $C$.  To enable the recorder-worlds to single out the old worlds they are associated with, we constrain $A$ to be true only at worlds that are amenable to being singled out, by adding the following pure sentence as a conjunct of our $C$ (recalling that properties $(\Phi)$ and $(\Psi)$ only need to hold for $A$ that entail $\exists pq.\,C(p,q)$):
$$
\exists n.\,n \wedge (\forall r.\,r \to \Box(n\to r)) \wedge \Box(\Diamond n \to n)
\tag{NoReturn}
$$
NoReturn is the principle [[vanishing-actuality|Vanishing Actuality]]. In a modal model, NoReturn is true at a world iff there is a strongest proposition true there, and no world it sees where that proposition is false sees a world where it is true.   So long as recorder-worlds only need to be attached to NoReturn-worlds, we can distinguish the *first* old world seen by a recorder-world from all the other old worlds it must also see (by the transitivity of accessibility) : from the perspective of a recorder-world, a proposition is true at the first visible old world iff it is true at some visible old world which sees all visible old worlds.   $C(p,q)$ then says, intuitively speaking: 'NoReturn is true, $\operatorname{Old}(q)$, and $p$ is the strongest proposition that is true at the first $q$-world visible from each non-$q$ world that sees no non-$q$ world other than itself'.  Since the old $A$-worlds are exactly the ones immediately seen by such non-$q$ worlds, this will hold exactly when $p$ agrees with $A$ on the old worlds. 

All of this is spelled out precisely in [the theorem's write-up](writeups/parameter-free-separation.html){data-open-writeup-page="parameter-free-separation"}.

This method works for any extension $T$ of Classicism whose models are closed under the operation used: adding recorders, an anchor pair and a new root.  This covers many of the cases listed in [[maximalized-classicism-inconsistent-results]].

Status: a paper proof, not yet independently read or formalized. An earlier version of the
construction, with a pair of recorders below each old no-return world where $A$ is false, was
checked by brute force on 46 small finite models with full propositional domains; the present
version has not been. The map's Lean proofs of the inconsistency of Strong Possibility use an earlier term
of the same kind, of type $e\to((e\to t)\to t)\to e\to t$, with an individual parameter (OpenAI Codex (GPT-6), prompted by
Daniel Kodsi, 27 November 2026). The same argument applies to any theory whose
models are closed under the construction of the proof; the write-up's last section gives
the general statement.
