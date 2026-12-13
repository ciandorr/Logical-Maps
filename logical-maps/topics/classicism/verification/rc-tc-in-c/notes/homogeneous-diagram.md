# A homogeneous diagram forced by any separation

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

External first-order model theory. Conditional on unboxed RC and a failure of TC in C, there is a countable BBK model with a much more uniform pattern of algebra endomorphisms than the original model need have. This is a necessary condition, without any claim about the support of an arbitrary element of an original countermodel.

## 1. Statement

Fix the type $\sigma$ of the failure. There would be a countable model $M$ of C with a true $v$, a failed equivalence $R$ at $\sigma$, and selectors $K_\tau$ for membership at **all** relational types. The following would hold.

* Necessarily, if $v$ holds then $R$ is a failed equivalence and each $K_\tau$ is a selector. This is one formula per type. The same holds for the closed event $e_\sigma$ in the simultaneous-tower note.
* $M$ has a family of algebra endomorphisms $j_d$ for nonnegative rational $d$, with $j_0$ the identity and $j_c j_d=j_{c+d}$. They commute with interpretation of all typed terms and fix $v,R$ and every $K_\tau$ as entities. The maps take necessary truths to truths. They need not preserve the valuation of contingent truths.
* Every positive $j_d$ takes the **same** internal well-order $M_v$ from §3 of the simultaneous-tower note increasingly into a bounded part of itself. That world-indexed order is a predicate calculated with guard $v$, not the entire model $M$. One can arrange a single $b\in M_v$ such that $j_d(a)<b$ for every $a\in M_v$ and all $d>0$.
* There is an action of the increasing bijections of the rational order fixing $0$ by ordinary automorphisms of $M$ preserving the valuation and all the indicated distinguished parameters. Every element has finite support under this action. In fact one of the elements of $M_v$ has a strictly increasing orbit along a copy of the negative rationals.

## 2. Constructing finite diagrams

Use the typed algebra presentation with evaluation of propositions as a predicate. The BBK requirements and the identities of C are first-order in this presentation. Equivalently one can include an operation symbol for each typed term with free variables and all its interpretation equations. This is countable. A semantic action model of C gives such structures at the reachable objects and transports respecting terms. If one starts with a separation syntactically consistent with C, use the completeness semantics of the Logical Maps framework.

First retain only finitely many of the selector requirements. At a point satisfying the full premises, take actual $R$ and actual selectors at these finitely many types. The conjunction of the chosen requirements, failure for $R$ and $e_\sigma$ gives a true proposition $v$. Each named requirement holds necessarily conditional on $v$. Other selector constants can be interpreted by arbitrary elements of their nonempty types. No inference from $\Box\exists$ to $\exists\Box$ is involved.

Start at this point. By the simultaneous tower there is a further $v$-point with a stage strictly bounding the image of the entire earlier $M_v$. Continue along such arrows and take composites. In this sequence indexed by the natural numbers, the interpretations of $R,v,K_\tau$ are always the transported ones. At each index $i>0$ choose a distinguished stage $b_i$ bounding all the images from the preceding index, hence from all earlier indices. Start with any $b_0\in M_v$. At each $i<k$ the transport $h_{ik}$ maps the $i$th order increasingly into the $k$th order strictly below $b_k$.

## 3. Compactness and indiscernibles

Use a first-order diagram language with a sort of indices and, for each type, a sort of elements with a projection to the index sort. Interpret each operation fibrewise, with a function for transport to a later index, or equivalent functional graphs. Add sections for all the named parameters and $b_i$. The axioms on individual fibres, transport of typed terms, coherent composition, agreement on the named parameters other than $b_i$, the implication from necessary truth at the source to truth at the target, strict order transport and the bound on all images are first-order. The formulas within a fibre are relativized to that fibre. Skolemize this language externally, including witnesses to nonempty fibres.

Introduce an ordered list of indices $i_q$ for $q\in\mathbb Q$, and require order indiscernibility for formulas in the Skolemized language **without these index constants**. Every finite subtheory is satisfiable. Use §2 for the finitely many required selector assertions, expand by arbitrary Skolem functions, then thin the infinite sequence by the infinite Ramsey theorem for the finite list of formulas and tuple sizes. Assign the finitely many index constants in order. The first-order compactness theorem and the elementary Skolem hull of the distinguished list give a countable diagram satisfying all the requirements. Allowing extra indices in the hull does no harm. Every increasing permutation of the list extends to an automorphism of the diagram by acting on the generating arguments of terms. This gives a group action, since it is determined by the images of the generators.

## 4. Endomorphisms

Abbreviate $i_q$ by $q$. Set $M$ equal to the fibre at $0$. Write $T_c$ for the diagram automorphism of translation by $c$. On this fibre define $j_d=T_{-d}h_{0d}$, including the identity at $d=0$. Since $T_c h_{st}=h_{s+c,t+c}T_c$ on the indicated fibres, the maps compose by addition. They fix all the named coherent sections. Transport takes the source order below $b_d$ and $T_{-d}$ takes this bound to $b_0$, proving the uniform bound.

An increasing permutation fixing $0$ acts on the fibre by an automorphism. Every element is a term in a finite tuple of distinguished indices, so the corresponding finite set, with $0$ adjoined, supports it. For $q<0$ let $a_q=h_{q0}(b_q)$. If $q<s<0$, then $h_{qs}(b_q)<b_s$, so $a_q<a_s$. Each permutation fixing $0$ sends $a_q$ to $a_{\pi q}$. In particular $M_v$ is externally ill-founded. The outside orbit is not an admitted subclass, since it has no least element. There is no contradiction with internal well-ordering.

## 5. Boundary of the reduction

The construction uses compactness on diagrams, not a direct limit valuation. For a direct limit one would have to prove that every existential truth has a witness represented by a fixed earlier element. A selector graph at each point only gives a pointwise witness. The diagram construction avoids any such assumption.

The maps obtained are not asserted to suffice on their own as an action-model semantics for $M$. Additional outgoing arrows may be essential to witness differences of intensions. In particular there is no justification for calculating the box using just the rational maps, or inferring Vicinity from that monoid. The obstruction to an identity action in the simultaneous-tower note is consistent with the nontrivial action here. What this rules out is a separation in which the resulting first-order theory forces all such well-orders to be externally correct across its countable models.


## 6. A refinement giving a common kernel

One can impose a further condition, with a slight change to the choice of hull. Write $\Box_v p=\Box(v\to p)$ and $\Diamond_v p=\Diamond(v\land p)$. Say $p$ is recurrent when
$$
 p\to\Box_v\Diamond_v p.
$$
In the countable fibre $M$ one may arrange that $j_d(p)$ is recurrent for **every** proposition $p$ and every rational $d>0$. This condition does not imply that $p$ itself is recurrent. The automorphism assertion of §1 then uses permutations of the nonpositive rational half-line fixing $0$, which act by extending them to be the identity above $0$.

First take a countable action diagram for the original counterexample. One justification is to encode the rooted, set-sized action model in a countable first-order language with sorts for objects and arrows, a projection to objects for each type, transport, typed operations and valuations. The truth clause for the box, term laws, and action laws are first-order in this language. A countable elementary substructure preserves the required statements with their restrictions to fibres. Equivalently, one may close a countable diagram under witnesses to the relevant first-order assertions including failures of necessity.

For each finite selector fragment in §2, choose the sequence of active points as before, interspersing the following additional steps. For each earlier proposition in a dovetailed enumeration, consider its current transport $p$. If some later active point satisfies $\Box_v\neg p$, move there. Otherwise $\Box_v\Diamond_v p$ already holds. In either case the outcome persists at active points. Every earlier parameter thus eventually satisfies
$$
 \Box_v\neg p\ \lor\ \Box_v\Diamond_v p.
 \tag{1}
$$
Extra movements do not destroy the previous bounds because strict comparison persists. At each round take a new bounded jump after the finitely many extra movements.

In §3 add the scheme that whenever $p$ in the fibre at $s$ is denoted by a Skolem term on indices at most $s$, its transport at $t>s$ satisfies (1). This is a conditional formula, with the fibre of $p$ tested explicitly. In each finite Ramsey argument color the tuples by the finitely many instances under consideration as well. A homogeneous infinite subsequence satisfies each of these implications: fix the earlier arguments and then let the last index go out the tail. The Skolem functions may have been chosen arbitrarily after the countable sequence was built, since (1) eventually holds for every earlier proposition.

After compactness, use for $M$ only the fibre at $0$ in the elementary Skolem hull of the indices $\le0$. Each $j_d$ maps this fibre into itself: the transport introduces at most the additional index $d$, then translation sends all arguments back to nonpositive indices. All previous composition and order conclusions follow by restriction. Every image proposition now satisfies (1), hence recurrence. Denote by $B$ the union over positive rational $d$ of the images of $j_d$ at each sort. It is a subalgebra closed under the typed term operations, since the images are nested. Each proposition of $B$, including its negation, is recurrent in $M$.

**Common kernel.** For any $a,b$ of one sort in $B$, if $a\ne b$ then $\Box_v(a\ne b)$. Indeed recurrence of $a\ne b$ gives $\Box_v\Diamond_v(a\ne b)$, and identity persists. Equality also persists. More generally for $p\in B$ with $\Box_v(p\to\Box_v p)$, either $\Box_v p$ or $\Box_v\neg p$ according to its present value. This follows by the same argument using recurrence of its negation. Consequently all positive $j_d$ have the same kernel on each sort: for $0<c<d$, reflect equality from $j_{d-c}j_c$ to $j_c$ by settlement of identity and preservation of the truth of $v$. In particular every $j_d$ is injective on $B$.

## 7. Precisely one useful witness principle, and its limit

If $P$ is a predicate in $B$ and $M$ satisfies
$$
 \Box_v\forall x(P(x)\to\Box_v P(x)),\qquad \exists x\,P(x),
$$
then some $b\in B$ satisfies $P(b)$ in $M$.

Write $P$ as a transport to time $0$ from some $s<0$, with its representative a term on indices $\le s$. This is possible directly from the formula $j_d=T_{-d}h_{0d}$. By order indiscernibility the two displayed assertions hold at an intermediate index $t$ with $s<t<0$, using the predicate transported there. They have a witness at $t$ in the hull generated by indices $\le t$, by elementarity. The witness transported to $0$ satisfies $P$ by conditional persistence and the truth of $v$. It belongs to $B$ by translating its representative at $t$ forward to $0$ and applying $j_{-t}$.

There is a sharp obstruction to extending this to arbitrary predicates. The term
$$
 L(q)=q\land\neg\Box_v\Diamond_v q
$$
belongs to $B$ because $v$ does. It has an instance in $M$: otherwise $v$ would witness Vicinity (even with return to $v$ required), and the unboxed RC instance would imply TC for $R$ by the Logical Maps Vicinity theorem. Yet no member of $B$ is an instance, by recurrence. The fixed selector $K_t$ therefore assigns to this predicate an output outside $B$. The selected output does not have to be the value of any term on $B$.

A further consequence is that the common kernel on propositions is nontrivial. For a witness $q$ to $L$ there need not be $j_d(q)=\bot$ without further choices of the path. But one can arrange such a witness. In each round at the current point pick $q_i$ true with $\neg\Box_v\Diamond q_i$ by failure of Vicinity there (include the selector at $\sigma$ in every finite fragment). Move first to a $v$-point with $\Box\neg q_i$. Its transport there is $\bot$ by Intensionality for propositions. Later movements preserve this identity. Add the section $q_i$ with the first-order requirements that it is true and its transport to any strictly later index is $\bot$. The previous Ramsey argument is unchanged. In the resulting fibre $q_0$ is true and $j_d(q_0)=\bot$ for all $d>0$.

Thus the reduction gives a nested family of images with a common nontrivial kernel and a definite failure of closure under the choice **graphs** even though it is closed under the term operations. The old elements cannot simply be used as a new model with the restricted valuation.
