# What happens to full ground function spaces under a change of semantics

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

This note uses the BBK term-algebra formulation of C. All the starting assumptions on maps are algebraic. The conclusion does not require the old valuation to survive.

## 1. A test for external subalgebras

Let $M$ be a BBK model of C. Suppose $B$ is a family of nonempty subsets of its sorts closed under all term operations, including terms with quantifiers. A quantified term is evaluated with the quantifier of $M$. In particular $B$ need not itself be a model. For a type $\alpha$, consider the following external condition:
$$
 (\mathrm{Test}_\alpha)\qquad
 P\in B_{\alpha t},\quad (\forall a\in B_\alpha\;\;P(a)=\top)
       \quad\Longrightarrow\quad P=\lambda x.\top .
$$
These are identities of entities. The premise is weaker than asking that all functions in $B_{\alpha t}$ be determined by their values on $B_\alpha$. Under this condition, a formula $\varphi(x)$ with parameters in $B$ satisfies the rule
$$
 \big[\ \forall a\in B_\alpha\quad M\models\Box\varphi(a)\ \big]
 \quad\Longrightarrow\quad M\models\Box\forall x^\alpha\varphi(x).
 \tag{1}
$$
Indeed take $P=\lambda x.\varphi(x)$ and use $\Box p=(p=\top)$. Quantify the identity of properties by substitution, using the closed theorem $\forall x.\top$. Conversely (1) gives the test by Intensionality. This rule ranges over formulas with the stated parameters only.

### A small obstruction using just two sorts

Assume $\mathrm{Test}_t$. If every non-bottom $p\in B_t$ has a test $F$ in $M_{tt}$ such that $Fp=\top$ and $F\bot=\bot$, then Vicinity holds in $M$. At any such $p$, necessity of identity gives $\Box(p\ne\bot)$, since the two displayed identities persist and truth and falsity cannot agree. Hence $\Box(p\to\Box\Diamond p)$ by 4. This last formula holds for $p=\bot$ too. Apply (1) then T. The resulting $\forall p(p\to\Box\Diamond p)$ gives Vicinity with witness $\top$. There is no assumption of distinctness-necessity for arbitrary arguments. Under RC the published Vicinity argument now gives TC.

### A stronger result without RC

Assume $\mathrm{Test}_\alpha$ and $\mathrm{Test}_{\alpha t}$. Suppose $r\in B_{\alpha\alpha t}$ has a table on $B_\alpha$ given by an external strict well-order $<$:
$$
  r(b,a)=\top\text{ if }b<a,\qquad r(b,a)=\bot\text{ otherwise}.
$$
Then $M\models\Box\,\mathrm{WO}(r)$, where this says $r$ well-orders the whole sort of $\alpha$. In particular TC holds at $\alpha$ without a choice premise.

For the linear order laws test the universal quantifiers in turn using (1). On tuples in $B_\alpha$ each needed instance is necessary by the table, classical tautologies and necessity of identities. For example, use trichotomy in the form $a=b\lor r(a,b)\lor r(b,a)$, irreflexivity and transitivity. These laws already imply asymmetry.

For well-foundedness fix **any** $P\in B_{\alpha t}$, including a contingent one. Put
$$
 H=\forall x\big((\forall y(r(y,x)\to P(y)))\to P(x)\big).
$$
By external induction on $a\in B_\alpha$ prove $M\models\Box(H\to P(a))$. Suppose the claim holds below $a$. For every old $b$ we have
$$
 M\models\Box(H\to (r(b,a)\to P(b))).
$$
Use the induction hypothesis when $b<a$ and the bottom entry of the table otherwise. Applying (1) to $b$ and then ordinary necessary implications gives $\Box(H\to\forall y(r(y,a)\to P(y)))$. The definition of $H$ yields the required step. Apply (1) on $a$ to get $\Box(H\to\forall x\,P(x))$. Finally apply (1) to the property variable $P$ itself, this time using $\mathrm{Test}_{\alpha t}$. This proves necessary induction even for the predicates in $M$ that are not in $B$. The equivalence to the minimum condition for a linear order follows by induction on the complement of a putative nonempty set without a minimum. Choosing the least representative in each equivalence class gives TC.

Notice that no ambient set of all ground objects needs to be admitted, and the relation on $M$ need not be externally well-founded. Only the restriction to $B$ was treated by external induction.

## 2. The full table obstruction

Take nonempty ground sorts $G_\alpha$ with distinguished truth and falsity and operations for the typed terms. Suppose there is a family of maps $f_\alpha:G_\alpha\to M_\alpha$ to a BBK model of C commuting with all term operations. Do not assume these maps injective, onto, or valuation-preserving. Suppose at every type:
* Each element of $G_{\alpha t}$ is determined by its application table on $G_\alpha$.
* All tables $G_\alpha\to G_t$ are present, and we have enough currying for the external order tables. Full set-theoretic function spaces suffice.

Then $M$ has TC at every type, without assuming RC.

Indeed $\top,\bot$ in $G_t$ are different because their images differ. At any sort two different inputs have a table sending one to truth and the other to falsity. Their images cannot coincide. Thus every $f_\alpha$ is injective. Take $B$ to be its image. For a predicate taking the value $\top$ on all old arguments in $M$, injectivity at truth makes the entire ground table constantly true. The ground interpretation of $\lambda x.\top$ has this table, by preservation of application, beta in $M$, and injectivity at truth. Table determination now gives $\mathrm{Test}_\alpha$. By external choice use any well-order of $G_\alpha$ as a truth/falsity table, and transfer it to the image. Section 1 applies.

In fact for the small obstruction of §1 it suffices to have table determination on $G_{tt}$ and enough truth-to-truth functions to separate distinct ground truth values by truth and falsity. Injectivity at $t$ and $\mathrm{Test}_t$ follow already. The maps need only be defined with the indicated closure under the tests and relevant terms.

### Changing the operations or adding elements

Injectivity would reflect any failure of a Boolean identity on ground constants. More generally, **redesigning the ground logical operations** so that the Boolean identities hold still cannot give a separation if the full tables and the operation-preserving map survive. This is stronger than the elementary objection to quotients preserving an existing valuation. The target may contain new, non-ground individuals and predicates, and the valuation may be chosen afresh.

Suppose one first passes to a structure with additional mixed elements, preserving the operation tables on the diagonal ground elements, and then takes a homomorphic image, or maps into a larger algebra. Composing the maps gives exactly the situation above. Ground operations include the operations interpreting abstraction and the quantifiers. If the new interpretation of abstraction preserves only instances of application on ground inputs, without preserving the actual abstraction entities, this composition premise needs proof. No claim here rules out changing the quantifiers or restricting function domains so as to lose the ground subalgebra.


## 3. What remains of a mixed lift with restricted ground tables

Here is a separate argument which does **not** assume the full ground tables of §2 are predicate entities. Assume a ground term algebra $G$ of C at an evaluation point, so in particular equations are identities of entities. Let $L$ be a lift of the underlying sets, with an auxiliary two-element ground sort $\{0,1\}$ lifted to $I$. Assume every ground set-theoretic function on these sorts has a lifted operation and all universally valid equational Horn clauses of the ground structure hold for these operations. For example, composition equations are required. This is a hypothesis on the lift in the external metatheory. Auxiliary operations need not be represented by terms of C. A presentation using total functional graphs with Horn transfer of their diagrams suffices. We use only standard set theory externally.

Suppose $f:L\to M$ preserves the C term operations into a BBK model of C. It need not preserve auxiliary operations. Then $f$ factors through a **single elementary copy or elementary extension of the ground term algebra**, in the sense made precise below. The statement concerns the algebra, not the valuation on $M$.

Lift the function $e:\{0,1\}\to G_t$ taking $0,1$ to $\bot,\top$. For each $i\in I$ one has
$$
  ((e(i)=_t\top)\lor(e(i)=_t\bot))=\top .
$$
The inner equalities are terms of C, the outer equality is an algebraic equation. In the ground model it holds identically by the two cases, Boolean identities, and reflexivity as a necessary truth. Thus it holds in $L$. Mapping to $M$ and evaluating by the actual truth predicate gives $f(e(i))=\top$ or $f(e(i))=\bot$ as entities. Set $U=\{i:f(e(i))=\top\}$. The ordinary Boolean operations on $\{0,1\}$ lift to Boolean operations on $I$, and $e$ commutes with the operations by transferred equations. Hence $U$ is an ultrafilter of $I$.

For each sort $S$ let $m_S(i,x,y)$ choose $x$ on bit $1$ and $y$ on $0$. The ground equations
$$
 (e(i)\to(m_S(i,x,y)=_S x))=\top,\qquad
 (\neg e(i)\to(m_S(i,x,y)=_S y))=\top
$$
hold identically for the same reason as above. Therefore $f(m_S(i,x,y))=f(x)$ if $i\in U$, and $f(m_S(i,x,y))=f(y)$ otherwise. The **same bit decision applies simultaneously at every sort and to every pair**. If $I$ has a nontrivial bit, no such map can be injective on the full lift of any ground sort with two distinct elements. Indeed choosing distinct diagonal inputs makes the mixture unequal to each input by the transferred characteristic equations with that bit and its complement.

For detail on the factorization, let $[x=y]$ denote the lifted $I$-valued characteristic function of ordinary ground equality. Define $x\sim y$ by $[x=y]\in U$. All functions respect this equivalence, since the Boolean inequalities expressing equality laws and functionality transfer as equations. Also
$$
 m_S([x=y],x,y)=y
$$
holds identically on the ground and hence after lifting, so $x\sim y$ implies $f(x)=f(y)$. This proves the factorization through $L/{\sim}$ on the C reduct. There may be further identifications.

The quotient in the language with the ground functions is an elementary extension up to the diagonal embedding. For a first-order formula $\phi$, use the lifted characteristic function $[\phi]$ of its ground satisfaction set. Atomic equations and truth connectives work by the transfer assumptions and the ultrafilter laws. For $\exists y\,\phi(x,y)$, the ground inequality $[\phi(x,y)]\le[\exists y\,\phi(x,y)]$ lifts. In the opposite direction choose a ground Skolem function $w(x)$, with arbitrary default, giving $[\exists y\,\phi(x,y)]=[\phi(x,w(x))]$. This equation lifts, so a witness in the quotient attains the value. Induction gives the satisfaction claim and elementary embedding. Additional relation symbols can be treated through characteristic functions. This proof uses the auxiliary operations in the lift, without assuming those functions are C entities or that $f$ preserves them. In particular the factorization does not imply that the final valuation agrees with any ground valuation.

## 4. A restriction even with a new valuation

Let $G$ in §3 be the ground algebra of an action model at a point $w$. If $M$ has all instances of RC and fails one specific TC instance, take any finite conjunction $q$ of those RC instances with the negation of that TC instance. We mean closed sentences, existentially quantifying a failed equivalence if needed. The value of $q$ at $w$ cannot be the bottom **entity**. That identity would transfer to $L$, then to $M$, contradicting actual truth. Hence in the original action model there is already an arrow out of $w$ at which $q$ holds. The conclusion applies even without the ultrafilter construction, since it uses only preservation of closed equations.

Consequently a construction acting on one fixed ground action model by this procedure requires the finite fragments to be witnessed in its reachable points. Such witnesses would themselves give a separation by ordinary compactness for the BBK structures. The argument does not concern a construction starting with a premodel that has no such semantics or a procedure which changes the interpretation of C's term operations. Neither the full-table argument nor the mixed-lift calculation establishes the unrestricted implication.

All arguments in this note are external mathematical proofs. The application to a particular realizability lift is conditional on the indicated transfer and preservation assumptions.
