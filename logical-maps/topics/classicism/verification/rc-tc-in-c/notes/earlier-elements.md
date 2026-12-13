# Regular predicates on the earlier elements

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

This continues the homogeneous diagram argument. It gives a relative interpretation of extensional sets, a restriction on where a missing join can occur and a distinction between two kinds of comprehension. It is conditional on a separation, not a construction of one.

## 1. Setup and two rules

Use the countable BBK model $M$, true guard $v$, algebra maps $j_d$ for positive rational $d$, and earlier subalgebra $B=\bigcup_{d>0}j_d[M]$ of §§6–7 of the diagram note. Write $\Box_v p=\Box(v\to p)$, $\Diamond_v p=\neg\Box_v\neg p$. All original terms with parameters in $B$ denote elements of $B$. We use the following two conclusions of the diagram argument.

1. For $p\in B_t$, if $p$ holds then $\Box_v\Diamond_v p$. In fact the stronger $\Box_v\neg p\lor\Box_v\Diamond_v p$ always holds.
2. If $P\in B_{\alpha t}$, $M\models\Box_v\forall x(Px\to\Box_v Px)$ and $M\models\exists x\,Px$, then $M\models Pb$ for some $b\in B_\alpha$.

Call $p$ settled if $\Box_v p\lor\Box_v\neg p$. Every $p\in B_t$ with $\Box_v(p\to\Box_v p)$ is settled. If false now, recurrence of its negation precludes its holding at any later active point. In particular identities on old arguments are settled.

## 2. A representation theorem

Put $d(p)=\Box_v\Diamond_v p$ and
$$
 \rho X=\lambda x.\ v\land d(Xx).
$$
Use the corresponding formula for several arguments. Call a property regular if $\rho X=X$ as entities. The operator is idempotent in C. At an active point $d(p)$ persists to active points, hence implies $d(v\land d(p))$. If $d(p)$ fails there is an active successor where $\Box_v\neg p$, and $d(p)$ then fails at every further active point. This precludes $d(v\land d(p))$. At inactive points the outer guard empties the two predicates. Apply Intensionality.

**Theorem.** For regular $X,Y$ in $B_{\alpha t}$ one has
$$
 \big(\forall b\in B_\alpha,\ M\models Xb\to Yb\big)
 \quad\Longleftrightarrow\quad M\models\Box\forall x(Xx\to Yx).
$$
Consequently the traces on $B_\alpha$ of regular predicates determine those predicates as entities. No assertion is being made about traces of arbitrary predicates.

For the nontrivial direction suppose necessary inclusion fails. At a later active point $Xx$ holds but $Yx$ fails. By regularity there is a further active point where $Xx\land\Box_v\neg Yx$. Thus the old proposition
$$
 w=\exists x\,(Xx\land\Box_v\neg Yx)
$$
is possible at an active point. At active points this proposition is persistent, by persistence of the matrix on each witness. It is settled at the start by §1. Hence it is true at the start. The witness rule in §1 gives an old $b$ satisfying the matrix, contradicting the assumption. The same argument works with any fixed finite number of arguments. To get an old tuple, existentially quantify the remaining coordinates. Persistence on witnesses makes that existential predicate persistent. Repeat the witness rule one coordinate at a time.

### A useful strengthening

Suppose an old expression $\theta(x)$ is settled on every old input. Its trace is realized by the regular predicate $\lambda x.\ v\land d(\theta(x))$, since $d$ preserves the current truth of settled propositions. This makes the realization unique. One may for instance use the comparison $\theta(x)=(x\le U)$ where $\le$ between predicates means necessary inclusion and $U$ is old. Equality on old parameters and all formulas starting with $\Box$ are other examples.

## 3. Logic on the traces

Take as ground sorts all $B_\alpha$, with the original term operations. Also allow relations on these sorts given by old terms whose values on old arguments are settled. In particular use equality, necessary inclusion, and membership in old regular predicates. Do not include arbitrary actual application to truth as a primitive *relation*. As an operation taking values in the sort $B_t$ application is allowed.

There is full definable comprehension for this many-sorted structure, with sets and relations represented by the regular predicates of §2. The argument is a structural translation, not an application of the original Tarski law to the smaller domains.

* Keep the indicated atoms and use ordinary truth-functional connectives. Each translated value on old arguments is settled.
* Translate $\exists x\,\varphi(x)$ as $\exists x\,\Box_v\varphi^*(x)$ using the original quantifier in $M$. This translation is persistent at active points, and hence settled on old parameters. A witness from $B$ works by settlement of $\varphi^*$ there. Conversely apply the witness rule to $x\mapsto\Box_v\varphi^*(x)$ and use $v$.
* Use negation for universal quantification. To quantify over sets, restrict the sort of predicates by $\rho X=X$. For membership with a variable set argument use $(\rho X)(x)$ so the atom is settled even for inputs outside the restricted sort.

Now regularize the translation as at the end of §2. If an argument ranges over regular predicates, include the corresponding sort restriction in the defining formula and set it false elsewhere on the old sort. The resulting regular predicate is uniquely determined by its trace on the entire old sort. This handles higher iterated sets, products by relations, and parameters from prior iterations. All the comprehension is Henkin comprehension. There is no claim that arbitrary external subsets of the countable structure have been added.

The maps $j_d$ restricted to $B$ preserve and reflect all the translated formulas. Indeed for a settled $p\in B_t$ the true one of $\Box_v p,\Box_v\neg p$ implies the corresponding truth of the transported proposition, since $j_d$ fixes $v$ and sends necessary truths to truths. The translation uses only original term operations with fixed guard $v$. Thus these restrictions are elementary self-embeddings in the indicated language with fixed parameters, also for quantification over the represented sets.

### An important limitation

An old selector for membership in $M$ need not select an old element even from a predicate defined with old parameters. In particular, the formula for the graph of such a selector involves the actual truth of an arbitrary application. The structural translation has no clause guaranteeing settlement for this. The witness rule gives an old instance of any instantiated regular old predicate. It gives no graph of choices for all such predicates in the trace structure.

## 4. A definable gap in an ordinary Boolean algebra

Use the fixed failed equivalence $R$, guard $v$ and choice graph at $\sigma$ in $B$. Write $Q(x,y)=\forall z(Rxz\leftrightarrow Ryz)$. Form a selection graph $K$ from the membership selector by asking for a point outside the saturation under $Q$ of the given stage, or any point when already full. This is a term and works at every active point, by the choice of $v$.

On $L=B_{\sigma t}$ take $a\le b$ to mean necessary inclusion in $M$. This is an ordinary Boolean algebra in the trace structure under the pointwise Boolean operations, by the laws of C and Intensionality. Take $X(a)$ to be the old predicate saying necessarily that $a$ is a partial transversal for $Q$ and $a(x)\to v$ for all $x$. This is a settled test on old $a$. Take $f$ to be the original term adjoining the uniquely selected point whenever active and that point lies outside the saturation. Since $f$ is a term it is an operation on old predicates, even if no old individual is chosen. It is strictly progressive on $X$, by exactly the local calculation in the simultaneous-tower and universal-height notes. The internal formula in the trace structure for $f(a)=b$ is an identity, with no valuation test on the output.

In the trace structure take the ordinary intersection tower $T$ in $X$ closed under $f$ and all existing least upper bounds in $X$ of admitted subfamilies. The intersection is available by §3. The ordinary pivot proof applies unchanged: it uses only the partial order, the operation $f$, and comprehension. Thus $T$ is internally well-ordered and $a<b$ there implies $f(a)\le b$.

**Claim.** This definable well-ordered chain has no least upper bound even in the whole Boolean algebra $L$, despite having the constant predicate $v$ as an upper bound.

Here is the algebraic point that permits the passage to the whole algebra. For any chain $Z\subseteq X$ suppose $S$ is its least upper bound in $L$. For each $a\in Z$ set
$$
 B_a(y)= S(y)\land\forall x(a(x)\land Q(x,y)\to x=y).
$$
This is an old term, with the quantifier interpreted in $M$. Every $b\in Z$ is below $B_a$, since $a,b$ are comparable by necessary inclusion and the larger of the two is necessarily a partial transversal. Hence $S\le B_a$. By symmetry of $Q$ this implies $a\le B_S$. Apply leastness again to get $S\le B_S$, so $S$ is necessarily a partial transversal. Also $S\le v$, since the constant predicate bounds $Z$. Thus $S\in X$. In the other direction a least upper bound in $X$ is least in $L$: intersect it with any proposed bound in $L$ and use downward closure of $X$.

Apply this equivalence to $Z=T$. If a least upper bound $S$ existed, it would be in $T$ by closure. Then $f(S)$ would also belong to $T$, contradicting strict progress.

For each $a\in T$, the set of successors of stages strictly below $a$ **does** have a join in $L$, namely $a$. For detail, induct by tower closure on the property of a stage $a$ that it belongs to $T$ and is the least upper bound in $X$ of those successors. It holds at successors since the successor itself occurs in the indicated family. At a limit given as the least upper bound of a family of such stages, a bound for the indicated successors below the limit bounds the corresponding successors below each stage of the family, hence each stage, hence the limit. The empty family is included. All successors below a given bound are bounded by it by the pivot lemma. Now use the equivalence above.

It follows also that the family $f(a)\setminus a$, indexed by $a\in T$, consists of pairwise disjoint nonzero elements of $L$. It has join $a$ on the strict segment before $a$, and no join on the whole order. To see this, any $U$ bounding the differences before $a$ bounds all $b\le a$ of the tower by well-order induction using $f(c)=c\lor(f(c)\setminus c)$ and the preceding join formula. Conversely $a$ bounds the differences before it. Bounds on the whole family coincide with bounds on the whole tower. The differences are old predicates each having exactly one instance at every active point of $M$.

## 5. What this does and does not establish

In the trace model, the power sort of $B_\sigma$ consists of the regular predicates, while $L=B_{\sigma t}$ is itself a ground sort. Although the former has ordinary unions by comprehension, an arbitrary element of the latter can encode contingent membership. The gap of §4 proves in particular that one cannot simply identify the two orders. It gives no contradiction with extensional higher-order comprehension, which permits incomplete Boolean algebras as internal objects.

The homogeneous diagram, the induced interpretation and its use of the earlier-element witness rule are external mathematical arguments. `RegularNames.lean` checks 15 internal lemmas about $d$, regularization, persistent tests and necessary inclusion. `AmbientGap.lean` checks 11 internal lemmas about the candidate and ambient joins, including the no-join result for the ordinary tower in $M$. In the trace structure §4 applies the same order argument separately, with the translated quantifiers. There is no presumption that its tower agrees with any existing tower in $M$.
