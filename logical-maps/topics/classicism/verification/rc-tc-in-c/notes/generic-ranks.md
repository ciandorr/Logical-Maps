# When is an earlier set visible in a generic quotient?

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

This continues [trace-cardinal](trace-cardinal.md) and [truth-tests](truth-tests.md), conditionally on a separation for the unboxed schemas. The arguments concern the countable homogeneous model $M$ with earlier subalgebra $B$, guard $v$ and its extensional trace structure of [earlier-elements](earlier-elements.md). Call elements of $B$ old. Use $A$ for the old Boolean algebra of truth entities below $v$, ordered by necessary implication. Terms are evaluated with the original quantifier operations, including on old arguments. Trace sets and trace maps are always the ones admitted by the trace structure.

## 1. Main result

There is a nonzero condition $q\in A$ and an internally infinite initial ordinal length $\lambda$ in the trace structure, presented by an ordinary trace well-order on old regular predicates. At every sufficiently generic ultrafilter $U$ on $A$ containing $q$ we have the model $M_U$ of C, RC and the same failed TC instance from [truth-tests](truth-tests.md). View the old elements as constants in it. There are simultaneous conclusions across all types.

* For any trace set $D$, its **exact copy** (all its old elements, with no new ones) is the extension of a predicate of $M_U$ iff there is a $p\in U$ on which its guarded singletons have a join among old predicates. This can be applied even if $D$ has no trace well-order.
* If $D$ is a trace well-orderable collection of regular predicates, its exact copy is admitted in $M_U$ iff it has trace cardinality strictly below $\lambda$. This condition on cardinality is in the trace structure, not the surrounding countable model. For old elements of arbitrary sorts the same criterion applies to the regular singleton codes of those elements.
* In particular, the indicated well-order of length $\lambda$ has every proper trace segment represented exactly, and lacks a representation of the whole field. Whenever a trace well-order has its exact field admitted, its restriction of the regular comparison predicate is an internal well-order there, including for tests having new parameters in $M_U$.
* If $D$ is an exact admitted field of old elements, any trace function on $D$ with values in old regular predicates has its exact graph admitted in $M_U$. This holds for such functions even without any prior bound on their codomain.

The assertion is about the given external copy. It does not exclude a different presentation of the same order type in $M_U$. The last bullet takes $D$ to be a trace set. The term representing the function on its members exists before the ultrafilter is chosen.

## 2. Relative joins

For nonzero $p\in A$ let $\mathcal I_p$ consist at each type of those trace sets $D$ for which the predicates
$$
                \lambda x.(p\land x=a),\qquad a\in D,
$$
have a join among old predicates. Support, persistence on $p$ and exact old membership on $p$ follow by the arguments of [dense-uniformity](dense-uniformity.md) §10. For example, if old $b\notin D$ then old inequalities are settled throughout $v$, so $x\ne b$ is an upper bound. If $r\le p$ is nonzero, intersect a join with $r$ for the new witness. For leastness use $r\to P(x)$ as the test on the original join. Thus $\mathcal I_p\subseteq\mathcal I_r$.

Let $I_p$ be the order of old nodes of $G_p$ at the fixed raw base $\sigma t$, using the same working data as for $v$. For trace membership use $\Box_p G_p(x)$, and similarly for comparison, since $p$ need not hold at the original point. Let $\kappa_p$ denote the order type in the trace. All such orders are considered in **one** trace structure.

Here is why the proof of [trace-cardinal](trace-cardinal.md) transfers to $p$. Use a later active occurrence of $p$, which exists by nonzeroness. Every old nonzero condition below $v$ occurs densely on $v$, by the old dichotomy. The transports of all old elements still constitute a copy of the same term algebra, since old inequalities are settled. All formulas on old arguments whose values are settled on $v$ have unchanged truth, and the value of any old boxed formula is unchanged. In particular necessary inclusion between old predicates is unchanged. The old recurrence dichotomy on $p$ follows by applying the one on $v$ to $p\land b$ for each old $b$.

The witness rule holds there for old predicates persistent on $p$. If such a predicate $P$ is instantiated there, so is $\lambda x.\Box_p P(x)$. The latter test and its existential closure persist on $v$, so the old existential is true back at the starting point. The old-witness rule gives an old $b$ with $\Box_p P(b)$, which works at the chosen occurrence. All uses here can be made in an action presentation of the BBK model.

The trace relations on the old elements are the same in the two constructions. Every $v$-regular predicate has settled values at old arguments through $v$ and can be regularized on $p$ to obtain its old trace there. Conversely $p$-regular membership at a $p$-point for old arguments is equivalent to $\Box_p$ of that membership at the starting point, by persistence and settlement of the boxed formula. Thus it has a $v$-regular representative. This works on every finite list of old arguments. It gives equality of the admitted trace relations, including for the ground sorts of the higher types over which induction and comprehension are used.

The result of [trace-cardinal](trace-cardinal.md) now gives
$$
  D\in\mathcal I_p,\ D\text{ trace well-ordered}
       \ \Longrightarrow\ \operatorname{otp}(D)<\kappa_p.
$$
Each proper trace segment of $I_p$ belongs to $\mathcal I_p$. Since $(I_p,<)$ can be put on regular singleton codes by a term injection, $\kappa_p$ is an initial ordinal in the trace. In detail, a surjection from a smaller segment into $I_p$ would place all the regular singleton codes of $I_p$ in $\mathcal I_p$ by the row operation below, an impossibility. It follows from the segment property and inclusion of ideals that $\kappa_r\ge\kappa_p$ for $0<r\le p$.


## 3. Decoding regular outputs

Let $\rho X(z)=v\land d(Xz)$ and $e(a)(x)=v\land d(x=a)$ where $d b=\Box_v\Diamond_v b$. For a trace function $f$ let $R$ be the regular representative of its graph. On any old $a$ in its domain, the **entity** $R(a,-)$ is $e(f(a))$ by the earlier representation theorem, since both are regular and have exactly the same trace. Any term image of a member of $\mathcal I_p$ belongs to $\mathcal I_p$ by the join mapping calculation, which works with $p$ throughout. This proves the regular singleton assertion needed in §2.

If $X,Y$ are predicates then
$$
                d(X=Y)\quad\Longrightarrow\quad \rho X=\rho Y.
$$
Indeed if $d(X=Y)$ holds, it continues to hold at every active point. At any such point a witness to $d(Xz)\land\Box_v\neg Yz$ is impossible. Otherwise take a further active point of identity, where $d(Xz)$ continues and $Yz$ is still impossible. The same applies with the arguments reversed. Now if $d(Xz)$ holds but $d(Yz)$ fails, go to a further point where $\Box_v\neg Yz$, giving just such a witness. Thus the regularizations agree everywhere, including off $v$, proving the implication by Intensionality.

For regular $Y$, the term
$$
                 L(P)(z)=v\land\exists X(PX\land(\rho X)(z))
$$
satisfies $L(e(Y))=Y$. At active points every instance $X$ has $\rho X=Y$ by the previous paragraph, and $Y$ itself is an instance. At inactive points both sides vanish. Regularity is identity with one's regularization, so persists.

This gives an actual term on the earlier inputs for any trace graph into regular predicates, by applying $L$ to the graph row. In particular, if $D$ is a trace well-orderable set of regular predicates, then
$$
                   D\in\mathcal I_p
               \quad\longleftrightarrow\quad
                   |D|_{\mathrm{trace}}<\kappa_p .
\tag{1}
$$
For the reverse implication take an admitted surjection from a proper segment of $I_p$ onto $D$ and apply the term image rule. The empty set is included. Also if a predicate of $M_U$ has extension precisely the old elements of the domain of a trace map into regular predicates, restrict the graph of the term to that predicate. Identity of terms on old inputs gives the required actual graph in $M_U$. Here and below even a current predicate with the desired extension may have an intension different from an old one.

## 4. What genericity gives

Write $[b]$ for $v\land b$ when $b$ is an old proposition. The algebra of these conditions is countable externally. Take $U$ meeting all dense sets of nonzero conditions admitted in the trace. This can be required simultaneously with containing any prescribed nonzero condition by successive refinement and ultrafilter extension. The genericity here only concerns sets definable in the trace structure with old parameters. All the arguments below use the Boolean values on names of [truth-tests](truth-tests.md) §§2–4. In particular evaluating a formula on old names gives an old Boolean condition by a term, and a name specifies its unique current output. A name is a predicate supported on $v$ with a unique instance throughout $v$.

Fix a trace family of old predicates $(B_i)_{i\in J}$ supported on $v$, whose indexing graph is admitted in the trace. For example the family may consist of the guarded singletons with guard $v$ of the members of a trace set. In $M_U$ consider the external union of their current extensions. We claim
$$
 \begin{split}
 &\text{this union is the extension of an admitted predicate of }M_U\\
 &\qquad\longleftrightarrow\
   \text{for some }p\in U,\ (p\land B_i)_{i\in J}
                         \text{ has a join among old predicates}.
 \end{split}
\tag{2}
$$

For the forward direction, let the admitted predicate be given by a name $N$. Replace it in current membership tests by the single old predicate
$$
                 B(x)=v\land\exists P\,(NP\land P(x)).
$$
This is a statement about current extensions, with no claim $N$ has an old value as an entity. For any old name $T$ of an argument put $b(T)=[B(T)]$ and $b_i(T)=[B_i(T)]$, using the Boolean-value convention for variable arguments. These operations on names and indices are definable in the trace. For example $b(T)$ is $\exists x(Tx\land Bx)$, an element of the Boolean algebra and a term in old parameters. The condition on a name itself is expressible by necessary inclusion and a boxed uniqueness assertion.

The following three alternatives form a dense set of nonzero conditions $p$.

1. For some $i,T$, $p\le b_i(T)\land\neg b(T)$.
2. For some $T$, $p\le b(T)$ and $p\land b_i(T)=0$ for every $i$.
3. For every $T$, $p\land b(T)$ is the join in $A$ of all $p\land b_i(T)$.

Indeed if the first two are impossible below $p$, every proposed summand is bounded by $p\land b(T)$. Any nonzero part of that upper bound meets some summand by absence of the second alternative. This is precisely leastness in the Boolean algebra. No completeness assumption is made. Alternatives 1 and 2 cannot hold at any $p$ of the ultrafilter under the union assumption. Genericity thus gives 3 at some $p\in U$. The name test of [truth-tests](truth-tests.md) gives the desired join, namely $p\land B$. One can also check this directly by taking a name for an instance of any difference from a proposed bound whenever possible, with the selector providing a default otherwise.

Conversely, a join $C$ on $p$ has the Boolean-value join property of 3 by the test in [truth-tests](truth-tests.md), now with $C$ in place of $B$. For each $T$ the conditions disjoint from $p\land [C(T)]$ together with those below some $p\land b_i(T)$ are dense. If the current element of the name satisfies $C$ in $M_U$, then some summand is true there by genericity. The reverse inclusion follows from the upper-bound property and $p\in U$. This proves (2), including the case of an empty family. The first bullet of §1 is the instance with guarded singletons.


## 5. A common bound on a whole cone

For nonzero $s\in A$ consider the supremum of the $\kappa_p$ for $0<p\le s$. No new ordinal sort is needed. Form all pairs $(p,x)$ for $p\ne0$ and $x\in I_p$, at fixed types. Compare pairs by comparing the strict prior segments, identifying isomorphic ones. This is a trace prewell-order by ordinary comparison of admitted well-orders. In detail, the positions below any pair are exactly those represented by the strict predecessors in its own order, by restricting an initial-segment isomorphism. A nonempty admitted family has a least position by starting with any member and taking the first earlier position of that family if one exists. Code each position by the regular representative of its equivalence class of pairs. Use the term for pairs from [trace-cardinal](trace-cardinal.md) §4 to use just one input type. Comprehension, uniqueness of regular representatives, and the typed graph of their comparison give a single ordered field $\Lambda$ of regular predicates in the trace.

For each $s$ the positions attained with $0<p\le s$ form an initial segment $\Lambda_s$ of $\Lambda$. Choose $q$ for which this initial segment is least among the nonzero $s$. For clarity, if all are the full order take $q=v$. Otherwise take the least of the first omitted points of proper such segments. These tests are uniformly expressible in the trace. Thus
$$
              0<r\le q\quad\Longrightarrow\quad \Lambda_r=\Lambda_q.
$$
Let $\lambda$ be the length of $\Lambda_q$. It is an infinite initial ordinal internally. Each $\kappa_p$ is an infinite initial ordinal and the $\kappa_p$ for $0<p\le q$ have this supremum. Equivalently if $\Lambda_q$ injected into some shorter segment then some $I_p$ whose length strictly exceeds that segment's length would also inject there. Every $\kappa_p$ is infinite since a finite family has a singleton join, and the order has no last member.

Given any position of $\Lambda_q$, the $p\le q$ which realize it already in $I_p$ are dense below $q$. This follows immediately from $\Lambda_r=\Lambda_q$ and uses a trace test. For generic $U$ containing $q$ the lengths for $p\in U$ below $q$ therefore have this same supremum, in the sense of realizing every such position. For a trace well-orderable $D$ of regular predicates of cardinality less than $\lambda$, a segment of that size can be named by a position of $\Lambda_q$. Choose a $p\in U$ realizing that position, so $|D|_{\mathrm{trace}}<\kappa_p$. Equations (1) and (2) give the exact field. Conversely if the field is admitted, some $p\in U$ gives the join by (2). Intersect it with $q$ if necessary. Then (1) gives the strict bound by $\lambda$. For an arbitrary well-orderable set take its image under $e$, an injective code on old elements. This proves the stated criterion.

## 6. New tests on old well-orders

Fix any trace well-order $(D,R)$. In $M_U$, for any admitted predicate $P$ with some instance among the old elements of $D$, there is an $R$-least such instance. This does not require that the field itself be admitted. As in §4 use a name for $P$ and flatten it in extension, and put $b_a=[P(a)]$ on $a\in D$. For each nonzero condition $p$, either it misses every $b_a$ or take the $R$-least $a$ with $p\land b_a\ne0$ in the trace. Refining to $p\land b_a$ forces that instance and excludes every earlier one. These two outcomes give a dense set of conditions admitted in the trace, so the assertion follows. On an exact admitted copy of $D$, use the regular representative of $R$ restricted to the copy. Its old atomic comparisons are settled on $v$ and hence unchanged in $M_U$. The argument with $P$ proves internal well-ordering there.

The same calculation applies to a trace assignment of **names** $a\mapsto T_a$, testing membership of their current outputs in $P$, with Boolean values $[P(T_a)]$. In particular, an externally described ordered family of distinct outputs of names in $M_U$ has the minimum property against all admitted tests. It does not follow that the family or its order is admitted. Formula (2) addresses the family itself by taking the singleton-valued names as the predicates $B_i$.

## 7. Boundary

The entire proof is conditional on the earlier model obtained from a separation. A witness for admission in a generic quotient need not be a fixed old join on the original guard. More seriously, an earlier set can have its regular codes admitted while the original elements are unavailable as a field. The proof of §3 removes this difficulty for regular outputs only. In §5 the ordinal $\lambda$ can be a supremum of strictly smaller $\kappa_p$ and is not asserted to be regular. A missing exact field is compatible with the full unboxed choice schema in the conditional quotients.


[Decode.lean](../lean/Decode.lean) checks 11 theorems on dense identity, regularization and the decoding term of §3 using the two repository audits. The genericity construction, trace comparison and ordinal arguments are mathematical.
