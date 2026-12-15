# Generic commitments on finite lists

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

Assume a separation of the two unboxed all-types schemas. Use the diagram and notation of [finite-covers](finite-covers.md) and [elementary-guards](elementary-guards.md). Superscripts indicating type on a list will often be dropped. In this note $B_s$ means $B^{<s}$ there, with $B=B_0$, and $N_s$ is the elementary hull of $B_s$ under the coherent selectors, with $N=N_0\prec M$. Write $J_i$ for the finite lists of actual outputs in [elementary-guards](elementary-guards.md), unrelated to the common branch notation for the forest.

## 1. Simultaneous refinement

All the conclusions of the finite cover construction and the generic commitment construction in [generic-shifts](generic-shifts.md) can be imposed simultaneously. Moreover, at each index $i$ for every fixed object-language formula $\phi(\vec x)$,
$$
   \Box_v\forall\vec x\in H_i\,
   (\Box_{c_i}\phi(\vec x)\lor\Box_{c_i}\neg\phi(\vec x)).          \tag{1}
$$
Here $\vec x\in H_i$ abbreviates the product of the appropriate sorts. Fixed coherent parameters may be used. The marked condition $c_i$ is true there and true after transport to the last index. It need not be an argument on the list. The construction does not put it on its own list.

Here are additional optional requirements. At $v$ put $\mathcal L(c)=(\Box_c v\land d_v c)$, with $d_v=\Box_v\Diamond_v$. For every $X\in H_i^{\tau t}$ we may impose, also throughout $v$,
$$
    \exists x\,\Box_{c_i} X(x)
       \quad\lor\quad
    \Box_v\forall x\,\neg d_v(c_i\land X(x)).                        \tag{2}
$$
The uniformity here concerns all arguments in the ambient type. In the first alternative the witness can be outside the lists.

## 2. Finite task lemma

Let $T(y,r)$ be a formula about a request $y$ and a proposed new condition $r$. Assume at every active point in the cone the two rules
$$
\begin{aligned}
 T(y,r)&\ \Rightarrow\ \Box_v\forall a\,(\Box_a r\to T(y,a)),\\
 \mathcal L(b)&\ \Rightarrow\
       \Diamond_v\exists r\,(\mathcal L(r)\land\Box_r b\land T(y,r)).
\end{aligned}
$$
For a finite predicate $A$ of requests, the second rule follows for $\forall y\in A\,T(y,r)$ using **one** $r$. Induct on the formation of the finite predicate. For the empty predicate choose $b$. For adjoining $y$ first use the induction hypothesis, then the second rule for $y$. The earlier requests continue to hold of all stronger conditions simultaneously by weak inextensibility of the earlier predicate applied to the first rule. In the induction statement keep finiteness as a conjunct, and the two uniform rules as an antecedent. This works for internally finite families regardless of their external size.

Three cases are used.

* For an arbitrary proposition $a$, decide it by $\Box_r a\lor\Box_r\neg a$. Either $d_v(b\land a)$ now or at a later active point $\Box_v\neg(b\land a)$. In the latter case there $d_v(b\land\neg a)$. Use the appropriate conjunction.
* For $D$ on propositions use $F(D)$ of [generic-shifts](generic-shifts.md) §2 or $\exists p\,(\mathcal L(p)\land\Box_r p\land\Box_v D(p))$. The single task step was proved there. All its witnesses persist between active points.
* For $X$ on any sort use (2) with $r$ in place of $c_i$. If the second clause for $b$ fails, at a later active point take a witness $x$ to $d_v(b\land X(x))$ and use $r=b\land X(x)$. The negative alternative for $b$ passes to stronger $a$ because $d_v(a\land X(x))$ would imply $d_v(b\land X(x))$.

In each case the first rule holds also at subsequent active points by 4. [FiniteTasks.lean](../lean/FiniteTasks.lean), [DecisionTasks.lean](../lean/DecisionTasks.lean) and [Freeze.lean](../lean/Freeze.lean) check these three cases in C.

## 3. Steps of the process

Work with finite fragments as in [modal-ramsey](modal-ramsey.md) §§7,9. Use local Skolem operations. Include the commitment as a mark in the base state, initially $v$, requiring $\mathcal L(c)$ and current truth of $c$. A step requires the target commitment to imply the former necessarily. All earlier tables, including those computing expressions involving marks, are treated as in [finite-covers](finite-covers.md) §3.

Keep that note's step conditions, including old proposition settlement in the sense of recurrence, and require on a step also the first two tasks on the appropriate **source** output tables using the new commitment. Impose these throughout the active cone. Require (1) for the finitely many chosen formulas and (2) on the new lists at the target. These extra conditions compose. The source tasks are hereditary on strengthening, and the target-only tests can just be read from the last step.

To verify the extension property first kill the previous $q$, settle the earlier proposition tables, and attain permanent distinction at active points of the elements of each proposed next cover. As in [finite-covers](finite-covers.md) use for that cover the union of the preceding cover with the finite fields of stored outputs. This term is now available, independently of the new tags and the new commitment. Apply §2 successively to the source tasks and to (2) on the proposed next covers, and decide the propositions obtained by evaluating the finitely many formulas on **all** tuples in the proposed next covers. Such a family of propositions is finite by products and term images. For tuple codes use the term asserting existence of a decoding satisfying the formula, which agrees necessarily on genuine tuples by injectivity. The finite predicates here are intensional. Their equations continue to hold at later points by the term laws. Weak inextensibility gives the desired universal requirements throughout the active cone from the individual ones. For (1) one can apply it directly to the finite product with the decision test.

This gives the preliminary point of the extension property. At any further active point go on if necessary to an active occurrence of the new commitment, using $\mathcal L$. Build the graphs on the transported proposed covers, the new bound, the next $q$ and the enlarged histories there as in [finite-covers](finite-covers.md). The conditions on the graphs persist and the conditions on the commitment were maintained. In particular its truth is required at sampled points only. There is no test on a table depending on its own proposed values.

Apply the thinning argument, whose projected steps are steps, to this process. For the target requirements use observations following at least one step. The compactness and local Skolem hull argument now gives (1), (2), the earlier comparison result including common prefixes, and the two requirements in [generic-shifts](generic-shifts.md) §4. In applying that section to an old dense-set code from $i<0$, choose the positive witness at an intermediate point $i<j<0$ using the local selector there. Thus it is old at $0$. The proof excluding the negative barrier uses only settlement and the persistent witness rule. The actual $U$ is generic as claimed, and the earlier construction of $N$ by singleton outputs coincides with the name evaluation.


## 4. The list detects old witnesses

For every fixed formula $\phi(\vec x,\vec y)$ and $\vec a\in N_s$,
$$
 M\models\exists\vec x\in H_s\,\phi(\vec x,\vec a)
 \quad\Longleftrightarrow\quad
 \exists\vec b\in B_s\quad N_s\models\phi(\vec b,\vec a).            \tag{3}
$$
This includes $s=0$. Tuples have fixed external finite length. Right to left follows from $N_s\prec M$ and the cover property.

Choose earlier singleton names $\vec Z$ for $\vec a$, all represented strictly before $s$. Use the formula $\psi(\vec x,\vec Z)$ asserting that the names have unique outputs and these outputs with $\vec x$ satisfy $\phi$. Each $Z$ is on $H_s$. If the left side holds, (1) and truth of $c_s$ imply at $0$
$$
        \exists\vec x\in H_s\,\Box_{c_s}\psi(\vec x,\vec Z).          \tag{4}
$$
For $s=0$, move the last observation of this sentence to $j<0$ later than the supports for $\vec Z$, by indiscernibility. A witness at $j$ transports into $B$. Membership persists and the box persists, hence $\psi$ holds of the transported witness at $0$ by truth of $c_j$ there. For $s<0$ one must distinguish the evaluation index $0$ from $s$. By an order automorphism fixing $0$ and the supports of $\vec Z$, move $s$ in the left side to a $j$ strictly between these supports and $s$. Its witnesses in $H_j$ at $0$ are in $B_s$ by the absolute finite predicate result. In both cases conclude by elementarity. In particular
$$
                         |H_s|\cap N_s=B_s                            \tag{5}
$$
by testing equality to a parameter. The first witness under the tag order for a single variable lies in $B_s$ whenever one exists, by initiality.

A second verification for $s=0$ uses genericity. For a single variable let $Y(x)=v\land\psi(x,\vec Z)$, an old predicate. In the old Boolean algebra one can densely either imply $Y(b)$ for some old $b$ or have zero intersection with every such truth value. This is a trace test, so if $Y$ has no old witness we have $r\in U$ excluding every old value. By the proof of (4) in [master-test](master-test.md),
$\Box_v\forall x\,\neg d_v(r\land Y(x))$.
Since $c_0$ implies $r$, this is incompatible with (4) and $d_v c_0$. [FrozenLists.lean](../lean/FrozenLists.lean) checks the core implication including the uniform absence from an entire decided list. This verification too avoids making any externally infinite conjunction inside the object language.

## 5. Name codes on the lists

There is a useful internal version of [generic-shifts](generic-shifts.md) §7. Work in $M$, with the actual $J_s^\tau$ defined using all predicates $X$ on $H_s^{\tau t}$ that currently have unique output, including predicates with no global naming property. For $x\in J_s^\tau$ take any such $X$ with output $x$ and put
$$
             P_s(x)=\lambda z.\,c_s\land X(z).
$$
For $Y\in J_s^{\tau t}$ take a corresponding singleton $Z$ on $H_s^{(\tau t)t}$ and put
$$
             Q_s(Y)=\lambda z.\,c_s\land\exists T\,(Z(T)\land T(z)).
$$
The graphs obtained by existentially quantifying over the indicated lists are admitted. For $P_s$ apply (1) to the assertion that two listed predicates are coextensive. For $Q_s$ apply it to the assertion of coextension of the two flattenings. In each case actual agreement entails agreement throughout $c_s$, giving identity of the codes by Intensionality. Conversely equality of codes gives agreement now. Hence $P_s$ is injective on the entire list and $Q_s$ identifies exactly coextensive predicates on its list. Both coincide with the external assignments of [generic-shifts](generic-shifts.md) §7 on $N_s$, using earlier names. When $s<0$ the graphs belong to $N_t$ for each $s<t\le0$ by the term laws. Neither a last graph in $N$ nor a list covering its own ambient fibre follows.


## 6. Verification boundary

[FiniteRows.lean](../lean/FiniteRows.lean) verifies the finite range argument for singleton outputs on a list and the finite coding lemma for a family of tests distinguishing all pairs used in [natural-cuts](natural-cuts.md). [ListCodes.lean](../lean/ListCodes.lean) verifies the masking and coextension calculation of §5, including the graph with an arbitrary formula in place of application as the decoding rule. [OrbitMasks.lean](../lean/OrbitMasks.lean) checks the mask equality and selector part of [normalizers](normalizers.md), and [ChoiceLayers.lean](../lean/ChoiceLayers.lean) checks the possibility, incompatibility and injectivity calculations for [incompatible-layers](incompatible-layers.md). Together with the four modules named above, 62 new theorems in eight files pass the logic and type checks. All external uses of Ramsey thinning, indiscernibles, trace definitions, generic evaluation, group actions and parent well-orders are mathematical arguments, as are the comparisons of the internal number systems and cardinals.
