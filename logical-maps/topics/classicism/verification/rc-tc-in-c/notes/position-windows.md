# Guarded initial segments of the comparison of lengths

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

All statements are about the actual unboxed theory in Logical Maps. This note concerns a particular case of failure. We obtain a coherent family of presentations of initial segments indexed by **all possible conditions**, including those that are false here. The length at each possible condition is the *attained* maximum of the lengths at current truths necessarily implied by it. We do not assume any of the hypotheses at other points.

## 1. Hypotheses

Assume RC on the proposition type $t$ and that every well-orderable family of truths admits a common true refinement (Reaching.boundedWO). Write $q\le p$ for $\Box(q\to p)$. Use a fixed type of labels $X$ and a relation $r(y,x)$ with the following properties.

* It is irreflexive, transitive and linearly orders the positions, where labels have the same position when they have the same strict predecessors. Write $y\sim z$ for $\forall u(r(u,y)\leftrightarrow r(u,z))$. Require $y\sim z\land r(z,x)\to r(y,x)$, and trichotomy including ties.
* It admits induction for every admitted predicate on the labels. Below each $x$ there is a well-orderable field of strict predecessors meeting every lower position.
* There is an admitted graph $G(x,p)$ with a true output at each $x$ protecting equality of positions. This means that for any $x\sim y$ and true outputs $p,q$ respectively, $p\land q\le(x\sim y)$. Protection in the sense of [protected-classes](protected-classes.md) applied to $\sim$ suffices since $\sim$ is necessarily an equivalence.

For the intended application use the well-order codes on $\sigma$ of [no-long-order](no-long-order.md) §1. Assign the invalid codes the zero position. The well-orderable representatives below a position are the strict cuts within a presentation of it. The strict comparison has the stated induction property since a nonempty field of counterexamples has a least position. Under RC at all types, failure of TC for some equivalence on $\sigma$, and boundedWO, every actual well-order admits an embedding into $\sigma$ by [false-regions](false-regions.md) §§2–3. Thus the comparison has all actual lengths as positions, denoted collectively by $\Omega$. No well-ordered field maps cofinally into these positions. Otherwise form the well-ordered sum of the displayed orders with one extra point in each summand, using RC if necessary to pick presentations from an admitted relation. The sum has a length in the comparison and exceeds every displayed length. Nor can there be a transversal of the positions. Such a transversal would itself be well-ordered and give a cofinal map.

The protection hypothesis is additional, even in this application. We need it only for equality of lengths at the one code type. Below, general $r$ needs the stated hypotheses only through §6.

## 2. Strengthening protection

We may additionally require that when $r(y,x)$ and $q,p$ are respectively true outputs for $y,x$,
$$
                  p\land q\le r(y,x).
$$
Here is the construction. Write $R_G(p,x)$ for the assertion that some true $G$-output for $x$ is refined by $p$. This assertion does not require $p$ to be true. Take as new outputs $p$ at $x$ those with $R_G(p,x)$ and such that for each $y$ with $r(y,x)$ and each original true output $q$ at $y$ we have the displayed comparison. The new graph inherits protection by refinement and has the added property by the same argument.

To see totality in true outputs, fix one $x$ and an ordered field meeting each position below $x$. For each $z$ on this field choose the truth $h_z\land r(z,x)$ for some true $G$-output $h_z$ at $z$, using RC on the conjunctions. The range is well-orderable by least preimages. Take a common true refinement and conjoin a true output at $x$ and the law respecting ties in the first argument of $r$. Call this $p$. For any lower $y$ and true output $q$ there, take a $z$ as above with $y\sim z$. Then $p\land q\le h_z\land q\le(y\sim z)$, so throughout $p\land q$ the desired comparison follows by the law. This proves the claim without choosing a representative field simultaneously for all $x$.

Continue to write $G$ for a graph with both properties, $R$ for $R_G$ and $S$ for the proposition asserting both protection properties. In particular when $p$ is true and $R(p,x),R(p,y)$ hold, ties and strict comparisons of $x,y$ here persist throughout $p$.

## 3. A single relation for modal recursion

Encode $(p,x)$ by the term $\lambda q y.(p=q\land x=y)$. These labels can be decoded uniquely at each point. Use the relation
$$
              (q,y)\ L\ (p,x)
    \quad\Longleftrightarrow\quad
           q\land q\le p\land R(q,y)\land r(y,x)
$$
on encoded pairs with no other edges. The parent need not satisfy any additional test. Write $A(p,x)$ for modal accessibility of this pair for $L$, as in [modal-recursion](modal-recursion.md). In detail, $A_L(a)$ means
$$
    \Box\forall P\left[
       \Box\forall v\big(\Box\forall u(L(u,v)\to Pu)\to Pv\big)\to Pa\right].
$$
This is persistent, hereditary and progressive. Restricting edges to accessible predecessors gives a single relation admitting the modal recursion of that note.

If $q\le p$ and $q\le(y\sim x)$ then
$$
                         A(p,x)\to A(q,y).                 \tag{1}
$$
Throughout the future every predecessor of the second pair is a predecessor of the first. Its condition is true and implies $q$, which there gives the tie and hence transfers the strict comparison. Apply heredity and progressivity. This proves monotonicity when $x=y$.

**Claim.** For each actual $x$ there is a true $p$ with $A(p,x)$.

Use actual induction on $r$. Choose a field of representatives $z$ below $x$ as in §1. At each $z$ take a true condition $q$ with $A(q,z)$ by induction and intersect it with a true output at $z$. Thus we can choose by RC on propositions one true $q$ with both $A(q,z)$ and $R(q,z)$. Take a common true refinement $v$ as in §2. Both assertions hold at $v$ for all displayed representatives. Put
$$
 c=v\land S\land\forall y\left(r(y,x)\to
         \exists z(y\sim z\land R(v,z)\land A(v,z))\right).
$$
It is true. At any later point with a predecessor $(q,y)$ of $(c,x)$, $q$ is true and implies $c$. There we obtain a **then-current** witness $z$ and have $R(q,y)$. Protection there gives $q\le(y\sim z)$ by $q\le v$. Now (1) at that point yields $A(q,y)$. As this covers all later predecessors, progressivity gives $A(c,x)$.

The assertion used inside $c$ need not have the same witnesses later. In particular neither RC nor boundedWO has been put inside a box by this proof.

## 4. Persistent initial segments

Define three tests
$$
\begin{aligned}
 T(p,x)&= A(p,x)\land\Box(p\to R(p,x)),\\
 B(p,x)&= \forall y\left(r(y,x)\to\exists z(T(p,z)\land y\sim z)\right),\\
 I(p,x)&= T(p,x)\land\Box(p\to B(p,x)).
\end{aligned}
$$
The first and last persist unconditionally. All three are monotone on strengthening $p$. For $T$ use (1) and the fact that $q\le p$ persists, so any witness to $R(p,x)$ at a $q$ occurrence works for $R(q,x)$ there. This transfers witnesses for $B$ and gives the boxed step for $I$.

For any true $p$ forcing transitivity of $r$, the positions reached by $I(p,-)$ are initial. Indeed for $I(p,x)$ and $r(y,x)$, take $z$ with $T(p,z)$ and $y\sim z$. Now $r(z,x)$ holds. As $R(p,z)$ and $R(p,x)$ both hold, this comparison holds throughout $p$. At any $p$ occurrence every predecessor of $z$ is then a predecessor of $x$, so $B(p,x)$ there gives $B(p,z)$. This proves $I(p,z)$.

Each $x$ satisfies $I(p,x)$ for some true $p$. To see this, first take a well-orderable field of representatives below $x$. As in §3 we get $v$ true with $R(v,z)$ and $A(v,z)$ for every displayed $z$. Strengthen to a common true refinement $w$ of the truths $v\land R(v,z)$ as $z$ runs over the field. Then $T(w,z)$ for each of them by (1) and necessary refinement, giving $B(w,x)$. For $x$ itself choose a true $q$ with $R(q,x)$ and $A(q,x)$ by §3 and intersection with a true output. Thus $T(q\land R(q,x),x)$. Now take
$$
               p=q\land R(q,x)\land w\land B(w,x).
$$
This is true. Monotonicity of $T$ gives $T(p,x)$, and of $B$ gives $B(p,x)$ throughout $p$, as claimed.

## 5. The combined order at a possible condition

Fix a true $g$ implying necessarily the order laws, $S$, and induction on $r$. One may take the conjunction of these actual propositions. Let $c$ be any possible proposition with $c\le g$, allowing $c$ false here. Put
$$
\begin{aligned}
 D(c,x)&=\exists p\,(p\land c\le p\land I(p,x)),\\
 U_c(x)&=\lambda z.\Box(c\to x\sim z),\\
 W_c&=\{U_c(x):D(c,x)\}.
\end{aligned}
$$
Use the order $<_c$ on $W_c$ given existentially by the strict comparisons of the representing labels, and no other edges. When $c$ itself holds, $D(c,x)$ is equivalent to $I(c,x)$. Always $D(c,x)$ implies $I(c,x)$.

Equality of codes is equivalent to $c\le(x\sim y)$, by testing at $x$ for one direction and applying 4, transitivity of ties and Intensionality for the other. For any two labels in $D(c,-)$ take the conjunction $p$ of their witnessing truths. Now $I(p,-)$ holds at both by monotonicity, and $c\le p$. The two protection laws give
$$
\begin{aligned}
     x\sim y &\Longrightarrow U_c(x)=U_c(y),\\
     r(x,y)&\Longrightarrow c\le r(x,y).
\end{aligned}
$$
In the second case the codes are distinct, using possibility of $c$ and irreflexivity throughout $c$. Thus comparison on $W_c$ is well-defined and equality means precisely a current tie. The positions represented form an initial segment by §4, since we may intersect a witnessing $p$ with $g$.

The order on $W_c$ is a well-order. Linearity and transitivity follow by the comparison just proved. For induction apply induction on $r$ to $D(c,x)\to P(U_c(x))$. Each predecessor of a represented code has a representative strictly below this particular $x$, by agreement of the incoming comparisons at ties.

If $d\le c$ is possible, the graph given by
$$
                 U_c(x)\longmapsto U_d(x)
                 \qquad(D(c,x))
$$
is an isomorphism onto an initial segment by the preceding proof and inclusion $D(c,-)\subseteq D(d,-)$. These graphs compose by their definition. Their assertions here are actual. At points where both conditions hold they can instead be evaluated on the then-current fields. There the same calculation applies with $I$ in place of $D$, under the laws guaranteed by $g$. A label satisfying $I(c,x)$ here continues to satisfy it, so the displayed graph on these entries commutes with transport between such occurrences. This assertion does not say that a witness $p$ in $D(c,x)$ remains true away from $c$.

## 6. The maximum is attained

For every $i\in W_c$, choose by RC at $t$ a true $p_i$ with $c\le p_i$ and some $x$ with $I(p_i,x)$ and $U_c(x)=i$. The image is well-orderable. Take a common true refinement $q$ and put $v=(q\lor c)\land g$. Then $v$ is true and
$$
                   c\le v\le p_i\quad(i\in W_c).
$$
Thus every position represented in $W_c$ is represented in $W_v$, by §4. The canonical map $W_v\to W_c$ is onto, so writing $h(c)$ for the order type in position notation,
$$
            h(c)=\max\{h(v):v\text{ true},\ c\le v\le g\}.       \tag{2}
$$
For the empty order the argument works with $q=\top$.

For modal recursion use the edges $c\land {<_c}$, under the standing boxed laws at $c$. In general insert the tests for the two protection laws, order laws and $c\le\operatorname{Irreflexive}(r)$ at use of an edge. Every code for $x$ with $I(c,x)$ is modally accessible for these guarded edges. In fact apply modal induction at the pair $(c,x)$ to the property of a node $a$
$$
      \forall z\big(a=(c,z)\land I(c,z)\to
              A_{c\land {<_c}}(U_c(z))\big).
$$
To check progressivity at a pair $(c,z)$ satisfying the antecedent, consider any later guarded predecessor of its code. There $c$ holds and $I(c,z)$ still holds. The predecessor is represented by $y$ with $I(c,y)$ and $r(y,z)$, by the incoming-comparison argument of §5. Then $R(c,y)$ holds and $(c,y)$ is an $L$-predecessor. Apply the modal induction premise there and progressivity of accessibility at the code. This proves the property. Every guarded edge has such an accessible source at its point, which also gives modal accessibility for every other input by progressivity. For false $c$ this argument concerns *guarded* edges. It does not put the actual comparisons on $W_c$ inside the guard at the starting point.

## 7. Consequences for $\Omega$

Return to the failed equivalence at $\sigma$ and protection of ties in $\Omega$, as in §1. Every $W_c$ is a well-order of an admitted field of one fixed type. It thus represents a bounded initial segment of $\Omega$, with a length $h(c)$ given by comparison to codes on $\sigma$. Formula (2) is consequently an equality of positions in $\Omega$. The graph can be expressed using *all* codes for each resulting length. No particular code needs to be selected for the value of $h$. The field $W_c$ reaches precisely the positions strictly below $h(c)$, by initiality.

These lengths are monotone on narrowing, cofinal even on the true refinements of **each** truth below $g$, and each one has a presentation by the same term with parameters $r,G,c$. For cofinality use §4 and intersect with the prescribed truth. Take any possible $c\le g$. All current truths $p\le g$ of length strictly greater than $h(c)$ must leave out a possible part of $c$. More generally for any well-orderable collection of such possible conditions, the heights of its members have a strict bound by §1. Any true condition of at least that bounding height must leave out a possible part of every member. It need not be disjoint from them.

For example in the elementary extension of [fixed-fields](fixed-fields.md) §1(3), let $p$ refine every old truth. Then $h(p)$ strictly exceeds all old positions by elementarity and cofinality. The same conclusion holds for any possible $c\le p$. Conversely any new true $p\le g$ with height above all old positions in any elementary extension contains no old possible part, by (2) in that extension, since $h(c)$ for old $c$ is an old position. Here $r,G,g$ are old. In particular in the rational-indiscernible construction of [tight-shifts](tight-shifts.md) for the equivalence of lengths, the invariant position lies above every position of the fixed elementary submodel $B$. Otherwise its index in the well-ordered predecessor field of a bounding code in $B$ is fixed by reindexings, and would belong to $B$, giving a representative there. Every true $p\le g$ supplying this position through $I(p,-)$ contains no possible part in $B$.

## 8. Verification

The following files use the repository's logic and type audits.

* [OrderReach.lean](../lean/OrderReach.lean) proves (1) and the claim of §3, using only protection of ties, on any field with the stated predecessor representatives and induction.
* [StrongReach.lean](../lean/StrongReach.lean) proves the uniform strengthening in §2.
* [PositionReach.lean](../lean/PositionReach.lean) proves persistence, transfer to refinements, initiality and coverage in §4.
* [PositionWindow.lean](../lean/PositionWindow.lean) proves the code comparison and persistence of strict comparisons on $c$, closure under taking earlier positions, the well-order and the actual simultaneous witness in §6. Its theorem attained first obtains $q\lor c$, which can then be intersected with $g$ by initMono.
* [WindowRec.lean](../lean/WindowRec.lean) proves the guarded modal accessibility argument of §6, with the local laws explicitly included in the step relation.

The application to well-order codes, the interpretation of the order comparisons and §7 are mathematical arguments. None of this produces a single well-order covering the positions. For an impossible condition all the displayed codes coincide, so one cannot take such a condition as a common refinement here.
