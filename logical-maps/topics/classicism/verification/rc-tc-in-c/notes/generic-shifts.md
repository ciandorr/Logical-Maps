# Generic evaluation inside a shift diagram

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

Work conditionally on a separation of unboxed RC from TC. This note uses the countable construction in [homogeneous-diagram](homogeneous-diagram.md) §§1–7 with the bounded jumps of [shared-cardinal](shared-cardinal.md) §8. It does not assume the other refinements using internally finite covers. The first-order compactness construction and its application to the trace structure are external arguments.

## 1. Result

We can arrange that the **actual truth ultrafilter** $U$ on the old Boolean algebra $A$ below $v$ meets every trace dense set of nonzero conditions. Thus the generic quotient of [truth-tests](truth-tests.md) and [generic-ranks](generic-ranks.md) can be the actual elementary hull $N\prec M$ of the earlier algebra $B$ under the selectors. All the positive rational shifts of the earlier algebra are available at the same time. In addition there are master conditions $c_s$ indexed by the rationals $s\le0$ that are true in $M$ and satisfy
$$
       c_s\le v,\qquad d_v c_s,\qquad
       s<t\ \Longrightarrow\ c_t\le c_s,\qquad
       a\in B^{<s}_t,\ M\models a\ \Longrightarrow\ c_s\le a.      \tag{1}
$$
Use $p\le b$ for $\Box(p\to b)$ and $d_v=\Box_v\Diamond_v$. Here $B^{<s}$ is the union of the images in the last fibre of the earlier fibres with indices strictly below $s$, and the subscript $t$ on $B^{<s}_t$ denotes the proposition type. In particular $B^{<0}=B$. The $c_s$ with $s<0$ are old, the last $c_0$ is in $M$. The elements $c_s$ for $s<0$ are cofinal in $U$ toward stronger conditions. A condition deciding truth on $B$ need not decide it on $N$. Section 5 exhibits a necessary distinction.

## 2. A step for a dense requirement

At a $v$-point put
$$
\begin{aligned}
 L(b)&=(b\le v)\land d_v b,\\
 H_D(c,r)&=L(r)\land r\le c\land\Box_v D(r),\\
 S_D(c)&=\exists r\,H_D(c,r),\\
 F(D)&=\exists b\,(L(b)\land\Box_v\neg S_D(b)).
\end{aligned}
$$
Here $D$ is a predicate on propositions and $L$ in this section is solely the test for a condition. Each witness to $F(D)$ persists between active points, as does each witness to $S_D(c)$.

Given a current $L(c)$, either $F(D)$ holds and persists, or there is a further active point with an $r$ satisfying $H_D(c,r)$. Otherwise $c$ itself witnesses $F(D)$. In the second case use $r$ as the new commitment. All future active points have a further active point with this commitment true. Strengthening it further maintains the necessary implications to all previous commitments. [GenericStep.lean](../lean/GenericStep.lean) checks these step facts in C.

At the end of the construction, for old $D$ defining a dense set in the trace by the test $\Box_v D(b)$, $F(D)$ is impossible. Otherwise the old persistent-witness rule gives an old $b$ with $L(b)$ and $\Box_v\neg S_D(b)$. This is a nonzero element of $A$. Choose by density an old $r$ with $0<r\le b$ and $\Box_v D(r)$. Old recurrence gives $L(r)$, a contradiction. For every trace dense set we can use as $D$ its regular representative, since its values on old arguments are settled.

## 3. Construction of the path

Start with a countable action diagram for the given separation, using finitely many selector assertions including the needed ones for the jumps and failure of Vicinity. As in [homogeneous-diagram](homogeneous-diagram.md), the other types are handled by compactness. A path records sampled active points, with arbitrary extra movements between them. Maintain a single commitment initially $v$. It satisfies $L$ at every subsequent active point, including at times when it is false there. At each sample demand that it be true by taking a final active step to achieve that. Record it as a marked element of the sample. Dovetail the following requirements over the elements of every earlier sampled fibre. Each round handles only finitely many.

* For each earlier proposition $a$ arrange $\Box_v\neg a\lor d_v a$ by a further active step if needed. This is the old rule.
* For each earlier predicate $D$ on propositions do the step in §2. The negative result persists. In the positive case the new commitment, and all its subsequent strengthenings, imply the chosen $r$.
* For each earlier proposition $a$ strengthen the commitment to decide $a$. There is a later active point with either $d_v(c\land a)$ or $d_v(c\land\neg a)$. Indeed if the first fails go to an active point with $\Box_v\neg(c\land a)$. As $d_v c$ persists, $d_v(c\land\neg a)$ holds there. Replace $c$ by the chosen conjunctive refinement.
* The additional steps in the homogeneous diagram, in particular the jump above the preceding $W_v$ and loss of a chosen nonrecurrent truth, can still be taken. They require arbitrary movements in the active cone. All prior commitments stay live, and previous bounds and permanent losses persist. On finishing a jump we can pass to a point satisfying the final commitment and retain the jump witness.

For clarity, the $L$ requirement on a condition includes unconditional support by $v$ and the order between commitments is unconditional necessary implication. Both properties persist at every later point. The observations on the path are made only at the samples, after the relevant finite preparations.

## 4. Thinning, then taking the hull

Use order indiscernibles on $\mathbb Q$ in the Skolemized path language with the commitment marks and the previous data. Add these schemes for any Skolem term denoting an element at a distinguished index $i$ using indices at most $i$. Write $D$ or $a$ for that term, suppressing transport. For $i<j$ require the following.

1. At $j$ the marked $c_j$ decides $a$, so $c_j\le a$ or $c_j\le\neg a$. Keep the earlier dichotomy on the transport of $a$.
2. At $j$ either $F(D)$ holds or there is a proposition $r$ in that fibre with $L(r)$, $\Box_v D(r)$ and $c_j\le r$.

These formulas only need $i<j$. The path already satisfies the support, recurrence, truth and nesting of the marked commitments and the bounds on images. For every fixed earlier tuple of arguments both numbered requirements hold for every sufficiently late $j$ on the original path. For the second one transport the actual chosen $r$ to $j$. The dovetail covered every element of each sampled fibre, so this assertion is valid regardless of how the external Skolem functions were chosen. In each finite compactness argument thin the sequence by Ramsey for the finitely many required formulas and argument patterns. On a homogeneous infinite subsequence fix the earlier arguments and let the last one go sufficiently far out. Thus each homogeneous truth value is the required one.

Use the fibre $M$ at $0$ in the hull of the nonpositive indiscernibles, and $B$ as in [homogeneous-diagram](homogeneous-diagram.md). Truth of the $c_j$ after transport to $0$ follows by nesting and truth of $c_0$. The decision scheme gives (1) because any old input from before $s$ is represented in some earlier fibre by a term using only indices through its date. For $s=0$ this is exactly the representation used in the common-kernel argument. For $s<0$ the earlier fibres in $B^{<s}$ here always refer to their own hulls through their date.

For each old regular dense-set code choose its representation at $i<0$ and take $i<j<0$. At $j$, $F(D)$ is impossible since it would persist to $0$ and contradict §2. The existential in requirement 2 therefore gives an $r$ in the fibre in the Skolem hull through $j$, by elementarity of that hull. Its transport to $0$ is old and has $\Box_v D(r)$. It belongs to $U$ by the bound $c_j\le r$. This proves genericity. Notice the need for a witness at the intermediate index. Existence at the final point alone would not imply that the condition was old.

## 5. Two meanings of the shifts

Identify $M_U$ with the elementary hull $N$ of old inputs in $M$ using current outputs of old names. A name is an old predicate necessarily singleton on $v$ and empty off $v$. Write $Z^U$ for its unique output. The Boolean values for formulas with named inputs are the old elements calculated in [truth-tests](truth-tests.md). On $B$ every positive rational shift $j_d$ preserves and reflects current truth of propositions, including contingent ones. Indeed represent any old proposition before $0$, use indiscernibility to evaluate the same transported parameter at the later index $d$ in place of $0$, then translate. Thus
$$
                 j_d^*(Z^U)=(j_d Z)^U
$$
is a well-defined elementary embedding $N\to N$. Apply the old truth observation to the formula's Boolean value, which is given by a term on names. On old arguments $j_d^*$ agrees with $j_d$ by using the constant name. On the other hand the **actual transport** $j_d:N\to B$ sends every such output into the earlier algebra. It respects typed term operations, but can destroy current truths.

These two maps necessarily differ. The predicate $P(a)=a\land\neg d_v a$ has a witness in $N$ by the failure of Vicinity and elementarity. No old proposition is such a witness. For any $a$ satisfying this test, $j_d^*(a)$ still satisfies it. The actual $j_d(a)$ is old and cannot. Also no $c$ satisfying $d_v c$ can have $c\le a$, so $c_0$ cannot settle all true propositions in $N$.

There is a precise positive statement for the master. At every active successor where $c_0$ holds, reevaluation of the transported old names gives an elementary embedding of $N$ into the structure there. This follows directly from (1) on the Boolean value of each formula or its negation. It is essential to use the new current output of the transported predicate. No equality to the transported original output is inferred.

## 6. Limits

All generic conclusions on exact fields apply to $N$. Even when a predicate from $B$ has only old members in $N$, its extension in $M$ can contain extra members. Elementarity compares formulas with parameters in $N$ and does not include the external condition of being old. In particular the bounded-jump element of $M$ in [shared-cardinal](shared-cardinal.md) §8 cannot be assumed to belong to $N$.


## 7. Canonical codes for the proper elementary images

For $s<0$ let $d=-s$, $B_{<s}=j_d[B]$ and $N_s=j_d^*[N]$. The first set agrees with $B^{<s}$ in (1), by translating indices. We have
$$
                           N_s\cap B=B_{<s}.                         \tag{5}
$$
In fact everything in $N_s$ has a name from $B_{<s}$. Suppose the current value of such a name $X$ is old. Represent $X$ at an index $i<s$. If the value itself is represented at an index below $s$ we are done. Otherwise a finite tuple defining it at or after $s$ and before $0$ can be moved by an increasing reindexing fixing $0$ and the indices for $X$, to use only indices strictly below $s$. There is room between the last fixed earlier index and $s$ for all the moved arguments. This is an automorphism on the last fibre and preserves the unique value of $X$, so the new representation works.

For $x\in N_s$ use a name $X$ from $B_{<s}$ to put
$$
                      \pi_s(x)=\lambda z.\,c_s\land X(z).
$$
This is an old object. It is independent of the choice of $X$, since the Boolean value of equality of two such names with the same current output is true and belongs to $B_{<s}$. Apply (1) and Intensionality. Conversely its present unique output recovers $x$. Likewise if $Y$ is a predicate in $N_s$ with earlier name $Z$, put
$$
             \gamma_s(Y)=\lambda z.\,c_s\land\exists P\,(Z(P)\land P(z)).
$$
Two such codes are identical exactly for current coextension. For the forward implication evaluate at $c_s$, true here. For the reverse use (1) on the Boolean value of coextension on the names. The value uses quantification over the full ambient type. Elementarity ensures the same test in $N_s,N,M$ on these parameters.

One also has the following equivalences inside this external comparison:
$$
\begin{aligned}
 x\in B_{<s} &\ \longleftrightarrow\ M\models L_{c_s}(\pi_s(x)),\\
 Y(N_s)\subseteq B_{<s} &\ \longleftrightarrow\
                         M\models L_{c_s}(\gamma_s(Y)).
\end{aligned}                                                       \tag{6}
$$
For the first, a value in $B_{<s}$ permits a constant name. The second follows from the master test of [master-test](master-test.md) and shifting as follows, and the same argument works with singleton names for the first. Present $Y$ as $j_d^*(Y_0)$, with $Y_0$ given by a name in $B$. If $Y_0(N)\subseteq B$ then $L_{c_0}$ holds on the old flattening. This is a boxed test, so $j_d$ carries it to the corresponding truth in $M$ at $c_s$. Restriction to support $c_s$ does not change the test. If $Y_0(N)$ contains a nonold element then (5) and injectivity give a nonold element of $Y(N_s)$. The field $\gamma_s(Y)$ is old and contains this element in $N$. Therefore $L_{c_s}$ on that field is impossible by the first equivalence of (2) in [master-test](master-test.md), as $c_s\in U$.

These maps describe a restriction on all the proper images simultaneously. Their formula using an earlier name of an element is not an internal function on that element in $N$. In particular taking an arbitrary current name for $x$ would generally lose the independence proved for the earlier names.
