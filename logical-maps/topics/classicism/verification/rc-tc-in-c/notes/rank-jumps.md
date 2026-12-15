# What must change at a jump in the natural numbers

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

We use [exact-ranks](exact-ranks.md) and [finite-range](finite-range.md). All terminology referring to an arrow has its action-model meaning. Keep a true guard $g$, the persistent natural field $S$ with the properties of those notes, and the following assumption at the starting point.
$$
      \text{For every }P,\quad \{g\land P(i):i\in S\}
                      \text{ is internally finite}.                 \tag{1}
$$
In particular (1) follows if every current subset has a presentation settling its current bits throughout $g$, $\mathrm{Reps}(S)$ fails, and TC holds at $t$. The first two assumptions here are special to the problem about subsets of natural positions. Condition (1) concerns predicates as terms. It says nothing directly about the images of current graph enumerations.

Let $h$ be an arrow to an active point at which some natural $j$ strictly bounds the images of **all** original naturals. Call this a jump. Assume failure of Vicinity at the target. There is no Barcan assumption at any type.

## 1. Result

For every original proposition $b\le g$ true after $h$, and every positive natural $m$ of the target, there is an admitted list $Y_i$ for $0\le i<m$ at the target, of pairwise disjoint nonzero propositions below $hb$. Every nonempty internally specified union of entries lies **outside the whole transport image of the original proposition sort**. In fact the symmetric difference between any two different subunions is outside this image. This concerns even internally finite families with nonstandardly many entries. In external terms the quotient of the target Boolean group by the image subgroup contains the group of all admitted subsets of the target cut $[0,m)$, under symmetric difference.

The same construction can avoid any prescribed additional internally finite list of elements as possible nonempty subunions. It does not claim that the group quotient is an internal object, or that the image subgroup is an ideal.

Such a jump exists if $\mathrm{WI}_g(S)$ fails and there is no Vicinity throughout $g$. Take a violating test and an active occurrence with a counterexample $j$. Apply WI on the strict cut of the successor of each original $i$, to the given test. The counterexample must be strictly above its image. More strongly, in the application of (1) above, let $r$ conjoin $g$, the settling presentations assertion, and failure of $\mathrm{Reps}(S)$. For **any** possible $p\le r$, even false, first reach $p$. At that point $\mathrm{WI}_p(S)$ fails, since the presentations there also work under the smaller guard and WI would give representatives as in [exact-ranks](exact-ranks.md) §5. Reach a $p$ counterexample there. The composite is a jump from the initial point to an occurrence of $p$. This uses no transfer of WI or non-WI to predicates of new arguments. Use no Vicinity throughout $g$ if applying §1 to that composite.

## 2. A bound which survives every arrow

For the guard $b$, define $F^b_n$ and $A^b_n(x)$ as in [exact-ranks](exact-ranks.md) §§1–2. The computation does not need $b$ true here. The values are computed on the $g$ number system, and every original value persists as that value throughout $g$. When $b$ is active, $A^b_n$ tests at least $n$ changes under $b$, and $E^b_n=A^b_n\land\neg A^b_{n+1}$ tests exactly $n$.

For each original proposition $x$, the sequence of entities
$$
                             b\land A^b_n(x)
$$
has finite range by (1) and the computation with a persistent graph, just as in [finite-range](finite-range.md). It decreases by descent of the iterates. Thus for some original $d$,
$$
                    \Box_b (A^b_d(x)\leftrightarrow A^b_{d+1}(x)).    \tag{2}
$$
Here and in this equation one can use the actual computed predicates as parameters. At a $b$ occurrence, transported $F^b_d$ has the correct value on new as well as original arguments.

Write
$$
       J_x(P)=(\neg x\land\Diamond_b(x\land P))
                         \lor(x\land\Diamond_b(\neg x\land P)).
$$
The successor test $A^b_{n+1}(x)$ is equivalent to $J_x(A^b_n(x))$. For example when $x$ is false, the required true occurrence of $x$ has $A^b_n(x)$ exactly when $F_n^b(\neg x)$ holds there. Use $\neg\neg x=x$ as an entity in the reverse sign. One may pass a boxed equivalence of arguments through $J_x$ at every $b$ occurrence. Thus (2) implies the same boxed equation at the next index. At **any** later active $b$ occurrence, induct there from the transported $d$ by this successor rule. The boxed equivalence holds for every index at or above that bound, including new indices. In particular no exact value at or above the bound is possible there for the transported $x$.

This is an upper bound on exact finite values. A proposition can keep passing every finite change test. [RunCount.lean](../lean/RunCount.lean) verifies the successor formula, propagation of the plateau and exclusion of an exact value on it.

## 3. Reading a binary word on the change ranks

At the target put $u=hb$. Take any target natural $L$, and use exact attainment to obtain $x$ with $E_L^u(x)$. At every $u$ occurrence there is a unique exact rank $k\le L$ of $x$. Indeed $A_{L+1}^u(x)$ remains false throughout $u$, by the no-rise calculation of [exact-ranks](exact-ranks.md) §2, which excludes even this lower-bound test. Look for the first failed test, using the true start. From rank $k$ every smaller exact rank is reachable. No further active occurrence has greater rank.

Let $W$ be a binary word on the labels $0,\ldots,L$, with its bits preserved on this cut between $u$ points. Use a finite predicate of its one-positions, available by finite restriction. Negative decisions on current labels persist by WI of the finite list and persistent distinction. Calculations on the entire cut persist by WI of the strict cut of the successor of $L$, including any calculation of a finite prefix count. Specifically a count starts at zero and adds one at each successive change of bit. Induct on the present cut with assertion of a persistent value, applying the successor and bit laws at each step. WI transfers the resulting equations to every index of that cut later. Alternatively use a finite list of index and value pairs for the calculation.

Put
$$
           Z_W = u\land \exists k\in S\
                        (k\le L\land E_k^u(x)\land W(k)).
$$
At any $u$ occurrence where $x$ has rank $k$, $Z_W$ has exact change rank the number of bit changes in $W$ from index zero through $k$. Here is a proof valid also for nonstandard lengths. At any such occurrence with count $a$, a later opposite bit implies a strictly lower count by the finite arithmetic of the prefixes. Conversely if $a>0$, go to the last earlier index with an opposite bit. Such an index exists by the count equation and finite maximality. Its count is exactly $a-1$, and the exact rank of $x$ there can be reached by the drop result. Induct on $n$ at the target with the assertion throughout $u$ that $A^u_n(Z_W)$ holds iff the count there is at least $n$. The start is immediate and the two facts just proved give the successor step by $J_{Z_W}$. At the target use the count of the full word for $n$ and then its successor. This avoids an external unrolling of a path of nonstandard length.

## 4. The disjoint family

Choose $l\ge j$, positive at the target, and use $L=2lm$. For each $i<m$ use a word with ones exactly at
$$
                         2li+2s+1,\qquad s<l.
$$
Each word has both endpoints zero. Different words have disjoint one-positions. Use their $Z_W$ as the entries $Y_i$. The assignment can be defined by the arithmetic test on the indices directly. For any admitted subset $B$ of $[0,m)$ use the finite predicate of its members as above. The word for the union pulses in exactly the blocks chosen by $B$. It has $2l\,|B|$ changes, since every selected odd position is separated from every other by a zero. Its proposition is the Boolean union of the corresponding entries as entities. This follows either by the bit rule at every active point, or by finite induction on $B$ using disjunction and the equality of the word formulas on adjoining a block. The empty word gives bottom and the pointwise symmetric difference of two block words is the word for the symmetric difference of their index sets.

For $B\ne\varnothing$ this gives an exact rank at least $j$ under $u$. It is impossible for any $hx$ by §2 with $b$, since $hd<j$ for every starting natural $d$. The same argument on symmetric differences proves §1. A prescribed extra finite list at the target has only finitely many exact ranks at that point by finite image and uniqueness, ignoring members with no exact rank. Take $l$ also above these finitely many values.

## 5. If every original proposition has a finite bound on changes

Now replace (1) by the following condition, sufficient on its own.
$$
                   \forall x\ \exists n\in S\quad \neg A_n^g(x).
                                                                    \tag{3}
$$
This asks for an internal bound on changes themselves. It holds, for example, with a genuine finite alternation bound on each proposition. One can use the ordinary finite unrollings of the tests in that case. For any original $x$ take a failed test and then its successor. By the both-signs argument, the failed successor test remains failed at active occurrences. At a later occurrence $A_n^g(x)$ would give both $F_n^g(x)$ and $F_n^g(\neg x)$ there, hence both already here since $n$ is a successor, a contradiction.

For **any true $u\le hg$ at the target**, even a new guard, this bound on $hx$ remains a bound for changes under $u$. At the target induct with the assertion throughout $u$ that each test $A_i^u(hx)$ implies $A_i^{hg}(hx)$. Use inclusion of the possible occurrences and the formula for $J$ at each step. Thus the construction of §4 applies with this $u$. In particular no such true restriction of the target algebra is entirely obtainable by restricting the old propositions. In this last assertion, if $Y=u\land hx$ then changes of $Y$ throughout $u$ are the same as changes of $hx$, again by induction on the numerical tests.

Consequently the target Boolean algebra cannot be generated by the image together with any **externally finite** set of target elements. Otherwise let $u$ be the conjunction of $hg$ and the true signs of all the extra generators. On $u$ any Boolean combination of image elements with these generators agrees necessarily with a Boolean combination of image elements alone. This contradicts the last paragraph. The reference to external finiteness here ensures both a true common restriction and membership of each resulting Boolean combination in the image. We have not asserted closure of an external image under arbitrary internally finite operations at the target.

As usual the action consequences in this note are mathematical deductions using commutation with terms and necessary implication at arrows. These restrictions do not rule out a target with sufficiently many new proposition entities. They do not establish (3) from (1).
