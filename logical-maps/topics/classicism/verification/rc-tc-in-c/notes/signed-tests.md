# New subsets force a descending family of recurrent truths

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

We work in the earlier algebra $B$ with guard $v$, the Boolean algebra $A$ of old propositions below $v$, and a trace generic phase $N=M_U$ as in [generic-ranks](generic-ranks.md). For $p\in U$ all old nonzero propositions below $p$ recur densely on $p$, i.e. $d_p b=\Box_p\Diamond_p b$. Here $\Box_p b=\Box(p\to b)$, $\Diamond_p b=\neg\Box_p\neg b$, $F_p b=d_p\Box_p b$. Use $a\le b$ for necessary implication, also for nonold propositions.

## 1. Statement on an order

Fix an old element $z$ of the common branch $J_p$ at $p$. Use $S=C_z$ for its strict predecessor field. In $N$ its members are exactly the old members $I$ of that field. This follows from $L_p(S)$ by [generic-ranks](generic-ranks.md). The order is the same as in the trace. We have $\Box_p\mathrm{WI}_p(S)$, and the corresponding facts hold on the proper initial segments. Write $\beta$ for the trace length of $I$. We use the term **trace subset** for one admitted in the earlier trace structure of [earlier-elements](earlier-elements.md). This is a property of the set of members.

If any subset of $I$ admitted in $N$ is not a trace subset, then in $N$ there is an admitted decreasing family of true propositions below $p$ with the following properties.

* The index order is an initial segment of $I$ of nonzero limit length $\delta\le\beta$, with equality allowed. Strict drops occur cofinally.
* Each member is **old** and hence dense on $p$. Every lower bound $c$ satisfies $F_p\neg c$. Even a lower bound taken among **all** propositions of $N$ cannot be dense on $p$ or become dense at any active successor.
* The family can be taken continuous at its internal limits, including the empty prefix with value a specified $r\in U$, taking the infima below $r$. If there was a new subset represented by a member of the settled power field $\mathcal P_p(S)$ of [settled-parts](settled-parts.md), one can ensure that the family itself has a **true greatest lower bound in $N$**. That infimum is necessarily nonold.
* In the settled case the differences at successive indices are disjoint old events, cofinally often nonzero and then dense. They have a supremum in $N$, and so does the restriction to any trace subset of the indices. In particular their full supremum differs from their least upper bound calculated among old propositions below $p$.

An ordinary common true refinement of a well-ordered list is therefore weaker than what would rule out the configuration. If there are no such families without a dense lower bound, *all* current subsets of $I$ are trace subsets. If there are no such families with true infimum, at least the settled power field has only its old members.

## 2. The internal obstruction

Let $g$ be true, with $D$ a field of any type. For any predicate $P$ and any $r$, suppose
$$
 \Box_g\forall X\,\neg d_g\left(r\land
          \forall i\in D\,\big(P(i)\leftrightarrow(\rho_g X)(i)\big)\right),
 \qquad(\rho_g X)(i)=g\land d_g X(i).                         \tag{1}
$$
If $\mathrm{WI}_g(D)$ holds, every $c$ satisfying
$$
  \Box_g(c\to r),\qquad
  \forall i\in D\ \left(\Box_g(c\to P(i))\lor\Box_g(c\to\neg P(i))\right)
                                                                    \tag{2}
$$
has $F_g\neg c$. The same holds under $\mathrm{DWI}_g(D)$ and $L_g(D)$ in place of WI. The signs of the decisions need not be the current ones.

Indeed let $Q(i)$ be the disjunction of boxes in (2), so each true instance persists. We have
$$
                         F_g(\forall i\in D\,Q(i)).
$$
With WI use persistence and apply WI immediately. With DWI use it on $\Box_g Q(i)$, giving $\Box_g\forall i\in D\,F_g Q(i)$, then apply $L_g(D)$. If at any active point $d_g c$ holds, proceed to one with $\Box_g\forall i\in D\,Q(i)$, retaining $d_g c$. At that point and every later active point with $c$, for all $i\in D$ we have
$$
               P(i)\leftrightarrow(\rho_g(\lambda j.c\land P(j)))(i).
$$
Indeed a positive decision gives dense recurrence of $c\land P(i)$ by density of $c$, and a negative one precludes it. As $c$ implies $r$ at such points, the pattern in (1) is dense there, a contradiction. This gives $\Box_g\neg d_g c$, equivalent to $F_g\neg c$.

Here is also a meet calculation. Assume $\mathrm{WI}_g(D)$ and persistence of the current $D$ members between active points. For a fixed $P$ take its **signed tests**, one per current $i\in D$, using the true one of $P(i),\neg P(i)$. If $Y$ agrees with $P$ on the field now and has both signs settled throughout $g$ on each such input, put
$$
                 m=r\land \forall i\in D\ (P(i)\leftrightarrow Y(i)). \tag{3}
$$
For $r\le g$, $m$ is the meet of $r$ and the signed tests among all propositions. It bounds the tests by persistence of $D$ and decisions by $Y$. For any other lower bound $c$, each current $i\in D$ satisfies $\Box_g(c\to(P(i)\leftrightarrow Y(i)))$. Apply WI to this implication. This proves $c\le m$, since $c\le r\le g$. For true $r$, (3) is true. If (1) holds, $F_g\neg m$ follows from (2).

## 3. Detecting a new subset

Let $S$ be any old field supported on $p$ with membership persistent between $p$-points, $L_p(S)$ and old trace $I$. We assume $\mathrm{DWI}_p(S)$ at $N$ for this paragraph. For any current subset of $I=S(N)$ use an old predicate $P$ agreeing with it currently. This is possible by flattening an old name of a current predicate, with no WI needed for this step. We have the criterion
$$
\begin{split}
  P|I\text{ is a trace subset}\quad\Longleftrightarrow\quad
  &\text{for each old }r\in U,\ r\le p,\ \text{there exists }c\le r\\
  &\text{with }d_p c\text{ deciding every current }P(i)
                   \text{ throughout }c,\quad i\in I .              \tag{4}
\end{split}
$$
In the positive case $c$ can be taken old and true with all decisions the current signs, simultaneously. In the negative case one $r$ makes every simultaneous decision below it satisfy $F_p\neg c$.

For the positive case take the old regular predicate of the trace subset at $p$. It has settled values on the old inputs, and its current agreement with $P$ over $S$ is an old true proposition. Conjoin that agreement with $r$ to get $c$. This uses persistence of $S$ on the current members.

For the negative case consider the old Boolean values
$$
        a_X=p\land\forall i\in S\ (P(i)\leftrightarrow (\rho_p X)(i))
$$
for old $X$. These are elements of $A$ indexed by a trace formula. If one is true in $N$, its regular predicate displays a trace subset, since the regular predicates at $p$ and at $v$ give the same trace sets. Thus no $a_X$ is in $U$. The old conditions below some $a_X$ or incompatible with every one are trace dense. This gives $r\in U$ below $p$ with $r\land a_X=0$ for every old $X$.

Consequently (1) holds in $N$ for $g=p,D=S$. Otherwise an active occurrence with a witness to $d_p$ of that pattern would give an old witness by settlement and the persistent witness rule at $p$, contradicting the incompatibilities. In more detail the question whether such an occurrence is possible on $p$ uses a formula with only old parameters. Its truth can be tested at an active occurrence of $p$ in the original diagram. There the existential with the dense matrix persists between $p$-points and is settled, and a witness can be taken old by [generic-ranks](generic-ranks.md) §2. The nonzero Boolean value for the possibility at the generic phase would give such an occurrence in the original diagram. Now apply §2.

For every current input $i$ the conjunction of $r$ with the true sign of $P(i)$ is old and true. Their graph is admitted in $N$ using $P,r$, with the sign determined by the actual truth test. Every externally finite subfamily has old true intersection. This already gives a family of old truths with no dense lower bound. Obtaining the particular decreasing family of §1 takes an additional argument.

## 4. The first missing trace restriction

Return to §1, with $P$ the old flattening as in §3. Include as possible cuts all strict segments of $I$ and $I$ itself. Work in the trace with this well-order of indices (including the last via the original endpoint). For each cut $J$ let $S_J$ be the old strict predecessor field defining it. Call a nonzero old condition $b\le p$ bad at $J$ when
$$
          b\land\forall i\in S_J\
                \big(P(i)\leftrightarrow(\rho_p X)(i)\big)=0
                    \qquad\text{for every old }X.                    \tag{5}
$$
Read the entire conjunction on the left as the proposition compared to zero. This uses only trace tests. Badness passes to stronger conditions. By the dense-set argument of §3 the current restriction is new exactly when there is a bad $b\in U$.

Some $s\in U$ is bad at the full field. Below every nonzero $t\le s$ there is a first cut $J$ admitting *any* condition $b\le t$ bad there, by the trace well-order. Strengthen to such a $b$. This procedure specifies a trace dense set below $s$ of $b$ which are bad at some $J$ and have **no** nonzero refinement bad at any earlier cut. No uniform choice of the refinements is used. Take such an $r\in U$ with cut $J$. Then the restriction to $J$ is new, and every proper initial restriction is a trace subset. Here we used the filter property to intersect $r$ with any purported witness to prior badness in $U$.

The cut $J$ is nonempty and has no last member, since adding a single old element to a trace set gives a trace set. Write $D=S_J$, and $\delta$ for its trace length. The old segment at every current $i\in D$ passes WI as does $D$. An admitted current settled representative on the original field, if given, restricts to one on $D$ by intersection, since each member of $D$ persists there. The equation (5) gives (1) for $D,P,r$.

## 5. A sequence of old meets

For each $i\in J$ let $u_i$ be the greatest lower bound of $r$ and the signed tests strictly before $i$. This exists by (3) applied with the old regular representative of the appropriate trace subset. That representative has settled values on every current input of the smaller segment, since all of them are old. Hence $u_i$ is an old entity and is true. The graph $i\mapsto u_i$ is admitted in $N$, by the universal property of a meet and predicate abstraction. The proof does not require an admitted simultaneous assignment of the old regular representatives.

The family is decreasing and continuous at limits by the meet calculation, with $u_i=r$ at the first position. The meet at the successor of $i$ is $u_i$ conjoined with the signed test at $i$. A lower bound on the whole family bounds $r$ and all the signed tests, using that $J$ has no last element. Thus it has $F_p$ of its negation by §2. This precludes an eventually constant tail, as all the $u_i$ are dense on $p$. Strict drops are cofinal even just at successors. Otherwise at any index beyond the alleged cutoff use the least later index of a strict drop from its value, which must be a successor by continuity. The construction works on the original initial segment, without requiring a choice of a shorter cofinal sequence.

If a settled representative $Y$ exists on $D$ the infimum is $m$ of (3). This is true and has $F_p\neg m$, so it is nonold. The successive differences are
$$
                           h_i=u_i\land\neg u_{i+1}.
$$
They are disjoint and old, and dense if nonzero by old recurrence. Their supremum is $r\land\neg m$. To see leastness, for any upper bound $q$ inductively $r\land\neg q\le u_i$ for all $i$, using continuity at limits and the bound on the difference at successors. Thus $r\land\neg q\le m$. On the other hand any old upper bound $q$ forces $r\land\neg q=0$, since this is an old proposition below $m$. So $r$ is the least old upper bound.

For a trace subfamily of the differences one gets the supremum directly. The $u_i$ can now be calculated by a **single term** on $i$ using $Y$ in (3), since its restriction to every smaller segment is settled. Use the version of (3) through $i$ for the successor value, with field the predecessors and the endpoint. WI there follows from WI on its predecessors and the singleton case. Thus $h_i$ on current inputs is also given by a term. Intersect the term with the regular predicate for the subfamily, whose decisions on current arguments persist. Existentially quantify over $D$ and conjoin $p$. This is the join, by WI on $D$ applied to the implication to each proposed upper bound. The argument concerns the original terms as entities, including at later points. Without a settled representative for the whole restriction, only the graph of prefix meets has been obtained here.

## 6. Consequences for sizes and the shift

For $p$ on the homogeneous cone of [generic-ranks](generic-ranks.md) §5 let $\lambda$ be its common supremum there. If the trace power set of $\beta$ has a trace surjection onto $\lambda$, a **settled** new subset is unavoidable by [settled-parts](settled-parts.md) §6. Thus §1 yields the sequence with true infimum. The proof also works given an injection of $\lambda$ into the trace power set, since it can be inverted with a default on the rest. No trace well-ordering of the whole power set is assumed.

In the other direction, if every admitted decreasing family of true propositions dense on $p$ of the indicated lengths having a true meet has some lower bound dense on $p$, the full settled power field on $S$ consists of old elements in $N$. By §1 and [settled-parts](settled-parts.md) it is exactly the set of the old representative predicates supported on $S$ for trace subsets of $I$. In particular the size obstruction in the preceding paragraph is then impossible. This is an extra hypothesis on the current algebra.

Assume the phase is the elementary submodel of [generic-shifts](generic-shifts.md) constructed with the rational shifts. For a settled new subset restricted as in §4, let $Y$ be its supported settled representative on $D$. Consider a positive shift. Write $j$ for transport to old elements and $j^*$ for the elementary map on $N$ induced by shifting old names. Then
$$
          j[J]\ \text{is strictly bounded in }\ (jD)(N).           \tag{6}
$$
Here $J=D(N)$ and $jD=j^*D$. To prove this, $Y$ is nonold, since under WI a trace subset has a unique settled supported representative and any old settled representative defines a trace subset. For the latter assertion use the old trace of $d_pY$ on earlier arguments. By (5) in [generic-shifts](generic-shifts.md), $j^*Y$ is nonold. But $jY$ is old. Both are settled parts of $jD$ at $jp$. For $jY$ use persistence of the settled part by WI, and the fact that $jp$ is true. The transport acts on the ambient fibre $M$, and the resulting assertions on parameters in $N$ transfer by elementarity. For $j^*Y$ use elementarity directly. By injectivity on coextensions they differ at a current input of $jD$.

For every $i\in J$, the restriction of $Y$ through $i$ is old by §4 and uniqueness of the settled representative on that smaller field. Use restriction by the old predicate of the closed segment, supported on $p$. Since $j$ agrees with $j^*$ on the resulting entity, and both preserve terms, the two transported predicates agree through $j(i)$. Any witness to their difference therefore strictly bounds $j[J]$. This argument allows $J$ to be externally ill-founded. It is a restriction on the specific initial segment producing the new subset, which can be much smaller than the whole stable branch used in the bounded jumps construction.

In fact **(6) also holds without a settled representative**. In $N$ let $G$ be the graph $i\mapsto u_i$ of §5, and take the shift by $d>0$. By elementarity $j^*G$ is decreasing on $(jD)(N)$ and no common lower bound recurs densely on $jp$. But $j^*G$ has value $j^*(u_i)=j(u_i)$ at $j(i)$, since each $u_i$ is old. For $s=-d$ the old master $c_s$ is below all these values by (1) of [generic-shifts](generic-shifts.md), since they are true and lie in $B^{<s}$. Also $c_s\le jp$ and $d_{jp}c_s$ by old recurrence. The master is in $N$. If $j[J]$ were cofinal this would contradict the conclusion about common lower bounds. This proof gives the bound by taking any index where the shifted value does not lie above the master.

## 7. Scope

[SignCover.lean](../lean/SignCover.lean) checks the decisions, recurrence calculation, and both versions of the obstruction in §2. [SignMeet.lean](../lean/SignMeet.lean) checks the meet formula, the bound on all signs, and the eventual failure of the meet. The trace, genericity, induction on current orders and shift applications here are mathematical arguments. The least cut in §4 uses a trace dense set. Checking mere dense recurrence of the current output of a variable old name would not justify identifying it as old. The occurrence might recur only outside the old condition excluding the old outputs. The use of $r$ in (1) and (5) is essential to the argument. There is no general exclusion yet of the sequence in §1 in C.
