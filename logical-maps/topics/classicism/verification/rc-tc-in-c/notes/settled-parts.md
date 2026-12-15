# Power fields decided on their current inputs

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

The internal criterion here uses C only. All applications to the power sets in the earlier structure are conditional on an unboxed separation. For the external arguments use the setting of [moving-boundary](moving-boundary.md) and [deciding-fields](deciding-fields.md).

## 1. The criterion

Use $\Box_g P=\Box(g\to P)$ and $\Diamond_g P=\neg\Box_g\neg P$. For any field $D$ define a field of predicates on its argument sort,
$$
 \mathcal P_g(D)(X)\quad\Longleftrightarrow\quad
 \Box\forall i(Xi\to g\land Di)
   \ \land\ \forall i\in D\,(\Box_g Xi\lor\Box_g\neg Xi).
$$
Only the **current** elements of $D$ are considered in the second clause. Say $\mathrm{WI}_g(D)$ holds at the point when every $P$ with $\Box_g P(i)$ at each current $i\in D$ satisfies $\Box_g\forall i\in D\,P(i)$.

When $g$ is true and each current $D$-member stays in $D$ throughout $g$, the following are equivalent.

1. $\mathrm{WI}_g(D)$.
2. Two members of $\mathcal P_g(D)$ agreeing on the current $D$ are identical.
3. The only member agreeing with $D$ on all its current arguments is $\lambda i.\,g\land D(i)$.

Under 1, agreement on current arguments is necessary agreement there through $g$ by decision. Apply 1 to agreement itself. The support clause gives necessary coextension on the entire type, hence identity by Intensionality. For 2 to 3 the full restriction is a member. For 3 to 1 take $P$ as in the definition of WI. The member $g\land D(i)\land P(i)$ agrees with the full restriction, proving the desired necessity.

Under 1 each member $X$ of the power field persists there throughout $g$. Apply WI to the decision test, which continues to hold on a given input once it holds. Any two distinct members stay distinct throughout $g$, by a current argument of disagreement at which both signs were settled. Again one need not assume absence of new elements at later points.

## 2. A proxy for possible members

Assume $\Box_g\mathrm{WI}_g(D)$, $g$ true and current membership in $D$ persistent on $g$. Say the point is directed on $g$ when $\Diamond_g\Box_g b\to\Box_g\Diamond_g b$ for every proposition $b$. Under this additional assumption the term
$$
 \widehat X(i)=g\land D(i)\land
          \Diamond_g(\mathcal P_g(D)(X)\land X(i))
$$
is a current member of $\mathcal P_g(D)$ for **every** $X$. In fact, for an original $i\in D$ an occurrence of the conjunction inside the possibility makes that conjunction persistent at $g$-points, by §1 and the positive membership decision. Thus its possibility, if true, persists by directedness. Its impossibility always persists. This proves both decisions using persistence of $D(i)$.

Also
$$
              \Box_g(\mathcal P_g(D)(X)\to X=\widehat X).
$$
Indeed wherever $X$ is a member, it stays one. At that point and each later active point on each current $D$-argument, $X(i)$ is equivalent to the possibility in the definition by the decision test. Off the field or guard both predicates vanish. This identity proof itself does not need directedness.

As a consequence, the Barcan rule at the **predicate** sort, relative to $g$, implies $\mathrm{WI}_g(\mathcal P_g(D))$ under the assumptions of this section. Suppose $Y$ holds throughout $g$ of each current power-field member. For any $X$ use $\Box_g Y(\widehat X)$ and the identity to obtain $\Box_g(\mathcal P_g(D)(X)\to Y(X))$. Use that Barcan rule. One can omit Barcan for this inference about an individual transported $X$. If directedness and Barcan are assumed at all active points and $D$ has the two base properties throughout, the power field has both properties throughout too.

## 3. Atomic evaluations

Take a nonzero old atom $p$ of the algebra of truths below $v$, and the principal phase $N$ there. All Boolean values and names here are those of [truth-tests](truth-tests.md). For any old formula on old parameters, current truth in $N$ is equivalent to necessary truth throughout $p$ in the original $M$, since truth at the principal ultrafilter means the value is above the atom. Such truths also hold throughout $p$ from $N$. This does not apply to old names used as **their current output entities**.

Take an old field $S$ supported on $p$ whose members persist on $p$ and with $L_p(S)$. It is the old join of the guarded singletons of its old trace $D$, and $S(N)=D$ exactly by [generic-ranks](generic-ranks.md). In these paragraphs subsets in the trace are represented by their unique old regular predicates. If $T\subseteq D$ is such a trace subset put
$$
                         S_T(i)= S(i)\land T^*(i),
$$
where $T^*$ is its regular representative. This is old. It belongs to $\mathcal P_p(S)$ in $N$, since each current $S$-input is old, with a settled membership test for $T^*$. Conversely, **every current subset** of $S$ in $N$ has trace extension, by testing the old flattening of its name against the atom as in [deciding-fields](deciding-fields.md) §3. In particular every such subset has at least one power-field representative. This much uses no WI hypothesis on $S$.

We have the equivalence
$$
 \mathrm{WI}_p(S)\text{ in }N\quad\Longleftrightarrow\quad
 \mathcal P_p(S)(N)\subseteq B .                                  \tag{1}
$$
In the forward direction §1 shows that the representatives just given exhaust the field. In the reverse direction take two current members agreeing on $S$. They are old by hypothesis and their whole current extensions agree by support. This is an old formula on old parameters so coextension holds throughout $p$. Off $p$ both are empty by the support clause in $N$. Hence the members are identical, and §1 applies again.

In the forward case the graph $T\mapsto S_T$ on trace subsets of $D$ is a trace bijection onto an **exactly admitted field of old elements**. The operation on representatives is a term, and distinctness follows on old arguments. The same atom calculation ensures that $\Box_p\mathrm{WI}_p(S)$ holds in $M$. At every $p$-point the power field represents every admitted current subset of $S$ exactly once. Indeed this last statement with the quantifiers over all predicates is itself a formula with only old parameters and holds in $N$.

When WI fails, the power field has a new predicate $Y$ coextensive with $S$ in $N$, given by the argument for 3 implying 1. It cannot be old by the reverse-direction calculation in (1). There are already new representatives for **every** trace subset $T$ of $D$. Take the symmetric difference of $S_T$ with $S\setminus Y$ as predicates on $p$. It agrees currently with $S_T$ and has the same decisions on all current members, yet differs as an entity since $S\setminus Y$ is possible on some argument. An old predicate with this same extension would be identical to $S_T$.

## 4. Consequences for the two trace cardinals at an atom

Use the trace initial ordinals $\mu_p\le\kappa_p$ from [shared-cardinal](shared-cardinal.md). They are the lengths of the old common branch $J_p^0$ and the old $G_p$ order $I_p$ respectively. The first is regular. Recall that $I_p$ contains every member of $J_p^0$ as the corresponding element of an initial segment. These are internal orders in the extensional trace structure.

**Power bound.** For every trace ordinal $\beta<\mu_p$ the entire trace power set of $\beta$ is trace well-orderable and
$$
                          2^\beta<\kappa_p.                         \tag{2}
$$
Use an old member of $J_p^0$ at position $\beta$. Its strict predecessor predicate $S$ has $L_p$ and WI throughout $p$, with membership persistent between $p$-points. It has exactly the proper segment as extension in $N$. Apply (1) to obtain the exactly admitted copy of the trace power set. This copy is well-orderable in the trace by [deciding-fields](deciding-fields.md) §3, using the atom and choice on the actual power field, and the old join exists on $p$ by [generic-ranks](generic-ranks.md) §4. Trace-cardinal.md then bounds its size strictly by $\kappa_p$. This proves (2), with no well-ordering assumption on the whole truth algebra or the other trace sorts.

Consequently if $\mu_p=\kappa_p>\omega$, this common ordinal is an uncountable regular strong limit in the trace, with all these power sets well-orderable there. The assertion extends to trace sets in place of $\beta$ by trace bijections. Even if $\mu_p<\kappa_p$, the power bound applies below $\mu_p$.

In terms of the ideal for singleton joins on $p$, the well-orderable trace fields admitting an old representation as in (1) with an all-old power field have size strictly below $\mu_p$, and every such size occurs. Indeed use (1), the transfer of the resulting WI to the entire guard and the small-field bound of [shared-cardinal](shared-cardinal.md). Conversely use the proper predecessor fields. For $\mu_p<\kappa_p$ the initial segment $J_p^0$ itself has an old join $S$ given by the cut at the first old $G_p$ position outside $J_p^0$. Every current subset of this $S$ has a trace extension, but the last paragraph of §3 applies to **all** those extensions. Existence of an old coextension of each new predicate thus does not supply uniqueness among the decided parts.

## 5. Directedness at an atomic moving boundary

Under the hypotheses of [moving-boundary](moving-boundary.md) with an atomic $p$, the nonzero old restriction $r\le p$ in that proof must equal $p$. Suppose directedness holds throughout $p$. Then the trace contains a **nonprincipal normal ultrafilter on $\mu_p$** for its admitted families. Indeed (4)–(5) of that note define, in the trace, a Boolean homomorphism on the subsets of $J_p^0$ into the interval below the atom, whose only two elements are $0,p$. Take the inverse image of $p$. All bounded sets have value zero and normality is the regressive test of (5). The closure under intersections indexed by ordinals below $\mu_p$ follows by the diagonal-union proof there.

Here the strong limit conclusion for $\mu_p$ itself also holds. If there were a trace injection from $\mu_p$ to the trace power set of $\beta<\mu_p$, take for each coordinate the measure-one side of its bit test. This is an admitted family by trace comprehension and uniqueness of the measure-one side. The intersection belongs to the ultrafilter and has at most one member, a contradiction. Apply (2) for well-orderability of the power set. In particular any failure of this stronger bound on a directed atomic guard with $\mu_p<\kappa_p$ forces $W_p(N)$ to be just its old common part. The first new position would exist otherwise by exact admission of $J_p^0$ at the atom. This last conclusion does not presume that the no-new case itself is impossible.

## 6. Without an atom

Keep a trace-generic $U$, $p\in U$, $S$ a proper cut at an old common position, with old trace $D$. Its actual extension is exactly $D$ and $\Box_p\mathrm{WI}_p(S)$ holds in $N$. The old predicates $S_T$ for trace subsets still belong to the power field, and are still uniquely specified there by their extensions. Suppose **every** extension realized on $D$ by this power field in $N$ is a trace subset. Then this power field is exactly the trace family $\{S_T:T\subseteq D\}$ by §1. If a trace well-ordered subfamily of these $T$'s is given, the corresponding old $S_T$'s alone are exactly admitted by restricting the power field using a regular predicate for that subfamily. By [generic-ranks](generic-ranks.md) the guarded singletons of that subfamily have a join on some member of $U$, and its size is strictly below $\lambda$ on the homogeneous cone of that note. More generally no trace map from this whole trace family onto $\lambda$ is possible, by the [trace-cardinal](trace-cardinal.md) bound on images of a field with a singleton join, using the regular codes of positions. Thus a trace family of at least that well-ordered size entails that the power field includes a predicate whose extension on $D$ is a new subset. No generic distribution assumption is implicit here. The bound with $\kappa_p$ in (2) used that the guard supplied by the generic is the atom itself.

## 7. Checks

[SettledParts.lean](../lean/SettledParts.lean) verifies the criterion of §1, persistence of power-field membership and persistence of distinction. [PowerProxy.lean](../lean/PowerProxy.lean) verifies the term, its membership under directedness, exact recovery on later members, and the Barcan application in §2. The applications to earlier elements and the two cardinal bounds are mathematical arguments. The extra directedness, atom or Barcan hypotheses have only been used where specified.
