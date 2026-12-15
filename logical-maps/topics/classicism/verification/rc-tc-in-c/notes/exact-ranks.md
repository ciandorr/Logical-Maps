# Exact ranks, events and a Boolean quotient

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

Use the notation of [alternation](alternation.md). Sections 1–2 need no Barcan or choice assumption. The transfer to a problem on proposition entities in §5 is conditional. Section 6 gives another use at fields that can become finite.

## 1. Attaining an exact internal length

Write $a\le b$ for $\Box(a\to b)$ and $\Diamond_g b$ for $\Diamond(g\land b)$. Fix $g$ true at a point with no Vicinity. For $F$ a function from propositions to propositions put
$$
 (LF)(x)=\Diamond_g(x\land F(\neg x)),\quad
 F_0=\lambda x.\top,\qquad F_{n+1}=L F_n.
$$
Use the actual entity recursion of [alternation](alternation.md). An equivalent way to state results for all its outputs is to quantify over the inductive family consisting of the start and closed under $L$. Its definition is by intersection of all admitted inductive predicates. Each generated $F$ necessarily remains generated. Prove this by induction with test $\Box\mathrm{Generated}(F)$, using the necessary start and step laws. By [alternation](alternation.md) $LF$ is below $F$ on every argument under necessary implication.

**Exact rank lemma.** For every generated $F$ there is an $x$ with
$$
                  \neg x,\qquad F(x),\qquad \neg(LF)(x).
$$

Call $v$ open here if $v$ is true, $v\le g$ and $g\land\Diamond v\le v$. Once $v$ is lost at an active point there is no return. At any such $v$ there exists another open $w$ for which
$$
                   w\le v,\qquad w\le\Diamond(v\land\neg w).
$$
Indeed pick true $q$ with $\Diamond(v\land\neg\Diamond q)$ by failure of Vicinity. Use
$$
             w=v\land\Diamond q\land\Diamond(v\land\neg\Diamond q).
$$
The last two conjuncts satisfy the openness implication by 4. The event inside the last possibility excludes $w$.

For every generated $F$ obtain open $v$ and $y$ such that **for every** $x$ satisfying $\Box(\neg v\to(x\leftrightarrow y))$,
$$
       v\le F(x),\qquad g\land\neg v\le\neg(x\land F(\neg x)).        \tag{1}
$$
At zero use $g$ for $v$ with any $y$. For the successor choose the above $w$, with new template $v\lor\neg y$. If $x$ agrees with this off $w$, then $\neg x$ agrees with $y$ off $v$. Apply (1) to $\neg x$. We have $v\le F(\neg x)$ and $v\land\neg w\le x$, giving $w\le (LF)(x)$. For the second half,
$$
                   g\land\neg x\land F(\neg\neg x)\le w.
$$
Indeed off $w$ the falsehood of $x$ would imply $\neg v$ by the new template, contrary to the second part of (1) for $\neg x$. Thus $(LF)(\neg x)\le\Diamond w$, which on $g$ implies $w$. This proves the second requirement at $w$. Finally use $x=\neg v\land y$ in (1). The first part gives $F(x)$ now. The second excludes any active occurrence of $x\land F(\neg x)$ since $x\le\neg v$.

This proof does not apply a locality principle to a nonstandardly long computation. The freedom to change the input anywhere in the remaining region is carried in the induction hypothesis.

## 2. Counting changes

Use an internal natural number field $S$ whose zero and successor are preserved between active points, with persistent membership and strict order and with $\mathrm{WI}_g$ on its strict cuts. For example use the persistent natural branch of [natural-cuts](natural-cuts.md) in a separation. Any use at other points presupposes these conditions there. For clarity, we use the graph $n\mapsto F_n$ at each point. Each value on a present $n$ persists as that value throughout $g$. Induct now on $n$ with assertion that there exists a value with that boxed computation equation. At zero the term is fixed. At a successor apply $L$ to the preceding witness and use the necessary recursion rule and persistence of the label successor. This proof is compatible with new natural labels appearing at later points. Order comparisons between old and new natural labels there are available within the Peano order there.

For $x$ a proposition write
$$
 \begin{aligned}
 A_n(x)&=(\neg x\land F_n(x))\lor(x\land F_n(\neg x)),\\
 E_n(x)&=A_n(x)\land\neg A_{n+1}(x).
 \end{aligned}
$$
Here $n$ is the number of changes, so the initial value of $x$ determines the first required sign. The letter $E$ in this note is unrelated to the failed equivalence of other notes. The following facts apply at active points.

* The $A_n$ decrease with $n$ by the previous descent lemma and ordinary induction. Thus $E_n(x)$ holds at most at one index for any $x$. Every present $n$ is reached by some $x$ if there is no Vicinity, by §1.
* If $E_{n+1}(x)$ holds, then $\Diamond_g E_n(x)$, in fact with sign reversed at the witnessing point. For instance if $x$ is false, $\Diamond_g(x\land F_n(\neg x))$ holds but $\Diamond_g(x\land F_{n+1}(\neg x))$ fails. At that first sign change one has $E_n(x)$. Use $\neg x$ for the other case, with $\neg\neg x=x$ as an entity by Modalized Fregeanism.
* Thus if $i<j$ and $E_j(x)$ then $\Diamond_g E_i(x)$. To check this for internal indices, induct on $j$ with assertion **boxed under $g$** that for all $i<j$ in the natural field and all $x$ this implication holds. Zero is vacuous. For the successor first take the one drop, retaining all relevant earlier comparisons and the indices. If the desired index is the predecessor we are done. Otherwise use the induction hypothesis at the new active point and transitivity. The induction uses the formula with the quantifiers inside the box. No assumption that every later index has an original preimage is needed.
* If $E_i(x)$ holds, then throughout $g$ no $E_j(x)$ holds with $i<j$. Indeed $A_{i+1}(x)$ at a later active point would imply **both** $F_{i+1}(x)$ and $F_{i+1}(\neg x)$ there. When $x$ is true there, $F_{i+1}(\neg x)$ is given and $F_{i+2}(x)$ follows by reflexivity, so use descent. The other case reverses signs. Since the two results are possibilities on the transported parameters, both hold already at the original point by transitivity. This contradicts $E_i(x)$. For larger $j$ use descent at the later point.

In particular the changes cannot jump back up to a higher value after attaining an exact value. Nothing here says that every $x$ attains an exact value.

## 3. Relative Barcan and new numbers

Assume $g$ true and $\Box_g\neg\mathrm{Vicinity}$, with the number conditions above. Write
$$
 \mathrm{BF}_t(g)=\forall P^{tt}
          ((\forall x^t\Box_g P(x))\to\Box_g\forall x^t P(x)).
$$
Then
$$
 \mathrm{BF}_t(g)\land\neg\mathrm{WI}_g(S)
       \ \Longrightarrow\
             \exists x^t\ \forall i\in S\ \Diamond_g E_i(x).           \tag{2}
$$
In $\mathrm{WI}_g(S)$ the same scheme restricts both quantifiers on arguments to $S$, the last one inside the box. This is a formula about tests, with no assumed actual surjectivity on arrows.

Suppose no $x$ as in (2) exists. For each original $x$ there is a present $i$ with $\Box_g\neg E_i(x)$. By the drop result, throughout $g$ every label $j$ with $E_j(x)$ satisfies $j\le i$ in the number order. Let $P$ be any test that holds throughout $g$ on each present number. Apply WI to the strict cut of the successor of $i$. This gives
$$
                    \Box_g\forall j\in S\ (E_j(x)\to P(j)).
$$
Apply $\mathrm{BF}_t(g)$ on $x$. At every active point each $j$ is reached by some $x$ by §1. Thus $\Box_g\forall j\in S\,P(j)$ as required. The bounding index could be chosen separately in the proof for each $x$. No uniformization is used.

For a witnessing $x$ in (2) let $c=g\land\exists i\in S\,E_i(x)$. This event is **false here** since any exact value here would exclude a higher one by §2. For each present $i$, put $e_i=g\land E_i(x)$. These are disjoint nonzero propositions below $c$. From each occurrence of a higher one every earlier one is possible, and the lower excludes the higher permanently. This is a family given by one term on the inputs $i$, using a single parameter $x$ in addition to the structural data. The facts about exact values also apply to new indices at active points. In particular, bounding the alternation of each $x$ by some current internal finite length forces $\mathrm{WI}_g(S)$ under the other assumptions.

## 4. A congruence on propositions

Here take any persistent field $S$ with a test $E(i)$ giving events $e_i=g\land E(i)$. Assume each event for a present index is nonzero and
$$
              \Box_g\forall i,j\in S\ (E(i)\land E(j)\to i=j).
$$
Use the following further hypothesis, called represented in [EntryGuards.lean](../lean/EntryGuards.lean).
$$
 \forall X\,\exists P\
    [\ \forall i\in S\ (X(i)\leftrightarrow P(i))
        \ \land\ \forall i\in S\ (\Box_g P(i)\lor\Box_g\neg P(i))\ ].    \tag{3}
$$
The quantifiers over $X,P$ are over predicate entities on the raw type of $S$. Let $\mathrm{Reps}(S)$ assert the existence of a field of such predicates with exactly one member for every subset in current extension on $S$.

Form the equivalence on $t$
$$
               z\sim y\quad\longleftrightarrow\quad
                             \forall i\in S\ e_i\le(z\leftrightarrow y).
                                                                    \tag{4}
$$
This is Boolean equality modulo the ideal $J$ of elements disjoint from every present $e_i$, by pointwise Boolean laws under a box. Write $B$ for the subalgebra of $z$ that are constant on each present $e_i$, i.e. $e_i\le z$ or $e_i\le\neg z$. This contains $J$. Define terms
$$
         R_z(i)=(e_i\le z),\qquad
         Z_P =g\land\exists i\in S\ (E(i)\land P(i)).
$$
The term for $R_z$ uses $E(i)$ and $g$ with the label variable $i$. For each current $i\in S$ we have $e_i\le(Z_P\leftrightarrow P(i))$ by persistence of membership and uniqueness of the label throughout $g$. Consequently for $P$ from (3), $Z_P\in B$ and $R_{Z_P}$ agrees with $X$ on $S$, using nonzeroness. For $z,y\in B$ agreement of $R_z,R_y$ on $S$ is precisely (4). This follows by considering each constant sign separately. Thus $B/J$ realizes the algebra of all admitted subsets of $S$ in current extension, with no assumption of a quotient type.

A transversal of (4) gives $\mathrm{Reps}(S)$. Restrict it to $B$, which is saturated, and take the image of the restriction by the actual entity-valued term $z\mapsto R_z$. The preceding calculation gives coverage and uniqueness. In fact only a transversal within $B$ is needed. Conversely $\mathrm{Reps}(S)$ with the RC instance choosing a proposition code $z\in B$ for each representative yields this latter transversal. No analogous converse about the entirety of $t$ is needed.

Let $c=g\land\exists i\in S\,E(i)$. The same proof works entirely in $t\!\upharpoonright c=\{z:z\le c\}$ with $B$ restricted by $c$, since $Z_P\le c$. A representative outside this interval can also be masked with $c$. If $\mathrm{Reps}(S)$ fails, the present $e_i$ cannot have a least upper bound $b$ in $t$. Otherwise $b$ would be disjoint from each $j\in J$ since $b\land\neg j$ is an upper bound. Then masking by $b$ would give unique representatives of (4). More locally for any one admitted subset of $S$ for which the corresponding subfamily has a join, that join represents exactly its required bits. The missing join of the whole family explains why the displayed existential for $c$ cannot be assumed to compute this join.

## 5. Conclusion for failure of representatives of natural subsets

Suppose all assumptions of §3 on the natural branch and (3) hold with $\mathrm{BF}_t(g)$. If $\mathrm{Reps}(S)$ fails, then $\mathrm{WI}_g(S)$ fails. In fact with WI take all predicates necessarily supported on $g\land S$ deciding every current bit on $S$. Masking witnesses of (3) gives coverage. Agreement here gives necessary agreement on present members and WI makes this universal throughout $g$. Thus equality follows by Intensionality.

Apply (2) and §4 to this $S$. We have a failure of TC **on $t$ itself** for the particular congruence (4), already on a subalgebra of a false principal interval, with the stated coding by exact changes. This works below every true refinement of $g$. Relative Barcan passes to a stronger guard by applying the original assertion to a conditional test. WI of each proper segment narrows in the same manner. The graph of $F_n$ is recomputed with the new guard. Membership in $S$ and all the other needed persistence properties continue under restriction. The representation hypothesis (3) only gets weaker.

In the setting of [possible-strings](possible-strings.md) with $S$ the natural branch, this gives an additional reduction when $\mathrm{BF}_t(g)$ and failure of Vicinity throughout are assumed. The passage to (4) itself needs no directedness and no Barcan at the raw number label or predicate type.

## 6. Fields that can become finite

Here is a separate variant. It uses a possible event $c\le g$, even if false here, and $\Box_c\neg\mathrm{Vicinity}$. Assume $\mathrm{BF}_t(g)$, $g$ true and the natural system available throughout $c$ with the persistence laws of §2. This system may be unrelated to the following field $A$.

Let $A$ be a field with membership and distinctions persistent throughout $g$. Suppose at each $c$ occurrence it is internally finite and linearly ordered by a given relation, and it stays so with its enumeration by the finite initial segment of the numbers preserved at subsequent $c$ occurrences. Concretely it suffices that comparisons on $A$ persist between those occurrences and $\mathrm{WI}_c(A)$ holds at each of them. Indeed the finite enumeration there can be carried by a finite list of pairs. To see this use finite induction on the domain length, adjoining each next pair as an equality predicate. The entries stay distinct on both sides and stay in the right order. WI on the number cut and on $A$ ensures coverage of both at later $c$ occurrences. For each old member the assertion of being hit by the carried list persists, so WI applies on both sides. No extra pairs can appear apart from this finite construction, by finite induction with the boxed assertion that the constructed list is an increasing bijection between its two lists of entries. Equivalently the finite predicate of pairs has WI by FinHist, and persistent distinctions and order comparisons preserve the finite graph properties. Thus the numerical index of each member at a $c$ point persists between $c$ points.

**Claim.** There is a term $i\mapsto e_i$ with an additional proposition parameter such that the $e_i$ for present $i\in A$ are pairwise disjoint nonzero propositions below $c$. If $A$ also has $\mathrm{WI}_g(A)$ now, the entire field $\mathcal P_g(A)$ of predicates necessarily supported on $g\land A$ that decide each current $A$ bit under $g$ has an injection by a term into $t\!\upharpoonright c$.

Use §2 with guard $c$. At a $c$ occurrence of length $m$ take a proposition $x$ with exact change rank $m$. For
$$
       U(i,x) = c\land A(i)\land
            \exists n\in S\ (\text{the index of }i\text{ in }A\text{ is }n
                                        \ \land\ E_n^c(x)),
$$
we have $\forall i\in A\ \Diamond_g U(i,x)$ there by the drop result and preservation of each index. Hence
$$
        \Diamond_g\exists x^t
          \big(c\land\forall i\in A\ \Diamond_g U(i,x)\big).
$$
By relative Barcan there is an original $x$ making the matrix possible. For each present $i\in A$ its membership persists, so $\Diamond_g U(i,x)$ holds here by 4. The term $e_i=g\land U(i,x)$ works, with disjointness by distinctness, injectivity of the numerical indexing and uniqueness of exact rank at every $c$ occurrence. For the second assertion use $Z_P$ of §4 for $E(i)=U(i,x)$. It recovers all the current bits of each such $P$, which determine it as an entity by WI. The image lies below $c$. This is also a Boolean embedding relative to the image of the full field predicate. The Boolean identities follow by uniqueness of the active index at every occurrence.

For example in [possible-strings](possible-strings.md) take an absent possible natural $m$, $A=A_m$ and $c=g\land S(m)$. This $c$ is false here. Throughout $c$ the interval is the strict cut of $m$. We get a single coding of the strings $T=\mathcal P_g(A_m)$ by propositions supported on the entry event of $m$, provided $\mathrm{BF}_t(g)$ and no Vicinity throughout $c$. For any possible smaller part of that event we can redo the construction inside it. In particular on $T$ the equivalence of agreement on the present naturals is just (4) on the image, with (4) using only the indices currently present as naturals. This follows by the bit calculation, whether or not those natural subsets have representatives. If there is no transversal on $T$, there is none on this field of propositions, since the coding is an injection with a graph inverse on its range.

We can likewise apply the claim to $T$ with its lexicographic order since it has persistent membership and comparisons, WI throughout $g$, and is finite throughout $c$. Iteration through any fixed finite number of further power fields is available with the additional relative Barcan instances ensuring WI there by PowerProxy.power. For detail, from a linearly ordered persistent WI field finite on $c$, use first differences to order its settled power field. For a disagreeing pair a difference persists to a finite occurrence, where a least difference exists. Pull back that least bit by WI as in [possible-strings](possible-strings.md) §4. Earlier agreement and the difference persist, again by WI. The power field at a finite occurrence is finite by finite restriction, uniqueness of settled presentations, and finite powers of lists. Its membership persists by WI of the earlier field. Directedness and relative Barcan on the predicate sort give the next WI. Thus the iteration needs those additional assumptions. Only the single $\mathrm{BF}_t(g)$ is used in the claim given the indicated field properties.

## 7. Checks and limits

[ExactRank.lean](../lean/ExactRank.lean) checks §1 and [ChangeRank.lean](../lean/ChangeRank.lean) checks the sign, one-drop, attainment, persistence of generation and no-rise calculations. [RankEvents.lean](../lean/RankEvents.lean) checks the general argument for (2) and current falsehood. [RankCodes.lean](../lean/RankCodes.lean) checks the congruence, coding and selection implication and the combined abstract transfer. [FiniteSignals.lean](../lean/FiniteSignals.lean) checks the Barcan argument, disjointness, recovery, injection and support in §6. The organization of the number system, the use of internal induction for arbitrary drops, exhaustion of the power field at a finite occurrence and the structural applications are mathematical arguments here. No inference of $\mathrm{BF}_t$ from RC is known. We have also not established that an arbitrary failure of TC implies failure on the subsets of natural positions. Most importantly, a reduction to a congruence on $t$ is not yet a transversal for it.


## 8. Every smaller event, including the false ones

There is a strengthening of §5 when the relative Barcan assumption holds throughout $g$. Let $r$ be the conjunction of $g$, (3) for $S,g$, and $\neg\mathrm{Reps}(S)$. It is true here. Keep the persistent number conditions and failure of Vicinity throughout $g$.

**Congruences.** For **every nonzero proposition $p\le r$**, the algebra under $p$ contains a subalgebra with the congruence failure of §4. Equivalently one can use (4) on the entire interval using the events specified below. All the choices and failed transversals in this conclusion concern the source structure.

At a $p$ occurrence use the number field there, with guard $p$. The $g$-conditions restrict to it. At the occurrence, (3) for $g$ holds, hence also (3) for $p$, and $\mathrm{Reps}(S)$ fails. Thus WI for this field fails there under $p$, by §5. Relative Barcan at propositions holds there under $p$ by restriction. Apply §3 there and let $U(i,x)=p\land E_i^p(x)$, extending by false if $i$ is outside the field. Thus at the source
$$
       \Diamond_g\exists x^t\left(p\land\forall i\in S\,\Diamond_g U(i,x)\right).
$$
Use the argument of §6 to obtain a single original parameter witnessing the inner possibilities on every current $i$. This gives events for §4 supported on $p$. In particular the conclusion does not need $p$ true at the source. The argument so far needs no directedness.

**Antichains.** Add the assumptions of [possible-strings](possible-strings.md) for the natural branch, including directedness and the two further Barcan assumptions throughout $g$. Then below **every** such $p$ there is an admitted field of disjoint nonzero propositions with an equivalence on the field having no transversal. The field is linearly orderable but not well-orderable. It even admits a graph into the predicates on number labels whose values represent every current subset of $S$ up to agreement on $S$.

Indeed let $D$ be the canonical field of possible positions there. At a $p$ occurrence the argument just given yields failure of $\mathrm{WI}_p(S)$. The criterion (2) of [possible-strings](possible-strings.md) at that point yields a position in $D$ absent there that can enter at a further $p$ occurrence. In particular
$$
      \Diamond_g\exists m\in D\ (p\land\neg S(m)\land\Diamond_g(p\land S(m))).
$$
By $\mathrm{WI}_g(D)$ some present $m\in D$ can satisfy this matrix. Persistence of membership in $S$ shows that $m$ is absent here. Transitivity makes $c=p\land S(m)$ possible from here. This is a false event regardless of the initial truth value of $p$.

Take $T=\mathcal P_g(A_m)$ as in §6. Its current members are strings, and by (3) every admitted subset of $S$ is represented by a string. For that assertion apply the operator $\Diamond_g\Box_g$ on the bits of a witness of (3) and mask with $g\land A_m$. The operator gives settled truth values by directedness and preserves both already settled signs, proving coverage. Now apply the **first** assertion of §6 to $T$ itself with this $c$. This gives $f(X)=e_X$, distinct disjoint nonzero propositions under $c$ for $X\in T$. The admitted range with its graph back to $T$ has all the claimed properties. In detail, use lexicographic comparison of the strings for its linear order and agreement of strings on $S$ for its equivalence. A transversal would pull back to one representative string for each present subset of $S$, contradicting $\neg\mathrm{Reps}(S)$. A well-order would give such a transversal by least members. It is also impossible to enumerate this antichain by $S$, since composing such an enumeration with the graph back to strings would list representatives of all subsets of $S$ and contradict the usual diagonal test.

Consequently even one nonzero principal part of this interval on which **all admitted antichains** are well-orderable rules out the indicated failure. This concerns current admissibility of well-orders, not external chain conditions alone. [LocalRank.lean](../lean/LocalRank.lean) checks the use of WI on the possible positions, the congruence implication at a possible event and the obstruction to an invariant section on the range. The finite indexing and order calculations are as in §6 and [possible-strings](possible-strings.md).
