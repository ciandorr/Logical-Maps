# The first new position and elementary initial segments

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

This continues [restricting-common](restricting-common.md) §6 and [master-test](master-test.md) §4. It does not assume the absence of a wide family of truths. All claims concern the unboxed all-types versions in C. The trace, old-parameter semantics and generic construction are from [earlier-elements](earlier-elements.md), [truth-tests](truth-tests.md) and [generic-ranks](generic-ranks.md). The new internal modal steps are separated below from the model theory.

## 1. Statement

Work with the trace structure on the earlier algebra $B$. Write $v$ for its original guard and $A$ for the Boolean algebra of old propositions below $v$. For a nonzero $p\in A$ use the forest order at $p$, its stable branch $W_p$, its common branch $J_p$ and the trace field $J_p^0$ of old common positions. This is a trace well-order of infinite regular initial length $\mu_p$ by [shared-cardinal](shared-cardinal.md). A position's strict predecessor predicate will be written $C_i$. Use a trace-generic phase $N=M_U$ with $p\in U$, and let $I=J_p^0$.

Suppose $J_p(N)$ has a first member $x$ outside $I$. Then

1. $\mu_p$ is uncountable **in the trace structure**.
2. There is an old $r\in U$, $r\le p$, and an old predicate $D$ whose extension at $N$ is exactly $I$. It is supported on $r$ and persistent between $r$-points. At every $r$-point of the cone from $N$ where the transported $x$ belongs to $D$, the strict cut of $x$ is a proper **elementary initial segment** of the order on $D$ with all trace relations on $I$ lifted. There are such points after every $r$-point. Elementarity refers to each ordinary first-order formula in that relational language, with arguments ranging over the cut. No quantification over all external subsets is intended.
3. There is a nontrivial normal ideal on the subsets of $I$ in the trace, defined with trace parameters by a test on old term values. A more informative version gives a map into $A$ with a pressing-down law for Boolean values. See §5. Normal ideals on uncountable regular ordinals in themselves give no contradiction.
4. With directedness relative to $r$ throughout $r$ as in [directed-cuts](directed-cuts.md), the Boolean map is a Boolean homomorphism to the interval below $r$. At a generic source one gets a normal ultrafilter relative to trace sets and trace regressive maps. It is external to the trace and its completeness is limited accordingly.

There is also a direct construction of a countable target at which $x$ has **exactly** the old elements below it in $D$, with no additional elements below it. In this construction the starting and target structures are first-order models of C connected by a transport. This is §6. The target need not be a trace-generic phase.

The same argument applies if the first new position is specified in $W_p(N)$. In fact a first new $W_p$ position then belongs to $J_p$, using the old join on a narrower guard as in §2.

## 2. Background data

Write $\Box_c P=\Box(c\to P)$ and $\Diamond_c P=\neg\Box_c\neg P$. Use $d_cP=\Box_c\Diamond_cP$, $F_cP=d_c\Box_cP$. A field $S$ has $\mathrm{WI}_c$ when, for every admitted $P$ at the point,
$$
  (\forall i\in S\ \Box_c P(i))\ \to\
             \Box_c\forall i\in S\ P(i).
$$
The condition $L_c(S)$ is defined in [shared-cardinal](shared-cardinal.md) §1, and $\mathrm{WI}_c$ need not follow from it.

For completeness here is how to obtain the data from the generic phase. Assume only a first element $x$ of $W_p(N)$ above the old common part $I$. The latter is initial by exactness of the strict predecessor sets of its members in $N$. Hence $C_x$ in $N$ has exactly $I$ as extension. Apply [generic-ranks](generic-ranks.md) §4 to that predicate. On some old $r\in U$ below $p$ the singletons of $I$ guarded by $r$ have a join $D$ under necessary inclusion **among old predicates**. This join is supported on $r$, and membership persists between $r$-points. Its members at $N$ are exactly $I$ by genericity. By the old join characterization $L_r(D)$ holds. These old facts are valid in $N$, using the Boolean semantics on old constants.

In $N$ we have $\mathrm{WI}_p(C_x)$ from $W_p(x)$, hence $\mathrm{WI}_r(C_x)$ by restriction. Since $C_x$ and $D$ have the same members there, $\Box_r(C_x\subseteq D)$ follows by this WI test applied to $r\to D$ or directly by persistence on $r$. It follows that $L_r(C_x)$ holds. As $r$ is dense on $p$ by old recurrence and $\Box_p\mathrm{WI}_p(C_x)$ holds, [restricting-common](restricting-common.md) §1 gives $L_p(C_x)$, as claimed. Thus $x\in J_p(N)$.

Let $X$ be an old name with current output $x$. As in [master-test](master-test.md) §4 shrink $r$ inside $U$ so that whenever $r$ holds, the output of $X$ belongs to $J_p$ with strict predecessor field currently coextensive with $D$. One can use $r\land D$ for the new predicate when shrinking. It is still the old join at the new guard. Also require on $r$ that every particular argument permanently ceases to be the output on a dense set of further $r$-points, in symbols $\Box_r\forall i\, F_r\neg X(i)$. This uses that the initial output was new, with the generic avoidance conclusion of [master-test](master-test.md) §§2,4. In particular for **any** current output $z$ of $X$ at an $r$-point, we have
$$
 \Box_r(C_z\subseteq D),\qquad F_rD(z).                           \tag{1}
$$
Indeed the inclusion uses WI as above, and once the output changes it must be strictly later. The earlier tag remains on the same branch, cannot lie above the new output by the inclusion, and therefore belongs to $D$ then. This is the calculation of [SlidingRank.lean](../lean/SlidingRank.lean).

We will use old join leastness also **before** the generic quotient. In the original $M$, a statement throughout $r$ about each old $a\in I$ given by one formula $\phi(a)$ with old parameters gives
$$
                      \Box_r\forall a\in D\,\phi(a).               \tag{2}
$$
Use $\phi$ as an old upper bound of the singletons. One may apply this successively to tuples. Every old $a\in I$ belongs to $D$ throughout $r$. Every old truth value below $v$ obtained by a term is evaluated in the old algebra $A$. In particular (2), as a boxed assertion on old parameters, still holds in $N$. All facts from the old argument transferred this way concern **old formulas with the same parameters**, including after a formula has been quantified. One cannot extend (2) freely to tests with the new $x$ as a parameter.


## 3. Transfer of the diagram and the initial segment

On $I$ use the order and an arbitrary collection of trace relations of finite arities. Use their old regular representatives on $D$ and the original forest comparison for the order. For each first-order formula $\phi$ in this language let $\phi^D$ denote the translation by restriction to $D$. For any tuple of old arguments from $I$, the truth value in the trace structure gives the corresponding necessary value of $\phi^D$ throughout $r$. For atoms this is settlement of old comparisons, identities and regular membership. Boolean operations preserve the assertion. For an existential with witnesses use an old witness. In the negative case use (2) on the quantified argument after applying the induction hypothesis to the matrix. This proves the assertion for all formulas. A constant for an element of $I$ can always be handled as an extra argument.

In particular $D$ is a linear order throughout $r$ and the lifted predicates agree with trace definitions there. Membership in $J_p$ and comparison imply the original strict order on the branch. The initiality of $D$ in $W_p$ also follows from its description as the cut of the current $X$ output. The order on $D$ is an internal well-order there for all admitted tests by restriction.

Now work from $N$, with $x$ fixed as an **entity**. At any $r$-point $C_x\subseteq D$. For any formula $\psi$ consider the witness demand
$$
 \forall\bar a\in C_x\,
 \left( \exists b\in D\ \psi^D(\bar a,b)
      \ \to\ \exists b\in C_x\ \psi^D(\bar a,b) \right).           \tag{3}
$$
On each original tuple from $C_x$ the implication holds throughout $r$. If the antecedent holds in the old structure, use the specific old witness just as above. It stays in $C_x$ by persistence. If the antecedent fails, it continues to fail. Apply $\mathrm{WI}_r(C_x)$ once per argument, using the implication with the other remaining arguments quantified in $C_x$ in the test at each step. Thus (3) holds at **all** $r$-points for arbitrary tuples of members there. The ordinary Tarski–Vaught test gives elementarity, since (3) holds for every fixed formula. The case of no parameters is covered by the old argument alone. Each $C_x$ remains nonempty. At an $r$-point where $D(x)$, the subfield is the proper initial part of $D$ below $x$.

This also explains why the same proof does not turn an arbitrary old singleton join into a field satisfying WI at the current point of $N$. The second, tuple-wise application in (3) has the **new parameter $x$**, so one uses WI from $W_p$ exactly there.

## 4. No countable moving boundary

If $\mu_p=\omega$ then in the trace $I$ is nonempty, has no last member, and every nonleast member has an immediate predecessor. The three properties hold on $D$ throughout $r$ by §3. Throughout $r$ the field $C_x$ is nonempty and has no last member, either by (3) or by transferring the witnesses of a strictly larger element with WI directly. By (1) go to an $r$-point where $D(x)$. This contradicts the rule about immediate predecessors applied to $x$. As $\mu_p$ is infinite initial, $\mu_p>\omega$ in the trace.

In the notation of [restricting-common](restricting-common.md) §§5–6 assume $p$ lies below a condition on which the two suprema $\eta,\lambda$ have been minimized. Suppose
$$
                            \mu_p=\omega<\lambda .
$$
Then $W_p(N)=J_p(N)=I$. Indeed the old initial part is admitted by the size criterion of that note. Thus any nonempty complement in $W_p(N)$ would have a first member. There is a stronger conclusion for all phases of this cone. In the original model let $\operatorname{Nat}_p$ denote exactly the members of $W_p$ with a finite predecessor predicate in the sense of [natural-cuts](natural-cuts.md) §1. It is an initial part closed under successor. Its old part has order type $\omega$ of the trace by the same finite argument, applied at $p$. These numbers are in the common branch since finite predicates pass $L_p$. They therefore exhaust $I$. For every trace generic on this cone containing $p$, the entire $W_p$ consists of those old positions, so $W_p=\operatorname{Nat}_p$ there in extension. If the assertion about extensions failed anywhere on $p$ in the original $M$, its failure on $p$ would be a nonzero old Boolean condition. Take a trace generic containing it, a contradiction. Thus $W_p$ and the natural part agree throughout $p$.

In this last case $L_p(W_p)$ holds already in $M$. To see it, the natural part of $W_p$ is old and its current membership is always persistent between $p$-points. Failure of $L_p(W_p)$ would supply some generic evaluation with a nonold member by [dense-uniformity](dense-uniformity.md) §6, since that argument works with $p$ in place of $v$. Consequently $W_p=J_p$ throughout $p$ and its endpoint belongs to $G_p$. In particular $\omega=\mu_p<\kappa_p$. The stronger test $\Box_p\mathrm{WI}_p(W_p)$ is impossible because it would put this endpoint in $W_p$.

## 5. A trace ideal from a moving boundary

Use $X,D,r$ from §2. For each trace subset $S$ of $I$ let $S^*$ be its regular representative and put
$$
 b(S)=r\land\exists z\,(X(z)\land\Diamond_r(D(z)\land S^*(z))).    \tag{4}
$$
Here $b(S)$ is an old **proposition entity** in $A$. The outer existential, the diamond and application are the original term operations, so the operation from the regular representatives in (4) is available in the trace. The inner use of $z$ concerns the transported earlier entity. At an occurrence of $r$, by uniqueness only the current $X$ output contributes to the outer existential.

By (1), $b(I)=r$. The empty set has value zero. Finite unions give disjunctions since (2) lifts the union identities on $D$. Every bounded subset has value zero. Indeed a bound $a$ in $I$ belongs to $D$ throughout $r$, hence at each $r$-point $a$ lies below the then current output $z$, and the comparison persists. At a later $r$-point with $D(z)$, $z$ cannot belong to that bounded set by the lifted bound. Thus the zero sets form a proper ideal containing all bounded sets.

For a trace relation $F$ on $I$ such that each $z\in S$ admits an $i<z$ with $F(z,i)$ let
$$
                S_i=\{z\in S:i<z\ \land\ F(z,i)\}.
$$
Then the following supremum exists even without completeness of $A$,
$$
                            b(S)=\bigvee_{i\in I} b(S_i).          \tag{5}
$$
The forward inequality is the point. Suppose $u$ is a nonzero old part of $b(S)$ disjoint from every $b(S_i)$. At a point with $u$ take the current output $z$. At some further $r$-point $z$ has entered $D$ and belongs to $S^*$. By the lifted regressive assertion there is some $i$ in $C_z$ with $F^*(z,i)$. Apply $\mathrm{WI}_r(C_z)$ back at the $u$-point to the negation of the desired future test. This yields some **then present** $i$ in $C_z$ with
$$
             \Diamond_r(D(z)\land S^*(z)\land i<z\land F^*(z,i)).
$$
This $i$ belongs to $D$ at the $u$-point by current coextension, so we have an instance of the old formula
$$
 u\land D(i)\land\exists z\,(X(z)\land
     \Diamond_r(D(z)\land S^*(z)\land i<z\land F^*(z,i))).
$$
Its possible instantiation gives a possible instance on an **old** $i$ by (2) applied to the negated test. This old instance contradicts disjointness from $b(S_i)$, by transfer of the defining identity for that particular $i$. Conversely every summand is below $b(S)$ by inclusion, proving (5).

In particular the ideal is normal, closed under diagonal unions of admitted sequences of its members. For the diagonal union take $F(z,i)$ to mean membership of $z$ in the $i$-th set. Closure under unions of length a proper initial segment follows by discarding a bounded initial segment before taking the diagonal union. The ideal contains the nonstationary ideal for trace clubs. Indeed for a closed unbounded trace set $T$, at an occurrence of $r$ with earlier output $z$ now in $D$, the strict predecessors of $z$ meet $T^*$ cofinally. One can justify this without supposing the point was generic. For each current $i<z$ at the source there is a $j$ in the current $D$ above $i$ in $T^*$ by the lifted unboundedness. Membership in $T^*$ on $D$ and the comparison persist by (2) applied to the persistence laws. Both $i,j$ were in $C_z$ and persist there. Apply $\mathrm{WI}_r(C_z)$ to this assertion for the individual $i$'s. Now use the lifted closedness condition on $D$ and nonemptiness of $C_z$ there. This proves $b(I\setminus T)=0$.

Suppose in addition $\Diamond_r\Box_r a\to\Box_r\Diamond_r a$ holds on $r$ for all propositions. The two events $D(z)\land S^*(z)$ and $D(z)\land (I\setminus S)^*(z)$ are persistent between $r$-points, by the same lifted persistence. If both possible at the source they would be possible together by directedness. Thus $b$ preserves complements relative to $r$, and is a Boolean homomorphism. The trace-generic inverse image of $U$ is an ultrafilter on the trace subsets. For every trace regressive map on a set in that ultrafilter, a fibre belongs to it. Indeed the dense family below $b(S)$ meeting the summands in (5) is admitted in the trace. This conclusion concerns trace functions, and does not make the ultrafilter itself an admitted trace object.


## 6. An exact initial segment in a further target

Here is a separate external construction valid at **any** countable model $N$ of C with $r$ true and membership selectors at all types working throughout $r$, in the sense of one boxed conditional for each chosen selector. In this application the selectors are old and $r\le v$. Assume $\Diamond_r q$ at $N$. There is a countable target model and a transport $h$ on term algebras taking $r,q$ to truths, such that for **every** field $S$ with $\mathrm{WI}_r(S)$ at $N$,
$$
           (hS)_{\rm target}\ \subseteq\ h[S(N)].                 \tag{6}
$$
Here $h$ respects all term operations and carries necessary truths to truths. For fields whose members persist between $r$-points, (6) is equality.

Use the Boolean algebra $A_N$ of **all** proposition entities of $N$ below $r$. A name $Z$ is a predicate in $N$ necessarily supported on $r$ with exactly one instance at every $r$-point. For a term $Y$ applied to names, represent the output by the predicate on $y$ asserting $r$ and the existence of the named inputs with $y$ identical to their term value. For formula values use the proposition asserting $r$ and truth on the named inputs. As in [truth-tests](truth-tests.md) §3, at every $r$-point the named inputs are unique. Boolean identities and typed term identities hold on them, and equality has Boolean value exactly the coincidence of the name outputs. Every existential value is attained by one name, using the selector with a default. Thus any external ultrafilter on $A_N$ gives a BBK quotient with the required identities of C, taking the classes of equal-valued names. Map each element of $N$ to its constant name. This map preserves terms and takes all necessary truths to truths. No old-parameter recurrence is needed for this construction. A general constant map need not be injective.

For each such $S$ and each name $Z$ the Boolean value $[S(Z)]$ is the supremum of
$$
                      [S(Z)\land Z=i]\qquad (i\in S(N)).
$$
In fact let $w$ bound all those summands. The test on $i$ saying $S(i)\land Z(i)\to w$ holds throughout $r$ for all current $i\in S(N)$. By WI that implication holds for all later members, giving the bound on $[S(Z)]$. This proof uses current $Z(i)$ as the assertion of coincidence with $i$. It applies to a name even if its output changes at every stage.

Choose the ultrafilter to contain $r\land q$ and to meet the dense sets given by the complement of the total value or a summand, for every such $S,Z$. More precisely use all nonzero elements refining these alternatives. There are countably many requirements externally, and $r\land q$ is nonzero by hypothesis. The supremum property gives density. In the resulting quotient, each $S$-member must therefore equal the image of some original $S$-member. This proves (6). The construction is also possible for a finite specified list of tests $q$ whose conjunction is possible on $r$.

Apply it at the generic model of §§2–4 with $q=D(x)$. By (1) the condition is allowed. Take $S=C_x$. Its original members and their order comparisons persist on $r$. Throughout $r$ the members are in $D$ and the lifted relations obey the transferred laws of §3. Thus the target contains an isomorphic copy of the original $I$ as exactly the strict predecessor field of $h(x)$ inside $h(D)$, and (3) makes this an elementary initial segment in the indicated relational language. The extra member $h(x)$ is least above the copy. All the genuine conclusions about this target follow from the boxed facts, the stipulated truths and (6).

This gives, in particular, a Boolean-valued explanation of the two different tests for exact fields. If $S$ has WI, target quantification over $S$ reduces to suprema over the **current** members for arbitrary names in the current algebra. In the earlier trace construction the $L$ test gives the reduction to **old** members only for tests with old parameters in the old algebra. Exactness in a trace-generic quotient by itself does not give the former property.

## 7. Verification and remaining cases

[CriticalCut.lean](../lean/CriticalCut.lean) checks the one-coordinate witness transfer and WI passage, the simultaneous inclusion, the regressive possibility calculation, the limit assertion excluding a field of natural order type, and the compatibility calculation in the directed case. [SlidingRank.lean](../lean/SlidingRank.lean) checks the movement mechanism used in (1). The trace interpretation, genericity, applications to the cardinals, first-order model theory and Boolean-valued constructions are mathematical arguments. No use of a boxed choice principle has been added. The argument permits an uncountable first gap in the trace sense. It also leaves the cases of no extra positions and of extra positions with no least one. It does not prove TC.
