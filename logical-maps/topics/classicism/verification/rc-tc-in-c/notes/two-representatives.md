# Changing one choice graph at the original failed type

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

The main result is a dichotomy at a single point in C with local RC and a failed equivalence. It uses the ordinary single-pair towers and the canonical current order $H_g$. There is also a trace version. In all these constructions the original equivalence is retained, even if it has some singleton classes.

## 1. The dichotomy

Fix $R$ on $\sigma$ with no transversal, a membership selector at $\sigma$, and one at $\sigma t$. Choose any true guard $g$ throughout which the equivalence, failure and the two selector conditions hold, for example their conjunction. Write $E=Q_R$ for agreement of $R$-rows, an equivalence at all points which agrees with $R$ at active ones. Use the forest $U_g$ with raw base $\sigma t$, and put $H=H_g$ with its current order. Use $u<b$ for forest comparison. For every ordinary predicate $P$ on the type $\sigma t$ we will define a fresh-class choice graph $K_P$, all using this same data. The heights below are those of the ordinary towers for $(R,K_P)$ with guard $g$. The choices at the two types are only required at the original point to obtain this setup.

There is a single term assigning to each $u\in H$ a predicate $Z_u$ of $\sigma$. It represents the classes already used before $u$. The order of these predicates under strict necessary inclusion copies $H$ and comparisons of distinct positions persist throughout the active region. Also there is a graph $F(B,x)$ functional at all active points on inputs $B$ of type $\sigma t$. It chooses one fresh representative when given any of the $Z_u$.

All the indicated towers have length at least the length of $H$. If none has length exactly that of $H$, the following hold.

1. For every $P$ there is an admitted predicate $Y_P$ on $\sigma$ such that, for every current $u\in H$,
$$
          \Box_g\forall x\big(F(Z_u,x)\to(P(Z_u)\leftrightarrow Y_P(x))\big).
\tag{1}
$$
   The values of $P(Z_u)$ may themselves change.
2. Let $D$ be **any** predicate on $\sigma t$ with $\Box_g D(Z_u)$ for all those $u$. At some active point as many distinct inputs in $D$ as desired, for any prescribed external finite number, give the same output under $F$. They can all be made to agree on any prescribed finite list of tests of their inputs from the original point. They can also be required to be strict extensions, under necessary inclusion, of every member of any fixed finite list of the original $Z_u$. The point can depend on the number, the tests and the list.
3. One can require that each input in item 2 be the saturated predecessor field of a forest node there. The nodes are then pairwise incomparable. This is an assertion about the later forest. Their membership in its **current** $H_g$ is not asserted.

In particular, if any such covering $D$ has a fixed finite bound on the multiplicity of $F$ on $D$ throughout $g$, some $K_P$ already has tower length exactly that of $H$. The argument for an unlimited number of inputs is a scheme over ordinary finite numbers.

## 2. The path, including singleton classes

At an active point let $\operatorname{sat}(B)$ be the $E$-saturation of $B$, and form the following requests.

* On $B$ ask first for a point in a nonsingleton class not met by $B$. If no such point exists, ask for a point in any class not met by $B$. If that too is impossible use the whole domain. Apply the fixed membership selector to this request. This is $F(B,x)$.
* Given its unique output $x$, apply the same selector to the rest of its class, with $\{x\}$ as fallback if that rest is empty. Use the graph of this output for $G(B,y)$.
* Put $K_P(B,x)$ equal to the first graph on $B$ when $P(\operatorname{sat}(B))$ and to the second otherwise.

Use formulas conditional on the respective tests to form the requests. In particular $F,G$ depend on $B$ only through its saturation as an entity. Saturation is idempotent as an entity by the equivalence laws for $Q_R$ at every point. If $B$ is a partial transversal, the first request succeeds. Otherwise $B$ together with the members of all singleton classes would be a full transversal. Thus both choices are in the same fresh class and are distinct in this case. The same reasoning applies if $B$ is the saturation of a partial transversal. On arbitrary $B$ the single-output and freshness-when-possible rules hold for $K_P$.

On all forest nodes form a graph $L(u,x)$ by modal recursion. Use the following equations with a guard on the outputs, so both rows are empty off $g$:
$$
 \begin{split}
  Z_u(z)&=g\land\exists b\,x\,(b<u\land L(b,x)\land E(x,z)),\\
  L(u,x)&=g\land F(Z_u,x).
 \end{split}
\tag{2}
$$
For recursion substitute the first expression into the second. The masked history supplies all and only the rows needed, so equality on predecessor rows throughout the future gives equality of requests as entities and hence of the two answers. This is the locality condition of [FutureRec.lean](../lean/FutureRec.lean). Irrelevant arguments outside the forest may also be given rows by the same recursion.

At each active point each row is a singleton. By ordinary induction in the forest, the members selected on the predecessors of a node form a partial transversal, and the new row selects a fresh nonsingleton class. Indeed the strict predecessors are linearly ordered, so for each two different ones the later member avoids the earlier class by the induction hypothesis at the later member. Apply the preceding paragraph for the new row. The ordinary induction theorem follows from the modal induction law, as in [universal-forest](universal-forest.md) §1. This works separately at all active points, without transporting a particular selected value as if it were fixed.

For $u<w$ the strict necessary inclusion $Z_u<Z_w$ now holds and persists at every active point. Transitivity gives necessary inclusion, and at every active point the output at $u$ is in $Z_w$ but outside $Z_u$. The projections are saturated as entities. Put
$$
 N^P_u(x)=g\land((P(Z_u)\land F(Z_u,x))\lor(\neg P(Z_u)\land G(Z_u,x))),\qquad
 X^P_u(x)=g\land\exists b\,(b<u\land N^P_b(x)).
$$
For all nodes at all active points, the latter predicate is a partial transversal and has saturation exactly $Z_u$, as an entity. This uses the same classes in each row in both alternatives. Hence the single-pair step at $X^P_u$ is the union of $X^P_u$ and $N^P_u$, as an identity of predicates. Write $N_u$ for the first choice alone.


## 3. The first possible extra stage

For current $u\in H$, $C_u$ is the singleton join for the present predecessors. The mapping property of [current-height](current-height.md) gives
$$
                    X^P_u=\bigvee_{b<u} N^P_b .
$$
It is also the join of the corresponding steps on $X^P_b$. Each step contains $N^P_b$, and is included in $X^P_u$ by persistence of comparison and transitivity. These are calculations in the ambient order of predicates under necessary inclusion.

Thus $u\mapsto X^P_u$ maps $H$ onto an initial segment of the ordinary single-pair tower. Indeed membership follows by induction and closure under existing joins in the candidate domain. Strictness follows by the same fresh-class comparison as for $Z$. If a member of the tower is missed below some image member, take the first image above the missed member. The earlier steps lie below the missed member by the pivot law, contrary to the displayed join.

If the image is proper, take its first further stage $Y_P$. It is a necessary partial transversal supported on $g$, and is the ambient join of all $N^P_u$ for $u\in H$. For the inclusion of each name use strict progress. For leastness, the ordinary tower join identity from [simultaneous-histories](simultaneous-histories.md) §2 applies just as well to a single pair. An upper bound of all names bounds each $X^P_u$ and its step, hence bounds the first further stage. Conversely if this family of names has a join, then the projections $X^P_u$ have the same join by the displayed identity and absence of a last position. A join of a chain of partial transversals is a candidate by the two restrictions in [earlier-elements](earlier-elements.md) §4. So the tower has that next stage. No claim is made that the actual predicate obtained by existentially ranging over $H$ is the required join.

Suppose now all these towers go further. Fix any $P$. At each active successor the transported $Y_P$ contains the output of $N^P_u$ for each original $u$. If $P(Z_u)$ is true there then the first output is included. If it is false there then the different second output in the same class is included, so the first cannot be. This proves (1). Use $Y$ for the join for the constantly true test, so $Y$ joins the $N_u$.

## 4. Why collisions are forced

Write $A$ for the current field of the $Z_u$ for $u\in H$. There is no singleton join for $A$ on $g$. Indeed if it existed, strict necessary inclusion compares these labels correctly and each comparison is decided throughout $g$, including on equal labels. The hypotheses of [OrderCopies.lean](../lean/OrderCopies.lean), theorem unstable, hold for the graph assigning each label to its node, since $H$ is covered exactly. Equivalently, restrict the supposed join at each label to the lower labels. This gives the correct singleton join of the strict predecessor field of that label. The recursion of [indexed-trees](indexed-trees.md) §7 then recovers the original node by a term. Its image would give the impossible singleton join of $H$.

Suppose $D$ bounds the guarded singletons of $A$ and there is never a collision on $D$ over any $x\in Y$ throughout $g$. Consider
$$
               S(B)=g\land D(B)\land\exists x\,(Yx\land F(B,x)).
$$
It covers the original labels throughout $g$ by the upper-bound property of $Y$ and existence of each first output. For any other upper bound $P$ of these singletons, the predicate on $x$ requiring at $g$ some $B$ in $D$ with $F(B,x)\land P(B)$ bounds every $N_u$. Hence $Y$ is below it. By the assumed uniqueness of the input in $D$ for that output, $S\le P$. This would make $S$ the missing join. Therefore some active point has a collision, with the common output in $Y$.

## 5. From two inputs to arbitrarily many

Refine $D$ for an arbitrary test $P$ by intersecting it with
$$
                 \lambda B.\,\forall x\,(F(B,x)\to
                                (P(B)\leftrightarrow Y_P(x))).
\tag{3}
$$
By (1) it remains an upper bound. Two remaining inputs over the same $x$ agree on $P$. Repeat for any prescribed finite list.

For a further refinement take $P(B)$ to say that for its $F$-output $x$, the fixed selector at type $\sigma t$ chooses $B$ from the predicate
$$
                       \lambda C.\,D(C)\land F(C,x).
$$
This is an ordinary term using the current intension $D$ as parameter and using an existential quantifier on the output $x$. At any active successor, if two distinct inputs over $x$ remain in the refined predicate, both must have failed $P$, since $F$ is functional and the selector makes only one choice on that nonempty fibre. Its chosen input belonged to the previous predicate and is absent from the refinement.

Make $n$ successive refinements of this last kind, updating $D$ each time. Apply §4 to the last upper bound. At a point of collision, going backwards through the refinements adds at least one distinct input in the same fibre at each step. The exclusions are disjoint because the predicates are nested. There are at least $n+2$ inputs satisfying the original restrictions, agreeing on the prescribed tests. No simultaneous choice through an infinite list is used.

To require strict extension of a fixed $Z_c$, intersect the initial $D$ with the test of being equal to, properly below or properly above $Z_c$ under necessary inclusion. For the first two alternatives require also a presentation $B=Z_b$ by a node $b$ equal to or below $c$. All original labels pass throughout $g$. To rule out a collision involving the first two alternatives and the third, impose agreement on the three-way comparison by the finite test procedure. Two different inputs in the first two alternatives cannot collide by linearity below $c$ and the fresh-class property. Repeat for the finite list of thresholds. To impose item 3 of §1 also intersect the starting predicate with the test $\exists b\,(U_g(b)\land B=Z_b)$, using forest membership. Comparable different nodes cannot select the same output, giving the assertion.


## 6. Consequences and the trace version

**Branch cover.** Suppose a branch $C$ at the current point contains all of $H$. In fact the first-choice tower stops exactly at $H$ without the use of the other variants. Otherwise its join $Y$ from §3 exists. The predicate of $B$ requiring $B=Z_b$ for some $b$ in $C$ covers every original label throughout $g$. At any active point it has no collision by linearity of the branch and freshness of the outputs, contrary to §4. This proof needs no selector at $\sigma t$. For this statement a branch means an entity satisfying the branch conditions necessarily, including persistence on the active cone.

**One extension witnessing all finite restrictions.** In the second case of §1, pass to an action diagram of the original model and use first-order compactness with its elementary diagram. There is an elementary extension with one arrow from the source to an active target and infinitely many distinct predicate inputs at the target over the same chosen output. Each input satisfies every transported upper bound of the original labels, extends each of the original predicates $Z_u$ strictly, and the inputs all have the same complete unary type over the transported source parameters, in the typed language of the target. For the finite satisfiability assertion take intersections of the finitely many upper bounds. Each requested unary test is a predicate abstraction in the source whose transport performs the indicated test in the target. Apply §5. The same argument covers parameters definable from the common output and transported source parameters, since the output is uniquely obtained from each input by the same formula. No elementarity of transport on arbitrary tuples is used.

**Trace calculation.** The same dichotomy holds in the earlier structure on the old order $I$ at guard $v$. Take old selectors as usual. Use the trace tower with original candidate domain, as in [trace-histories](trace-histories.md). All induction steps on the forest needed for (2) are still full calculations in $M$. In §3 use the old joins of the predecessor fields of $I$, and in §4 the lack of an old join for the singletons of the $Z_u$ follows by [trace-cardinal](trace-cardinal.md) since they are a copy of $I$. Every other application of leastness in §§3–5 uses an old term as upper bound. In particular $P,D$ can be arbitrary old predicate entities, and (3) gives another old entity. The possible collisions are in the active cone of $M$, with no demand that the colliding inputs be old.

In the strictly longer case all trace subsets $J$ of $I$ can therefore be recovered on the first outputs by old predicates throughout $v$. Take $P$ to be the regular representative of the corresponding set of $Z_u$. Its values on each old $Z_u$ are settled. More strongly the predicate $Y\land Y_P$ is the old join of the names $N_u$ for $u\in J$. Each is included by (1). For leastness let $V$ bound those names. Every $N_u$ for $u\in I$ is below $\neg Y_P\lor V$, so $Y$ is below that predicate. By [generic-ranks](generic-ranks.md) §4 all these subfamilies of labels are realized exactly in every generic quotient. This does not assert an admitted graph giving the position of a label.

## 7. Recording the position at a larger type

There is also a direct method giving a single-pair tower of exactly canonical length if the failed type may be enlarged. At an active point let $\nu$ be the type of forest nodes and use coded pairs $[b,x]$ of a node and an element of $\sigma$, for example $\lambda c\,z.(b=c\land x=z)$. On the whole code type use the equivalence induced from $E$ on the second coordinate, sending any malformed code to the same fixed default $d\in\sigma$. This total decoding is expressed by a functional graph, and uniqueness on codes is by application. At active points a transversal would project by the graph to a transversal for $E$, since all second coordinates occur.

For a candidate $B$ write $\pi B$ for its projection to second coordinates by the graph, and $T B$ for its set of first coordinates from valid codes. Use the fixed choice rule which on $B$ returns
$$
                    [s(T B),x]\qquad\text{where } F(\pi B,x).
$$
Here $s$ is the endpoint term of the original forest, a term even off its intended domain. On candidates $\pi B$ is a partial transversal. The choice rule is total at every active point and fresh whenever possible even on noncandidates. It does not have to be a membership selector on the code type.

The stages indexed by nodes are
$$
               B_u(z)=g\land\exists b\,x\,(b<u\land L(b,x)\land z=[b,x]).
$$
At every active point $T B_u=C_u$ by totality of the first choices, and both vanish off $g$. Hence the label returned at $B_u$ is exactly $[u,x]$ with $L(u,x)$, using $s(C_u)=u$ and saturation of $\pi B_u$. These predicates are candidates by §2. For $u\in H$ the analogue of §3 makes them an initial part of the ordinary single-pair tower. If a first further stage existed it would give the join of the named tagged rows for all $u\in H$. Applying $T$ to that join gives the guarded singleton join of $H$. For any upper bound on the singletons, require on the code argument that its first coordinate, whenever decoded, satisfy the bound. This bounds every tagged row, so bounds their join, which proves leastness after projection. The contradiction proves equality of lengths. The same construction on old parameters works for $I$ in the trace. The ordinary construction also holds at every active point for the same terms.

## 8. Verification boundary

[Collision.lean](../lean/Collision.lean) proves the join pullback and collision requirement of §4 abstractly for arbitrary rows with the stated hypotheses. [SameChoice.lean](../lean/SameChoice.lean) proves the binary readout from a partial transversal, refinement by one test, agreement and the step removing a further input in a colliding fibre. Together these give 12 theorems checked by the two repository audits. The use of forest recursion, the correspondence with ordinary and trace towers, the finite iteration, the elementary extension and the tagged construction above are mathematical arguments. Neither alternative in §1 by itself contradicts C. In particular a tower stopping at $H$ is compatible with the prior necessary conditions for a separation.
