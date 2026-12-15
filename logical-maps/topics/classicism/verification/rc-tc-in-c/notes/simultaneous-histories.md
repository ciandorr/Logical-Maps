# Exact histories in the simultaneous tower

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

This note uses the ordinary tower of [simultaneous](simultaneous.md), including its original step. In particular no separate record of the history has to be added to the type of a stage. This proves some extra closure laws for that tower. The intended background is C with one choice instance and a failed equivalence at the same type. The universal-forest comparisons use the forest construction and its induction and recursion laws. The implication for all types is still unresolved.

## 1. The statement

Suppose $R$ is an equivalence on $\sigma$, $K$ is a choice graph on predicates of $\sigma$ giving exactly one output outside the $R$-classes met by the input whenever possible, and $R$ has no transversal. Use $Q_R$ for coextension of the $R$-rows in formulating both the choice and the partial transversal conditions. Take any true $g$ such that
$$
 \Box(g\to(\operatorname{Equiv}(R)\land \operatorname{Chooses}(R,K)
                                \land\neg\operatorname{TCFor}(R))).
 \tag{1}
$$
This is available by using the conjunction as $g$. In particular the witness $K$ does not have to be chosen under an outer necessity.

Write $T$ for the **ordinary local** tower of [simultaneous](simultaneous.md), and $A\mapsto X_A$ for its projection to $(R,K)$, i.e. $X_A(x)=A([R,K,x])$. At any active point ($g$ true), for each $a\in T$, there is a predicate $S_a$ on $\sigma t$ such that

* $S_a$ is the least upper bound under necessary inclusion of the predicates $g\land(B=X_c)$ for **currently** $c\in T$ with $c<a$. In the notation of [current-height](current-height.md) §2 it witnesses the singleton join on that field.
* Its present members are exactly those earlier $X_c$. Its membership persists between active points. These two statements together do not say every later member has to be the image of some current one.
* The $S_a$ are given by a single term. At each $c<a$, necessarily at $g$-points, $S_c$ is exactly the restriction of $S_a$ to the part below $X_c$ in the projection order.

The method is to let a second selector follow the original until a test of the original history fails. At that time it inserts an element outside the entire original slice of $a$. The resulting response of the slice of $a$ to a change of selector tests the whole previous history. The proof uses universal quantification *inside* a box at a limit stage.

## 2. Ordinary tower facts

A stage $d$ is a predicate on the type of codes $[L,J,x]$. All triples are decoded uniquely. Use $d_{L,J}(x)=d([L,J,x])$. The domain $\mathcal X$ says that necessarily all slices are partial transversals for $Q_L$ and the whole predicate is supported on $g$. The step $f$ keeps the predicate and adds each coded triple at $g$ where $J$ selects $x$ uniquely on $d_{L,J}$ and its class has not been met. It preserves the domain and gives $d\le f(d)$ for necessary inclusion $\le$. The domain is downward closed under $\le$. $T$ is the intersection of families closed under $f$ and all existing suprema of admitted subfamilies in $\mathcal X$, including the empty family. By the pivot and minimum results in [persistent-chain](persistent-chain.md) it is an ordinary internal well-order, and
$$
        c<d,\quad c,d\in T\qquad\Longrightarrow\qquad f(c)\le d.
 \tag{2}
$$
The step on the indicated slice is exactly the single-pair step. All these background assertions are in [PersistentChain.lean](../lean/PersistentChain.lean) and [Simultaneous.lean](../lean/Simultaneous.lean).

We will use the local identity
$$
          d=\bigvee\{f(c):c\in T,\ c<d\}\qquad (d\in T)
 \tag{3}
$$
in the ambient predicate order. Here is a proof. The upper bound is (2). For an admitted $U$ consider the family of $d\in T$ for which, if $U$ bounds all indicated $f(c)$, then $d\le U$. It is closed under $f$, since $d<f(d)$ at the present point by (1), strict progress and the slice at $(R,K)$. If $s$ is an existing supremum of a subfamily and $U$ bounds the steps strictly below $s$, then the defining property holds on each contributor and each contributor lies below $U$. Intersect $U$ with $s$ to get a bound in $\mathcal X$ if necessary. Thus $s\le U$. This proves (3) by the intersection definition. Equivalently use the same argument when $f(d)=d$ by retaining the previous implication in that case. This reasoning does not assume that all unions taken by existential quantification are suprema.

We need one distributive consequence. If $H$ is a fixed pair $(L,J)$ and every $f(c)$ in (3) has the $H$-slice included necessarily in a predicate $V$, then $d_H\le V$. Indeed restrict $d$ by requiring
$$
      \forall x\,(z=[L,J,x]\to V(x))
$$
on its input $z$. This is an upper bound. The restriction handles possible later coincidences of the parameters of different slices. The same argument permits a **universally quantified** restriction on the slice at **every later point**, if each contributor satisfies that same boxed restriction. We will spell out the latter use.

For each $c\in T$ the fixed working selector gives a label $x_c$, the unique output on $X_c$. The existence of a class outside the partial transversal $X_c$ follows from (1), so $x_c$ is in a fresh class. For every $c<d$ the comparison $X_c<X_d$ persists on $g$, since the inclusion of $f(c)$ in $d$ persists, and at every active point the projection of $c$ is still a partial transversal, with the step still inserting a fresh element. This uses no persistence of $T$ and no preservation of the specific $x_c$. The order on projections here and below is strict necessary inclusion. In particular for the current comparison we also have $X_d(x_c)$ and $\neg X_c(x_c)$.


## 3. Testing by a second selector

Fix $a\in T$. For each predicate $P$ on $\sigma t$ form the relation
$$
       K_P(B,x)=(P(B)\land K(B,x))\lor
                     (\neg P(B)\land K(X_a,x)).
$$
Define $Y_d(P)=d_{R,K_P}$ and
$$
           E(P)=(Y_a(P)=X_a),\qquad
           S_a(B)=g\land\forall P\,(E(P)\to P(B)).
 \tag{4}
$$
These are terms with $a,R,K,g$ as parameters, including the dependence of $K_P$ on $a$. The second selector is merely a relation, with no requirement that it be an actual choice for a fresh class on all inputs. The simultaneous step already checks freshness and uniqueness.

**Lemma A.** For $d\in T$ with $d\le a$ we have
$$
       \Box_g\forall P\,(E(P)\to Y_d(P)=X_d).
 \tag{5}
$$
Also if $d<a$, then $\Box_g S_a(X_d)$, and (5) holds with $f(d)$ in place of $d$.

Here and below $\Box_g$ abbreviates $\Box(g\to\cdot)$. Induct on the current tower through $a$. Suppose the last claim about $f(c)$ for all $c<d$. We first prove (5) for $d$ by the following simultaneous restriction of $d$ at argument $z$. Require for every $P$ with $E(P)$, and every $x$,
$$
\begin{aligned}
        z=[R,K_P,x]&\ \to\ X_d(x),\\
        z=[R,K,x]&\ \to\ Y_d(P)(x).
\end{aligned}
$$
This restriction is imposed in the body of a predicate abstraction. Every $f(c)$ is below it under necessary inclusion. Indeed at any active target, for **all** $P$ there satisfying $E(P)$ the two slices of the transported $f(c)$ agree by induction. Moreover $f(c)\le d$ and off $g$ there are no entries. Thus (3) shows $d$ is below its restriction. At every active target this gives agreement in extension for the indicated slices of $d$. If $E(P)$ holds there, it persists by necessity of identity. Hence the agreement in extension continues at all further active points for that transported $P$. At all other points the slices are empty. Intensionality gives their identity, as asserted. The use of a restriction over **arbitrary later** $P$ is essential.

Now let $d<a$. At any active target take any $P$ with $E(P)$. The projected inputs to the two steps are the same entity by (5). If $P(X_d)$ is false there, the second step chooses the unique $K$-output on $X_a$. That point is outside all classes met by $X_a$, hence outside all classes met by $X_d$, since $d\le a$. The step must insert it in $Y_{f(d)}(P)$. But $f(d)\le a$ by (2), and $Y_a(P)=X_a$. This is impossible. Thus $P(X_d)$ holds there. The two steps therefore use the same $K$-row and give the same extension. As before use persistence of $E$ and inactive emptiness to obtain equality of entities in (5) for $f(d)$. This proves all parts of the induction. The element chosen on $X_a$ was calculated separately at the active target and its identity was never transported.

**Lemma B.** For a fixed present $P$ suppose that $\Box_g P(X_c)$ for every present $c\in T$ strictly below $a$. Then $E(P)$.

Induct again through $a$. If $Y_{f(c)}(P)=X_{f(c)}$ for every $c<d$, then $Y_d(P)=X_d$ by (3) and the two slice restrictions of §2. To check each inclusion, the other slice of $d$ is an upper bound on the corresponding slices of all the contributors. For $d<a$, at every active point the projected input to the two steps is identical and satisfies the transported $P$ by hypothesis. Hence the slices of the steps again agree, even as entities by their inactive emptiness. Applying this to $d=a$ at the limit or successor calculation gives the claim.

It follows from A and B that (4) is the required singleton join. In fact A makes it an upper bound. For any predicate $P$ giving an upper bound, B gives $E(P)$. This identity persists, so (4) implies $S_a\le P$. The predicate $B\mapsto g\land\Box_g S_a(B)$ is itself an upper bound by 4. Consequently $S_a$ has persistent membership on $g$. It also has the property
$$
 [\,\forall c\in T,\ c<a\ \Rightarrow\ \Box_g P(X_c)\,]
       \quad\Longrightarrow\quad \Box_g\forall B(S_a(B)\to P(B)).
 \tag{6}
$$
No Barcan rule was used.

## 4. Exactness and coherent restriction

For any fixed $c<a$ all earlier projected stages $X_d$ for $d<a$ are comparable with $X_c$ under strict necessary inclusion or identical, and each of the three outcomes persists between active points. Apply (6) with the test
$$
      B=X_c\quad\lor\quad
      \Box_g(B<X_c)\quad\lor\quad \Box_g(X_c<B).
$$
All current members of $S_a$ therefore pass the test. If such a member $B$ differs now from every earlier projection, it is necessarily distinct on $g$ from each by this test. Hence $V(C)=(C\ne B)$ satisfies the premise of (6), contradicting membership of $B$. This proves current exactness. Here and below the use of (6) with a fixed $c$ allows arbitrary current parameters.

For $c<a$ the join for $S_c$ is bounded by $S_a$ and by the restriction to projections below $X_c$. For the reverse inclusion apply (6) for $a$ to the test
$$
                        B<X_c\ \to\ S_c(B).
$$
All earlier projections pass this test necessarily at active points, since those below $X_c$ persist in $S_c$ and the others stay equal or above. This gives
$$
           S_c=\lambda B.\,(S_a(B)\land B<X_c).
 \tag{7}
$$
Both sides vanish off $g$. Also $S_a(B)$ implies $B<X_a$ throughout $g$, using (6). These statements have been obtained with no assumption on membership of $a$ or $c$ in $T$ at later points.


## 5. The order is exactly the canonical current height

Use the raw forest of [universal-forest](universal-forest.md) at base $\sigma t$, with the same $g$. Recall $H_g$ is its field of nodes $u$ for which $C_u(v)=(v<u)$ has weak inextensibility on $g$ **now**. We use initiality and ordinary well-ordering from [current-height](current-height.md) §3, steps 1–3. Those steps do not use the endpoint construction. When invoking the separate theorem about absence of a singleton join of all of $H_g$, include a working membership selector under $g$ as in that note. This extra condition can be imposed when taking $g$ in the original application to RC and failed TC.

**Building legal orders.** For $a\in T$ take the relation $s_a$ on $\sigma t$ ordering the field
$$
                  S_a(B)\ \lor\ (g\land B=X_a)
$$
by strict necessary inclusion. It is legal. To see linearity and persistence of the order on this field, apply (6) twice to the comparison-or-equality test with the strict comparisons boxed on $g$. For a fixed old projection, at every active target all members compare with its image in this fashion, as in §4. Hence (6), applied to the test that every member compares in this fashion with its argument, gives the joint conclusion for all pairs there. The comparisons with $X_a$ follow from the last assertion of §4. Weak persistence of membership was proved in §3. Transitivity is immediate. All edges are supported on $g$.

For modal accessibility of the labels use ordinary induction on $T$ through $a$, with the relation $s_a$ fixed. For $c\le a$ its strict predecessors at $X_c$ are exactly $S_c$, as entities by (7) and the comparison with the top. If all earlier $X_d$ are modally accessible, then those assertions persist. Formula (6) at $c$ therefore gives that at every active target every predecessor of $X_c$ is accessible. At inactive targets there are no edges. This proves accessibility by modal progressivity. A final use of (6) at $a$ gives accessibility of the whole field at all active points, so the legality condition on the relation holds necessarily.

Write
$$
                   r(a)=[s_a,X_a]^*
$$
for the canonical rank term. For $c<a$ the rank $[s_a,X_c]^*$ equals $r(c)$. Indeed below and including $X_c$ the two orders have identical cuts at every future point, by (7), transitivity and the fact that every member of $S_c$ lies below $X_c$. Match equal labels in these two restricted orders. In detail, at each matched pair require necessary agreement that the label is in both restricted fields on $g$, and use the two raw codes with that label. This condition persists. At every active target each predecessor is again such a match by persistence of field membership and comparisons. At inactive points both orders have no edges. Thus this is a bisimulation as in [universal-forest](universal-forest.md) §2, including when the starting label is $X_c$. This proves the equality of ranks.

By exactness, the current predecessors of $r(a)$ are precisely the $r(c)$ for $c<a$. The cut has weak inextensibility here by (6), using the term $B\mapsto [s_a,B]^*$ and the exact predecessor equation of the raw order at every target. Thus $r(a)\in H_g$. The map is strictly increasing, and its image is initial.

**Recovering the stages.** Apply modal recursion on the forest to obtain $F$ with the following equation of entities, where $z$ has the triple code type:
$$
       F(u)(z)= g\land\exists v\,(v<u\land f(F(v))(z)).
 \tag{8}
$$
The operator uses only the history on predecessors. If two histories agree there as entities at every future point, the displayed answers agree necessarily in extension. This is the locality needed by the recursion theorem. Use its explicit fixed point term with the forest and step parameters.

At each $u\in H_g$ the right side of (8) is the ambient least upper bound of the $f(F(v))$ for current $v<u$, provided those terms are supported on $g$. This follows from persistence of edges and weak inextensibility of $C_u$, testing $v$ by $f(F(v))\le V$ for any proposed upper bound $V$. This is the mapping property of the singleton join. Consequently by induction on $T$, using (3),
$$
                         F(r(a))=a.
 \tag{9}
$$
The support required in the induction follows from the stage condition on the earlier terms.

Suppose there is a first $u\in H_g$ outside the image. Its current predecessors are exactly the image. Now $F(u)$ is the supremum of all current steps by the same argument. It belongs to $\mathcal X$. Here is the check of partiality at later points. The individual predicates $f(F(v))$ belong to $\mathcal X$ for current $v<u$ and they are pairwise comparable by necessary inclusion, since the corresponding steps belong to $T$. These assertions persist. The double application of weak inextensibility on $C_u$ used above gives the same conditions on all predecessors at every active point. Thus each slice of the union in (8) is partial there. It is empty at inactive points. This proves the check even when new predecessors occur.

The supremum is therefore an existing supremum in $\mathcal X$ of an admitted subfamily of $T$, and so lies in $T$. It is at least its own step, contradicting strict growth. Hence $r$ is onto.

**Conclusion.** The ordinary simultaneous tower and $H_g$ are order-isomorphic by terms in both directions. Different working choices of the projection give the same $r$ on the tower, by uniqueness of order-isomorphisms. The restriction to necessary active membership $M_g(a)=\Box_g T(a)$ is exactly the part corresponding to the stable field $W_g=\{u\in H_g:\Box_g H_g(u)\}$ at an active point. Indeed the terms commute with transport, and the two membership implications just proved hold at every active point. In particular $M_g$ is initial in $T$ in this construction. The result concerns the simultaneous tower. The single-pair tower takes suprema with fewer constraints and the proof does not automatically identify its whole ordinary part with $H_g$.

The proof of §5 also gives a singleton join of the full earlier stages $c<a$ themselves. Use the term $F$ on $C_{r(a)}$ in the mapping property. Its current image is exactly these stages by (9), and the image predicate with membership $\exists v<r(a)\,(F(v)=c)$ persists and is weakly inextensible. All statements above use local tower induction. None requires that the original ordinary tower be persistent.


## 6. A consequence for loops in an action model

For this consequence return to the simultaneous tower with **closed** guard $g=e_\sigma$ of [simultaneous](simultaneous.md). Here we do not use (1) or §§3–5. The working $R,K$ can be different at every point. At any active point, for a fixed working pair there, the closed persistent stages $\Box T$ have an admitted order-isomorphic copy on the failed sort $\sigma$ consisting of pairwise $R$-inequivalent elements. Give a stage the current label $x_c$ from the end of §2. For $c<d$, $x_c$ is already in $X_d$ while $x_d$ is outside its saturation, so they are inequivalent. Transport of labels is not asserted. This is a local transfer of the strict linear order and the minimum principle by an admitted one-to-one graph. In particular **the slice extension** at just one working pair distinguishes all these stages.

Suppose a loop at this point acts on the closed order by an increasing map $h$ with all values below a member $b$. Such a loop is required in every one-object countermodel, by [simultaneous](simultaneous.md). A bounded loop is also required somewhere if the active subcategory has finitely many isomorphism classes. The external sequence $b,h(b),h^2(b),\ldots$ strictly descends. Take its labels for the same original working pair. The resulting sequence in $\sigma$ is pairwise inequivalent, has an admitted strict order in which it descends, and every admitted subset of its range is **externally finite**. Indeed the least element gives the greatest ordinary index in the subset and hence a finite bound on all its indices. In particular the entire range does not occur as an actual extension.

Consequently one-object constructions cannot work if internal well-orders of subsets of the failed type are externally well-founded, or even if every countably infinite set of pairwise inequivalent elements has some infinite admitted subset. For a model constructed in an ambient universe this last condition need only apply to sequences definable there from the loop, the bound, and the working pair by ordinary recursion. This obstruction does not require universal availability of countable sequences at the higher types.

Here is a separate loop test. Suppose the loop acts surjectively on $\sigma$. Suppose there are admitted predicates giving the graph $L(x,y)$ of the transport of $\sigma$ and the truth test $D(p)$ which holds just if the transport of $p$ is true. Suppose at least one working pair remains working after the loop. Write $R',K'$ for the transported pair. The relation on closed stages
$$
     \forall x,y\big(L(x,y)\to
           (D(a([R,K,x]))\leftrightarrow d([R',K',y]))\big)
$$
gives exactly $d=h(a)$. Commutation of the terms gives the condition, surjectivity turns it into equality of the target slice extensions, and the last assertion of the first paragraph gives uniqueness. Now a strictly increasing map with an admitted graph cannot move any member down. Choose the least moved-down element and apply the map again to contradict leastness. Thus no such bounded loop exists. The test does not follow just from the presence of truth as a predicate on propositions. It concerns truth after a specific arrow. It applies in particular with a fixed working pair, and one can use a guard for the working pair instead of the closed guard when the arrow fixes that guard.

## 7. Verification boundary

[StageLabels.lean](../lean/StageLabels.lean) checks the transfer to a partial transversal, uniqueness of the labels and stages, order reflection, asymmetry, transitivity, the minimum principle and the separation of stages by a single working slice in 12 theorems. It takes $\Box T$ as its field and a working pair at the point. OrdinaryStage, Marker and HistoryMatch check the local tower, the marker test, the singleton joins and their coherent restriction in §§2–4 in 38 additional theorems. The rank argument of §5 and the full union argument in §8 use mathematical proofs with the modal recursion and forest results. The loop deductions are external. None of these assertions alone settles the existence of a separation.


## 8. At the full ordinary union

Keep (1) and a working membership selector under $g$ so the missing join theorem for $H_g$ applies. Write
$$
 \mathcal D(B)=\exists a\,(a\in T\land B=X_a),\qquad
 J(z)=g\land\exists a\,(a\in T\land a(z)).
$$
Here $J$ uses the entire ordinary tower. Its definition is local and does not assert that it bounds all its stages under necessary inclusion.

**No singleton join for $\mathcal D$ on $g$.** Suppose $S$ is one. It satisfies (6) with all $c\in T$ in the premise and $S$ in the conclusion, and its membership persists on $g$, by the same upper bound argument. The proof of §4 applies without a top. Thus $S$ has exactly the current projections and for each current $c\in T$,
$$
                S_c=\lambda B.(S(B)\land B<X_c).
$$
Use the legal order on $S$ with no extra top, by the same argument as §5. Explicitly, each $X_c$ has predecessor predicate $S_c$ as an entity and thus is accessible by ordinary induction through $T$ using (6) for each of these cuts. Transfer accessibility to all members at all active points using the singleton join for $S$. The rank term for that one order agrees with $r(c)$ at $X_c$ by the same bisimulation. Its current image is all of $H_g$. Push the join forward by that term. This would give a singleton join of $H_g$, a contradiction.

**A test using just actual coextension.** The domain condition $\mathcal X(J)$ holds since the union of comparable partial transversals at any active point is partial. For each $P$ on $\sigma t$ take the variant
$$
     L_P(B,x)=(\Box_g P(B)\land K(B,x))\lor
               (\neg\Box_g P(B)\land K(X_J,x)).
$$
Then at each active point
$$
       J_{R,L_P}\equiv X_J
            \quad\Longleftrightarrow\quad
       \forall c\in T\quad\Box_g P(X_c).
 \tag{10}
$$
On the right the two slices of every present $c$ are identical, by the induction of Lemma B, using 4 to propagate $\Box_g P(X_c)$ to later active points. Taking current unions gives coextension. Conversely, if there is a first violation $d$, the same induction up to $d$ gives identity of the two input slices there. The step now selects the point chosen on $X_J$, outside every class met by $X_J$. It must actually appear in the second slice of $f(d)$, since $X_d$ is currently included in $X_J$. This puts a point of $J_{R,L_P}$ outside $X_J$, as $f(d)$ belongs to $T$.

**Testing a stronger assumption.** Suppose $J_{R,L_P}=X_J$ for every $P$ satisfying the right side of (10) here. Put
$$
      S(B)=g\land\forall P\,\big((J_{R,L_P}=X_J)\to P(B)\big).
$$
The proposed identities would give leastness against every upper bound, by persistence of identity. To prove that $S$ is itself an upper bound we would need the test for **transported** $X_c$ at all active points. Formula (10) alone is insufficient, since $c$ may have ceased to belong to $T$. The following argument avoids that dependency for the stable part.

For $M_g$ in place of $T$, $J$ using $M_g$, and $\mathcal D$ defined analogously, (10) holds by exactly the same proof since $M_g$ is initial in $T$ and closed under the step. Moreover $\mathcal D$ now persists on $g$, so (10) at every later point does give the upper-bound property of $S$. Thus for this stable variant, if the projected family lacks a singleton join, some $L_P$ gives a coextensive but nonidentical slice. In particular at any point where the entire ordinary tower is stable the projected family has no join by the first paragraph, and one obtains that pair of slices for the stable $J$. This last conclusion is conditional. The distinction between the two unions is material.


**A stable example of nonidentity is always reached.** Here the relevant local failure can be weak inextensibility of the projected family itself, even if some different predicate gives its singleton join. Use $\mathcal D^s,J^s$ for the construction on $M_g$. For $c\in M_g$, the cut below $X_c$ in $\mathcal D^s$ ordered by strict necessary inclusion is exactly $S_c$ as an entity. Indeed $c$ is in $M_g$ at every active point, so initiality in $T$ and current exactness apply there.

For clarity, there is a term recovering $c$ from $X_c$ uniformly on this field. The order on $\mathcal D^s$ just described, restricted to $g$, is legal. Its linearity, persistence and transitivity follow immediately from persistence of $M_g$ and the step comparison. Modal accessibility follows by ordinary induction at each active point using the weak inextensibility of the cuts $S_c$. Its rank at $X_c$ equals $r(c)$ by agreement on the whole cut as in §5, so (8) recovers $c$. The correspondence holds at every active point. If $\mathcal D^s$ has weak inextensibility here then $M_g$ does too, by applying the term to the inputs of tests. If this happened at all active points, $W_g$ would have weak inextensibility at every active point by the exact map $r$. But $W_g$ is an initial branch with a representing endpoint. Its endpoint would then be in $W_g$ with predecessor field $W_g$, an impossibility. Thus from every active point a point is reached with an upper bound $P$ on all the guarded singletons of the current $\mathcal D^s$, but with
$$
             \Diamond(g\land\exists B\,(\mathcal D^s(B)\land\neg P(B))).
$$
By (10) for the stable construction, $J^s_{R,L_P}$ and $X_{J^s}$ are coextensive here and differ in extension at the indicated target. This is an unconditional consequence of the active assumptions including the endpoint hypothesis. It is not yet the lack of a transversal on these particular coextension classes.
