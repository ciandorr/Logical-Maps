# Failure requires large predicate spaces on false regions

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

This resolves the case of all false supports being well-orderable in [output-blocks](output-blocks.md). All statements here use actual admitted orders, fields, propositional entities and graphs in C, with unboxed RC. Say $A$ is well-orderable if it has an internal strict well-order. No external well-foundedness is assumed. Write $p\le q$ for $\Box(p\to q)$, and put
$$
 \mathcal S_\tau(c)=\{Y^{\tau t}:\Box\forall x(Yx\to c)\}.
$$
A wide family is a set $B$ of true propositions such that **no true proposition** refines them all. The family need not be cofinal among truths. Boundedness in this note means that a common true refinement exists.

## 1. Statements

Suppose some equivalence on $\sigma$ has no transversal. Define
$$
 \delta=\sigma\to t,\qquad
 \epsilon=\delta\to t\to t,\qquad
 \tau=t\to\epsilon\to t.
$$
Then for **every true $g$** there is a proposition $c$ which is false here and satisfies $c\le g$, for which $\mathcal S_\tau(c)$ cannot be well-ordered. In particular all predicates in the field agree in current extension with the empty predicate. The type $\tau$ is fixed before the guard. If a well-orderable wide family exists, the conclusion holds with $\sigma$ itself in place of $\tau$. The same is true if some internal well-order on any type cannot be listed by $\sigma$.

There is a separate fact using just RC on propositions. If every well-orderable family of truths is bounded, then **every actual well-order admits a true guard for modal induction on its present labels**, without changing those labels. In particular all well-orders support the extensional dependent choice of [reordering-and-cofinality](reordering-and-cofinality.md) with RC at the output type. Under the failure assumption this implies that *every* internal well-order, at every type, injects into a partial transversal at $\sigma$. No set of ordinal representatives is assumed in that statement.

## 2. Gathering modal accessibility on one guard

Write $A_r(a)$ for modal accessibility as in [modal-recursion](modal-recursion.md) and $r_p(b,a)=p\land r(b,a)$. Let $r$ well-order $D$ now. Put
$$
 C(a)=\exists p(p\land A_{r_p}(a)).
$$
The laws from [extend-guard](extend-guard.md) are used in the following form.

* If $q\le p$, then $A_{r_p}(a)$ implies $A_{r_q}(a)$. This uses monotonicity under necessary restriction of the edge relation.
* Let $t=p\land \forall b(r(b,a)\to A_{r_p}(b))$. Then $A_{r_t}(a)$ holds. Necessarily every $r_t$ predecessor satisfies accessibility for $r_p$ and hence for $r_t$. Now apply modal progressivity of accessibility. The condition $t$ need not be true for this inference.

Obtain an actual choice graph for the property $\lambda p.(p\land A_{r_p}(a))$ whenever it has an instance. This uses membership selection at $t$, and we keep only outputs meeting the property. Restrict to $D$. Its image is well-orderable, by least preimages. If every such family of truths has a common true refinement, let $q$ be one for this image. Then
$$
 \forall a\in D\ (C(a)\to A_{r_q}(a)).
$$
Apply ordinary well-founded induction to $D$ with predicate $A_{r_q}$. At a point $a$, all its predecessors already satisfy the predicate, so the guard $t$ in the second bullet with $p=q$ is true. It witnesses $C(a)$. The display gives the required induction step.

The use of well-founded induction in the checked statement takes all predecessors of $a$ in the induction hypothesis. If a well-order is given off-field edges, first restrict it to sources in $D$ so it has this form. The assertion for an arbitrary such presentation concerns the restricted relation.

## 3. A long order gives a wide family

Still assume every well-orderable family of truths bounded. Let $E$ be the failed equivalence on $\sigma$ and $J$ any well-order. Use the guard from §2 and the modal choice theorem, FutureRec.classesForAccessible, with empty starting partial transversal and universal covers. This supplies an admitted graph on $J$ with exactly one member of $\sigma$ per row and outputs in distinct $E$-classes at distinct indices. Indeed modal recursion uses the necessarily inductive relation obtained by keeping just the accessible predecessor sources of $r_q$. On current labels this retains all the edges. A membership selector chooses from the property avoiding the classes of earlier outputs. Successful rows are pairwise separated, so their range misses a class and every row has a successful output. The selector is used only at the starting point.

The inverse graph lists $J$ by $\sigma$. Here a list can even have unused or multivalued rows, as long as each target occurs as a unique output somewhere. Thus if any well-order is too long for $\sigma$ in this sense there must exist a well-orderable wide family.

## 4. A basis from the failure of well-orderability

Fix a true $g$. Suppose
$$
 \forall p\,[p\to\mathrm{WO}(\mathcal S_\sigma(g\land\neg p))]
 \tag{1}
$$
and suppose $\sigma$ cannot be well-ordered. Consider the field
$$
 O_g(x)=x\land\Box(x\to g)\land\Box(g\land\Diamond x\to x).
$$
This uses the relative form of openness. **$O_g$ is a basis of truths** under these hypotheses. For any true $p$ map $a$ to
$$
             M(a)=\lambda z.(g\land\neg p\land a=z).
$$
This is a map into the field of (1). If it were injective, $\sigma$ could be well-ordered. Thus some distinct $a,b$ have identical images. By necessity of identity, $g\land a\ne b\le p$, with the inequality of propositions read as $(g\land a\ne b)\le p$. And $x=g\land a\ne b$ belongs to $O_g$, since $\Diamond(a\ne b)$ implies $a\ne b$. No lower bound on the size of a fibre beyond two elements was needed.

The proposition algebra below any $g\land\neg p$ for true $p$ also has a well-order. In fact $y\le g\land\neg p$ maps injectively to the constant predicate $\lambda z^\sigma.y$ in (1), since $\sigma$ is inhabited. Denote this weaker local algebra hypothesis by (2).

## 5. Well-ordering the relative opens

Use only (2), a true $g$ and membership selection at the type of binary relations on propositions. For any true $p$, the field of $x\le g$ with $p\le x$ is well-orderable. Map $x$ to $g\land\neg x$. Its value is below $g\land\neg p$, and the original $x$ is recovered by relative complementation.

For every true $p$ the field
$$
                \{x\in O_g:x\not\le p\}
 \tag{3}
$$
is well-orderable. For any member $x$ take $y=x\land\neg p$. We have $\Diamond y$, $y\le g\land\neg p$ and
$$
                   g\land\Diamond y\le x\le g.
$$
The first inequality follows from $y\le x$ and relative openness. The possible $y$ range over a well-orderable field by (2). For each such $y$, $g\land\Diamond y$ is true, so its upper cone through $g$ has a well-order by the preceding paragraph. These cones cover (3). Use the well-ordered cover lemma of [output-blocks](output-blocks.md) §4, which selects a well-order of each cone and orders points by first index and then within that index.

Now let $B$ be well-orderable and wide. The fields (3) for $p\in B$ cover $O_g$, since a member left over would be a true lower bound on $B$. Applying the cover lemma again gives a well-order of $O_g$.

## 6. The contradiction and choice of a single higher type

Under (1) and with $B$ as in §5, $\sigma$ must be well-orderable. Otherwise §4 and §5 give a well-orderable basis $O_g$. By [output-blocks](output-blocks.md) §§3–4 this suffices. Indeed the currently empty predicates supported on $g$ are covered by the spaces in (1) for $p\in O_g$. For each such empty predicate $Y$ choose for the argument some $p$ refining the truth $\forall z\neg Yz$. This makes $Y$ supported on $g\land\neg p$. The cover lemma gives a well-order on the entire field of these empty predicates. By the selector output recursion and local Cantor calculation of the earlier note, this gives a well-order of $\sigma$. That calculation requires no Vicinity, as supplied by the original failure with RC via the Logical Maps Vicinity theorem. The argument works for any type with (1) in place of $\sigma$ in the presence of this same wide $B$ and no Vicinity.

Consequently a failure of TC at $\sigma$ and a well-orderable wide family imply failure of (1) for every true $g$. By §3 it suffices to have a well-order too long for $\sigma$.

For the unconditional conclusion suppose (1) held at $\tau$ of §1. In particular the spaces restricted to the field $W_\sigma$ of finite words on this type have well-orders, by restriction. The local diagonal construction in [output-blocks](output-blocks.md) §5 then gives a well-order too long even for $\sigma t$ and hence for $\sigma$. Here $W_\sigma$ has room for pairs from $t\times W_\sigma$ by appending a letter at a strictly stronger marker. The membership selector on listing relations would combine individual lists of the false pieces into a list of the currently empty predicates if each piece were listable by $W_\sigma$. This is excluded by [sample-masks](sample-masks.md). The large piece is well-orderable by the assumed instance of (1). A single letter codes each element of $\sigma t$ with no ambiguity between distinct inputs, proving the length assertion.

By §3 a well-orderable wide family exists. Thus the argument of the first paragraph of this section well-orders $\tau$. But $\sigma$ injects into $\tau$. For example, use the constant function with value the singleton of the letter that codes the singleton of the input paired with truth. A well-order of $\sigma$ would give a transversal of $E$ by least members. This contradiction proves the statement.

## 7. Checks and scope

[Reaching.lean](../lean/Reaching.lean) checks §§2–3, including the extraction of a wide family from the well-ordered word pieces. [OpenCone.lean](../lean/OpenCone.lean) checks §§4–5 and the well-order implication in §6. [FalseRegion.lean](../lean/FalseRegion.lean) checks the final consequences with an explicit list of finitely many RC assumptions and failure of Vicinity. All 26 new declarations passed both repository audits. The unboxed Vicinity theorem is used separately. No rule of necessitation is applied to a hypothesis of choice.

The new theorem rules out a separation with all false supports well-orderable. It leaves open whether an equivalence with no transversal must already occur on one such support. The empty current extension of every predicate in one of these fields provides no well-order on their distinct entities, and coextension on the field itself is just the universal equivalence.


## 8. When the failure of TC itself transfers

Write $\mathrm{TC}[B]$ if every actual equivalence whose nonsingleton classes lie in $B$ has a transversal. For $\sigma$, the type of the original failed $E$, now assume a well-order $J$ too long for $\sigma$ exists. Only the nonexistence of a list of this one $J$ by $\sigma$ is used. The existence of an arbitrary external cardinal larger than the size of a sort does not suffice.

For every true $g$ put
$$
 I=I_g(\sigma)=\{Z:\Box\forall x(Zx\to g),\ \neg\exists x\,Zx\}.
$$
Then $\mathrm{TC}[I]$ fails. To see this use the relation on $J\times I$ in §3 of [output-blocks](output-blocks.md). Its rows are single-valued where defined and its range covers the original sort. Fix the first coordinate $i$ and form the pullback of $E$ to the active $Z$ using their unique outputs. Give all other predicates singleton classes. A transversal for this pullback would give a partial $E$-transversal covering the outputs at $i$, by taking the unique outputs at the representatives. If every $i$ gave such a partial transversal, use the well-ordered cover argument of [output-blocks](output-blocks.md) §7 to combine them. RC at the predicate type supplies the actual graph of partial transversals used for this argument. This proves the claim. More generally the same proof applies to a field $T$ on $\sigma$ whose touched $E$-classes cannot be covered by one partial transversal, using $J$ too long for $T$ and $I_g(T)$.

Let $R$ be one failed equivalence with singleton classes off $I$. Call a field good if its touched $R$-classes can be met by one partial transversal with outputs allowed outside the field. Then $I$ is not good, since all outside singleton points could simply be added. Any field $D$ satisfying $\mathrm{TC}[D]$ is good, by applying that hypothesis to the restriction of $R$ to $D$ with singleton classes outside.

If a well-orderable basis $B$ exists then
$$
               \exists p\in B\ [p\land\neg\mathrm{TC}[\mathcal S_\sigma(g\land\neg p)]].
 \tag{4}
$$
Indeed these spaces at true $p\in B$ cover $I$. Otherwise the same well-ordered cover argument would make $I$ good. This covers the case that all propositions themselves can be well-ordered, subject to the length assumption on $J$.

## 9. A weaker density hypothesis in place of the basis

Continue to assume the long order of §8. Suppose for a true $g$ that $\mathrm{TC}[\mathcal S_\sigma(g\land\neg p)]$ holds for every true $p$. There is a single true $p$ with a strong property. Put $c=g\land\neg p$, a false proposition. For **every** well-orderable family $D$ of true propositions there exists $y\le c$ such that
$$
             \Diamond y,\qquad
             \forall r\in D\ \Diamond(g\land r\land\neg\Diamond y).
 \tag{5}
$$
One $y$ serves the entire family. The points realizing the possibilities may differ. Furthermore $\mathrm{TC}[L_p]$ fails, where
$$
 L_p=\{Z:\exists y\le g\land\neg p\
                   (\Diamond y\land Z\in\mathcal S_\sigma(g\land\neg\Diamond y))\}.
$$
Each fixed $y$ with $\Diamond y$ gives a field satisfying TC by assumption. Failure is located on the union.

For the proof, $O_g$ is again a basis. In §4 if $M$ were injective, its image would lie in a field satisfying TC. Pull back $E$ using the inverse of $M$ on that image and make every other point a singleton class. A transversal gives one for $E$, a contradiction. Now by §3 take a well-orderable wide family $B$. The $L_p$ for $p\in B$ cover $I$. Given $Z\in I$, take $x\in O_g$ refining $\forall z\neg Zz$, and pick $p\in B$ with $x\not\le p$. As in §5 put $y=x\land\neg p$. Then $g\land\Diamond y\le x$, so $Z$ is supported on $g\land\neg\Diamond y$ as required.

Take $R$ and goodness from §8. Some $p\in B$ has $L_p$ not good. Fix it. If (5) failed for some $D$, then for each such $y$ at least one $r\in D$ would have $g\land r\le\Diamond y$. Thus every member of $L_p$ would lie in some $\mathcal S_\sigma(g\land\neg r)$ with $r\in D$. This would be a well-ordered cover by good fields, a contradiction.

In particular given any well-orderable family $Y$ of possible propositions, substitute its well-orderable image under $\Diamond$ for $D$. There is some possible $y\le c$ with
$$
                     \forall x\in Y\ \Diamond(x\land\neg\Diamond y).
 \tag{6}
$$
Indeed at the points supplied by (5) one can continue to a point of $x$ and impossibility of $y$ persists. Equivalently use $\Box(x\to\Diamond y)\leftrightarrow\Box(\Diamond x\to\Diamond y)$ by S4. In particular, below this fixed false $c$ there is **no** well-orderable family $Y$ of possible propositions such that for every possible $y\le c$ some $x\in Y$ satisfies $x\le\Diamond y$. Even the stronger density condition with $x\le y$ cannot hold. Consequently if these families with $x\le\Diamond y$ exist below each false $c\le g$, (4) follows with the truth $p$ unrestricted by $B$.

[EmptyFailure.lean](../lean/EmptyFailure.lean), [LostPiece.lean](../lean/LostPiece.lean) and [RegionDensity.lean](../lean/RegionDensity.lean) check these results in 18 more declarations, all passing both audits. The currently empty predicate field in §8 is one coextension class after imposing support on $g$. Its failed equivalence $R$ is generally different from coextension. The length assumption on $J$ remains in §§8–9. Nothing yet excludes a fixed false $c$ with property (5).
