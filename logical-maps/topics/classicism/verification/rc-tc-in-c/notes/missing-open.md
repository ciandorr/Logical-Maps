# Earlier events with no supremum in every true region

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

This is an alternative using **only** $\neg\mathrm{Vicinity}$ and RC at the proposition type. In particular these hypotheses hold if the unboxed schema holds and TC fails at any type, by Logical Maps. The conclusion with a common true refinement uses the indicated extra condition. It does not need any assignment of ordinal ranks or protection of any equivalence.

## 1. Construction

Fix a true $g$. Write $O_g$ for the truths $s$ with $s\le g$ and $g\land\Diamond s\le s$, where $\le$ is necessary implication. The order on events is that of [event-order](event-order.md),
$$
     d\prec e \quad\Longleftrightarrow\quad
                      e\le\Diamond d\ \land\ d\le\neg\Diamond e .
$$
For a field of propositions take lower bounds **in the interval below $g$**. In particular its empty subfamily has infimum $g$ there. A greatest lower bound $s$ of members of $O_g$, if true, belongs to $O_g$. Indeed $g\land\Diamond s$ is also a lower bound by monotonicity of possibility and the defining inequalities on the members.

For $s\in O_g$ use the following request on truth values:
$$
        y\in O_g,\qquad y\le s,\qquad s\not\le y,\qquad
                           y\le\Diamond(s\land\neg y).             \tag{1}
$$
It always has an answer. Choose a true $q$ with $d=s\land\neg\Diamond q$ possible, by failure of Vicinity. Then $y=s\land\Diamond q\land\Diamond d$ works. The relative openness follows by 4. The possible $d$ is outside $y$ and $y$ sees $d$. Select by a fixed membership selector at $t$ on the indicated request with input $s$.

Construct an attempt as a strict well-order of a field of propositions such that at each label $y$ the strict predecessor field has an infimum $s$ below $g$, and $y$ is the selected answer to (1) at $s$. This is a partial step on fields, single-valued and invariant under current coextension of the given field, since the infimum is unique as an entity by Intensionality. An answer cannot belong to the given field. Two attempts agree up to exhaustion of one of them. At the first unmatched label on either side the two predecessor fields would have identical current members, forcing identical answers. The union of all attempts by existential quantification has the same predecessors at each label, is well-ordered and itself satisfies the attempt rules. No output can be supplied to the full union, since we could otherwise append it. These are the general partial step lemmas of [PartialSteps.lean](../lean/PartialSteps.lean).

Let $A$ be this union, $s_y$ the preceding infimum and $d_y=s_y\land\neg y$. The $y$'s are strictly decreasing for $\le$, and for earlier $x$ one has $s_y\le x$. The events $d_y$ are possible and false at the start. If $x$ is earlier than $y$, then $d_y\le x\le\Diamond d_x$. Also $d_x\le\neg\Diamond x$ since $d_x\le g$ and $x\in O_g$, so $d_x\le\neg\Diamond d_y$. Thus the $d_y$ are pairwise incompatible and form a copy of the order of $A$ under $\prec$. There is no last label, since a last label would itself be a true infimum, allowing a further step. The union is nonempty by (1) for $g$.

## 2. The alternative

If $A$ has no common true refinement, it is an admitted well-ordered **wide** family in $O_g$. Otherwise $A$ has no infimum. Indeed a common true refinement can be intersected with $g$, so an infimum would be true and would allow (1) to continue. For the latter alternative put $b=g\land\Diamond p$ where $p$ is a common true lower bound below $g$. Then $b\in O_g$ and $b\le y$ for every $y\in A$. Consequently
$$
             d_y\le g,\qquad d_y\prec b.
$$
In particular all these events are inside the one false region $g\land\neg\Diamond b$, and $b$ sees each of them.

In this latter case the $d_y$ have **no supremum in the entire proposition algebra**. If $q$ is any upper bound on them, $g\land\neg q$ is a lower bound on $A$. Indeed, at the first failed label $y$ it would already imply $s_y$ by the definition of the preceding infimum. Since $s_y\land\neg y\le q$ this implies $y$ as well. Conversely, for every lower bound $p$ of $A$, $\neg p$ is an upper bound on all the $d_y$. Thus a least upper bound $q$ would give $g\land\neg q$ as an infimum of $A$. The same argument on any strict predecessor field shows its corresponding events have supremum $g\land\neg s_y$. For a direct leastness check, $g\land\neg q$ would be a lower bound on that field and hence imply $s_y$.

It follows that if every well-orderable family of truths has a common true refinement, this second alternative holds for every $g$. The unmet completeness requirement has a special shape. It would suffice, on some true region, to have suprema of well-ordered families of events ordered by $\prec$ which all lie below that region, all precede one true event there and all have suprema on their proper segments.

For $g=\top$, a wide family from the first case supplies a coinitial well-ordered family for $T=O_\top$ if $V$ from [visibility](visibility.md) holds. Indeed for each $x\in T$ choose a $v$ from (2) of that note and take a family member not implied by $v$. It must imply $x$. Under the stronger visibility requirement $T$ is a basis for all truths, so this yields BWO. This does not dispense with the additional protection hypothesis in the [protected-classes](protected-classes.md) use of BWO.

## 3. Verification and limitation

[PartialSteps.lean](../lean/PartialSteps.lean) checks comparison, the union, extension and termination for an arbitrary partial extensional request that can only add a fresh proposition. [MissingOpen.lean](../lean/MissingOpen.lean) verifies (1), the alternative, strict decrease, the comparison of the layers by $\prec$, their disjointness and the implication from missing infimum to missing supremum. The restriction to $b$ and the smaller-segment calculation were given mathematically above. Unlike [countable-gaps](countable-gaps.md) there is no assurance of countable cofinality here. A missing supremum is consistent with the Boolean laws used in this argument. A proof of TC would need something further.

## 4. A variant with a certificate of selection

Drop the relative openness requirement. Fix a membership selector $K$ for propositions. For any input $s$ form the following terms, writing $A_s$ for the predicate in the first line.
$$
 \begin{aligned}
 A_s(r)&=r\land(r\le s)\land\Diamond(s\land\neg\Diamond r),\\
 P_s(r)&=A_s(r)\land K(A_s,r)\land\forall z(K(A_s,z)\to z=r),\\
 N(s,y)&=\exists r\,(P_s(r)\land y=P_s(r)).
 \end{aligned}
$$
For a true $s$ we may use $r=s\land q$ as an answer to the first line with $q$ as in §1. Hence $N$ has a value at every true input at the start. At all points, **even without the selector law**, it is single-valued wherever defined. Indeed, if there are two witnesses, each is the unique $K$-answer. For a current output $y$ with witness $r$,
$$
 y\le N(s,y),\qquad y\le s,\qquad
 y\le\Diamond(s\land\neg\Diamond y),\qquad y.
$$
The first inequality follows directly by using the same witness under $y$. The second follows from $y\le r$ and $r\le s$. The third follows since the proof of possibility at the current point works whenever $N(s,y)$ holds. In particular $s\not\le y$.

Use $N$ after taking the preceding infimum in §1. The termination and missing-infimum proof still works. The full differences $s_y\land\neg y$ are disjoint and in the missing-infimum case lack a supremum by the same first-failure argument. The smaller events $s_y\land\neg\Diamond y$ are possible and satisfy $\prec$ in the original order, since every later input necessarily implies $y$. No missing-supremum conclusion about just these smaller events follows from that calculation. [LiveSteps.lean](../lean/LiveSteps.lean) verifies the construction of $N$, its certification, the well-order and missing infimum under the common-refinement hypothesis, and $s_y\land\neg\Diamond y\prec y$.

One consequence concerns the part of the construction indexed by the internal natural numbers. Take the Peano data of [reordering-and-cofinality](reordering-and-cofinality.md) §4 with a successor term. Form the least graph $\Gamma$ containing $(0,g)$ and closed under $(n,s)\mapsto (Sn,y)$ whenever $N(s,y)$, restricting to numbers. This is the intersection of the admitted closed graphs. At the original point each number has exactly one value, and it is true. Indeed the graph equals the union of the starting pair and the one-step images of its own pairs, since the latter union is itself closed. Apply ordinary Peano induction using disjointness from zero, injectivity and the properties of $N$. These values comprise the first $\omega$ inputs of the ladder, as the infimum after a last label is just that label. At the first step $g$ is the empty infimum.

With $g$ chosen to imply the numerical closure laws necessarily, each current pair $(n,s)$ on this orbit satisfies $s\le\Gamma(n,s)$. Induct on current $n$, including $g\le N_{\rm num}(n)$ in the induction. At successor use $y\le s$ and $y\le N(s,y)$ for the old transition. The closure rule for $\Gamma$ is a theorem at every point. Thus under a common lower bound the graph recovers all the original steps. If the Peano laws are included in $g$, uniqueness holds on these old numbers there by the same predecessor argument, without any assertion of totality at new numbers. This gives no identification of the greatest lower bound of an old limit history at a later point.
