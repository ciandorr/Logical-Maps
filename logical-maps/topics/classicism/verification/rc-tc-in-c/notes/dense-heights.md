# A single target height for all the false regions

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

This strengthens the projection conclusion of [guarded-orders](guarded-orders.md) §4, with an extension to a family of labels and to other prewellorders. Use RC at the evaluation point. Write $c\le g$ for $\Box(c\to g)$, and $\Box_c P$ for $\Box(c\to P)$. The field $I_g(\sigma)$ of predicates on $\sigma$ is defined by necessary support on $g$ and emptiness at the starting point.

## 1. One label

Suppose every well-orderable family of truths has a common true refinement. Let $A$ be a field of labels at type $\sigma$ with an admitted prewellorder. Call its positions heights. Assume

* every strict initial segment of heights has a well-orderable field of representatives in $A$,
* every admitted partial single-valued map from $I_g(\sigma)$ into $A$ has a strict upper bound in the comparison.

Use $A_\beta$ for the labels at a given height. All height comparisons, classes and ranges here are at the starting point. No set of representatives for all heights is used. Write $x\in C_g(S)$ if
$$
       \forall c\,[(\neg c\land c\le g)\to\exists y\in S\ \Box_c(y=x)].
$$

**Theorem.** There exists a height $\delta$ such that for each lower bound $a$ there is a strict upper bound $b$ working simultaneously for **all** $x$ of height at least $\delta$. In detail,
$$
 \forall x\in A\ \big[\operatorname{ht}(x)\ge\delta\ \to\
      \exists\beta\in[a,b)\ \ x\in C_g(A_\beta)\big].
 \tag{1}
$$
Here $a,b,\beta$ are heights. In (1) a single target height $\beta$ works for all false $c\le g$. The matching label can depend on $c$. The interval can be placed above any given height. In particular, arbitrarily high targets work for each such $x$.

This applies to the nodes of $U_g$ under [guarded-orders](guarded-orders.md) §§3–4. There, representative lists for strict segments are supplied by the predecessor chains, by transitivity and linearity of cuts. The maps out of $I_g(\sigma)$ need only have bounded heights. No assumption of TC on the empty fields is needed here.

## 2. The operator on fields

For each fixed $g$, $C_g$ contains the original field, is monotone and is idempotent. For the last claim, given $c$ as in the definition use the same $c$ for both applications and compose the two guarded identities. For fixed $x\in C_g(S)$ and any false $c_0\le g$ we still have
$$
 x\in C_g(\{y\in S:\Box_{c_0}(y=x)\})
$$
by using $c\lor c_0$. If $x$ is outside $S$ and $g$ is true, the conditions $g\land y\ne x$ for $y\in S$ form a basis for all truths. Indeed take $c=g\land\neg u$ for each true $u$. Under failure of Vicinity no true $p$ can force membership in $S$ of every current member. Otherwise $g\land p\land\neg S(x)$ would refine the entire basis and witness Vicinity.

**Narrow unions.** Suppose $J$ is narrow in the sense of [narrow-rows](narrow-rows.md). If $S$ is covered by the fields $V_i$ for $i\in J$ and $x\in C_g(S)$, then $x\in C_g(V_i)$ for some one $i$. For every truth $p$ there exists some $i$ with
$$
                  \exists y\in V_i\ \Box_{g\land\neg p}(y=x).
$$
For one $i$ these $p$ are cofinal for refinement. Otherwise use RC to choose for each $i$ a truth without any such refinement. A common refinement by narrowness is impossible by the display. For false $c\le g$, take a $p$ in the cofinal set with $p\le\neg c$. Then $c\le g\land\neg p$ so the same $y$ works. Consequently $C_g$ commutes with narrow indexed unions. This applies to well-orderable index fields by the hypothesis on truths.

## 3. Bounded intervals of heights

The following observation will be used twice. For **any** relation $P(M,x)$ between $I_g(\sigma)$ and $A$ there is a single $\delta$ above every height occurring in any bounded fibre. Indeed use RC to choose a strict bound on each bounded fibre and then take a strict bound on these choices. For any lower bound $a$, use RC to choose one label of height at least $a$ for every $M$ admitting one with $P(M,-)$. Take a single strict upper bound $b$ on these choices. Thus
$$
  \operatorname{ht}(x)\ge\delta,\quad M\in I_g(\sigma),\quad P(M,x)
   \quad\Longrightarrow\quad
  \exists y\in A\,[a\le\operatorname{ht}(y)<b\land P(M,y)].
 \tag{2}
$$

Take $P(M,x)=\Box\forall z(Mz\to x=z)$. For any false $c\le g$ the predicate $M=\lambda z.(c\land x=z)$ works for $x$, and a match at $y$ gives $\Box_c(y=x)$. Thus $x\in C_g(\{y\in A:a\le\operatorname{ht}(y)<b\})$. Cover the interval by height classes indexed on the representatives strictly below $b$. Apply §2 to obtain (1).

A version with a prescribed truth works in the same way. Let $G(x,p)$ be any relation. Use the test $P$ and the marked predicate of [repeated-tests](repeated-tests.md) §3 in (2). Put $h=g\land p\land d$, with $d$ the proposition that the label type has at least two members. Then (1) strengthens, with possibly different $\delta,b$, to
$$
  \forall p\ [(G(x,p)\land p)\to
    \exists\beta\in[a,b)\,
       x\in C_h(\{y\in A_\beta:\exists r\,(G(y,r)\land r\land\Box_g(p\leftrightarrow r))\})].
 \tag{3}
$$
The common interval bounds work for every current true output. Only the target $\beta$ and the individual matches can depend on the output. Use §2 on the subfield of the interval obeying the output requirement. Both (2) and (3) are useful without the further assumption of [repeated-tests](repeated-tests.md) on transversals.

## 4. Several labels at the same time

Fix a nonempty narrow field $J$ at type $\iota$. Take as new labels the graphs $F:\iota\sigma t$ with exactly one value $x_j\in A$ on each current $j\in J$, with all those values at the same height. Compare graphs by this height. The heights are the same as before, since constant graphs supply representatives. Every strict segment still has well-orderable representatives by the same construction. Now assume the boundedness condition of §1 on **$I_g(\iota\sigma t)$** for this new comparison.

There are $\delta$ and, for each $a$, an upper bound $b$ as in (1). For every such graph $F$ of height at least $\delta$ we may take a single true $p\le g$ and one $\beta\in[a,b)$ such that, for every false $c\le p$ under which the graph type has at least two members, there is a matching graph $H$ **all of whose current values $y_j$ have height $\beta$**, with
$$
                    \Box_c(H=F),\qquad
              \forall j\in J\ \Box_c(y_j=x_j).
 \tag{4}
$$
Here $g$ is assumed true. A single $p$ for each $F$ works for all lower bounds. If necessary one can include the two-member test in the final true guard when it is true now.

In fact choose $G(F,p)$ to say $p\le g$ and that throughout $p$ every original row at $j\in J$ is exactly the singleton of its present value. This is one assertion per original pair, under separate boxes. A true $p$ exists by narrowness as in [narrow-rows](narrow-rows.md) §2. Apply (3) with this $p$. At a false $c$ under the indicated guard the matching graph has its own $r$ forcing its original rows. Since $c\le r$ by the agreement of the guards, both sets of original rows are in force there. The identity of graphs on $c$ then implies identity of all corresponding original values on $c$. This proves (4). Equality of graphs by itself would not imply the second part of (4) in C.

The comparison on graphs may also be restricted to a given admitted family of allowed configurations, provided the comparison still has the stated representative and boundedness properties. This uses the general theorem with that family as its domain.

## 5. Verification and limits

[MaskClosure.lean](../lean/MaskClosure.lean) checks seven lemmas including narrow unions and failure of uniform preservation. [DenseHeight.lean](../lean/DenseHeight.lean) checks four including (1). [PinnedHeight.lean](../lean/PinnedHeight.lean) checks four including (2) and (3). [TupleHeight.lean](../lean/TupleHeight.lean) checks two for (4), with abstractions for the comparison on the graph type and the field of admissible graphs. Both proof audits passed. The identification of the positions of equal-height graphs and the application to $U_g$ use the mathematical arguments above.

The fixed-domain hypothesis in (4) matters. On a whole height class of the forest, the family of row assertions can be wide, and the current test of the class may change after transport. Replacing a predicate by another with the same extension by a case distinction can encode a raw current order, but a forest node must satisfy conditions about its entire future behaviour. A case distinction that switches between two arbitrary nodes may give a predicate failing these conditions. No uniform approximation of a whole height class of forest nodes is asserted. Neither (1) nor (4) yields a graph that stays serial in the transported forest.
