# A cofinal family of possible identities

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

This is an extra constraint on the case $\mu_p<\delta_p$ in [dense-constant](dense-constant.md). The pointwise result uses relative Barcan at just the type of the labels. The principal application is to a potential separation for the unboxed all-types formulations. This argument does not derive Barcan from C.

## 1. Pointwise result

Use a true $g$. Events are propositions below $g$ in necessary implication. Write $\Box_g b=\Box(g\to b)$, $\Diamond_g b=\neg\Box_g\neg b$, $d_g b=\Box_g\Diamond_g b$, $\rho b=g\land d_g b$. Call an event $u$ downward closed when $\Box_g(\Diamond_g u\to u)$. For a field $B$ the current tests are
$$
\begin{aligned}
 \mathrm{WI}(B)&=\forall P\,((\forall i\in B\,\Box_g P(i))\to
                       \Box_g\forall i\in B\,P(i)),\\
 \mathrm{DWI}(B)&=\forall P\,((\forall i\in B\,\Box_g P(i))\to
                       \Box_g\forall i\in B\,d_gP(i)).
\end{aligned}
$$
Suppose a field $B$ of type $\alpha t$ is linearly ordered by $<$ at all active points, and membership, strict comparison and distinction on the field persist between active points. At the starting point assume
$$
 \mathrm{DWI}(B),\qquad\neg\mathrm{WI}(B),\qquad
                 \forall a\in B\ \mathrm{WI}(\{i\in B:i<a\}).    \tag{1}
$$
Then either the relative Barcan law at $\alpha$ fails, or there is a **single original argument** $x$ such that the set
$$
                    T=\{i\in B:\Diamond_g(x=i)\}
$$
is strictly cofinal in the starting order. Its members index pairwise incompatible nonzero persistent events $a_i=g\land(x=i)$. There is a possible $q\le g\land B(x)$ with
$$
          \forall i\in B\text{ at the source},\qquad
                            q\le\Box_g(x\ne i).                    \tag{2}
$$
The event $q$ is false at the source. The downward closed events $b_i=g\land\Diamond_g(x=i)$ for $i\in T$ have least downward closed upper bound $g\land\Diamond_g B(x)$. **No least upper bound of them among all events can be downward closed.** The regularizations of the $a_i$ have supremum $\rho B(x)$ in the regular event algebra. This assertion is compatible with (2).

For the proof use any witness $P$ to $\neg\mathrm{WI}(B)$. If there is no current $x$ with
$$
               \Diamond_g(B(x)\land\neg P(x)),
$$
then $Y(x)=(B(x)\to P(x))$ directly refutes the Barcan instance $(\forall x\,\Box_gY(x))\to\Box_g\forall x\,Y(x)$. Otherwise fix such an $x$ and take $q=g\land B(x)\land\neg P(x)$. It is false here by the premise on $P$. For each current $i\in B$, at a $q$-point $i$ still belongs to $B$ with $P(i)$, so $x\ne i$. This distinction persists there. For each original $a\in B$ we even have $a<x$ at every $q$-point, since the whole strict segment before $a$ has $P$ there by (1). Thus for each such $a$ the existential
$$
                     \exists i\in B\ (a<i\land x=i)
$$
is possible, with a persistent matrix on the field. By DWI some original member $i$ satisfies $\Diamond_g(a<i\land x=i)$. Indeed otherwise apply DWI to the negative test, contradicting persistence at any witness. Trichotomy and persistence reflect $a<i$ to the source, proving strict cofinality. Incompatibility follows by distinction on $B$.

For the assertion about downward closed bounds we may include all original $i\in B$, since outside $T$ their $b_i$ are zero. By persistence and equality, each $b_i$ is below $g\land\Diamond_g B(x)$. Suppose $w$ is a downward closed upper bound. Apply DWI to $i\mapsto(\Diamond_g(x=i)\to w)$. At any active point with $B(x)$, instantiate at $x$ and use reflexivity of identity, getting $\Diamond_g w$, hence $w$. Downward closure then gives $g\land\Diamond_g B(x)\le w$. But $g\land\neg q$ is another upper bound by (2), missing a nonzero part of $g\land\Diamond_g B(x)$. This proves the claim. In particular **if** the raw join exists, $\Diamond_g$ does not preserve it. For the regular join use [regular-measures](regular-measures.md) §2 with $P(i)$ there the test $x=i$. The existential of a member with dense equality to $x$ agrees with $B(x)$ after regularization, by persistence of membership and using $x$ itself in the reverse direction. This proves the regular claim. In fact $\Box_g\neg d_g q$ follows by applying DWI to $P$ at the future input $x$.

## 2. Reading the result on the old order

Use an old condition $p$ with $\mu=\mu_p<\delta_p$. Take $S=C_y$ in the forest for $p$ at the old $G_p$ position $y$ with trace rank $\mu$. By [dense-branch](dense-branch.md) §6, $S=W_p$ throughout $p$. Thus the proper segments have WI throughout, membership and order persist, $L_p(S)$ holds and $S$ passes DWI throughout. At some active point WI on $S$ fails since $y$ is outside $W_p$. This last requirement with $p$ is a nonzero old condition. Take a trace generic through it. Its current extension of $S$ is exactly the old order $I=J_p^0$ of length $\mu$. At an old atom we can only take the principal phase and failure holds throughout. Also if $\mu_p=\eta$ on the homogeneous region of [restricting-common](restricting-common.md), failure holds throughout $p$ by [master-test](master-test.md) §5.

Consequently if Barcan at the node type holds at that phase, the family of §1 exists on $I$. Its index set is admitted in the phase. At an old atom it is a trace set, and its inherited order type is precisely $\mu$ since $\mu$ is regular in the trace. More generally it is enough that every current subset of $I$ be a trace set, e.g. if $\mu<\theta$ by [trace-distributivity](trace-distributivity.md). Distinct nonzero cells are different proposition entities. Ordering them by their indices is therefore an admitted order on an antichain of persistent events in the current model. Under directedness not even two such events could coexist as possibilities, recovering the directed Barcan obstruction in this case. A bound against antichains of the indicated order type also suffices. In particular finite branching in the sense of a fixed finite bound on the size of pairwise incompatible persistent possibilities excludes the family.

## 3. A stronger local bound on the support of the gap

Assume here that $p$ is an atom. For all trace $U\subseteq I$ put
$$
            h(U)=q\land U^*(x),\qquad
            j(U)=\rho(S(x)\land U^*(x)),
$$
using the old $p$-regular representatives. Both maps are admitted on current subset presentations. To see this use a settled representative $Y$ on $S$ of the given subset. Such a representative exists in the current phase by the atom calculation, and $\rho_p Y$ is uniquely determined by DWI and agrees on $S$ with $U^*$ by using $Y=S\land U^*$, as in [position-values](position-values.md) §3. The map $h$ is the Boolean homomorphism into the raw events below $q$ in that note, preserving the indicated suprema of length less than $\mu$. In particular it kills bounded sets. The map $j$ is a homomorphism into the regular events below $\rho S(x)$ by [regular-measures](regular-measures.md) §3. More directly, for every $U$ it satisfies
$$
             j(U)=\bigvee_{i\in U}\rho(x=i)
                     \quad\text{in the regular event algebra}.     \tag{3}
$$
Use the same DWI argument as in §1 applied to $x=i\land U^*(i)$. On $S$ the membership decision persists in both signs by lifting old tests. Thus the total existential of densely matching inputs in the regular supremum formula gives the displayed event. The restriction to $U$ on the right follows from settlement on every original input.

For every $U$ one has $h(U)\le j(U)$ since $S(x)\land U^*(x)$ persists between active points. If $h(U)$ is nonzero, then **$T\cap U$ is cofinal** by (3) and the bounded-set rule. Indeed if bounded, subtract this bounded trace subset from $U$, retaining the nonzero $h$ value while the $j$ value becomes zero. In particular $h(T)=q$ and, for each $U$ with $h(U)>0$, the family of downward closed events indexed by $T\cap U$ has the same failure of downward closed raw supremum as in §1. Apply its proof to the test $U^*(i)\land x=i$ on $S$, with downward bound $p\land\Diamond_p(S(x)\land U^*(x))$ and missing part $h(U)$. Equivalently, (3) gives the least downward closed bound since a downward closed bound on the cells contains their regular supremum and its downward closure.

Here the antichain carries the entire regular power algebra on the support. On trace subsets of $T$, $j$ is injective by the nonzero disjoint cells and (3). It preserves every union in the trace for which the individual subsets and the union are given, by taking the least bound of the same cells. The map $h$ is very different on these same inputs, vanishing on each singleton despite taking $T$ to $q$.

## 4. Scope of checks

[ManyValues.lean](../lean/ManyValues.lean) checks extraction of a current argument from relative Barcan, strict cofinality from dense reflection, separation and persistence, (2), and the exclusion of a downward closed raw join. [RegularSup.lean](../lean/RegularSup.lean) and [DensePress.lean](../lean/DensePress.lean) give the regular supremum and reflection steps. The application to the trace and the Boolean algebra interpretation are mathematical. No assumption of Barcan, or of a restriction on antichains, is made in the target question.
