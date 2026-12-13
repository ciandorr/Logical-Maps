# Old representatives and modal coverage

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

Work in C and keep the local unboxed choice assumptions as in [master-test](master-test.md). The first two sections need no choice. In the diagrams below, $B$ is the old algebra of term values, $v$ is the guard and $A$ is the algebra of old propositions below $v$. The test works for arbitrary binary relations, including equivalences. No persistence is assumed of the relation or field.

## 1. A test for representatives

Write $\Box_g b=\Box(g\to b)$, $\Diamond_g b=\neg\Box_g\neg b$, $d_g b=\Box_g\Diamond_g b$ and $F_g b=d_g\Box_g b$. For a field $D$, relation $E$ and test $P$ on the same sort put
$$
  H_E(P,x)=\exists y(E(x,y)\land P(y)),\qquad
  C_E(D,P)=\forall x\in D\, H_E(P,x).
$$
The representing $y$ need not be in $D$. Consider
$$
 L^E_g(D)=\Box_g\forall P\left[
        \Box_g\forall y\,F_gP(y)\to F_g C_E(D,P)\right].          \tag{1}
$$
Failure is equivalent to the possibility at a $g$-point of a test $P$ satisfying
$$
             \Box_g\forall y\,F_gP(y),\qquad d_g\neg C_E(D,P).    \tag{2}
$$
Indeed the failure of an $F_g$ conclusion gives a $g$-point from which its negation recurs densely. Both clauses in (2) persist between active points.

If $c\le g$ and $d_g c$, then (1) implies $L^E_c(D)$. At a $c$-point use $c\to P(y)$ in (1). For every subsequent $g$-point and every $y$ there, from each further $g$-point one can reach $c$ and apply the premise on $c$ to get $\Box_c P(y)$ at some still later $c$-point. This gives $F_g(c\to P(y))$ as required. The conclusion passes from $F_g$ to $F_c$ by density and implies the required coverage there. One can also restrict the test
$$
 \mathrm{WI}^E_g(D)=
    \forall P\,[(\forall y\,\Box_g P(y))\to\Box_g C_E(D,P)]
$$
to any $c\le g$, without density, by the same conditional substitution.

## 2. Meaning in the old algebra

Fix old $0<p\le v$ and old $D,E$. We have
$$
 \begin{split}
 L^E_p(D)\quad\longleftrightarrow\quad&
 \text{for every old }T,\ \Diamond_p\exists x(Dx\land Tx)\\
 &\Rightarrow\ \text{some old }b\text{ has }
       \Diamond_p\exists x(Dx\land Tx\land E(x,b)).               \tag{3}
 \end{split}
$$
The old settlement and witness rules work on $p$ as in [generic-ranks](generic-ranks.md). In particular an old event having any active occurrence recurs densely, and an old predicate persistent on $p$ with a possible instance has an old witness at an active occurrence. If $p$ is false at the starting evaluation, the arguments can be made at a $p$ occurrence with the old algebra transported. Old nonzero subevents recur there, so tests of possibility for old parameters agree.

If (1) fails pick an old witness $P$ to (2) by persistence. Put $T(x)=\neg H_E(P,x)$. For an old $b$ the event $\exists x(Dx\land T x\land E(x,b))$ implies $\neg P(b)$. Its dense recurrence would contradict (2), while the original test does meet $D$. Conversely if (3) fails for $T$, put $Q(y)=\exists x(Dx\land Tx\land E(x,y))$. There can be no $p$-point and $y$ there with $d_p Q(y)$. Otherwise the persistent test gives an old witness, contrary to failure of (3). This proves $\Box_p\forall y\,F_p\neg Q(y)$ by unfolding the modalities. Every hit of $T$ on $D$ refutes $C_E(D,\neg Q)$, so (2) holds by recurrence.

At any trace generic phase $N=M_U$, the result is
$$
 \big(\forall x\in D(N)\ \exists b\in B\ N\models E(x,b)\big)
     \quad\longleftrightarrow\quad
        \exists p\in U\quad M\models L^E_p(D).                     \tag{4}
$$
On the right, for each old name $X$ whose output is in $D$, the conditions below $p$ and the value of $D(X)$ forcing $E(X,b)$ for some old $b$ are dense there by (3), putting the condition and the name into the test. This dense requirement is in the trace. This proves the left side by genericity. For the reverse, below any nonzero $p$ either the test holds, or use $T$ from the failure of (3) and strengthen to $p\land\exists x(Dx\land Tx)$. On that subcondition an instance exists and no such instance can have an old representative. The disjunction of these alternatives is a trace dense requirement, expressed using the old conditions, old parameters and tests of necessary implications as in [master-test](master-test.md). In the shift diagram the single master $c_0$ can replace the existential on the right. Use restriction in §1, and in the opposite direction use the same indiscernibility and persistence argument as for (2) of [master-test](master-test.md). In particular with equality the criterion agrees with that of the earlier note.

## 3. Coextension

Here $\alpha$ is any argument sort, and $X,Y$ range over $\alpha t$. Write $X\sim Y$ for $\forall i(Xi\leftrightarrow Yi)$. Suppose a total membership selector $K$ at $\alpha t$ works throughout $g$, for example by putting its actual choice property into the guard. No boxed RC premise is used. For any $D,P$ on the predicate sort let
$$
   B(Z)=D(Z)\land\neg H_\sim(P,Z),\qquad
   W(i)=\exists Z(K(B,Z)\land Z(i)).
$$
This is a term for a predicate, even though $K$ is just a graph. At a $g$-point where coverage fails, the chosen $Z$ meets $B$. Since the output is unique, $W\sim Z$ and there is no $P$-member coextensive with $W$. In particular
$$
                   \Box_g(P(W)\to C_\sim(D,P)).                  \tag{5}
$$
This proves both $\mathrm{WI}^\sim_g(D)$ and $L^\sim_g(D)$ for **every** $D$. In the latter case use the pointwise premise at the point of the test, then apply monotonicity of $F_g$ to (5). This agrees with the independent proof by flattening old names that all current extension classes contain old predicates in every phase, even without genericity.

When Vicinity fails at the starting point there is a stronger fact for **each fixed current $X$**,
$$
\begin{aligned}
   (\forall Y\sim X\,\Box_g P(Y))&\ \to\ \Box_g C_\sim(D,P),\\
   (\forall Y\sim X\,F_g P(Y))&\ \to\ F_g C_\sim(D,P).
\end{aligned}                                                      \tag{6}
$$
Both tests on $Y$ persist unconditionally by 4. By [switches](switches.md) §2, having either test on this one class gives it on the particular $W$ above, so (5) applies. In detail, if the test fails on $W$, call its failure $a$, true now. By failure of Vicinity there is a truth $q$ with $\Diamond(a\land\neg\Diamond q)$. Take $Y$ equal pointwise to $X$ on $q$ and $W$ elsewhere. At the later occurrence $Y=W$ **as entities** since $\Box\neg q$ there. The persistent test carried by $Y$ contradicts $a$ there. This argument works even if the initial point does not satisfy the guard.

Suppose $g$ is true and $\Box_g\neg C_\sim(D,P)$. Then in **each** current class there is $Y$ with
$$
                   \Diamond_g\Box_g\neg H_\sim(P,Y).               \tag{7}
$$
The term $W$ has the inner boxed failure by construction. If every $Y$ in the class failed (7), this last failure is itself persistent and would extend to $W$, a contradiction. For instance $P$ could be a partial transversal, or the union of a fixed finite number of partial transversals, at all active points for a failed coextension relation. Their union cannot cover, since giving priority to the first partial transversal meeting each class would give TC. In this example every current class, even a represented one, contains a representative that can escape all those partial transversals permanently on $g$.

## 4. What (6) does not say

One cannot replace the premise by $C_\sim(\top,\lambda Y.\Box_g P(Y))$. In fact if the new implication holds for every $P$, then **every current truth is necessary throughout $g$**. For any current truth $q$ let $P(Y)=q\lor\exists i\,Y(i)$. Each $X$ has a representative $Y(i)=(q\land X(i))\lor\neg q$ now with $\Box_g P(Y)$, using existence at the argument sort. Coverage entails $q$ by considering the empty predicate. Thus $\Box_g q$. Conversely if $g$ is true and it forces every current truth, current coverage by such representatives implies necessary coverage by applying the assumption to the current coverage assertion itself. Under failure of Vicinity this cannot happen at a true $g$. The same example shows that even with $\Box_g P$ in this weaker premise one cannot in general conclude $F_g$ of coverage, since some true $q$ has $\Diamond(g\land\neg\Diamond q)$.

[QuotientCover.lean](../lean/QuotientCover.lean) and [FlatCover.lean](../lean/FlatCover.lean) verify 19 internal statements in §§1,3. The earlier-element argument of §2 and the example of §4 are mathematical. No uniform selection of one predicate per extension has been obtained.
