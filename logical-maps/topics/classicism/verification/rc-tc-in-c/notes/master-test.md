# Detecting earlier elements by a single condition

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

Let $N\prec M$ be the generic evaluation with master $c=c_0$ of [generic-shifts](generic-shifts.md). Identify the earlier algebra $B$ with the constants in $N$ and call its elements old. The arguments of §§1–3 also apply to a generic quotient in general, with the master assertions omitted. Use the notation of [restricting-common](restricting-common.md).

## 1. Arbitrary fields under restriction

The forward implication for $L$ there needs **no** persistence of the input predicate. For a dense restriction $s$ of $g$ and arbitrary $D$,
$$
                          L_g(D)\Longrightarrow L_s(D).           \tag{1}
$$
First use the subset rule to put $L_g$ on $A=s\land D$. Assume $\Box_s\forall x\in D\,F_s P(x)$. At every $g$-point any $x\in A$ gives $s$ and $F_s P(x)$ there. Thus $F_g(s\to P(x))$ there by the modal conversion. Apply $L_g(A)$ to $s\to P$ and pass the $F_g$ conclusion to $F_s$. This proves the test at each $s$-point.

## 2. The criterion

For an old predicate $D$, without any restriction on its type, support or persistence,
$$
 \begin{aligned}
        D(N)\subseteq B
        &\ \longleftrightarrow\ \exists r\in U\quad M\models L_r(D)\\
        &\ \longleftrightarrow\ M\models L_c(D).                    \tag{2}
 \end{aligned}
$$
Here $D(N)$ is the extension in the elementary submodel. For a predicate of $N$ given by a name, replace the predicate by its old flattening in the test. The flattening is $\lambda x.\,v\land\exists P\,(Z(P)\land P(x))$ for a name $Z$. It has exactly the prescribed extension in $N$ and the same current extension in $M$ by elementarity.

For the first equivalence recall the old-parameter characterization of $L_r$ for an arbitrary field in [dense-uniformity](dense-uniformity.md) §5, transported to $r$ as in [generic-ranks](generic-ranks.md) §2. Equivalently every old test $Y$ that can meet $D$ on $r$ can meet it there at some old input. Hence $L_r(D)$ implies that for each old name $X$ the old Boolean values of $D(X)\land X=a$ for old $a$ have join $[D(X)]$ after restriction to $r$. Indeed any nonzero part under $r\land[D(X)]$ can be conjoined with the name predicate to give the test. Genericity gives old membership whenever the name gives a member and $r\in U$.

Conversely below any old $s\ne0$ either $L_s(D)$ holds, or take the old witness $Y$ to the failure of the test and strengthen $s$ to the nonzero condition $s\land\exists x(D(x)\land Y(x))$. On this condition there must be a nonold $D$-member at every evaluation, since none of the old inputs can witness that existential there. Both alternatives are expressible in the trace. Thus if $D(N)\subseteq B$, some $s\in U$ passes $L_s(D)$.

For the last equivalence the implication to $L_c$ follows from (1), since $c$ is a dense restriction of every $r\in U$. Conversely if $M\models L_{c_0}(D)$, take a presentation of the old $D$ from index $i<0$ and evaluate the same statement at $j$ with $i<j<0$ by order indiscernibility. Its truth persists to $0$ by the outer box in $L$. The transported $c_j$ belongs to $U$. This argument applies to many other boxed tests of $c_0$ as well.

A direct check of the negative case is useful. If $X$ names a nonold member of $D(N)$ there is some $r\in U$ with
$$
         r\le [D(X)],\qquad r\land [X=a]=0\text{ for all old }a.  \tag{3}
$$
The alternatives of forcing one specified old equality or excluding every one form a trace dense set. Let $P(x)=r\land X(x)$. We have
$$
              \Box_v\forall x\,\neg d_v P(x),\qquad
              \Box_v\forall x\,F_v\neg P(x).                       \tag{4}
$$
In fact the existential with matrix $d_v P(x)$ persists on $v$, so any active occurrence would give an old witness by settlement and the old-witness rule. The second formula follows at every active point since $\neg d_v P(x)$ gives an active point with $\Box_v\neg P(x)$. Passing the second assertion to $c$ gives the pointwise premise for $L_c(D)$ with $\neg P$. Yet at every $c$-point some member of $D$ satisfies $P$, ruling out that conclusion.

In particular on **old names** $X$ the single test $L_c(X)$ says exactly that $X^U$ is old. If so (1) of [generic-shifts](generic-shifts.md) gives $\Box_c X(X^U)$, where the second argument now stands for the constant entity. Otherwise (4) gives $\Box_c\forall x\,F_c\neg X(x)$. Both statements concern the transported name and current evaluation. They do not classify arbitrary names of $M$ as if those names came from $B$.

## 3. New positions in the two branches

The following is an internal fact for any dense restriction $r$ of $p$.
$$
 L_r(J_p)\ \longleftrightarrow\ L_r(W_p),\qquad
 L_r(J_p)\ \Longrightarrow\ \Box_p\forall x(W_p(x)\to J_p(x)).    \tag{5}
$$
Suppose $L_r(J_p)$. At any $p$-point, if there is a first member $x$ of $W_p$ outside $J_p$, then all its predecessors are in $J_p$. Apply $\mathrm{WI}_p(C_x^p)$ to that persistent membership, giving $\Box_p(C_x^p\subseteq J_p)$. The subset rule gives $L_r(C_x^p)$. The cut passes $T_p$, so the reverse implication under dense restriction gives $L_p(C_x^p)$. This puts $x$ in $J_p$, impossible. The tests and density assumptions persist throughout $p$. This proves the second assertion and the forward direction, and the other direction follows by inclusion.

Consequently, for every old $p\in U$,
$$
 J_p(N)\subseteq B\quad\longleftrightarrow\quad W_p(N)\subseteq B. \tag{6}
$$
Apply (2) and (5) with $r=c$, or take the old condition in (2) and intersect it with $p$. In the positive case $W_p(N)=J_p(N)=J^0_p$ and even $W_p=J_p$ throughout $p$. In particular, if any old $W_p$-member fails $G_p$, both branches have new members in every generic evaluation containing $p$. Formula (5) also gives (6) for generic evaluations with no designated master.

## 4. A first new position must keep moving

Suppose $J_p(N)$ contains a first element $x$ outside $J^0_p$. Let $X$ be a name for $x$. The exact extension $J^0_p$ is admitted as the current cut at $x$. By [generic-ranks](generic-ranks.md) §4, on some old $r\in U$ below $p$ there is an old predicate $D$ given by the join of its guarded singletons on $r$. It is persistent on $r$ and passes $L_r$. In $N$ its current extension is the cut at $x$. Strengthen $r$ within $U$ so that at every $r$-point the current output of $X$ is in $J_p$ and its current cut there equals the extension of $D$. This uses the old Boolean value of that very formula. Intersect further with a condition from (3) excluding every old value of $X$. By (4), on $r$ we have
$$
        \Box_r\forall i\,F_r\neg X(i).
$$

At any $r$-point write $b$ for the current output of $X$. From $\mathrm{WI}_p(C_b^p)$ by restriction, current inclusion in $D$ and persistence of $D$ on $r$, obtain $\Box_r(C_b^p\subseteq D)$. At every subsequent $r$-point the transported $b$ remains in $W_p$. Thus the new output of $X$ cannot be strictly below it, by that inclusion. Eventually from every such point the output must differ from $b$ by the displayed avoidance, hence it must be strictly higher. In fact $F_r D(b)$ holds.

This also implies $\neg\mathrm{WI}_r(D)$ there. If WI held, current coextension and persistence of $C_b^p$ would give $\Box_r(D\subseteq C_b^p)$, contradicting $F_r D(b)$. The same proof works under **every dense restriction** $s$ of $r$, with $F_s$ and $\mathrm{WI}_s$ in the corresponding conclusions. The movement assertion uses the original comparison on $W_p$.

Thus the generic cut at the first new position has an old description with $L_r$ but
$$
                  \Box_s\neg\mathrm{WI}_s(D)
        \quad\text{for every dense restriction }s\text{ of }r.       \tag{7}
$$
This is stronger than failure of the boxed WI condition.

## 5. Reading the cardinal tests at the master

Take $q\in U$ on which the bounds $\eta,\lambda$ are constant as in [restricting-common](restricting-common.md) §5. Such conditions are dense by the same minimization in each cone. For $p\in U$ below $q$,
$$
        M\models L_c(W_p)\land T_c(W_p)
               \quad\longleftrightarrow\quad \mu_p<\eta .
$$
If the left side holds, move to an intermediate marked index by the argument of (2) using that both tests are boxed. Use an index late enough that $p$ is represented before it. Its old condition $c_j$ implies $p$ and both tests hold at $0$ with that guard. Now apply growth rule (3) of [restricting-common](restricting-common.md). Conversely if $\mu_p<\eta$ choose $r\in U$ below $p$ with $\mu_r>\mu_p$. Apply growth and restrict both tests to $c$.

Even without any master, if $\mu_p=\eta$ and $L_r(W_p)$ holds on some old $0<r\le p$, then for each old $0<s\le r$,
$$
                           \Box_s\neg\mathrm{WI}_s(W_p).
$$
Otherwise $b=s\land\mathrm{WI}_s(W_p)$ would be nonzero and old. Restriction gives $\Box_b\mathrm{WI}_b(W_p)$, since $b$ requires the original WI at each of its points. Persistence is inherited and (1) supplies $L_b(W_p)$. This gives growth, a contradiction. This argument does not replace “old” by an arbitrary dense condition.

## 6. Checks and limitations

DenseSubset, NarrowOverlap and SlidingRank check 19 internal lemmas, covering (1), the obstruction of (4), (5) and the movement in §4. GenericStep checks the eight earlier lemmas on the commitments of [generic-shifts](generic-shifts.md). The trace forcing and elementary arguments are mathematical. The master need not belong to the elementary submodel $N$. In particular (2) alone gives no formula within $N$ with which to take the collection of all old elements.
