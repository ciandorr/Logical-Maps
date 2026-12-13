# A constant regular cardinal on the old conditions

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

Continue [regular-measures](regular-measures.md), retaining the trace of a hypothetical separation and the old algebra $A$ below $v$. No directedness, atomicity, or distributivity hypothesis is needed for (1)–(9). In the notation of [restricting-common](restricting-common.md), there is now a **third height** with
$$
                          \mu_p\le\delta_p\le\kappa_p .
$$
The sets and ordinals in the argument are internal to the extensional trace. The evaluations $M_U$ are taken at external trace generics and the comparisons with them are mathematical arguments. [DenseRestriction.lean](../lean/DenseRestriction.lean) checks the internal DWI restriction and term image calculations, including the directed case of §3.

## 1. Stability under restriction

If $s\le p$ and $d_p s$, then at $s$-points
$$
             \mathrm{DWI}_p(H)\quad\longleftrightarrow\quad
             \mathrm{DWI}_s(H)                                    \tag{1}
$$
for fields persistent throughout $p$. For the forward implication apply DWI to $i\mapsto\Box_s P(i)$. A dense occurrence on $p$ of $\Box_s P(i)$ gives a dense occurrence on $s$ of $P(i)$, by reaching $s$ again. For the reverse use the pointwise boxes on $s$ obtained by restriction. At a $p$-point with $i\in H$, reach $s$ after any further $p$-point. Membership persists so there is a still further $s$-point with $P(i)$. This is the required $d_p P(i)$.

DWI passes to an image under a term, by testing against the composite on the original field. It suffices that the original field maps into the image currently and onto it throughout the guard. Apply this at $s$-points to the rank projection of [restricting-common](restricting-common.md) §2. On old trace orders $I_p$ this is an initial embedding into $I_s$ by §4 of that note. The projection is onto the cut of the projected label throughout $s$. Thus for old $0<s\le p$,
$$
                         \delta_s\ \ge\ \delta_p.                  \tag{2}
$$
Here $s$ is dense on $p$ by the old recurrence property. Every old position before $\delta_p$ still has DWI on its cut throughout $s$. This argument handles the case $\delta_p=\kappa_p$ as well.

## 2. A witness that prevents growth on one region

We prove
$$
       \forall p>0\ \exists\,0<r\le p\ \forall\,0<s\le r,\qquad
                              \delta_s=\delta_p .                 \tag{3}
$$
By §§5–6 of [regular-measures](regular-measures.md), for this particular $p$ there are a trace well-ordered field $D$ of length $\delta_p$, a nonzero old $r\le p$, and one old name $X$ with the following property. In **every** trace generic phase $N=M_U$ through $r$, write $a=X^U$ and use $T^{*p}$ for the old $p$-regular representative of $T$. In the algebra $\mathcal R_p(N)$,
$$
               D^{*p}(a)\ne 0,\qquad
               \{b\}^{*p}(a)=0\qquad (b\in D).                    \tag{4}
$$
The first inequality is a statement of possibility. We need not and do not assume $D^{*p}(a)$ true now. In the case $\delta_p<\kappa_p$ use the node with the matching current cut and possible strict descent, and for $\delta_p=\kappa_p$ use the regular code field of §6 there. Both constructions are uniform on $r$.

For any old $0<s\le r$,
$$
                   T^{*s}(z)=s\land T^{*p}(z)                     \tag{5}
$$
as a predicate identity. In fact $p$-regular membership persists on $p$, and its absence implies possibility of reaching permanent absence on $p$. This permanent absence can in turn be reached at an $s$-point by density. Hence the right side is $s$-regular and the trace is correct, proving (5). Take a generic through $s$. Both predicates and their identities transfer to $N$. The singleton tests in (4) continue to be zero for $s$, and the nonzero event continues to be possible by persistence and density. If $\delta_s>\delta_p$, the singleton family of $D$ indexed in length $\delta_p$ is a short sequence for $s$. By [regular-measures](regular-measures.md) §3 evaluated at $a$ with guard $s$, the supremum of these zero events would be nonzero. This proves the upper bound in (3) and (2) gives equality.

Consequently, in every trace generic $U$ we can choose $q\in U$ with the two homogeneous suprema $\eta,\lambda$ of [restricting-common](restricting-common.md) and with
$$
            \forall\,0<s\le q,\quad \delta_s=\xi,\qquad
                              \eta\le\xi\le\lambda,                \tag{6}
$$
where $\xi$ is itself an infinite regular initial ordinal. All these conditions are definable by comparison between indicated trace well-orders, so (3) indeed gives a dense requirement. We can also take the distributivity threshold $\theta$ of [trace-distributivity](trace-distributivity.md) on that region by refining. In particular there is no possibility of an unattained supremum for this intermediate height even in the low-distributivity case. If $\eta=\lambda$ then the common value is regular, even if $\mu_p$ never attains it. If $\xi=\lambda$, the upper height $\kappa_s$ attains that value on **every** $s$ under $q$.

## 3. What is measured by the height

Here is an equivalent test on old regular predicate objects. Fix $p$, and take a trace well-orderable set $D$ of such objects regular on $p$. Write $m_p(D)$ for the following condition. At every trace generic $N=M_U$ through $p$, for every current argument $a$ of the appropriate type,
$$
     D^{*p}(a)=\bigvee_{b\in D} \{b\}^{*p}(a)
                            \qquad\text{in }\mathcal R_p(N).       \tag{7}
$$
The indexing set is the old set, with no requirement of its admission in $N$. The right side requires an actual least upper bound among the regular events. Then
$$
                m_p(D)\quad\longleftrightarrow\quad
                         |D|_{\rm tr}<\delta_p.                   \tag{8}
$$
The implication from small size to (7) holds for arbitrary old elements by the short-join result.

For the other direction take a field $C$ and name witnessing (4) and let $f:C\to D$ be a trace injection. The following change of variable is useful. If $R$ is the $p$-regular representative of the graph, at each old $z\in C$ one has the entity identity $R(z,-)=e_p(f(z))$. Use the term decoder of [generic-ranks](generic-ranks.md) §3 to get a term $F$ with $F(z)=f(z)$ on all these old inputs, since the outputs are regular. For each trace subset $T$ of $D$,
$$
          C^{*p}(z)\land T^{*p}(F(z))=(f^{-1}T)^{*p}(z).           \tag{9}
$$
Both sides are regular by the laws of §2 of [regular-measures](regular-measures.md) and substitution of a term. They agree on every old input, so this is an identity even on new arguments. In the generic evaluation take the nonzero event $c=C^{*p}(a)$ of (4). It lies below $D^{*p}(F(a))$ and is disjoint from every singleton value at $F(a)$ by injectivity and (9). This violates (7). For an arbitrary well-orderable trace field use $D$ consisting of its regular singleton codes.

Under directedness throughout $p$, (7) is equivalent to the field
$$
                   D^{*p}(a)\land(\rho_p a=a)
$$
having exactly its old members at every generic through $p$. Indeed the regular event algebra at such a phase is two-valued. If a regular $a$ belongs to the field, a nonzero singleton event gives actual equality by Decode.fixed. Conversely if there is a trace injection as above, $F(a)$ can be taken regular by using $\rho_p F$ in (9), and gives an extra member in a generic phase. More directly for any $a$ satisfying $D^{*p}$, one has $d_p(a=\rho_p a)$. This follows on all arguments by regularity and the old traces, since $D$ consists of regular predicates. Regular membership then also holds on $\rho_p a$. If the latter is old it equals some $b\in D$, proving the singleton value is one. This is a criterion at the stated guard on **every** generic phase, stronger than having a single favorable phase.

## 4. Consequences for exact power fields

Use (6). If a trace ordinal $\gamma$ is less than both $\xi$ and $\theta$, choose an old label $z$ at length $\gamma$ in $I_q$ and use $S=C_z$ in the generic phase. This field has exactly its old members, DWI and persistent membership. Every current subset of $S$ is a trace subset by the simultaneous sign decisions of [trace-distributivity](trace-distributivity.md) §2. Conversely every trace subset is present by restriction of its regular representative. For such a subset $T$, $S\land T^{*q}$ settles both signs throughout $q$ on each original argument by old settlement and persistence. Apply [dense-powers](dense-powers.md) §1. Thus
$$
            \{\rho_q X:X\in\mathcal P_q(S)\}
$$
in $N$ consists of precisely the old images $\rho_q(S\land T^{*q})$ of the trace subsets. Here $\mathcal P_q$ is the settled power field, with necessary support on $q\land S$ and the two-sided decision test just on current arguments. Different $T$ have different images by the decisions. This precisely admitted field has an old singleton join on some $r\in U$ under $q$. Consequently no trace surjection from this power set onto $\lambda$ exists, by [generic-ranks](generic-ranks.md) §§3–5. If $\theta>\lambda$, [trace-distributivity](trace-distributivity.md) §4 gives well-orderability and $2^\gamma<\lambda$ throughout $\gamma<\xi$. In particular if $\xi=\lambda$ and $\theta>\lambda$ this is a regular strong limit, without requiring the lower bound $\eta$ to be equal to it.


## 5. A stronger power bound in the directed case

Suppose directedness holds throughout $p$ as in [regular-measures](regular-measures.md), and let $\theta$ denote a homogeneous distributivity threshold on a region below $p$ **on which the witness homomorphism is available**. To avoid ambiguity take $p=q$ in (6), with $\theta$ already chosen and directedness relative to $q$. The same argument works after dense restriction, since a persistent event possible on $q$ can be reached on any such restriction, and the directedness formula transfers by density.

For $\gamma<\min(\xi,\theta)$ there is no trace injection of $\xi$ into the trace power set of $\gamma$. Indeed take the homomorphism for $p$ of [regular-measures](regular-measures.md) into $A\!\upharpoonright r$, killing every singleton. Given such an injection, for each bit take the image of the set of indices with value one at that bit. Use distributivity to find a single nonzero condition $s\le r$ deciding all $\gamma$ Boolean values. For each bit the chosen side has image above $s$. The intersection of the chosen sides still has image above $s$ by preservation of short joins and complements. By injectivity at most one point survives, a contradiction.

If $\xi<\theta$ then moreover **all** these power sets are well-orderable in the trace, so $2^\gamma<\xi$ for each $\gamma<\xi$, even if $\lambda>\xi$. To see this put $Y=\mathcal P_{\rm tr}(\gamma)$ and use the uniform assignment $h_T$ into $A\!\upharpoonright p$ from [regular-measures](regular-measures.md) §8 for all nonempty trace subsets $T\subseteq Y$. The bit argument just given proves that below any condition one can refine to $s$ and find a $t\in T$ such that
$$
                            s\le h_T(\{t\}).
$$
For a fixed condition and $T$ such a $t$ is unique. Attempt to enumerate $Y$ without repetition by this partial rule at that condition on the successive remainders. The rule persists under strengthening. If there is no well-order, every attempt of ordinal length has nonempty remainder. By induction for $\alpha\le\xi$ the conditions admitting an attempt of length $\alpha$ are dense open. For a successor, refine and decide the next choice. For a limit intersect the earlier dense open families by distributivity and take the union of the compatible attempts at one condition, using uniqueness to form the graph by comprehension. At $\xi$ this contradicts the absence of an injection proved above.

The directedness transfer used here follows directly if $s\le q$ is dense on $q$ and the argument takes place at an $s$-point. A possible $\Box_s b$ on $s$ yields a possible $\Box_q\Box_s b$ on $q$ by 4, hence $d_q\Box_s b$ by directedness. Reaching $s$ again gives $d_s b$. This addresses the case when directedness is initially known for a larger guard.
