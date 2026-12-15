# A first omission need not be the image of a fixed argument

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

This strengthens [dense-powers](dense-powers.md) §4. In particular there is an additional obstruction in its first alternative, where an extra position in the current order can eventually become equal to the old endpoint. We use the unboxed versions of the schemas.

## 1. An elementary initial segment at every omission

Take an old $p>0$, with $\mu=\mu_p<\kappa_p$. Let $y$ be the old $G_p$-member at position $\mu$, $S=C_y$ and $I=J_p^0$. Throughout $p$, $S$ is a subbranch of $J_p$ with $L_p(S)$. Its old trace is $I$ in order. In any trace generic phase through $p$, $S$ has exactly $I$ as extension. For finite-arity trace relations on $I$, restriction of their old regular representatives to $S$ gives the first-order diagram throughout $p$ on old tuples. Both signs of every first-order formula with variables in $S$ persist between active points. This is the old-join reasoning of [moving-boundary](moving-boundary.md) §3 and [dense-branch](dense-branch.md) §4.

Work in such a generic phase $N$. Suppose a branch $B$ satisfies
$$
   \forall i\,(S(i)\leftrightarrow B(i)),\qquad
              \mathrm{WI}_p(B),\qquad B\ne S .                    \tag{1}
$$
Only the current WI test is needed. Since $S$ persists, testing it in WI gives $\Box_p(B\subseteq S)$. The two predicates are supported on $p$. Hence
$$
                            q=p\land\exists z\,(S(z)\land\neg B(z))
$$
is a nonzero event, false now. At **each** $q$-point let $z$ be the first $S$-member outside $B$ at that point. There $B$ has precisely the strict predecessors of $z$ in $S$ as its extension. The description uses the current least omitted member, whose identity may change.

At every active point the inclusion $B\subseteq S$ is elementary for the lifted first-order language of the order and trace relations. Indeed for each fixed formula $\phi$ with the indicated interpretation one needs
$$
       \exists b\in S\ \phi^S(\bar a,b)
                    \ \Longrightarrow\ \exists b\in B\ \phi^S(\bar a,b)
                                                              \tag{2}
$$
on all tuples from $B$. At every original tuple from $I$ this holds throughout $p$. Either the antecedent is permanently false or a specific old witness belongs to $B$ permanently. To get the assertion for arbitrary later inputs, apply current WI on $B$ one coordinate at a time, taking the previously transferred coordinates universally quantified in $B$ in the test for the next coordinate. This proves the witness test, hence elementarity. Only the present agreement and persistence were used. No condition concerning the motion of an endpoint is required.

In particular at $q$ the first omitted position has a nonempty strict segment with no last element. Thus
$$
                              \mu>\omega .                        \tag{3}
$$
Otherwise the first-order statement that every nonleast position has an immediate predecessor holds throughout $p$ on $S$, contradicting the description of that position. This proof also works if the nonzero event is only transient.

## 2. Normality for the first omitted position

For $T$ a trace subset of $I$ put
$$
 h(T)=p\land\exists z\,(\operatorname{First}(S,B,z)\land T^*(z)),
$$
where $\operatorname{First}$ says $z\in S$ and $\forall i\,(B(i)\leftrightarrow S(i)\land i<z)$. Its domain of existence is exactly $q$. By uniqueness of the first omission and transfer, this is a unital Boolean homomorphism into the algebra of **all** current propositions below $q$. It kills bounded subsets by permanence of all the original members in $B$ and the lifted bounds.

If every $z\in T$ in the trace has an $i<z$ with $F(z,i)$ for some trace relation $F$, then, with $T_i=\{z\in T:i<z\land F(z,i)\}$,
$$
                              h(T)=\bigvee_{i\in I} h(T_i)          \tag{4}
$$
in this raw algebra. Suppose $u$ is an upper bound of all the displayed values. For each original $i\in B$, throughout $p$,
$$
 \big[\exists z\,(\operatorname{First}(S,B,z)\land T^*(z)
                  \land i<z\land F^*(z,i))\big]\to u
$$
by the lifted definition on $S$ at that particular $i$. WI on $B$ gives it for every member at every later active point. Wherever $h(T)$ holds, the lifted regressive demand on the first omitted point has a witness in $B$. Thus $h(T)\le u$. The other inequality is immediate. This proof does not require the value of the formula defining the first omission to persist.

The kernel is a normal ideal with respect to trace subsets and functions. For a diagonal union of null sets use (4) with membership in the corresponding earlier indexed set. In addition, complements of trace clubs are null. At any first omission the lifted club is cofinal strictly below that position by §1. Now apply lifted closedness. In particular the map preserves joins along all shorter ordinal lengths. One can also see this directly by using (4) above the initial interval indexing the family and discarding that bounded interval.

There is a uniform trace version of this statement, including in the nonatomic case. Take an old name for $B$ and a nonzero old condition $r\le p$ in the generic requiring its output to satisfy (1) and the branch condition. These are assertions on the current output, including all the quantifiers and modalities in the tests. At every generic through $r$ the above argument applies. Use the algebra of old proposition names modulo coincidence of their outputs throughout $r$, with operations given by Boolean operations of the outputs. Compare by the value of necessary implication on the outputs. This is the construction of [regular-measures](regular-measures.md) §4 **without** the restriction to regular outputs. Use the interval below the name of $q$ as top. It is nontrivial since all these evaluations have $q\ne\bot$. The formula defining $h$ on the named $B$ now gives one trace map. Test Boolean operations and both bound comparisons for (4) at every generic through $r$. Any violation of a comparison of named outputs would be an old condition met by a generic. In this way the ideal itself is a trace set. In particular this conclusion does not require every subset of $I$ admitted in a generic to be a trace subset.

In the case $\mathrm{DWI}_p(S)$ the event $q$ has $F_p\neg q$. Apply DWI to $\Box_p B(i)$ on current members of $S$. Then apply $L_p(S)$ as in [dense-powers](dense-powers.md) §2. Thus even directedness of the guard would not by itself turn the homomorphism of (4) for this $q$ into a homomorphism to a two-element interval. It is important here that (4) uses all events.

## 3. Consequences for the current height

In the situation of §1 let $H_p$ be the current branch of forest nodes whose strict cuts pass WI at the source. If $H_p$ strictly extends $S$ in extension, it has a first extra node $b$. Then $C_b$ agrees now with $S$, and it has WI. Thus either $b=y$ by identity of their cuts, or §§1–2 apply with $B=C_b$. In particular at an old atom, where $\mathrm{WI}_p(S)$ fails at every active point by atomicity, a strict extension always gives (3) and (4). This includes the case $\mathrm{DWI}_p(S)$ where $d_p(b=y)$ and there need be no occurrence of $b<y$.

Without atomicity the same conclusion holds whenever the present $\mathrm{WI}_p(S)$ fails. If $\mu_p=\eta$ on the region of [restricting-common](restricting-common.md) and $\mu_p<\kappa_p$, this failure holds throughout $p$. In fact a nonzero old $s=p\land\mathrm{WI}_p(S)$ would give WI on $S$ relative to $s$ throughout $s$, by ordinary restriction. The projection into the forest at $s$ then takes $y$ to an old common member still at position $\mu_p$ in $I_s$, by $L$ restriction and the initial embedding, contradicting maximality of $\mu_p$.

For clarity, assume now
$$
                         \mu_p=\eta=\omega<\kappa_p .
$$
In every generic phase through $p$ the current order $H_p$ must have precisely $I$ as extension by (3). Consequently throughout $p$ in the original $M$ one has equality in extension
$$
                       H_p=W_p=J_p=S=\operatorname{Nat}_p .        \tag{5}
$$
The assertion on $H_p$ transfers since a failure on the old parameters would be a nonzero old condition with a trace generic. Between $S$ and $H_p$ are $J_p,W_p$. For the last equality, in every generic the common natural subbranch has old members exhausting $I$ and is included in $S$ there, using [natural-cuts](natural-cuts.md) §1 or the first-order natural order on $S$ and induction. Equivalently, at every active point $S$ is a nonempty initial chain with no last element and each nonleast member has an immediate predecessor. It contains all finite positions by successor closure. If it had any others, the least such would have to be a successor of a finite one, impossible.

If $\mu_p=\omega<\kappa_p$ without maximality, the same proof shows that any strict extension of $S$ by $H_p$ can start only at $y$ itself. In fact at each active point one has
$$
         H_p\text{ extends }S\text{ strictly}
                         \quad\Longleftrightarrow\quad
                            \mathrm{WI}_p(S).
$$
For the implication from left to right use (3) at generics as above and transfer on old parameters. For the converse $y\in H_p$ follows directly. This identifies the possible change under strengthening the guard.

## 4. Checks

[VariableCut.lean](../lean/VariableCut.lean) checks the variable first-omission obstruction and the regressive lifting in (4), using [CriticalCut.lean](../lean/CriticalCut.lean). The elementary initial segment statement for arbitrary formulas, interpretation of the trace and comparison across guards are mathematical arguments. In particular (5) leaves open a branch consisting precisely of the natural positions with WI failing on the full branch. No contradiction in that case is asserted.
