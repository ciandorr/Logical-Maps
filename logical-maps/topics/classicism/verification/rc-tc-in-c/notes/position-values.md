# Values on subsets of an order without a first new position

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

The conclusions in this note apply even in the no-extra case of [dense-powers](dense-powers.md) §5. They do not assume any current weakly inextensible field representing the entire old common order. We use weak inextensibility of its **proper** segments.

## 1. Setting and results

Use an old atom $p$, principal evaluation $N$, and $\mu=\mu_p<\kappa_p$. Use $I=J_p^0$, $y$ the first old $G_p$ position beyond $I$ and $S=C_y$. All hypotheses and facts here follow as in [dense-powers](dense-powers.md) §§3–4. In particular
* $\mu$ is an infinite regular initial ordinal in the trace, $I$ has that length, and $S(N)=I$ exactly.
* $S$ is a branch supported on $p$, it has $L_p$, and all proper segments at members have WI throughout $p$. In $N$, $S$ does **not** have WI. Otherwise $\mathrm{WI}_p(S)$ holds throughout $p$ by atomicity and $y$ would be in the common part.
* Every admitted relation in $N$ on any fixed finite power of $I$ agrees there with a trace relation and conversely. Each such trace relation has an old lift, persistent with persistent negation on $S$ between $p$-points. First-order diagrams relativized to $I$ lift to $S$ throughout $p$ by the old join calculation. See [boundary-branching](boundary-branching.md) §3. All mentions of membership on a lifted subset are restricted to $S$.

An event necessarily implies $p$. Its persistence means $\Box_p(a\to\Box_p a)$. Write $\mathcal A_N$ for the Boolean algebra of **all** events of $N$, ordered by necessary implication. Unlike the old algebra restricted to $p$, this algebra is far from two-valued.

Here are the conclusions.

1. Some nonzero event $q$, false at the source, carries a unital Boolean homomorphism from the trace power set of $I$ into $\mathcal A_N\!\upharpoonright q$, killing every bounded set and preserving suprema of every trace sequence of length below $\mu$. Its graph can be read in the trace by coding the propositions of $N$ as old names. It is nontrivial on every nonzero restriction. An assertion that it is admitted in $N$ requires a separate argument.
2. If $\mathrm{DWI}_p(S)$ fails, $q$ can be taken persistent with **all** the values of the homomorphism persistent. If instead DWI holds, one can arrange that $q$ eventually becomes permanently false densely, and the homomorphism on presentations of subsets is **admitted in $N$**.
3. If $\mu$ is a successor cardinal in the trace, every nonzero part of $q$ has an antichain of nonzero events of current order type $\mu$ in $N$. In the persistent version one obtains persistent cells on each persistent part. We do not assert that the antichain covers that part or has all its subfamily joins.
4. With directedness on $p$ at the source and failure of DWI, the trace carries a uniform $\mu$-complete ultrafilter on $I$, and for every $\beta<\mu$ we have $2^\beta<\mu$ in the trace. The case $\mu=\omega$ is possible under these conclusions. Failure of DWI follows from directedness and a Barcan assumption on the forest sort. No normality of this ultrafilter has been established here.

## 2. Producing an output beyond every current position

Take an event $q$ and a predicate $Z$ on the forest sort with the following properties. Require $q$ possible and throughout $q$ a unique output of $Z$ belonging to $S$. For each original $a\in I$ require
$$
             \Box_q\forall z\, (Z(z)\to a\prec z),                 \tag{1}
$$
where $\prec$ is the forest comparison. Thus $q$ is false at the source since the output here would itself be an original position. These demands concern a fixed output predicate, not the perpetuation of any current assertion about all members of $S$.

For general existence use a witness $P$ to failure of WI. Each current $a\in S$ has $\Box_p P(a)$ but
$$
                      q=p\land\exists z\in S\,\neg P(z)
$$
is possible. For the output take the first such failure in $S$ there, including $q$ in the test. Restriction of the forest order to this branch gives an internal well-order at each $p$-point. Each original $a$ stays in $S$, and all later predecessors of $a$ have $P$ by WI on $C_a$ at the source. Thus (1) holds.

If DWI holds we can use the same construction. Applying DWI to $\Box_p P(-)$ gives
$$
            \Box_p\forall i\in S\,d_p\Box_p P(i).
$$
Consequently $L_p(S)$ gives $d_p\Box_p\forall i\in S\,P(i)$ and hence $d_p\Box_p\neg q$. Here $d_p b=\Box_p\Diamond_p b$.

If DWI fails there is a stronger construction. Use [forced-order](forced-order.md) §1 with $c=g=p$ at $y$. The strict predecessors all pass WI, hence DWI. The criterion there gives a node $x$ having the same current predecessors as $y$ with $\Diamond_p(x\prec y)$. Put $q=S(x)$ and $Z(z)=(z=x)$. This gives a persistent $q$ and (1) holds by persistence of all the original comparisons $a\prec x$. Nothing here requires $\mathrm{WI}_p(C_x)$. In particular, the witness $x$ may fail to belong to the current order $H_p$.

## 3. The Boolean homomorphism

For $T$ a trace subset of $I$ use the old regular representative $T^*$ and put
$$
             h(T)=q\land\exists z\,(Z(z)\land T^*(z)).
$$
The diagram transfer and uniqueness of the output give the Boolean operations, including complement relative to $q$. A bounded $T$ has value zero by its lifted bound and (1). In the persistent case membership in $T^*$ on $S$ persists and the same entity $x$ is used throughout, proving persistence of all the events $h(T)$.

For $d\in I$ and a trace relation with sections $T_j$, $j\prec d$, use the lifted relation as a term family. Its section at an original $j$ agrees with $T_j^*$ on $S$ throughout $p$. The value of the union is the event
$$
           q\land\exists z\,(Z(z)\land\exists j\prec d\,T^*(j,z)).
$$
This event is the supremum in $\mathcal A_N$ of the individual $h(T_j)$ for **original** $j\prec d$. It bounds each by persistence of comparison. Given a bound $u$, take the test
$$
                (q\land\exists z\,(Z(z)\land T^*(j,z)))\to u .
$$
It holds throughout $p$ at each original $j\prec d$. WI on $C_d$ gives the universal assertion throughout $p$, which is the required bound. Thus neither an application of WI to $S$ nor completeness of $\mathcal A_N$ is involved. Meeting with any event below $q$ preserves these suprema by Boolean adjunction.

For the trace interpretation of the graph, use old predicates necessarily singleton throughout $p$ and empty outside. Every element of $N$ has such an old name by restriction of its name on $v$. They are unique. If two old names have the same output there, their coextension is a statement on old parameters and so holds throughout $p$, giving identity by support and Intensionality. All terms and comparisons of the output elements of $N$ are trace operations or tests on these codes, using the name calculations of [truth-tests](truth-tests.md). In particular one can use names for $q,Z$ and constant names on $T^*$ in the formula for $h$. This also proves the trace assertion about its kernel, a proper ideal containing the bounded sets and closed under unions indexed by proper segments.

If DWI holds, for a current subset represented by $X$ take any settled part $Y$ of $S$ agreeing with $X$ on $S$ now. Such a part exists since the trace representative restricted to $S$ works. Use $\rho_p Y$ in place of $T^*$ in the calculation of $h$. By [dense-powers](dense-powers.md) §1 this regularization is uniquely determined. It agrees throughout $p$ on $S$ with $T^*$, since for the specific settled part $S\land T^*$ both signs on $S$ persist. Thus an ordinary graph in $N$ given by existential quantification over the suggested parts has the desired value on every input and depends only on the subset of $S$. This proof does not give a graph for the case of DWI failure.

## 4. Successor cardinals

Suppose $I$ has length the successor cardinal of $\beta$ in the trace. Fix $d\in I$ at position $\beta$, with strict segment $H=C_d$. For every $z\in I$ there is a trace injection from the strict segment before $z$ into $H$. Use RC in $N$ to take a simultaneous family for these inputs as in [boundary-branching](boundary-branching.md) §3. The resulting ternary graph on $I$ is a trace relation $F(z,i,j)$ and its lift works on $S$ with $H$ interpreted as the strict segment at $d$. In particular this test is simultaneous **including** whenever the output $z$ in (1) is reached.

Fix a possible $u\le q$. Define the cells
$$
        a_{ji}=u\land\exists z\,
                (Z(z)\land i\prec z\land j\prec d\land F^*(z,i,j)).
$$
For every original $i\in I$ some original $j\prec d$ has $a_{ji}$ possible. Indeed by (1) there is a possible instance with a $j\prec d$, and WI of $H$ pulls such an index back to the source. For fixed original $j$ the cells are disjoint on distinct original $i$ by persistence of their inequality and the injection law. The current relation of possibility of these cells is admitted in $N$. By regularity against current graphs on $I$, one $j$ has a cofinal set of $i$ with possible cells, or else the least bounds of the rows would be cofinal. This set has order type $\mu$. The cells themselves are given by a term and on those indices form an admitted copy of this order in $N$. Persistence under the additional hypotheses follows from the same fixed output and the lifted relation. This proves 3 of §1.

In the example of $\mu=\omega_1$ in the trace the injections use just the internal natural numbers for $H$. A single one of those numbers then has $\omega_1$-many incompatible ways to occur as the image of an original position. This conclusion about the varying map is stronger than mere ill-foundedness of a potential position order. The proof has no control over the indices $i$ of all values at a later point. The attempted lifting on $i$ would require exactly the missing WI on the domain of the injection. This is why the joins in [boundary-branching](boundary-branching.md) §2 have not been inferred.

## 5. Directedness and relative Barcan

Assume directedness on $p$ at the source, meaning $\Diamond_p\Box_p a\to\Box_p\Diamond_p a$ for all $a$. Suppose DWI fails. Then for the persistent construction of §§2–3, $h(T)$ and $h(I\setminus T)$ are persistent, disjoint and have union $q$. If both possible they would be possible together by directedness. Hence every value is either zero or $q$ as an entity. The trace graph of $h$ gives a trace ultrafilter on $I$ by taking the preimage of $q$. Its completeness on trace families indexed by shorter ordinals follows from the supremum assertion. It is uniform since bounded sets are excluded and $\mu$ is regular. For $\beta<\mu$, the trace power set of $\beta$ is well-orderable by [settled-parts](settled-parts.md) §4. An injection into this power set from $I$ is impossible, since the intersection of the measure-one sides of all the bit tests would have at most one member. This proves $2^\beta<\mu$. A trace nonprincipal ultrafilter on $\omega$ is allowed by the statement, and the higher-cardinal conclusion concerns the trace universe.

Here is a useful internal criterion. At a point with $g$ true let $D$ be a field at sort $\alpha$ whose members persist on $g$, and whose distinct members stay distinct throughout $g$, requiring this latter rule at every active point. Use directedness on $g$ at the starting point. Under the relative Barcan test
$$
        \forall P^{\alpha t}((\forall x\,\Box_g P(x))
                                        \to\Box_g\forall x\,P(x)),
$$
we have $\mathrm{DWI}_g(D)\leftrightarrow\mathrm{WI}_g(D)$.

Indeed, by DWI if $\Diamond_g D(x)$ then for some current $i\in D$ we have $\Diamond_g(x=i)$. Otherwise apply DWI to the inequalities with $x$ and evaluate at $x$ where it lies in $D$. By NI and directedness, the equality remains possible at every active point. Where $D(x)$ holds the two members cannot differ, by persistent distinction. Thus $\Box_g(D(x)\to x=i)$. Given a test $P$ with $\Box_g P(i)$ on the current $D$, for every $x$ this proves $\Box_g(D(x)\to P(x))$, with the impossible case immediate. Use the Barcan test. The other direction needs no assumptions by 4. This applies to $S$ by the forest laws, proving the last claim of §1.

## 6. Checks and limits

[GapValues.lean](../lean/GapValues.lean) checks the witness transfer using WI only on the smaller sort, the cofinal row, antichain and persistence conclusions, the small supremum argument and the directed decision. [PresentLift.lean](../lean/PresentLift.lean) checks the directed Barcan criterion in §5. [DenseExact.lean](../lean/DenseExact.lean) provided the predecessor criterion used in §2. The trace constructions, the existence of the simultaneous injection family and the applications to sizes are mathematical deductions. This argument has not eliminated a case of the general implication without adding hypotheses. In particular the relative Barcan and directedness rules, and the existence of an old atom, have not been deduced from C and RC.
