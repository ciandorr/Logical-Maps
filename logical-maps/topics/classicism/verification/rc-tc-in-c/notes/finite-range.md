# Finite range or a congruence failure, without Barcan

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

This strengthens the natural-number reduction of [exact-ranks](exact-ranks.md). The main theorem uses neither Barcan nor any choice principles. We still need a hypothesis on the presentations of current subsets. No deduction of that hypothesis from RC is known.

## 1. Statement

Fix a true $g$. Use an internal Peano field $S$ at all $g$ points. We assume persistence of membership, zero, successor, strict comparison and distinction between active points, and weak inextensibility on each strict cut. In particular this applies to the natural positions of [natural-cuts](natural-cuts.md). Write $\Box_g A=\Box(g\to A)$, and use $\le$ on propositions for necessary implication. For predicates $Y,Z$ on any one type, $\le$ means necessary pointwise implication, also on new arguments. Finiteness is internal throughout this note.

Suppose

* Every current subset of $S$ has an admitted presentation deciding the bit on every current member throughout $g$. Precisely, for each predicate $X$ there is a $Y$ agreeing with $X$ on $S$ now, and for all current $i\in S$, $\Box_g Y(i)$ or $\Box_g\neg Y(i)$.
* $\mathrm{Reps}(S)$ fails. This says there is no admitted field of predicate names containing exactly one representative of each subset of $S$ up to agreement there.

The following is one form of the result. For **any** proposition $p\le g$ consider the internal Boolean algebra of propositions below $p$ with top $p$. If even one admitted predicate $P$ on the number labels has an infinite set of values
$$
                     \{p\land P(i):i\in S\}                         \tag{1}
$$
as proposition **entities**, there is a Boolean congruence with no transversal on this interval. It is agreement on each member of a countable disjoint family in the sense of (4) of [exact-ranks](exact-ranks.md). Thus if TC holds on $t$, all (1) are finite. This includes $p=g$. Conversely an infinite algebra of propositions, or even an admitted graph enumerating infinitely many distinct such entities, does not by itself give the required $P$.

There is also a higher-type version. Take a type $\tau$ and an admitted predicate $A$ there necessarily supported on $g$. If a binary predicate $P$ gives infinitely many distinct predicates
$$
                    \lambda x.\, A(x)\land P(i,x),\qquad i\in S,   \tag{2}
$$
then a congruence fails TC on the Boolean algebra of all predicates below $A$. The convention for (1) just omits the argument $x$. In particular an infinite enumeration **by terms** in either algebra yields the conclusion. A family specified by a graph also suffices if for each original index the value as an entity continues to be the graph value throughout $g$.

## 2. A first occurrence calculation

Suppose for now that the values of a term $E(i)$ on some infinite admitted subset $I$ of $S$ are nonzero disjoint elements of the algebra under consideration, either propositions or predicates. We include the mask by $p$ or $A$ in $E$. In the predicate case, nonzero means that at some accessible point there is an argument satisfying $E(i)$, by Intensionality. Thus the occurrence is active. A disjointness assumption on the original values is a necessary incompatibility even on later arguments.

Take a presentation $J$ of $I$ as in §1. Use the test
$$
 L(i,x)=E(i,x)\ \land\
             \forall j\in S\ (j<i\to(J(j)\to\neg E(j,x))).
$$
Use $S'=S\cap J$ as the field of indices. For propositions omit $x$. At every active point at most one index in $S'$ passes $L$ at a given argument, by linearity. Moreover for each **original** $i\in I$,
$$
                             L(i)=E(i)                              \tag{3}
$$
as entities. Indeed on every current earlier $j\in S$ the implication
$$
                   \Box_g\forall x(E(i,x)\to(J(j)\to\neg E(j,x)))
$$
holds. For $j\in I$ use disjointness, and otherwise use the decision by $J$. Weak inextensibility of the cut before $i$ applies to that test with the universal quantifier over arguments inside. It carries the implication to every earlier index at each active point. Off $g$ the mask is empty. This proves (3). The use of the earlier indices in $L$ is important because $J$ says little about indices that can be new at a later point.

Use on the interval the congruence
$$
           z\sim y\quad\Longleftrightarrow\quad
                    \forall i\in I\quad L(i)\le (z\leftrightarrow y).
                                                                    \tag{4}
$$
The equivalence on the right within the necessary implication is pointwise. Equivalently the symmetric difference lies in the ideal of elements disjoint from every original $L(i)$ for $i\in I$. Given any subset of $I$, use a settled presentation $Y$ as in §1, and form
$$
             Z_Y(x)=g\land\exists i\in S'\ (L(i,x)\land Y(i)).
$$
For any current $i\in I$, throughout $g$ the membership $i\in S'$ persists. Uniqueness of the index gives $L(i)\le(Z_Y\leftrightarrow Y(i))$. Thus $Z_Y$ is constant in sign on every one of the present disjoint pieces and codes the desired subset. These statements also follow from §4 of [exact-ranks](exact-ranks.md) for propositions. If a transversal of (4) existed, keep the representatives constant on each present piece. Send each $z$ retained to the predicate
$$
                            i\mapsto (L(i)\le z).
$$
It has the intended bits by nonzero support. Two retained representatives giving the same bits would agree on each piece, hence be identical. This yields $\mathrm{Reps}(S')$.

Finally $I$ is in admitted bijection with $S$. For each $n$ take the next unused index of $I$ after its first $n$ members, which exists since $I$ is infinite. Ordinary induction and finite histories give a unique graph and increasing enumeration. No $i\in I$ can be skipped since only finitely many numbers precede it. For any present bijection $F$ from $S$ onto $S'$ the term
$$
                    X\mapsto \lambda n.\exists i\in S'\,(F(n,i)\land X(i))
$$
takes a system of representatives on $S'$ to one on $S$. Coverage uses the image in the other direction. Agreement of two results implies agreement of their inputs on $S'$, hence identity of the inputs and then identity of the outputs. The graph $F$ is the same parameter throughout the construction. It need not transport as a bijection. This contradicts the hypothesis.

## 3. Producing the disjoint family by Boolean operations

It suffices that the masked values in (1) or (2) be infinite. We give details because a graph enumerating disjoint values obtained entirely by current choice would not suffice for §2.

First form one new term family $E(i)$ whose values contain the masked values and the relative unit and are closed under the finite Boolean operations, with all values still in the interval. Use the natural labels as codes for expressions. For example take zero for the unit, $3n+1$ for generator $n$, $3n+2$ for the relative complement of expression $n$, and $3(k+1)$ for the meet of the two expressions at the inverse pairing of $k$. Use the ordinary triangular pairing, for which both coordinates are at most $k$. All expression dependencies are on smaller numbers. The operation on the interval used for complement is intersecting the unit with the negation. For predicates use pointwise operations.

One may compute an initial segment of the values by a graph satisfying the equations **as identities of entities**. It exists by induction appending one pair, and any two computations agree on overlaps by induction. The arithmetic and pairing operations on present inputs persist by their finite recursions on the number system, or for inverse pairing by uniqueness from the forward equations. For the values use strong induction with the assertion that there exists an entity which is the computed value now and is still the computed value under $\Box_g$. For a compound expression use the witnesses on its constituents, the term for the operation, and the recursion equation valid at every active point. For a generator use the given masked term on its preserved numerical input. This gives persistence on each current label separately. Abstract $E(i,x)$ by existentially quantifying the computed value and applying it at $x$, masking by $g$. Consequently the resulting predicate at each original label is exactly the computed entity by Intensionality and support. For propositions use the computed truth itself in the existential. The argument works through every internal finite length. There is no infinite simultaneous comprehension of a graph of chosen future entities.

Call the current range $\mathcal B$. It is an infinite Boolean algebra with a surjection from $S$. Call $b\in\mathcal B$ large if $\{b\land y:y\in\mathcal B\}$ is infinite. Starting with the unit, for each large $b$ choose the **least** index $j$ splitting it into two nonzero parts by $E(j)$. Such an index exists, for otherwise there would be only two restrictions. At least one part is large since restriction to $b$ is determined by its two restrictions to the parts. Keep the first large part in a fixed order and put the other part on a list. Repeat by ordinary recursion on the present numbers. All requests are determined by the previous **entity** $b$ and the fixed data, using ordinary admitted graphs. The list is infinite, nonzero and pairwise disjoint by the nested remainders. Assign to each listed part its least code under $E$. The set $I$ of these codes gives exactly the hypothesis of §2 with the **term** $E$, even though the recursion selecting the subfamily is only current.

This proves both versions. The proof has used finite operations and actual induction. No witness for a possible existential was pulled back by a Barcan law.

## 4. Local finiteness, including the modal operator

Keep the two hypotheses of §1. Suppose TC holds on $t$. Given finitely many propositions supported by $g$, the Boolean algebra they generate **with**
$$
                           a\mapsto g\land\Diamond a
$$
is internally finite. Indeed add a unary symbol for this operation to the expression coding of §3 and mask all outputs as before. The computed entities at original indices persist as computed values, exactly as in that proof. Hence the range of the resulting term is finite by §1. More generally one may start with a family given by a term on $S$, include any fixed finite collection of operations on the interval given by terms with parameters and of ordinary finite arities, and apply the same proof. For an operation use a tag and a numerical code of a tuple of prior indices. The interval can always be enforced by masking. In this sense there is local finiteness for more than just the modal operators.

For predicates the same argument works with TC on the indicated predicate sort. For instance, with TC on predicates on propositions, take the term family
$$
                        n\mapsto\lambda x.\, g\land E^g_n(x)
$$
of exact change ranks from [exact-ranks](exact-ranks.md) using $S$. Under failure of Vicinity here, it already has distinct members on all current $n$ by exact attainment. In fact in that special case current coverage alone would suffice to transfer representatives, by coding a subset of $S$ on all propositions having one of the selected ranks and reading it back on propositions of each rank. That simple argument would not give the general result for possibly disjoint families whose current extensions can all be empty.

For intuition on the modal assertion, the finite Boolean algebra in the first paragraph has a finite set of atoms. Each atom has an active occurrence, and at each active occurrence exactly one of the original atoms holds. The latter assertion for internally finite lists can be seen by taking their finite joins by the Boolean computation, with necessary equivalence to the existential on the finite list. This last fact follows by finite induction on adjoining entries using the finite predicate for the list. Alternatively, without using any statement about transported atoms individually, all necessary calculations with the algebra can be made in its internal finite atom presentation. The relation $aRb$ on its atoms given by $a\le g\land\Diamond b$ is reflexive and transitive by S4. Each element is the join of the atoms it contains and the masked possibility preserves finite joins, by the binary law and finite induction. Thus in this presentation possibility corresponds to existence of a successor. This reduces each such generated algebra to an internal finite S4 frame. This does not give a single finite frame for all parameters.

## 5. Uniformity for numerical tests

Still assuming TC at $t$, for any formula $\phi(i)$ with arbitrary typed parameters there is a true $q\le g$ on which **all present** numerical instances retain their current signs. Indeed the values $g\land\phi(i)$ on current $i\in S$ are finite in number. Intersect $g$ with their finitely many signed truths, using Boolean meet by finite induction. The result is true and below the required signs in necessary implication. This works also for each fixed tuple of numerical variables by pairing, or for finitely many formulas jointly by intersection. Existence of such a $q$ does not imply that the set of their currently true instances at a later $q$ point consists only of old numbers.

Another consequence concerns an arbitrary test $V(j)$, with parameters. There is a present bound $b\in S$ with
$$
  \forall i\in S\ (i\ge b\ \longrightarrow\
       \Box_g[(\exists j\in S\ (b\le j\land V(j)))\to
                            \exists j\in S\ (i\le j\land V(j))]).
$$
The family of events on the right, parameterized by the lower bound $i$, decreases since numerical order persists. It has finite range and thus attains its least member. In particular if a later occurrence of $V$ has a greatest index at least $b$, that greatest index is at least the image of every current index. For a single-valued numerical test this excludes infinitely many different current arguments ever being its unique output. For an arbitrary possible future list of numbers it similarly bounds the range of original lengths at which the list can become finite. In these last applications the list or numerical test must be specified by a fixed formula on transported parameters.

## 6. Extent of the checks

[FirstEvent.lean](../lean/FirstEvent.lean) checks the first-occurrence reduction for propositions, retention by WI, inheritance of settled presentations on a subfield and the transfer of representatives by any admitted bijection. It uses [RankCodes.lean](../lean/RankCodes.lean) for the congruence and selection argument. The parallel predicate version, the internal expression coding and finite Boolean arguments are mathematical proofs. The theorem permits a branch in which all these ranges are finite. It neither establishes that a separation gives the two hypotheses of §1 nor rules out failures at higher types when these hypotheses do hold.
