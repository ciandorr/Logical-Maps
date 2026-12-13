# Uniform visibility of regions and the ordinal alternative

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

Work with $\le$ meaning necessary implication and $T$ the field of truths $u$ with $\Diamond u\le u$. Call a proposition $c$ visible if there is one true $v$ with
$$
            v\le\Diamond d\qquad(\Diamond d,\ d\le c).           \tag{1}
$$
This is visibility at the starting point and concerns **all** possible subparts, not just a specified family. Say $V$ holds if $\neg\Diamond u$ is visible for every true $u$. The stronger version requires this for every presently false $c$.

## 1. Order interpretation

For any $x$, a truth $v$ satisfies (1) for $\neg x$ iff
$$
              \forall z\in T\quad z\le x\ \lor\ v\le z.           \tag{2}
$$
Forwards, $z\not\le x$ gives the possible part $z\land\neg x$, whose possibility implies $z$. Backwards take $z=\Diamond d$, which cannot imply $x$ when $d\le\neg x$ is possible. The truth $v$ in (1) may be replaced by $\Diamond v\in T$ by 4. Thus linearity of $T$ suffices for $V$ by taking $v=\Diamond u$ in (2) for $x=\Diamond u$.

In (1), every inequality of two predicate entities necessarily supported on $c$ holds throughout $v$. Their difference has a possible instance on $c$ if the predicates differ, by Intensionality. Throughout $v$ such an instance is still possible by applying (1) to the proposition asserting its existence on $c$. Identity at a $v$ occurrence would persist against such an instance. This argument works at any type. More generally $v$ settles every test $\Diamond(c\land X)$, with any parameters, in the sense that either it or its negation holds throughout $v$.

In the absence of Vicinity, the stronger version of $V$ implies that $T$ is a basis of all truths. For each true $x$ use (2) on $\neg x$. If no $z\in T$ refines $x$, the $v$ in (2) refines all of $T$, giving Vicinity. Conversely $V$ and the basis property imply the stronger version, by restricting (1).

## 2. Rank levels

Use the standing assumptions of [pressing-down](pressing-down.md) and assume the **weak** assignment of [ordinal-bounds](ordinal-bounds.md). Use $k$ there on all possible propositions. Thus $k(\Diamond d)=k(d)$ by 4, ranks increase weakly on narrowing, and they are cofinal on truths. Every possible $d$ admits a threshold for being seen, since
$$
            k(y)>b(\Diamond d)\quad\Longrightarrow\quad
                                 y\le\Diamond d.                   \tag{3}
$$
The rank $k(y)$ presupposes $\Diamond y$. If $y$ fails the displayed comparison, it misses $\Diamond d$ in the sense used in (4) of [ordinal-bounds](ordinal-bounds.md). This proves (3) by the minimum. Say $d$ is constant of rank $\alpha$ when it is possible and every possible part of it has rank $\alpha$. Every possible $e$ has a constant part of rank $k(e)$, by intersecting with the permanent loss of a truth minimizing the definition of $k(e)$.

For **every** such constant $d$, whenever $k(y)>\alpha$ we have
$$
                             d\le\neg\Diamond y.                  \tag{4}
$$
Otherwise $d\land\Diamond y$ is a possible part of $d$ of rank at least $k(y)$. This extends the directional restriction in [ordinal-bounds](ordinal-bounds.md) to all constant parts of that rank.

With $x\prec y$ meaning $y\le\Diamond x$ and $x\le\neg\Diamond y$ as in [event-order](event-order.md), the following are equivalent.

1. $V$.
2. For each occupied rank $\alpha$ there is one true $v$ with $v\le\Diamond d$ for every constant $d$ of rank $\alpha$.
3. For each occupied rank $\alpha$ there is a position $\beta$ such that for every possible $y$ with $k(y)>\beta$, **every** constant $d$ of rank $\alpha$ has $d\prec y$.

For 1 to 2 take one true $u$ of higher rank. By (4) the family in 2 lies in $\neg\Diamond u$. For 2 to 3 take a threshold at least $\alpha$ and $b(\Diamond v)$ for the displayed truth, then use (3), 4 of S4 and (4) here. For 3 to 2 take a true $y$ of sufficiently high rank.

For 2 to 1 take $c=\neg\Diamond u$ with $u$ true. The ranks of possible parts of $c$ are bounded by $b(u)$. They admit a well-ordered family of representatives. For example take a code strictly above $b(u)$, use all cuts of that code at occupied positions in this region, and select a part of the indicated rank at each cut by RC. The image is well-orderable. Choose a truth as in 2 at each of those representatives and take a common true refinement by the standing hypotheses. Every possible $e\le c$ has a constant part of its own rank, so its possibility follows throughout that refinement. This proves 1. In the last proof one only needs the version of 2 restricted to constant parts **inside $c$**.

## 3. Sharper forms of the two cases

If $V$ fails at $c=\neg\Diamond u$, there is therefore one occupied rank $\alpha$ for which no single true $v$ sees all constant parts of rank $\alpha$ under $c$. In that one field the positions $b(\Diamond d)$ for those parts $d$ are cofinal, by (3) and cofinality of $k$ on truths. In particular the equivalence on those parts by equality of $b(\Diamond d)$ has no transversal. A transversal would itself be well-ordered by the values with cofinal image. Even a map assigning to each such $d$ the least threshold guaranteeing visibility as in (3) has cofinal range by the same argument. All this can occur within a single $k$-level because (3) uses the cost of seeing $d$, not $k(d)$.

If $V$ holds, take for each occupied rank the least threshold in 3 enlarged to be at least that rank, denoted by $B(\alpha)$. One can thin to a cofinal **collection of positions** at which any two different levels are strictly ordered by $\prec$ on every pair of constant parts. Index the thinned collection by positions. At index $\xi$ take the least occupied rank strictly above all $B$-values of ranks taken earlier. The earlier outputs are bounded because $\xi$ has a well-ordered presentation and one can choose codes for these $B$-values by RC on that presentation. For exactness, define attempts on strict initial segments of the comparison as graphs sending a label to all codes of one position, constant in output position at ties. Require the recursion at each earlier index of the attempt. The least disagreement between two attempts is impossible since their earlier output positions agree. For each index there exists an attempt through that index, by induction, taking the union of all shorter agreeing graphs by existential quantification and adding the prescribed value. These steps use relations on fixed code sorts. The resulting strictly increasing map on the positions is cofinal by induction that its value is at least its input. No cofinal list of actual parts has thereby been chosen.

In this case a second useful necessary condition holds. For every $u\in T$ there is a rank bound $\beta$ such that
$$
          z\in T,\ k(z)>\beta \quad\Longrightarrow\quad z\le u.
$$
In fact (3) itself gives this with $\beta=b(u)$. Conversely, for every position $\alpha$ all $z\in T$ of rank at most $\alpha$ have a **common lower bound in $T$**. Choose $u$ with rank above $\alpha$ and apply (2). No such $z$ can imply $u$, by monotonicity. This converse uses $V$.

## 4. The exact old part

Take the model $M$ and the extension $N$ with first new position $\lambda$ from [pressing-down](pressing-down.md) §4. Within this section suppose $V$ and (1) of [countable-gaps](countable-gaps.md) hold in $M$. Let
$$
          J=\{s\in T(N): k(s)<\lambda\}.
$$
Then $J$ is exactly the upward closure in $T(N)$ of $T(M)$. Indeed each old $v\in T(M)$ has an old rank, and ranks decrease weakly on passing to weaker conditions. Conversely for $s\in J$, its rank $\alpha$ is old. In $M$ take the common lower bound in the last paragraph of §3 at this $\alpha$. Its property is first-order on an old code of $\alpha$, so it refines $s$ as well in $N$. Equivalently, $J$ is the open part of the filter in [countable-gaps](countable-gaps.md) §4. Thus $J$ has an internal countable coinitial sequence but no greatest lower bound. That it has no greatest lower bound is a statement in $N$.

If the fields $\{s\in T:v\le s\}$ for $v\in T$ are bounded for $\Omega$ in $M$, the preservation property of $N$ gives
$$
                        J=T(M).                                  \tag{5}
$$
Moreover **every** member $s\in T(N)\setminus J$ refines all members of $T(M)$. For each old $v$ use (3) with $b(v)$ old, or apply (2) in $M$ and then elementarity. Conversely a lower bound of all old $T$ in $T(N)$ cannot belong to $J$ by failure of Vicinity. Thus under (5) the two parts are separated by strict necessary implication. The new side has no greatest element, and the old side has no least element. In fact for any two members of the new side their disjunction is a member of the new side, since it refines all old $T$. It is in $T$ by distribution of possibility over finite disjunction.

Here is a useful identity, independently of the size assumption, whenever $v$ in the extension necessarily implies every old true open proposition. For every proposition $p$ of $M$,
$$
                         \Diamond(p\land\neg v)=\Diamond p.      \tag{6}
$$
If $p$ is impossible this is immediate. Otherwise some $u\in T(M)$ satisfies $p\not\le u$, since otherwise $\Diamond p$ would witness Vicinity in $M$. Thus $p\land\neg u$ is possible in $M$ and $v\le\Diamond(p\land\neg u)\le\Diamond(p\land\neg v)$. Now $p$ implies $\Diamond(p\land\neg v)$ necessarily, by splitting on $v$. Apply 4 and Intensionality. In particular from every occurrence of $v$ every old possible test can be realized after leaving $v$, and if $v$ is open it stays false thereafter.

## 5. Bounded Boolean intervals

Suppose instead of separately requiring $V$ and the size condition of §4 that every Boolean interval below a false proposition is bounded for $\Omega$. Retain the weak assignment. For each such $c$ the map $d\mapsto b(\Diamond d)$ on its possible parts is bounded. This uses RC to select codes for the values if needed. By (3) the stronger visibility property of §1 follows. Thus $T$ is a basis and $V$ holds. The upper interval of all truths above each fixed truth $v$ is bounded by using complementation into the Boolean interval below $\neg v$. This gives (5).

The weak assignment upgrades to a strong assignment. Set
$$
                 b'(q)=\min\{b(u):u\in T,\ u\le q\}
$$
for each true $q$. For a given threshold apply the weak assignment to see every $u$ whose cost is at most that threshold. Seeing a member of $T$ throughout a guard makes that guard imply it necessarily. Hence the same guard implies every $q$ with $b'(q)$ at most the threshold. It follows from [ordinal-bounds](ordinal-bounds.md) §4 that bounded fields and narrow fields coincide in this case.

The upward closure in the extension of all old truths is now precisely the field of old truths, by preservation of the upper intervals. It is definable over $\lambda$ by [countable-gaps](countable-gaps.md) §4 or by upward closure of (5). Complementation thus makes the whole old proposition sort definable as a field over the position. Every new member $v$ of $T(N)$ refines all old truths, so every arrow retaining $v$ is elementary on $M$ in the sense of the term-algebra language. For a strict comparison $w<v$ between two new members, every occurrence of $v\land\neg w$ also has this property. The difference is possible. There is a further new member above each new member, by the absence of a greatest and closure under finite joins. There is also a strictly smaller new member by failure of Vicinity in the extension.

Being a field definable over $\lambda$ is not the same as possessing a uniquely definable predicate entity naming it. The distinction is essential here. The argument concerns the original sorts of the specified elementary extension. On passing to an enlarged action diagram, formulas with original parameters transfer by elementarity but identifications with the *external* old sets such as (5) are not thereby preserved.

## 6. Verification

[Visibility.lean](../lean/Visibility.lean) verifies (1)–(2), the inequality result, the closure facts and the application to linear $T$. [RankCells.lean](../lean/RankCells.lean) works with a comparison $r(x,y)$ for $k(x)<k(y)$ on possible propositions. The hypotheses called backwards, lit, rich and sectionsAt there express respectively antitonicity under $x\le\Diamond y$, availability of visibility thresholds, existence of constant parts and availability of well-ordered representatives for levels in the given region. The last hypothesis is needed only on $\neg\Diamond u$ for true $u$. It verifies (4), the separated-level criterion of §2 and the extraction of a single bad level. Its threshold in splitRanks is given by a truth of sufficiently high rank, equivalent to a position threshold by cofinality. The connection with the length comparison and the subsequent arguments are mathematical proofs.

[OldGuard.lean](../lean/OldGuard.lean) additionally verifies the equivalence in the last paragraph of §1 and the erasure identity (6), for a predicate on old propositions with the indicated closure and loss properties. The latter are automatic by elementarity on the original submodel and failure of Vicinity there.
