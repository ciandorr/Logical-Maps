# Branching forced by a cofinal map at a moving boundary

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

Continue [moving-boundary](moving-boundary.md) and [dense-powers](dense-powers.md). The internal calculation used here is about possible events at one point and uses no global choice. The interpretations in the trace remain conditional on a separation in C with unboxed RC.

## 1. The internal calculation

At a point where $g$ holds write $\Box_g,\Diamond_g$ for the usual relativizations. Call a proposition an event here if it necessarily implies $g$. Call it persistent if $\Box_g(a\to\Box_g a)$. Take $B$ a field whose current members persist throughout $g$ and which satisfies
$$
     \mathrm{WI}_g(B)=
       \forall X\,((\forall i\in B\,\Box_g X(i))\to
                                      \Box_g\forall i\in B\,X(i)).
$$
Take a second field $H$ having WI now. Let $<$ well-order the current $B$, with its comparisons persisting between $g$-points and current distinct members staying distinct there. We use the following current regularity property relative to $H$. Whenever a relation $T(j,i)$ with $j\in H,i\in B$ has union of its rows strictly cofinal in $B$, one row is strictly cofinal. For instance this follows from regularity of an infinite length of $B$ and a strictly shorter well-order on $H$. If every row were bounded take the least bound of each and use regularity.

Suppose $P$ is a possible event. Throughout $P$ a relation $F(j,i)$ is functional and for every $a\in B$ there exist $j\in H,i\in B$ with $F(j,i)$ and $a<i$. Suppose also that $P\land F(j,i)$ is persistent for each original $j,i$ in these fields. Then for one original $j\in H$ there is a cofinal set of original $i\in B$ such that
$$
                            a_i=P\land F(j,i)                       \tag{1}
$$
are possible, pairwise incompatible, persistent events.

To see this, WI on a field $D$ gives
$$
 \Diamond_g\exists z\in D\,Q(z)\quad\Rightarrow\quad
              \exists z\in D\,\Diamond_g Q(z)
$$
by applying WI to the negative test. Given any current $a\in B$, its membership persists so we may apply this rule twice to obtain **current** $j,i$ with $\Diamond_g(P\land F(j,i)\land a<i)$. Trichotomy here and persistence of the alternatives exclude $i\le a$ here. Thus the current relation $T(j,i)=\Diamond_g(P\land F(j,i))$ has cofinal union. Take the cofinal row by the regularity hypothesis. Distinct $i$ in that row cannot give compatible events by functionality and persistent distinctness. If $P$ itself is persistent and $F$ persists on the pairs in question while $P$ holds, the persistence requirement on (1) follows.

## 2. Joins of subfamilies

Suppose in addition that every admitted current subset of $B$ is the extension on $B$ of some $X$ for which every current $i\in B$ has $\Box_g X(i)$ or $\Box_g\neg X(i)$. Let $D$ be the current set of $i\in B$ for which (1) is possible, using the chosen $j$. For any admitted $T\subseteq D$ choose such an $X$ representing it and put
$$
                  h(T)=g\land\exists i\in B\,(X(i)\land a_i).
$$
Then $h(T)$ is exactly the least upper bound under necessary implication of the $a_i$ for current $i\in T$. Membership of each such $i$ in $B$ and the positive decision on it give the upper bound. For leastness take any upper bound $u$. On every current $i\in B$ we have $\Box_g(X(i)\to(a_i\to u))$, using the negative decision when $i\notin T$. WI gives the universal conclusion. In particular there is no dependence on which $X$ was used. The result is persistent. Apply WI once more to
$$
       X(i)\to(a_i\to\Box_g h(T)).
$$
On each current member this holds throughout $g$ by the same decisions, persistence of $B(i)$ and persistence of the corresponding event.

It follows that $h$ is an order embedding of the algebra of admitted subsets of $D$ into the Boolean interval below $h(D)$. It preserves complements relative to this interval and every union whose individual sets and union are admitted. In fact a bound of all individual suprema is exactly a bound for all cells of the union. Each cell outside $T$ is disjoint from $h(T)$ since its complement bounds the cells in $T$. Using leastness again gives disjointness of the two complementary suprema. Nonzero individual cells give order reflection. The graph on subset presentations is admitted by the least-upper-bound formula. If throughout $P$ the row of this particular $j$ is total into $B$, then $h(D)=P$, by taking $X$ constantly true to form the join of all the cells on $B$, which differs from the join on $D$ only by zero summands. This last equality can also be obtained by testing $h(D)$ as upper bound for every current $i\in B$.

## 3. An atom and a first new position

Use an old atom $p$ with principal evaluation $N$, $\mu=\mu_p<\kappa_p$, $I=J_p^0$, and $S=C_y$ for the first old $G_p$ member outside $I$. Thus $S$ has $L_p$, is a subbranch of $J_p$ and has current extension exactly $I$. Suppose $x$ is the first extra member of $H_p(N)$ and that $\Diamond_p S(x)$. This includes the first-extra-member case for $W_p$ by [moving-boundary](moving-boundary.md). The field $B=C_x$ has WI at the source, has the same current extension $I$ as $S$, and is necessarily contained in $S$. No further WI on $B$ is needed. Write $a\prec b$ for the forest comparison.

Throughout $p$, if $S(x)$ holds then $B$ is exactly the part of $S$ below $x$. For each trace relation on $I$ of any fixed finite arity take its old regular representative on $S$. These relations have the first-order diagram of the trace order, relativized to $S$, and both truth values persist there. These are the old-join consequences in [moving-boundary](moving-boundary.md) §3. We will use the following extra consequence of the atom.

**All admitted relations in $N$ on any fixed finite power of $I$ are trace relations, and conversely.** For the forward direction flatten an old name for the relation and test its Boolean value on old arguments against $p$. Conversely use the regular representative. Therefore for the current order on $I$ we have regularity at length $\mu$ also against the current graphs of $N$. For example, if an admitted relation on a proper segment times $I$ had cofinal union with all rows bounded, its trace would contradict regularity in the trace. Every current subset of $I$ has a settled representative on $B$ as required for §2. Finally, for a trace family of requests indexed by $I$ for relations on $I$ given by a first-order test over the order with trace relations, if each has some trace solution then we can take a **simultaneous** family in the trace. Use RC in $N$ with output a relation predicate and read the resulting graph as a relation with one more input in $I$. Restrict the test to $S$ there. Its truth on any proposed solution depends only on membership on this power of $I$, so the trace translation applies also to the resulting family. There is no assumption of an arbitrary choice axiom in the trace.

## 4. A branching alternative

Call a position $z$ in $I$ regular if its strict initial part has a regular infinite initial ordinal as length, all in the trace. Let $T$ consist of the **nonzero limit** positions which are not regular. For each $z\in T$ there is a $\delta\prec z$ and a function on the segment before $\delta$ cofinal in the segment before $z$. Indeed either the length is not initial or it is singular. Choose the least possible $\delta=\delta(z)$ in the trace and use §3 to choose the cofinal functions simultaneously. Denote their joint graph by $F(z,j,i)$ and the graph of $\delta$ by $L(z,d)$. The conditions for a function on these segments to have strictly cofinal image are first-order on $I$ with the indicated relations. Thus throughout $p$ they hold on $S$ for the representatives $F^*,L^*$ on $T^*$.

Suppose a possible persistent event $q$ necessarily implies $p\land S(x)\land T^*(x)$. Then there is a possible persistent event $P\le q$ such that the interval below $P$ has a family as in §§1–2 indexed by a cofinal subset of $I$, with $h(D)=P$. All its cells are persistent, their field is admitted in $N$ and has current order type $\mu$ in its indexing order. The cells are false at the source since $S(x)$ is false there.

In fact throughout $q$ there is a $d\in B$ satisfying $L^*(x,d)$. Pull a witness back by WI of $B$ and keep this **original** $d$ fixed, giving the possible persistent event
$$
                         P=q\land L^*(x,d).
$$
Persistence follows by the diagram on $S$, with $d$ always in $S$ on $p$. Use $H=C_d$ in §1. It has WI since $d\in I$. Throughout $P$ the graph $F^*(x,j,i)$ with domain restricted to $H$ and range to $B$ is total, functional and cofinal. Both fields are exactly the intended initial parts there. On current arguments the cell events are persistent because the relation is persistent on $S$ and the memberships persist. The conclusion now follows from §§1–3. A cofinal subset has order type $\mu$ by regularity and the initial ordinal property.

Consequently, if $\mu$ is not weakly Mahlo in the trace, **every** possible persistent part of $p\land S(x)$ admits such a further partition. Here weak Mahloness means an uncountable regular cardinal with the infinite regular cardinals below it stationary. We already have uncountable regularity. If those smaller cardinals are nonstationary take a trace club omitting them, restricted further to nonzero limit positions. The club calculation in [moving-boundary](moving-boundary.md) §5 shows that $S(x)$ implies membership in this club's lift throughout $p$. This gives the hypothesis about $T^*(x)$. In particular a successor cardinal in the trace forces the branching conclusion. One can use the club of limit ordinals strictly above the predecessor cardinal in that case.

Equivalently, if there is even one possible persistent subevent of $p\land S(x)$ with no such persistent antichain of order type $\mu$ below it, the trace must have a weakly Mahlo $\mu$. This uses a much weaker restriction on branching than the directedness giving a normal measure. These alternatives concern possible countermodels and prove no inconsistency in the external mathematics.

## 5. A version without an atom

Take the full setting of [moving-boundary](moving-boundary.md), with $N=M_U$, $I=J_p^0$ of length $\mu$, $r\in U$ and $D$ as there. Use $g=r$, $S=D$ and $B=C_x$ in §1. Suppose there is a trace relation giving the simultaneous cofinal maps in §4. Equivalently for this application one can take any specified trace set $T$ of limit positions with such maps and lengths $\delta(z)\prec z$. We do not know the simultaneous choice assertion of §3 in this generality.

There is the following sufficient condition for the current regularity used in §1. Assume there is no trace sequence of length $\mu$ of pairwise disjoint nonzero old conditions below $r$. Then the order on $I$ in $N$ passes the regularity test of §1 relative to each strict initial part. Here is a proof that does not select conditions from arbitrary trace sets.

Otherwise take the first bound of each bounded row of a current witnessing relation, giving an admitted cofinal function on the segment below some $d\in I$ into $I$. Use a name for its graph. On some $s\in U$ below $r$ it is forced total and functional on that segment of $D$ into $D$. For every old $j\prec d$ consider the old Boolean values, restricted to $s$, of this name relating $j$ to the old $i\in I$. They are pairwise disjoint for distinct $i$. This uses that old $i$ remain distinct and in $D$ throughout $r$. The set of $i$ with nonzero value is a trace subset, so must be bounded in $I$, or else its enumeration in order gives the excluded trace sequence. These bounds can be taken uniformly in the trace by taking least bounds. The trace regularity of $\mu$ gives a common bound. At $N$ all the current inputs and outputs are old because $D(N)=I$. All graph entries there have nonzero value and hence the same bound applies. This contradicts cofinality.

Under the two assumptions of the preceding paragraphs, for every possible persistent $q$ implying $r\land D(x)\land T^*(x)$, §4 gives a further possible persistent $P$ with the antichain indexed by a cofinal subset of $I$. Apply §1 as before. To see that any such cofinal subset has full order type in $N$, if its order were shorter the isomorphism from an initial segment to this cofinal subset would itself violate the regularity test. Without the atom, for the join calculation of §2 one can always use trace subsets of $I$, or other subsets with a settled representative on $B$. We have not proved that all current subsets have such representatives in general. If the condition on disjoint old conditions fails, the provided family is in the earlier Boolean algebra. There is no assertion that such a family consists of persistent events.

## 6. Verification

[WideCofinal.lean](../lean/WideCofinal.lean) proves the two witness lifts for cofinality, the incompatibility calculation and the antichain theorem of §1 using the explicit current regularity hypothesis. [CellJoin.lean](../lean/CellJoin.lean) proves the supremum and persistence calculation of §2. These seven additional theorems passed both repository checks. The Boolean embedding deduction, cardinal arguments, generic application and simultaneous family construction are mathematical proofs. The proof does not produce a first new position, force the trace to have an atom, or rule out the branching that it detects.
