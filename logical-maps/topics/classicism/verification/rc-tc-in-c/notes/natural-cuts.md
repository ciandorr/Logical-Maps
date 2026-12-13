# The two number systems in the generic pair

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

Assume a separation of the unboxed schemas. Use the model of [joint-lists](joint-lists.md). Distinguish the pair $\mathcal Q=(N,B)$, with predicates for old elements on the first-order term structure $N$, from the further expansion $\mathcal P$ in [ordered-pair](ordered-pair.md). We first use only $\mathcal Q$. Write $M$ for the larger final fibre. Use $W=W_v$ of [shared-cardinal](shared-cardinal.md). At active points it is an initial, well-ordered branch whose members and strict comparisons persist between active points. Its zero and its successor on a member $x$ are given by the endpoint terms for the empty branch and $C_x^+$.

## 1. Finite positions

In an active fibre put
$$
 D(x)\quad\Longleftrightarrow\quad
   W(x)\ \land\ \exists F\,
       (\mathrm{Fin}(F)\land C_x=(\lambda z.\,v\land F(z))).
$$
Here $C_x$ is the strict predecessor predicate in the forest. This is equivalent to $W(x)$ with a currently finite predecessor extension, using finite in the sense of admitting a coextension satisfying $\mathrm{Fin}$. Indeed for $x\in W$ the cut passes weak inextensibility. If it agrees currently with a finite $F$, each current predecessor stays in $F$, and each current member of $F$ stays a predecessor at active points. Apply the two weak inextensibility assertions, the second with the conditional test $v\to C_x(z)$. Both displayed predicates are supported on $v$. Thus Intensionality gives the identity. Membership in $D$ persists between active points by the boxed or persistent conditions on witnesses.

This field is the internal natural number system. It contains zero and is closed under successor by adjoining $x$ to the witness. It is initial in $W$ by finite restriction. Every nonzero member has a predecessor, by the greatest-element calculation on its finite cut, and is its successor by the strict order and the equation for $C_x^+$. Induction for admitted tests follows by taking the first failure in $W$. These facts apply in $M$ and by elementarity in $N$. A field of any type has finite coextension iff it is bijective by an admitted graph with the predecessors of some $n\in D$. For the forward implication use finite induction, extending the graph by one pair at a new entry, with activity in the antecedent. For the reverse use ordinary induction on $n$ taking the image up to $n$ and adjoining the next value. The length is unique by the finite pigeonhole argument, proved by induction removing the last entry and its match. The same finite constructions work on ordered pairs coded by the equality terms.

Let
$$
          D^0=B\cap D(M)=B\cap D(N).
$$
This is a trace field since the test is persistent on $v$. For an old $n$ in it there is an **old** witness $F$ in the display by the persistent witness rule, applied to finiteness and the identity. Every actual member of $F$ in $M$ is old by [finite-covers](finite-covers.md) §4. Thus $D^0$ is initial even in $D(M)$, and has all the predecessors there of each of its members. Zero and successor on it are old by the term laws. Trace induction follows either by trace well-ordering of the old part of $W$, or by using the regular representative of an inductive trace set up to an arbitrary $n\in D^0$ in $M$, where all those inputs are old. In particular $D^0$ represents $\omega$ of the trace. Every nonold natural in $N$, if there is one, lies above this cut, and its predecessor is nonold as well.

## 2. Absolute sizes

An old finite predicate $F$ in $M$ has length in $D^0$. Here and below finiteness of an *entity* means $\mathrm{Fin}$. To see this, all its current members are old, hence distinct current members remain distinct throughout $v$. For any finite predicate with this property at an active point there exist a natural $n$ and a finite graph that throughout $v$ gives a bijection from $C_n$ to the field. Use finite induction on the predicate, retaining the distinction hypothesis as antecedent. At a fresh adjoining, extend the previous graph by the pair with the previous length as index, and replace that length by its successor. The new point stays distinct from all of the previous field by weak inextensibility applied to the inequalities. The successor equation retains the domain bijection at every active point. At a duplicate adjoining use the old graph. Now for old $F$ the existential with matrix $D(n)$ and the boxed bijection assertion on $n$ and the graph has persistent matrix between active points. The old witness rule yields an old $n$ and graph, as claimed.

Conversely let an admitted predicate of $N$ have extension $S$ there with length $n\in D^0$. A bijection in $N$ from $C_n$ onto the extension is also a bijection in $M$ after interpreting its parameters there. Every member of $C_n$ in $M$ is in $N$. For each such input, the output must therefore be in $N$ by elementarity and uniqueness. Thus the extension in $M$ has no additional members. If $S\subseteq B$ the unique finite coextension is old by [finite-covers](finite-covers.md) §5. In particular $S$ is trace finite, since the old graph in the preceding paragraph on that finite coextension can also be read as a trace bijection. On old arguments its membership is settled by persistence.

In the other direction every trace finite set is the current extension of an old finite predicate. This follows by trace finite induction, using the trace formula asking for an old finite predicate with the indicated trace. The empty and adjoining terms work, and the extension in $M$ contains only old members. These arguments distinguish internal finite length in $N$ from length in the old cut.

## 3. Where the two number systems agree

Use the trace initial ordinal $\lambda$ of [generic-ranks](generic-ranks.md) §5 on a homogeneous cone from the generic $U$. Such conditions are dense, since its minimization proof applies below any nonzero starting condition, and the homogeneous-cone test is a trace formula. We have
$$
 \lambda>\omega
 \quad\Longleftrightarrow\quad D^0\text{ is admitted exactly in }N
 \quad\Longleftrightarrow\quad D(N)=D^0.                            \tag{1}
$$
For the first equivalence use that note's size criterion on the regular singleton codes $e(a)$ for the members of $D^0$. The forward map is a term. Decode each such code in $N$ by testing it on $W$. Its old member is the unique output because distinct members of $W$ remain distinct throughout $v$. Thus the exact code field and the exact original field are interdefinable in this case. For the second equivalence, if the admitted copy omitted some natural there would be a first omitted one. It could neither be zero nor have a predecessor, a contradiction. Conversely the full field is given by the formula for $D$. Equivalently by [master-test](master-test.md) §2 the cases are distinguished by $L_{c_0}(D)$ in $M$.

For $\lambda>\omega$ it follows that **every internally finite field in $N$ has no extra members in $M$**. Moreover, an arbitrary predicate of $M$ restricted to such a field has a finite coextension in $N$. Indeed the finite coextension of the field is in $N$ by elementarity and uniqueness, its finite power is in $N$ by the term laws, and this power too has no extra members. Apply finite restriction in $M$. In this case a finite field in $N$ consisting of old members always has old finite coextension. Nothing so far implies that all infinite admitted fields have the same absolute extension.


## 4. Induction for the pair

Every trace well-order has the minimum property for **all formulas of the pair $\mathcal Q$**, allowing any parameters of $N$. The same argument works for every trace relation with the minimum property for nonempty trace subsets. No externally given stage orders occur in this result.

Use the old names of [truth-tests](truth-tests.md), choosing a name for each parameter. Each formula of the pair on named arguments has a trace condition test $T_\phi(p,\vec X)$, downward closed on nonzero old conditions, such that
$$
 \mathcal Q\models\phi(\vec X^U)
      \quad\Longleftrightarrow\quad
        \exists p\in U\ T_\phi(p,\vec X).
$$
For an ordinary atom require $p$ to imply its Boolean value as calculated by terms on the old names. To test old membership of an argument require that $p$ imply equality of its value with some old constant, existentially quantifying that constant in the trace. These two tests have exactly the claimed equivalences. For conjunction use both tests, for existential quantification take some old name witnessing the test, and for negation require absence of any stronger nonzero condition passing the inner test. This last equivalence follows since the conditions passing a given trace test or with no refinement passing it are trace dense. All tests are trace formulas by induction, and each quantifier over names is legitimate by the boxed definition of a name. This avoids assuming joins of infinite families of Boolean elements. Using ordinary first-order atoms involving the term operations suffices. A condition passing a test and a condition passing its negation are necessarily incompatible.

For any $p$ consider the trace set of $a$ in the indicated trace field for which some $r\le p$ passes $T_\phi$ on the constant $a$. If empty, $p$ excludes all instances. Otherwise choose a minimal such $a$ and take the refinement witnessing it. This refinement passes the test at $a$ and excludes every earlier instance. These alternatives form a trace dense requirement. Meeting it proves the assertion. In particular one may use in $\phi$ the test for a natural of $N$ being outside $B$, even though the ordinary typed formulas cannot directly apply this test.

## 5. The case of new naturals

Suppose $\lambda=\omega$. Then for **every** admitted $S$ in $N$ with $S(N)\subseteq B$ the following hold.

1. The image of $S(N)$ under any trace map into a trace well-order is trace finite. It suffices for the domain of the map to be a trace field including all those inputs.
2. If $S(N)$ is included in a trace field which injects in the trace into the power set of a trace well-order, then $S(N)$ is trace finite. In particular this applies to trace reals and to trace well-orderable fields. The actual extension in $M$ has no extra members and has an old finite coextension in these cases.
3. For a trace well-ordered family of trace predicates on the type of $S$, some **trace finite subfamily** distinguishes every pair in $S(N)$ distinguishable by the family. The same holds on every fixed finite power of $S$.

For 1, let $f$ be the trace map with output field $I$, order $R$. For each $x\in S(N)$ the row at $x$ of the old regular graph representative is exactly $e(f(x))$, by [generic-ranks](generic-ranks.md) §3. Its image on $S$ is thus an admitted field $Z$ of old regular predicates in $N$. Transport $R$ to the trace field $e[I]$ and restrict its regular representative to $Z$ in $N$. This gives an actual linear order on $Z$. All its actual inputs are old and each comparison has the trace truth value. By §4 every nonempty subset of $Z$ definable in the pair has a least member. In particular the order is an internal well-order of $N$.

If $Z$ is internally infinite, in $N$ it has an initial part isomorphic to $D(N)$. Indeed for each $n$ take the first $n$ entries by finite induction, extending by the first unused element. These uniquely determined initial enumerations agree on overlaps, and the graph of the next entry as a function of $n$ is admitted by comprehension. If instead $Z$ has internal finite length $n$ outside $D^0$, use the actual isomorphism with $C_n$. In **both** cases the members corresponding to nonold indices are a nonempty subset definable in the pair with no least member, since a nonold natural has a nonold immediate predecessor. For the bounded case use $n-1$ for nonemptiness. This contradicts §4. Thus $Z$ has length in $D^0$. Apply §2 and the trace inverse to $e$ on the range to conclude 1.

For 3 apply 1 to the admitted field of pairs from $S$ that are distinguished. All pairs are old, using the term code for ordered pairs. The predicate of being distinguished has a regular trace representative whose restriction to those pairs gives exactly the right test in $N$. On this trace domain take the first index distinguishing the two entries. The trace finite image supplied by 1 works. Under the hypothesis in 2 use the family of membership tests at the coordinates of the proposed injection. The finitely many coordinates obtained in 3 give an injection **on $S(N)$** into the subsets of a trace finite field. To justify the conclusion without assuming $S(N)$ itself a trace set, take the finite coordinate field as an old finite predicate by §2. Its entire finite power in $M$ has only old members. Within $N$ associate to each $x\in S$ the finite coextension of the coordinates passing its regular membership test. This is an admitted injection into that power by uniqueness and the distinguishing property. The power has length in $D^0$ by §2, hence so does $S$. Apply §2 again to finish.

For the special case of an internally finite $S$ the argument for 1 that prevents a nonold length on a trace well-ordered image applies whenever $D(N)$ has new elements, and §2 already handles the case without new elements. Thus for **either** value of (1), the finite sets in $N$ contained in old elements of a trace field admitting the injection in 2 have old finite coextensions.


## 6. A bound at any attained common cardinal

There is a more general form of the order argument in §5. Suppose $p\in U$ on the homogeneous cone satisfies $\mu_p=\lambda$, using the cardinals of [restricting-common](restricting-common.md) for the common branch $J_p=W_p\cap G_p$. Here $J_p$ denotes the branch, not a list of outputs. Every admitted linear order $Z$ in $N$ with the minimum property against all tests definable in $\mathcal Q$ is isomorphic in $N$ to a **strict proper segment of the old part** $J_p^0$. More precisely, the segment is the set of predecessors of one old member of $J_p$.

Indeed compare the order in $N$ to the admitted well-order $J_p(N)$. By [restricting-common](restricting-common.md) §6, the old part is initial, is not admitted, and the complement is nonempty with no first element. If an initial part of $Z$ were isomorphic to all of $J_p(N)$, pull that complement back by the isomorphism. The resulting nonempty test is definable in $\mathcal Q$ and has no least member. Therefore $Z$ embeds as a strict initial part of $J_p(N)$. If its image met the complement, the same pullback works on the initial part reached, since no member of the complement is least there either. The image cannot be the entire old part by nonadmission. Thus the first member outside the image is old, as required. Conversely each of the claimed segments satisfies the minimum property by §4 and exactness. In particular this bounds the order of all the regular-coded images used in §5, including the well-ordered index sets in [incompatible-layers](incompatible-layers.md). It does not presume that $\lambda$ is attained among the $\mu_p$ in general.
