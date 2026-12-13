# Splitting coextensive properties while retaining unary tests

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

Here $\mathrm{Fin}$ is the strong finite predicate of [modal-ramsey](modal-ramsey.md) §2. The proof is internal in C, in the sense of a scheme at each fixed finite tuple length. Its main assumption is failure of Vicinity. It does not assume failure of a choice principle.

## 1. Statement

Fix a predicate type $D=\sigma t$. Use $X\sim Y$ for current coextension, $\forall z(Xz\leftrightarrow Yz)$. Fix a type $I$ of colors, an internally finite predicate $C$ on it, and an arbitrary admitted relation $L(c,X)$ covering $D$ at the evaluation point:
$$
                 \forall X\exists c(C(c)\land L(c,X)).
$$
It may give more than one color to a point. Fix any current truth $p$ and an ordinary integer $m\ge2$. For a tuple $\bar X$ write $\mathrm{Diff}(\bar X)$ for pairwise failure of coextension. Use
$$
   B_c(\bar X)=
    \Diamond\left(p\land \mathrm{Diff}(\bar X)\land\bigwedge_{i=1}^m L(c,X_i)\right).
$$
A successful class has $m$ current members $X_1,\ldots,X_m$ and a single current $c\in C$ such that $L(c,X_i)$ holds for all $i$ and $B_c(\bar X)$ holds. Thus the same arrow separates all $m$ while all the indicated color tests hold also at the target. The $m$ entities were already distinct here, by NI. Define $A(X)$ to say that the class of $X$ is unsuccessful. This is an admitted, coextension-invariant field.

**Theorem.** If Vicinity fails, there is a predicate $F$ with $\mathrm{Fin}(F)$ and
$$
                 \forall X\,(A(X)\to\exists Y(F(Y)\land Y\sim X)).
 \tag{1}
$$
This is internal finiteness of the exceptional **classes**, by a finite list of representatives. No external finite bound on their number is claimed. In particular if coextension fails TC, then the successful classes cannot all be met by one admitted partial transversal. Otherwise combine it with a finite partial transversal covering the exceptions. One can make the latter directly by induction on the finite list, skipping an entry if already covered. In fact the successful classes for some **one** color cannot be met by any partial transversal. If every color had such a partial transversal, combine finitely many by adjoining one at a time with priority for those already covered. This final argument is about transversals allowed to pick arbitrary representatives of the classes.

## 2. Finite tools and large configurations

The following are the finite calculations used in the proof. They do not require the external elements of a finite predicate to form an externally finite set.

* Finite predicates persist as finite predicates, their members persist, and they satisfy weak inextensibility. Two with the same current extension are identical. A currently specified subfamily of a finite family has a unique finite coextension. Write $\mathcal P_f(S)$ for the finite predicate of finite subpredicates necessarily contained in $S$. Its current members are in one-to-one correspondence with the admitted current subsets of $S$. See [FinHist.lean](../lean/FinHist.lean) and [FinPower.lean](../lean/FinPower.lean). Finite products use the equality codes of tuples and are finite.
* Ordinary induction on a finite predicate is available for statements about its current extension. In an adjoining step the hypotheses of the assertion being proved are local to the step. For example, given a predicate $E$ with no finite coextension and a finite $J$ of any type, one can assign distinct elements of $E$ to the indices in $J$ by an admitted graph, with all the outputs in some finite predicate. For the empty set take the empty graph and finite predicate. At a duplicate do nothing. Otherwise pick one point of $E$ outside the accumulated finite set of chosen points, adjoin the graph pair and enlarge that set. Keep it contained in $E$ at each step. The inductive assertion is conditional on the absence of a finite coextension of $E$. In particular we may take $E=D$ when (1) fails. The same proof for a serial relation picks one output per index without asking for distinctness. These are proofs of the empty and adjoining conditions **at all points**, so the boxed induction rule applies. We use only finite choice here.
* More directly if (1) fails, at any finite list of indices one can assign members of $A$ that are pairwise inequivalent. Use the same construction, choosing at each new index an $A$-member whose class is missed by the accumulated finite predicate. It exists by the negation of (1). No representatives of all classes are needed at once.

Suppose henceforth (1) fails. For a finite subpalette $S$ of $C$ and a field $P$ of $D$-objects, say $\mathcal L(S,P)$ if the following holds:

> For every finite predicate $J$ **on $D$**, there is an admitted list $(Y_i)_{i\in J}$ of members of $A\cap P$, of finite range up to coextension of its range predicate, with distinct indices having pairwise inequivalent outputs, such that every ordered $m$-tuple of distinct indices has outputs satisfying $B_c$ for every $c\in S$.

Here and below a list is a currently single-valued total graph on the specified field. In the condition on $B_c$ one first obtains the outputs **here** and then uses these individual variables in the modal test. The graph is not recomputed inside the possibility. A finite range in this description means the set of output entities itself has a finite coextension. It suffices to require containment in a finite predicate, by [FinPower.lean](../lean/FinPower.lean).

This definition is a single typed formula for each $m$. It implies the version with requests from any fixed other type. Indeed inject the requested finite index field into $D$ by the second tool above, take the finite coextension of the image, use $\mathcal L$ on it and compose the graphs. This permits use of product requests without impredicative quantification over types.

Write $\mathbf 1$ for the whole field. By the last tool $\mathcal L(0,\mathbf 1)$ holds.

### Finite unions

For fixed $S$, if $\mathcal L(S,P\cup Q)$ then $\mathcal L(S,P)$ or $\mathcal L(S,Q)$. Otherwise let $J,K$ witness the respective failures. Request a list for the product $J\times K$ in $P\cup Q$. If there is a row entirely in $Q$, that row gives the prohibited $K$-list. Otherwise take a $P$-entry in each row using finite choice. They give the prohibited $J$-list. The pairwise and tuple conditions are hereditary under restriction along injections, with the same finite bound on the range. This proves the assertion also if either field or index set is empty.

Thus a large field covered by a finite family has a large intersection with at least one member of the family. Formally one applies finite induction to the implication with the union of the fields as antecedent, the displayed binary assertion at an adjoining step, and the empty case using a singleton request. To avoid necessitating a local premise, include the assumption that $D$ has no finite coextension in the implication being proved at each point, and use the product argument conditionally as just given. Equivalently one can put the binary union rule itself in that implication.

### Maximal subpalette

Choose an inclusion-maximal finite $S$ in $\mathcal P_f(C)$ with $\mathcal L(S,\mathbf 1)$. This is a current calculation. The finite power set is finite and its nonempty definable parts have maximal members under the strict inclusion order by [FinOrder.lean](../lean/FinOrder.lean). The empty subpalette qualifies.

## 3. Clearing a palette of colors

We show that whenever $\mathcal L(S,\mathbf 1)$ holds, so does
$$
          \mathcal L(S,\lambda X.\,\forall c\in S\,\neg L(c,X)).
 \tag{2}
$$
This is the main point. The hereditary condition remembers the possible later colors even though the entries will avoid them here.

Fix any finite request $J$ on $D$. For each $i\in J$ choose a point $X_i\in A$ with the chosen points pairwise inequivalent, as in §2. Let $K$ be a copy of $m-1$ distinct labels with finite predicate. Such labels exist in $D$ by failure of (1) and successive adjoining. Use the auxiliary finite field
$$
                    Z=\mathcal P_f(S\times K).
$$
Use $\mathcal L(S,\mathbf 1)$ to obtain an array $(Y_{i,z})_{i\in J,z\in Z}$, with the required inequivalences and all the required $B_c$ tests on distinct entries. A single point from each row will suffice.

**Simultaneous switch.** There is a single true proposition $r$ with the following property. At an arrow satisfying $r$, all the currently required $B_c$ assertions on the transported $Y$-tuples and transported colors are still true. This is a statement about the modal tests themselves. To see it take a finite field $T$ containing the array entries. In $S\times T^m$ take the finite coextension of the subpredicate of records $[c,\bar Y]$ satisfying $B_c(\bar Y)$ here. Call the resulting finite predicate $F$. Put
$$
       r=\forall c,\bar Y\;(F([c,\bar Y])\to B_c(\bar Y)).
$$
It holds here and membership of each indicated record persists by finiteness. This does not presume that different indices or inputs remain distinct. Nor does it use a conjunction over an external list.

By failure of Vicinity take $q$ true with $\Diamond(r\land\neg\Diamond q)$. Use the term
$$
       f(X,Y)=\lambda u.\,(q\land Xu)\lor(\neg q\land Yu).
$$
Here $f(X,Y)\sim X$. At the indicated point, $f(X,Y)=Y$ as entities for all inputs there, by the switch lemma of [Switches.lean](../lean/Switches.lean). It follows that for any $m$ distinct entries of the array, **replacing each $Y$ with $f(X,Y)$, for any respective $X$**, still gives $B_c$ at the starting point for every $c\in S$. Indeed take the common first arrow. At its target the switched entries equal the transported original ones and their test is true by $r$. Then take an arrow witnessing that test and compose. The second arrow can depend on the tuple and color. This is just the S4 implication $\Diamond\Diamond\phi\to\Diamond\phi$.

In particular set $W_{i,z}=f(X_i,Y_{i,z})$. Its class is the unsuccessful class of $X_i$. For each $i$ and each $c\in S$, there cannot be $m$ distinct columns $z$ with $L(c,W_{i,z})$. Such columns would give a successful tuple in the class of $X_i$, by the preceding paragraph. This inference does not require any assertion about extensionality of $L$.

**An unused column in each row.** For each $i$ there exists $z\in Z$ with $\neg L(c,W_{i,z})$ for all $c\in S$. Otherwise the subsets of $Z$ tested by the colors of $S$ cover $Z$ and each has fewer than $m$ elements. This would give a surjection from a subfield of $S\times K$ to $Z$. Explicitly, for each $c\in S$ choose a partial list on $K$ enumerating all its columns in the row. Such a list exists by $m-1$ ordinary steps of choosing a still unlisted column while one exists. Choose these lists by finite choice on $S$. Use the resulting graph $G([c,k],z)$ of the partial surjection. Its domain need not be all the pairs. The predicate on $S\times K$ with membership
$$
                 d\mapsto \exists z\,(G(d,z)\land\neg z(d))
$$
has a finite coextension $z^*\in Z$ by the finite power lemma. Take $d$ mapping to $z^*$. Functionality gives $z^*(d)\leftrightarrow\neg z^*(d)$, impossible. For $m=2$ even the list choice can be omitted, since each color already gives a single-valued partial assignment of its column.

Use finite choice to select an unused column for each requested index. The corresponding entries $W_{i,z}$ are in $A$ and avoid all the colors in $S$ here. Different rows give inequivalent entries since they are coextensive with the respective $X_i$. All the $B_c$ tests required for (2) hold by the simultaneous switch. The chosen outputs have a finite range by the same finite-choice induction, keeping the chosen outputs in a finite predicate. This proves (2).

## 4. Contradiction and consequences

Apply (2) to the maximal subpalette of §2. The field avoiding $S$ is covered by the colors in $C$ outside $S$. This relative complement has a finite coextension by [FinPower.lean](../lean/FinPower.lean). By the finite union argument there is one $d\in C$ outside $S$ such that arbitrarily large configurations as in (2) also have color $d$ throughout. Since $p$ holds here, each tuple of $m$ distinct entries already satisfies $B_d$ by the identity arrow. The same lists therefore witness $\mathcal L(S+d,\mathbf 1)$. Adjoining the color gives a strict extension in $\mathcal P_f(C)$ by finiteness and persistence of membership in $C$. This contradicts maximality, proving (1).

### Unary types over an earlier elementary submodel

Work in the special model of [elementary-guards](elementary-guards.md) and choose as the failed relation coextension on a predicate type $D$. This can always be arranged by passing from the original failure to coextension using RC. Let $N$ be the earlier elementary submodel there. Take $p$ to include its truth guard. Let $H=J_0^{D t}$ be the finite list of predicate tests on $D$ containing all such predicates from $N$. For colors use pairs $[U,V]$ of elements of $\mathcal P_f(H)$ that currently partition $H$ into two parts. Restrict the finite product by the partition test, taking its unique finite coextension. Use
$$
           L([U,V],X)=\forall Y(U(Y)\to Y(X))\land
                        \forall Y(V(Y)\to\neg Y(X)).
$$
Define this by unpacking the pair. The coding is necessarily injective and the two finite parts persist on their members. Every current $X$ has such a color by the restriction lemma. Therefore, except on a family of classes with a finite list of representatives, there are $m$ representatives in one coextension class with the same complete one-variable type over $N$, transported by a single $p$-arrow to $m$ different classes while retaining this very same one-variable type over the transported $N$. The arrow is elementary on $N$ itself. Both statements concern actual transports. The property about the unary type means that for each $\phi(X,\bar b)$ with $\bar b$ from $N$, all original and target instances share one truth value. It follows by taking the predicate term abstracting that formula, which is in $H$, and using the appropriate sign.

For some one type of this kind, no partial transversal meets all the classes giving successful witnesses in that color. In particular the field consisting of the first coordinates of such witnesses for that color has a failed restriction and all its members have a simultaneous split available with other members of the same field. To see the last assertion, a permutation of a successful tuple is still successful. One may first discard classes met by a specified partial transversal, including the joint partial for all earlier partial transversals of [elementary-guards](elementary-guards.md), since adding one more such partial cannot turn a coverable family into an uncoverable one.

### A necessary distinction

The conclusion concerns unary formulas on the original objects. It does not preserve all formulas about their pair, and does not assert that the transport on the elementary hull of each individual object is elementary. The stronger guard $p_a^*$ in [elementary-guards](elementary-guards.md) §4 includes the actual current outputs of singleton rows. The dependence on those outputs is expressed by a graph. Replacing (2) there by $p_a^*$ inside the color test here would require the later recomputed guard to equal the transport of the old guard. No such inference is warranted. In fact if there were a canonical representative graph in $N$ and the transport were elementary on both hulls, the common canonical output would have to transport to the chosen output of each separated object. That would be inconsistent with separation. Failure of Vicinity alone permits models where such a graph exists.


## 5. Formal verification of the pair case

[FinClique.lean](../lean/FinClique.lean), [Palette.lean](../lean/Palette.lean), [SwitchGuard.lean](../lean/SwitchGuard.lean), [SplitPairs.lean](../lean/SplitPairs.lean), [SplitFailure.lean](../lean/SplitFailure.lean) and [SplitSigns.lean](../lean/SplitSigns.lean) contain 48 new audited theorems. The end statements are `SplitPairs.splitPairs` for (1) with two representatives, `SplitFailure.failedPairs` for a color containing a field of split witnesses whose classes cannot be met by any partial transversal, and `SplitSigns.splitSigns` for the version with a finite list of signed tests and the same failure. The relation named `near` in [SwitchGuard.lean](../lean/SwitchGuard.lean) means failure of coextension. Each of these files passed the axiom and type checks.

There are two simplifications in the formal pair argument. A requested list may give several possible outputs per index, and the pair tests are required across **all** choices of outputs at distinct indices. The proof bounds a sublist by a finite field only when needed for freezing the tests. Also it freezes the single formula that every color on the subpalette satisfies its possible separation test on a given pair. Membership of each original color persists. The formal reasoning does not require names for either future point or a Barcan principle.

For the use over the elementary part one interprets the final signed-test theorem externally with the indicated finite list containing all the old abstractions. The assertion for arbitrary fixed lengths in §§1–4 remains a mathematical proof.
