# Ranks of local well-orders

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

Work in C at the designated point with the unboxed RC schema. This is a product rank argument in the style of ranks modulo a countably complete filter. It uses only the admitted relations of the typed system. In particular it does not assume an actual ordinal-valued rank function or that any of the internal orders are well-founded externally.

## 1. Statement

Let $B$ be an admitted basis of truths. Thus every truth has a refinement in $B$, where $p\le u$ means $\Box(p\to u)$. All notions of cofinality here refer to refinement. Write $D\alpha=\alpha t$ for the predicate type on $\alpha$. Let $E$ be an actual equivalence on $\sigma$, and $T$ an admitted field there. Put
$$
  Q(x,y)=\forall z\,(E(x,z)\leftrightarrow E(y,z)),\qquad
  F_p(x,y)=\Box(p\to Q(x,y)).
$$
Assume the following.

1. Each piece $\{y\in T:F_p(x,y)\}$ for $x\in T$, $p\in B$ has a well-order. There is no uniform bound on their sizes.
2. Any serial predecessor problem on a nonempty field at the row type $t\sigma t$ has a nonempty field on which it is still serial and which is narrow. A field is narrow if every admitted partial function on it with true propositions as values has a common true refinement for all these values. One may ask for the serial field to be a subfield of the original one, though the proof only requires seriality for the specified relation.
3. All admitted tests of subsets of $B$ have a well-ordered list in extension. In detail, a test is a predicate $D_0$ on predicate names for subsets of $B$ such that if $A,C$ agree in current extension on $B$ then $D_0(A)\leftrightarrow D_0(C)$. There is an admitted well-ordered field $L$ and a table $H(i,A)$ such that for each test there is $i\in L$ with $\forall A\,(D_0(A)\leftrightarrow H(i,A))$.

**Theorem.** There is a partial transversal of $E$ meeting every class touching $T$. In particular if the individual $E$-classes are well-orderable then assumptions 2 and 3 imply TC for $E$. The first assumption then holds by restriction for $T$ the entire sort, since actual truth of $p$ gives $F_p\subseteq E$.

For an ordinary formulation of 2, suppose an internal Peano system is given with induction for all admitted predicates and the usual zero and successor laws. It suffices that **every sequence of truths has a common true refinement**, for sequences on this system. To see this, for a serial predecessor problem use RC to obtain a single-valued predecessor graph on the field, then take an orbit starting at any one member. Ordinary functional iteration is available internally. For example take the intersection of all binary relations containing the starting pair and closed under going simultaneously to the next index and the selected predecessor. This relation consists precisely of the starting pair together with the one-step images of its members, since their union is itself closed and included in the intersection. Induction on the index gives existence and uniqueness by the zero and successor laws. The range is a nonempty serial subfield. For any partial graph into truths on its range, compose with the orbit and use $\top$ where undefined. This proves narrowness. Conversely each such orbit range is covered by the number field, so this sufficient condition can just be stated as narrowness of that field. No uniform witness for arbitrary transfinite dependent choice is necessary.

A sufficient condition for 3 is a well-order at the single type $D(Dt)$ of all test entities. Even TC for coextension of predicates on $D(Dt)$ suffices together with RC. Indeed it gives an extensional selector on all nonempty fields of test entities. The usual comparison of well-ordered attempts, with each point the chosen member of the complement of its predecessors, then gives a well-order of the whole type. This is the same initial-segment argument used for DSC in [protected-classes](protected-classes.md) §2, now taking all remainders.

Under these assumptions, failure for a restricted field implies that some single piece inside that field lacks a well-order. A stronger consequence is that **every** positive subfield contains such a piece, where positive means that no partial transversal meets all classes touching it. This is a size restriction on pieces. By itself it does not imply the failure of TC on any one piece.

## 2. Coherent comparisons on the pieces

At each $p\in B$, use the membership selector at type $\sigma\sigma t$ on the predicate of orders of the piece of $x$. An order used here may be taken to be a well-order. In the checked argument it suffices that any distinct two members are compared in at least one direction and that each nonempty subset has a member with no predecessor in it. This latter property rules out having both directions. The expression for the piece at $x$ is identical as a predicate to that at $y$ whenever $F_p(x,y)$ holds. This follows from Protected.exchange and congruence of intersection with $T$. Consequently the same order is selected on that whole piece.

Let $W_p$ be the resulting disjoint union of the strict comparisons, with no edges outside $T$ or between pieces. It is empty away from $B$. Each $W_p$ admits induction. If a progressive predicate fails somewhere, any counterexample has a predecessor counterexample, and one can take a minimal counterexample in its single piece. Moreover for distinct $E$-related $x,y\in T$,
$$
       p\in B,\quad p\le Q(x,y)
             \quad\Longrightarrow\quad W_p(x,y)\ \lor\ W_p(y,x).
 \tag{1}
$$
The proof from here on uses only induction and this eventual comparison property of the $W_p$.

## 3. A well-founded product with variable supports

Allow all rows $X$ of type $t\sigma t$, written $X_p(a)$. A row may be multivalued. Its domain is the field of $p$ with some $X_p(a)$. Call the domain cofinal when it has a true refinement of every truth. Define $X\lhd Y$ by these clauses.

* The two domains agree in current extension and are cofinal.
* There is a true $u$ such that whenever $p$ is true and $p\le u$, every $a,b$ with $X_p(a),Y_p(b)$ satisfy $W_p(a,b)$.

This relation admits induction. Otherwise the field of failures of some progressive predicate is nonempty and serial under predecessors. Use assumption 2 to obtain a nonempty narrow field $A$ serial for $\lhd$. For each $Y\in A$ choose by RC at $t$ a true bound $u_Y$ witnessing the second clause for some predecessor $X\in A$. Narrowness supplies a single true $u$ refining all $u_Y$. Take any $Y_0\in A$ and choose a true $p\le u$ in its domain by the first clause. Then the nonempty field
$$
                   \{b:\exists Y\in A\ Y_p(b)\}
$$
is serial under $W_p$. Indeed, given a witnessing $Y$, take a corresponding predecessor witnessing $u_Y$. Its domain contains $p$ and all its entries there precede $b$. This contradicts induction at $p$.

## 4. Comparing ranks without ordinal representatives

For any relation $r$ admitting induction, say $a\preceq b$ if some admitted relation $S$ contains $(a,b)$ and is a simulation. The latter means
$$
  S(x,y)\land r(u,x)\ \Longrightarrow\ \exists v\,(r(v,y)\land S(u,v)).
$$
Write $a\prec b$ if some $v$ with $r(v,b)$ has $a\preceq v$. Here $\preceq$ means comparison of levels, while $r$ itself need not be transitive. These definitions are internal. The following facts justify speaking of ranks.

* The union $\preceq$ of the simulations is itself a simulation. If every predecessor of $a$ is strictly below $b$ in level then $a\preceq b$, by adjoining just this pair. The identity relation and relational composition show reflexivity and transitivity. Composing a strict comparison on either side with a weak one gives a strict comparison.
* No $a\prec a$, by induction on $a$. A witness $v$ would have $v\prec a\preceq v$. Every strict comparison is weak, again by induction on the upper argument. If $a\preceq v$ for a predecessor $v$ of $b$, then each predecessor of $a$ is strictly below $v$, hence weakly below $v$ by induction, hence strictly below $b$.
* For all $x,y$ either $y\preceq x$ or $x\prec y$. Induct on $x$. If $x\not\prec y$ and $b$ precedes $y$, then $x\not\preceq b$. If $b\not\prec x$, every predecessor $a$ of $x$ satisfies $b\not\preceq a$, so $a\prec b$ by induction. This would give $x\preceq b$. Thus every such $b$ is strictly below $x$, proving $y\preceq x$.
* Every nonempty admitted field has a member of least level. Induct on $z$ to prove that if a member $x$ is weakly below $z$ then a least-level member exists. Either $x$ is one or a member strictly below it is weakly below a predecessor of $z$.

No well-order of a set of rank names has been postulated. Apply these facts to $\lhd$.

## 5. The rank of a disjoint union

If $X$ is a restriction of $Z$ to a cofinal subdomain, agreeing on all its rows there, then $Z\preceq X$. The relation of being such a pair is a simulation, since a predecessor of $Z$ restricts to a predecessor of $X$. For this purpose take the intersection with the domain of $X$.

Suppose $X,Y$ are restrictions of $Z$ to disjoint cofinal domains covering its domain. Then
$$
                    X\preceq Z\qquad\text{or}\qquad Y\preceq Z.
 \tag{2}
$$
Thus the rank before the split is the smaller of the two ranks after it. Induct on $Z$ for the assertion with arbitrary $X,Y$. If both alternatives fail there are $A\lhd X$ and $C\lhd Y$ with $Z\preceq A$ and $Z\preceq C$, by comparison. Merge $A,C$ by union. This gives a predecessor $D$ of $Z$, using the conjunction of the two witnessing truths as bound. The domains agree on the respective sides, so the induction hypothesis gives $A\preceq D$ or $C\preceq D$. Both imply $Z\preceq D\prec Z$, impossible.

## 6. Distinguishing equal ranks

Write $x_D$ for the singleton row with domain $D$ and sole entry $x$ everywhere on that domain. Associate to $x$ the test
$$
              I_x(A)\quad\Longleftrightarrow\quad x_{B\cap A}\preceq x_B.
$$
The test depends only on the current subset of $B$ determined by $A$. Indeed the predecessors for two such restrictions are exactly the same, so the two ranks agree by §4. This includes the case of noncofinal domain. On cofinal restrictions the test says the rank has stayed the same.

Let $x,y\in T$ be distinct and equivalent and suppose $x_B,y_B$ have the same rank. Put $A=\{p:W_p(x,y)\}$. Both $B\cap A$ and $B\setminus A$ are cofinal. If the first misses a cone of truths, intersect that cone with the cone below $Q(x,y)$ and use (1). This gives $y_B\lhd x_B$, impossible. If the second misses a cone, $x_B\lhd y_B$ is equally impossible.

We have $x_{B\cap A}\lhd y_{B\cap A}$, and $y_{B\setminus A}\lhd x_{B\setminus A}$ by (1). Hence
$$
                  \neg I_y(A),\qquad \neg I_x(\neg A).
$$
For example, $I_y(A)$ would give
$$
       y_{B\cap A}\preceq y_B\preceq x_B\preceq x_{B\cap A}
                 \prec y_{B\cap A}.
$$
Apply (2) to $x_B$. It follows that $I_x(A)$ holds. In particular the two tests differ, and even the following stronger statement holds. There is a partition such that each of the two points retains rank on one side and the other has strictly higher rank there.

## 7. Choosing the representatives

In each class touching $T$ retain all the points in $T$ of minimum rank of $x_B$. This is a single admitted predicate and it meets every required class by §4. By §6 any one test in extension identifies at most one of these points in its class. Therefore the first index in $L$ listing any test of a retained member of the class picks a unique member of it. This gives the required transversal on the classes touching $T$. The checked version combines the single fields at each index by CoverLift.combine.

Assumption 3 can be weakened to a well-ordered cover of the realized tests which never groups two with the opposing behavior of §6. Indeed only the single-field property and coverage are needed here. If (1) holds for **all** pairs of distinct points in $T$, one gets a well-order of $T$ itself. Compare first by the product ranks and then by first test index. Every nonempty admitted subfield has minimum rank and a first represented index at that rank. This last variant does not require an equivalence relation.

## 8. Two formulations and a limitation

The condition on countable sequences in §1 and the well-order on tests are separate. Here is another sufficient condition, with no well-ordered list of tests. Suppose there is an admitted ultrafilter on the current subsets of the basis containing every cone of refinements and closed under intersections of admitted sequences indexed by an internal Peano system. Take the order $x<y$ when the set of $p\in B$ with $W_p(x,y)$ belongs to that ultrafilter. In this argument use strict well-orders on the pieces. Within each $E$-class in $T$ this gives a strict linear order, by (1) and finite intersections. If a nonempty subfield within that class had no least member, use RC and iteration as in §1 to give a descending sequence. Taking the intersection of the comparison sets would give a single $p$ admitting a descending sequence for $W_p$, impossible by taking the range. Thus the order picks one representative in each required class. The ultrafilter is an additional hypothesis.

In the rank argument one can always take as $B$ all the truths. If the truth basis is indexed by the ordinary internal naturals, the countable refinement assumption already gives Vicinity. Thus the interesting cases for the rank argument have larger coinitiality. A countermodel with assumptions 2 and 3 could still have a failed equivalence with non-well-orderable pieces. Even though each $F_p$ has a simultaneous selector under RC, choosing one member per piece does not by this argument order the piece. No opposite inference is used.

## 9. Verification

The five files CurrentLevels, ProductLevels, LevelTests, FragmentOrders and OrbitLevels contain 38 theorems checked against both repository tests. They establish the theorem in §1 with the serial-field condition, including all the product rank, comparison, gluing and tie-breaking steps. The assembled result is OrbitLevels.main, with FragmentOrders.localOrders supplying the local hypothesis in the case of individually well-orderable classes. The Peano-system sufficient condition, the well-ordering variant, the ultrafilter result and interpretive consequences are mathematical arguments. The choices of local comparisons and of parameters for the graph masks were never necessitated.
