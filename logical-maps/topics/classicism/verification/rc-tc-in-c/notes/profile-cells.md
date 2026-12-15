# Choice of test profiles on a well-order

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

The setting is C with unboxed RC at every type. Except for §5 the results use only the ordinary current deduction rules. In particular no Barcan, persistence or necessitated choice premise is used. All orders, graphs, classes and tests are internal. The elementary extensions in §7 are external constructions.

## 1. Main implications

Let $E$ be an actual equivalence on $\sigma$, let $T$ be a field on that type, and say $T$ is covered if some admitted partial transversal meets every $E$-class touching $T$. Representatives may be outside $T$. A field is positive if it is not covered. Let $A$ be a well-order with strict order $q$. Say it is too long if there is no admitted functional graph on $A$ taking values in $T$ with pairwise $E$-inequivalent values. This can be strictly more useful as a hypothesis than ruling out all injections into $T$. Use $A_i$ for the strict cut before $i$.

For a field $B$ write $\operatorname{Reps}(B)$ for a transversal on the predicate entities for current agreement on $B$. Write $\mathsf{S}(A,B)$ for dependent choice of subsets of $B$ along $A$, as in [regular-cut](regular-cut.md) §3. It asserts solvability for every serial relation of the form $U(i,H,P)$ respecting current agreement on $B$ in the earlier rows of the history $H$ and in the candidate output $P$. The solution is one binary table whose row at each $i$ is allowed on that history.

Here are the results.

1. $\operatorname{Reps}(A_i\times B)$ for every $i\in A$ implies $\mathsf{S}(A,B)$. This does not require representatives on the full product.
2. Suppose $T$ is positive and $A$ is too long. If $\mathsf{S}(A,B)$ holds then for **every** admitted family of tests $F(x,b)$, some one current pattern on $B$ occurs on a positive part of $T$. In particular the pattern of an individual point can be used. No uniformity of the initial test pattern across an equivalence class is required.
3. With the same positivity and length hypotheses, for every admitted prewellordering on $T$ one tied level contains a positive field. This does not require $\mathsf{S}$, any representatives of the levels or any class invariance.
4. Suppose also that the truths have a well-orderable basis $D$, and each part of one $E$-class in $T$ can be well-ordered individually. Then for some such part $J$ one has
$$
      \neg\mathsf{S}(A,D\times J),\qquad
      \neg\operatorname{Reps}(A_i\times D\times J)
                     \quad\text{for some }i\in A.
$$
Thus one obtains a failure for agreement on an actual well-orderable field and an explicit serial request without a solution. No bound on the sizes of the classes is used here.

In these statements products can use one actual field of pair codes. For positions $a,b$ the predicate $\lambda z w.(a=z\land b=w)$ is injective in the pair by application. Agreement of tables on the product is interchangeable with agreement of predicates on its pair codes. Read by application and write by existentially quantifying the two coordinates. These are inverse up to actual agreement and are terms. For example, to transfer representatives of predicates on pairs to representatives of tables, read exactly the chosen predicates and keep their term images. Two such readouts agreeing on the product have equal source predicates by uniqueness, hence equal readouts as entities. Pulling representatives back by an admitted injection of fields also works. Encode each subset by its image with no other points and restrict the chosen name to the original field using the fixed injection graph in the reading term. The same reasoning transfers $\mathsf S$ along admitted bijections on the output field, since the requests respect current agreement.

## 2. Normalizing just what the step reads

Take a family of fields $G_i$ of tables, each with exactly one entity per current matrix on $A_i\times B$. RC supplies the assignment by a graph on $i$ by selecting an instance of the property of fields just stated. Take another membership selector $K$ at the type of predicates on $B$'s sort. If $V$ is an arbitrary trial history, let $M$ be the unique member of $G_i$ agreeing with $V$ on $A_i\times B$. Let $P$ be the instance chosen by $K$ on the request $U(i,M,-)$. Use the following deterministic rule for the bits of the next row.
$$
                 H(i,b)\quad\longleftrightarrow\quad P(b).
$$
The graph notation on the right means existentially quantify the chosen field, its matching matrix and the chosen output. The set of qualifying matrices before applying $K$ is unchanged by a change of history preserving the earlier bits on $B$. Thus the prescribed row on the whole sort depends only on the earlier rows in current extension. Ordinary deterministic recursion CurrentRec.solve applies. For the resulting history $H$, the selected $P$ satisfies $U(i,M,P)$. Since $M$ matches the history on the earlier rectangle and $P$ agrees with the actual output row, the required $U(i,H,H_i)$ follows. There was no need to pass a merely coextensive argument to a selector.

There is a useful transfer from $\mathsf{S}(A,B)$ to the ordinary current-history dependent choice principle of [Blocks.lean](../lean/Blocks.lean). Suppose $F(x,-)$ distinguishes all entities of one sort by their bit patterns on $B$. For a trial bit table $H$, read its row $i$ as the predicate on points $x$ saying that $F(x,-)$ has just those bits. Given a serial ordinary rule on point histories, allow a bit row precisely if it has the pattern of some point permitted by that rule on the read table. Earlier bit agreement gives earlier read-row agreement. A solution in bits reads as a solution in points by separation. Pairwise disjointness of the codes is unnecessary. The version restricted to a field of points uses the same construction with membership imposed on readout and requests.

## 3. A test family with covered fibres gives a failed request

For $P$ on the sort of $B$, let
$$
 C_P=\{x\in T:\forall b\in B\ (P b\leftrightarrow F(x,b))\}.
$$
Suppose all these fields are covered. Empty fibres cause no problem. For a trial bit history $H$ define
$$
 R(i,H,x)\quad\longleftrightarrow\quad
   x\in T\ \land\ \neg\exists j\in A_i\ \exists y\in C_{H_j}\ E(y,x).
$$
For every $i,H$ this has a witness. Indeed a partial transversal covering $C_{H_j}$ covers its entire saturation, by transitivity. If there were no witness, the saturations would cover $T$. A well-ordered union of covered fields is covered. Use RC at the predicate type to choose the partial transversals on the indices, and use the first one hitting each class. This is CoverLift.combine.

Now demand a bit row agreeing on $B$ with $F(x,-)$ for some $x$ satisfying $R(i,H,x)$. The demand is serial and respects present agreement, including on arbitrary trial histories. Given a solution $H$, RC at $\sigma$ chooses one witnessing $x_i$ per index. If $j<i$ then $x_j\in C_{H_j}$ and hence $\neg E(x_j,x_i)$. This contradicts the length bound. This proves the assertion for $\mathsf S$ and specifies the failed request precisely. An alternative checked proof under the stronger premise of §2 runs the recursion directly on a graph of selected points. Before each step read earlier profiles and normalize on the rectangle, then apply the selector at $\sigma$ to $R$ on this normalized table.

In fact, before imposing any length assumption, under the same premise on the fibres one can solve **every** $\mathsf{S}$-length with values in distinct classes, in the sense that $\mathsf{S}(A,B)$ gives such a graph on $A$. Thus if all well-orderable fields have representatives for their subsets and some well-orderable test field has only covered fibres, every actual well-order at every type fits into a partial transversal within $T$.

## 4. Thinning by an extensional operation

Suppose $T$ positive and $A$ too long. Let $\Phi(X)$ be a predicate operation such that $X\cap\Phi(X)$ is nonempty for positive $X\subseteq T$. Require that coextensive inputs give coextensive outputs. Then for some $X\subseteq T$ the field $X\cap\Phi(X)$ is positive.

Indeed define the following by ordinary current recursion on $A$.
$$
   X_i=T\setminus\bigcup_{j<i}[H_j]_E,\qquad
   H_i=X_i\cap\Phi(X_i).
$$
Here brackets indicate saturation. The rule respects earlier extensions. If each $H_i$ were nonempty, choosing an instance at each $i$ by RC would violate the length bound. Fix an empty row. If every row is covered, their union is covered, and so is its saturation. Thus $X_i$ is positive, since otherwise combining two partial transversals with priority would cover $T$. This contradicts emptiness of the row.

For a prewellordering use the operation taking all current minima. The proof only needs that every nonempty admitted subfield has an element weakly below all of it. No ordered quotient has to be represented by a field. This yields item 3.

For the size application order $x,y$ by whether $T\cap[x]_E$ injects into $T\cap[y]_E$. If each such part is well-orderable then every nonempty family has a least size. For clarity, fix one member and one well-order on its part. Every strictly smaller size occurring is the size of a proper initial segment of that order, by comparison with any well-order on a smaller part. If there is such a segment take the first and choose one member realizing its size. No part can be strictly smaller than that one, by comparison with the segment. Otherwise the original member works. Comparison uses the union of isomorphisms of initial segments, and if both orders have a remainder their least unused points extend that isomorphism. Only one order at a time has been chosen. By item 3 there is a positive $X\subseteq T$ and a $y\in X$ such that all the original class parts of $x\in X$ inject into $J=T\cap[y]_E$. The same applies to their restrictions to $X$. The length bound persists for $X$.

## 5. Distinguishing points in a class

Take a basis $D$ of truths under necessary implication. The proof works for any $D$ at this stage. Put
$$
 Q(x,y)=\forall z(E(x,z)\leftrightarrow E(y,z)),\qquad
 F_p(x,y)=\Box(p\to Q(x,y)).
$$
For $p\in D$ this is an equivalence refining $E$. If $F_p(x,y)$ then the predicates
$$
                U_{p,x}=\lambda z.(Xz\land F_p(x,z))
$$
and $U_{p,y}$ are identical as entities. Indeed $F_p$ persists by 4 and is an equivalence at every point by the laws of coextension, without any requirement on $E$ at other points. Hence the predicates agree necessarily and Intensionality applies.

Suppose each such piece for $x\in X$ separately injects into $J$. This follows in §4 and is all that is used here. Apply a membership selector on binary graphs to the property of injecting $U_{p,x}$ into $J$. The selected graph is the same for all members of that piece by identity of the input predicate. Let $c_x(p)$ be its value at $x$. The assignment is by a graph using existential quantification, as in [fragment-labels](fragment-labels.md) §2.

Use as tests on $D\times J$ the graph of $c_x$. If $x,y\in X$ are $E$-equivalent, $Q(x,y)$ is true, so for some $p\in D$ one has $F_p(x,y)$. Agreement on all the tests forces equal labels at this $p$, hence $x=y$ by injectivity. Each fibre is therefore a partial transversal and covers itself. Section 3 gives the failure of $\mathsf{S}(A,D\times J)$ and §2 gives the required proper rectangle without a representative field. This proves item 4. In particular, if representatives exist on every well-orderable field, the three conditions of a long order, a well-orderable basis, and individually well-orderable class parts cannot all hold in a separation.

## 6. The first failure on a well-order

If there is a failure of $\operatorname{Reps}$ on some well-orderable field, there is a first length $\kappa$ of such a failure. Within one witnessing order take the least strict cut where it fails, or use the full order if there is no such cut. Comparison and transfer along bijections imply that this is an initial ordinal. This notation designates an admitted well-order and does not assume any type of ordinal representatives. The order is infinite. On a finite field every subset can be given by a finite predicate, and coextensive finite predicates are identical by strong finiteness as in [finite-covers](finite-covers.md) §2. Alternatively, inductively carry along a finite list of distinct predicate representatives, adding a new bit by two copies with the new argument respectively removed and adjoined.

For $\lvert B\rvert<\kappa$ with $B$ well-orderable, one has $\mathsf S(\kappa,B)$. Indeed the strict cuts times $B$ have size below $\kappa$. Here is the internal cardinal calculation. If the square of some smaller infinite initial ordinal does not inject into that ordinal, take the first such $\lambda$ among the cuts of $\kappa$. Sort pairs first by maximum, then lexicographically. The predecessors of any pair are contained in the square of a segment through a point below $\lambda$. That segment has strictly smaller cardinal since an infinite initial ordinal is a limit, by shifting the first copy of the naturals to absorb one point. Its square has cardinal below $\lambda$ by minimality or finiteness. If the order on the pairs had type greater than $\lambda$, one pair would have predecessors of size $\lambda$, impossible. This comparison proves the assertion on products, including when the two factors have different sizes, by bounding both by the larger. Finite products of finite fields are finite. The argument only compares actual well-orders and their cuts.

Consequently every positive $T$ admitting a family on such a $B$ with all fibres covered admits a graph of $\kappa$ many inequivalent members. In particular if $\kappa$ is too long and the basis and each individual class part are well-orderable of cardinal below $\kappa$, the argument of §§4–5 rules out positivity. Conversely if $A$ is any infinite initial ordinal too long and the basis and each class part have cardinal below $A$, a failure of representatives occurs strictly **below** $A$. No regularity of $\kappa$ or $A$ is required.

## 7. Elementary extensions preserving subsets

Work over a countable fibre $M$ with positive $T$ and $A$ too long. There is an elementary extension of the kind in [fixed-fields](fixed-fields.md) §3 which in addition preserves **all admitted subsets** of each old well-orderable field $B$ for which $M\models\mathsf S(A,B)$. That is, for each predicate in the extension, some predicate in $M$ has exactly the same current bits on $B$ in the extension. In particular all well-orderable fields qualify when all such fields admit representatives of their subsets. If $A$ has length at most a first failure $\kappa$, every well-orderable $B$ smaller than $\kappa$ qualifies by §6 and restriction.

Use a type of one generator. As in [fixed-fields](fixed-fields.md) choose a membership selector per type in $M$ for definable Skolem operations. Build a descending sequence of positive definable fields inside $T$, deciding unary formulas, omitting the classes hit by each old partial transversal, and making each definable function into an old well-ordered field constant whenever its value is in the field. These steps use only finite union and the well-ordered union rule of §3. Every later field remains positive and $A$ stays too long for it.

Also enumerate all tests $F(x,b)$ over $M$ for all eligible old $B$. Section 3 makes each of them constant as a bit pattern on a further positive field. The chosen pattern is presented by an old predicate. Realize the complete type by compactness and take the Skolem hull over $M$ of this realization. Every old well-orderable field stays fixed since every object of the hull is definable from the generator over $M$. Apply the same observation to a new predicate $Z$ and use the test describing membership of $b$ in the predicate defined at $x$. Such tests are admitted by translating their first-order graphs into formulas and using abstraction. This proves the assertion on subsets, without any need for uniqueness of a representative. In fact the agreement formula quantified over $B$ is in the type.

It follows that an old field $W$ of any type also stays fixed if its members have distinct profiles on some such $B$ under one old family of tests. A new member would have an old profile, realized in the smaller model by elementarity and with unique realization in the extension. This includes actual representative fields whenever present.

One may iterate for $\omega_1$ steps using the same $T,E,A$ and taking unions at limit stages. The output has size $\aleph_1$ and $\aleph_1$ distinct classes meeting $T$, since each new class omits all earlier points. Each admitted well-order is externally countable, and each admitted well-orderable $B$ satisfying $\mathsf S(A,B)$ has only countably many distinct admitted subsets. Indeed its field, its order and the relevant formula occur at a countable stage. No later step or union adds any elements or subsets to it. The Skolem hulls need not contain all predicate names with the same bits.

## 8. Verification boundary

Four files pass both repository checks.

* [ProfileCell.lean](../lean/ProfileCell.lean) proves the direct proper-rectangle argument, including room, normalization, locality and the contradiction by distinct classes.
* [Thinning.lean](../lean/Thinning.lean) implements §4 through the result on minimum levels for any relation with the stated minimum property.
* [ProfileLabels.lean](../lean/ProfileLabels.lean) checks the pair-coded test argument and the implication to coverage from the minimum property on injections and the relevant proper-rectangle representatives. It uses [FragmentLabels.lean](../lean/FragmentLabels.lean) for the modal calculation.
* [ProfileDC.lean](../lean/ProfileDC.lean) proves the factorization through dependent choice of sets, including the failed request and transfer to point choice by bit patterns.

The order comparisons, cardinality calculations, elementary extensions and general product-transfer discussion are mathematical arguments. The four files add 23 checked declarations. Nothing here shows that a too-long order must exist, that the basis and classes are well-orderable or that the required representative fields always exist. In particular the result gives no contradiction when choice already fails for agreement on a small well-orderable field. A well-order of $B$ does not select representatives of arbitrary predicates on $B$. The original implication remains unresolved.
