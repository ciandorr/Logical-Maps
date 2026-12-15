# Arrays and the Baire property of the truth filter

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

Only a single unboxed membership selector is needed, at the type of binary tables. This note concerns the possibility of constructing a countermodel in a surrounding universe where elementary selections on reals are available but well-ordering fails. The obstruction applies even without the failure of TC. The internal calculation in §1 uses C. Beginning at §2 the assumptions about countability, Baire category and coding are external and will be stated separately.

## 1. Equality of answers to requests for rows

Let $I,J$ be fields of types $\iota,\sigma$. For a predicate $F$ on $\sigma$ let $\mathrm{Fin}(F)$ be strong finiteness as in [modal-ramsey](modal-ramsey.md). Write $X,Y$ for tables of type $\iota\sigma t$. Use the equivalence
$$
 R(X,Y)\quad\longleftrightarrow\quad
 \forall i\in I\ \exists F\,\big(\mathrm{Fin}(F)\land
       \forall j\in J\setminus F\,(Xij\leftrightarrow Yij)\big).
$$
It is necessarily an equivalence, using binary unions of finite fields. There is no requirement of a uniform bound on the row errors.

More generally suppose $R$ is necessarily an equivalence on $\tau$. Let $Q_R(X,Y)$ say the $R$-rows of $X,Y$ are coextensive. Fix a membership selector $K$ on $\tau$ at the point. For every proposition $p$ let $S_p(X)$ be the actual output of $K$ on
$$
                   \lambda Z.\,\Box(p\to Q_R(X,Z)).
$$
The request contains $X$. Its unique chosen instance, which is described by a graph, satisfies
$$
           S_p(X)=S_p(Y)\quad\longleftrightarrow\quad
                       \Box(p\to R(X,Y)).
 \tag{1}
$$
For the forward direction use transitivity and symmetry inside the box, on the original common output. In the reverse direction the requests are identical as entities. The boxed comparison persists, and implies current coextension of the two requests at every subsequent point. This gives identity by Intensionality. In particular for true $p$ we have $R(X,S_p(X))$. Whenever $R(X,Y)$ holds now the answers agree for every $p\le R(X,Y)$, with $\le$ denoting necessary implication.

For tables fix a row $a\in I$ and a true $p$. Let $P_F(X)$ mean that $X$ and $S_p(X)$ agree on this row at every column in $J\setminus F$. Each table belongs to such a field for some $\mathrm{Fin}(F)$. Write $\theta_{ab}(X)$ for the **term** flipping bit $(a,b)$ by exclusive or with the equality code of $(a,b)$. It is an involution on the entities by necessary pointwise equivalence. At every point any row of these two inputs differs on at most the singleton of the transported $b$, so (1) implies $S_p(X)=S_p(\theta_{ab}(X))$. Consequently
$$
                 P_F(X)\ \land\ b\in J\setminus F
            \quad\Longrightarrow\quad \neg P_F(\theta_{ab}(X)).
 \tag{2}
$$
Even more generally, toggling a mask whose support on each row is contained in a strongly finite set throughout $p$ leaves the answer identical at the starting point. The finite sets witnessing the condition may vary with the row and the point.

## 2. Countably infinite rows and columns

In this section assume $I,J$ at the point have specified enumerations without repetition of order type ordinary $\omega$, that each strongly finite field of columns meets $J$ in an externally finite set, and that every external binary table on $I\times J$ is realized in current extension. For example use the same externally countably infinite field for both and assume all its external binary relations are admitted. An infinite intersection with a strongly finite field would then carry an admitted strict order with no least member, contrary to FinOrder.minPart applied to its restriction. The finite witness assumption makes $R$ exactly equality modulo finite changes separately in each row, usually written $E_3$. The other direction uses iterated adjoining of a fixed ordinary finite number of points.

For orientation, topologize the **names** of tables by cylinders specifying finitely many current bits. This may not separate names. On this space at least one definable $P_F$ fails the Baire property, without any basis assumption. Indeed the $P_F$ for finite initial segments of the columns cover by §1. The space is Baire since its opens are exactly the inverse images of opens of binary array space under a surjection. If any $P_F$ has the Baire property and is nonmeager it is comeager on some nonempty basic cylinder. Take $b$ outside $F$ and all columns mentioned there. The map $\theta_{ab}$ is a homeomorphism of that cylinder. Intersecting the two comeager sets contradicts (2). Here and below the Baire property means equality with an open set modulo a meager set.

This argument on names does not yet say that real sets fail the Baire property. Different names of one array need not have the same answer. The next argument handles arbitrary choices of names. It uses infinitely many rows, with a separate finite error allowance on each.

## 3. A category lemma for arrays

Write $W=2^{\mathbb N\times\mathbb N}$ with its ordinary product topology, and
$$
      G=\prod_{i\in\mathbb N}[\mathbb N]^{<\omega}
$$
with discrete row factors and coordinatewise symmetric difference. The action $g x$ flips in each row of $x$ just the columns specified by $g$. Both $W$ and $G$ are Polish spaces. A basic open condition in $G$ may specify entire finite sets in finitely many rows and leaves all other rows free. The map $(x,g)\mapsto(gx,g)$ is a homeomorphism and its own inverse.

**Lemma.** Suppose $f:W\to W$ is Baire measurable and $f(x)\,E_3\,x$ for comeager many $x$. Then
$$
              \{(x,g)\in W\times G:f(x)=f(gx)\}
 \tag{3}
$$
is meager. It suffices that $f$ be given and Baire measurable on a comeager subspace, considering pairs with both arguments in that subspace.

To prove this, extend arbitrarily by the identity on the remaining meager set. The equality test in (3) has the Baire property by checking bits, using the homeomorphism above and the open coordinate projection. Suppose it is comeager in a nonempty basic rectangle $U\times V$. Fix a row $a$ unrestricted in $V$. For $m\in\mathbb N$, put
$$
     D_m=\{y:\forall j\ge m,\ f(y)(a,j)=y(a,j)\}.
$$
These are Baire sets whose union is comeager. We need a restriction on $y=gx$ which retains arbitrarily late free bits of $g$ at row $a$.

In coordinates $(y,g)=(gx,g)$ the image of $U\times V$ contains a rectangle $U_0\times V_0$ with the action at row $a$ restricted only by finitely many bits. Indeed prescribe a possible $y$ on the finite bits defining $U$, and require that $g$ give on these bits exactly the toggles of one fixed member of $V$. Then $gy\in U$. This condition on $g$ inside $V$ is clopen and places no constraint on other bits in row $a$. Use the Baire category theorem on $U_0$ and shrink only $U_0$ to a basic cylinder $U_1$ where some $D_m$ is comeager.

Choose $j\ge m$ outside the bits restricted at row $a$ by $V_0$ and $U_1$. On $U_1\times V_0$ the map
$$
                  (y,g)\longmapsto(\theta_{aj}y,g+\{(a,j)\})
$$
is a homeomorphism preserving $x=gy$. Choose a point and its transform both in the comeager set satisfying $y\in D_m$ and $f(gy)=f(y)$. The two $f(y)$ values must be equal, since $gy$ was unchanged. Their $(a,j)$ bits differ by $D_m$, a contradiction.

## 4. Covers by truth conditions

Continue the hypotheses of §2. Suppose there is a specified assignment $x\mapsto L(x)$ of names realizing the arrays on a comeager subset $C\subseteq W$. It need not be an admitted operation. Let $f_p(x)$ be the actual array of $S_p(L(x))$. Take a family $B$ of truths for which every $f_p$ with $p\in B$ is Baire measurable on $C$. Write
$$
  Z=\{(x,g):x,gx\in C\},\qquad
  r(x,g)=R(L(x),L(gx))\quad((x,g)\in Z).
$$
The set $Z$ is comeager in the product. Every value of $r$ is a **true proposition entity**. By (1), for each $p\in B$ the set
$$
             Z_p=\{(x,g)\in Z:p\le r(x,g)\}
 \tag{4}
$$
is contained in the meager set (3) for $f_p$. Equality of the outputs as entities implies equality of the actual arrays. Only that implication is used.

Thus if $B$ refines all truths these meager sets cover $Z$. In particular $B$ cannot be countable. In an ambient ZFC universe its size is at least the covering number of the meager ideal of $W\times G$. The proof needs only **one** of the membership selectors, and no assertion that any particular term in C must define a Baire function on a space of external names.

## 5. When all real sets have the Baire property

Work now in a surrounding universe of ZF with dependent choice in which all subsets of the usual real spaces have the Baire property. Keep the lift $L$ on $C$ from §4. Every $f_p$ then has the required regularity. Here are stronger consequences.

* There is no coinitial linearly ordered family of truths, even one which is not externally countable. More generally no well-ordered family of chains has coinitial union. Orders and families in this assertion are external.
* For any fixed countable lists of operations from finite tuples of propositions to propositions there is an injection of Cantor space into the truths, with the following independence property. No member is refined by any true output of an indicated operation on finitely many **other** members. Fixed parameters and the finite conjunction operations can be included. The operations need not be terms. In particular the family can be chosen pairwise incomparable, with no member refined by a finite conjunction of others.

For the first assertion let $D$ be any chain and $U=\bigcup_{p\in D} Z_p$. The sets $Z_p$ for $p\in D$ are nested. If $U$ were nonmeager, take an open set on which it is comeager. On $U$ compare two points by reverse inclusion of their nonempty sets of witnessing $p\in D$. These sets are final segments for the direction of refinement and are comparable. For a fixed point $z$ choose any one witness $p$. All points whose witness set includes that of $z$ belong to $Z_p$, hence form a meager set. The comparison relation has the Baire property. The Kuratowski–Ulam theorem applied in the open set makes the comparison and its inverse meager, although their union contains the square of a comeager set. This proves $U$ meager without any choice of witnesses as a function.

A well-ordered union of meager sets of reals is meager under the present assumption. For if the union is comeager on a nonempty open set, assign to each point in the union its first covering index. Equality of indices has meager sections and the Baire property, hence is meager in the square. There is a Cantor set of points in the union with pairwise distinct indices, by the elementary perfect set construction given below. This would well-order Cantor space, impossible here. For example, such an order would pick one element from each orbit of the countable group of finite bit flips. Its translates are disjoint and cover. A set meeting each orbit once cannot be meager, and if it had the Baire property it would be comeager on a cylinder fixed by a nonidentity translation, which is also impossible. This proves the more general chain assertion by applying it to their meager unions $U$.

For the independence assertion, for each operation $h$ of arity $k$ take the relation on $(W\times G)^{k+1}$ which requires every argument in $Z$ and
$$
             h(r(z_1),\ldots,r(z_k))\text{ true},\qquad
             h(r(z_1),\ldots,r(z_k))\le r(z_0).
$$
Every section in $z_0$ is meager by (4). The relation is meager by Kuratowski–Ulam. Include the identity function to ensure distinctness of the resulting values.

Here is the required perfect set construction for countably many meager relations on finite powers, avoiding each one on tuples of distinct points. Include the complement of the prescribed comeager set as a unary relation. Cover the meager relations by countably many closed nowhere dense sets, keeping track of arities. In a nonempty open set of a perfect Polish space construct a binary tree of open sets with disjoint sibling closures inside their parent and diameters tending uniformly to zero. At each level after choosing the splits, shrink the finitely many open sets so that the closed products for each list of distinct nodes of that level avoid the first finitely many listed closed sets of matching arity. This is possible by successive shrinkings using nowhere density in the product, since the nodes are distinct. Increase the number of tests at each level without bound. The limit points are a copy of Cantor space as desired. Apply $r$ to these points to obtain the independent family.

## 6. A version without choosing names

One can remove the lift assumption for the **countable** basis exclusion when the surrounding universe satisfies dependent choice and determinacy of games on integers. Suppose $p_n$ is a countable coinitial list of truths, with repetitions allowed. For each $x\in W$ consider all sequences of binary tables $(y_n)_n$ for which a **single** name $X$ of $x$ has $y_n$ as the current table of $S_{p_n}(X)$ for every $n$. This defines a total multivalued relation from reals to reals by §2. On a comeager subset it has a continuous uniformization by the game argument below. Write $f_n(x)$ for the $n$th table supplied by that uniformization. For $x,gx$ in this domain use one witnessing name for each, just for this pair. Some $p_n$ refines the truth that these names are $R$-equivalent. Equation (1) yields $f_n(x)=f_n(gx)$. This contradicts §3 by a countable union. There is no simultaneous selection of witnesses on a family of pairs.

For completeness, uniformization on a comeager set for a total real relation follows from the following integer game. Identify the input space with Cantor space by flattening bits, and use Baire space for outputs. Player I and player II alternately extend a common finite string of input bits, each move adding a nonempty finite block. At every move II also announces one output integer. II wins just if the completed pair belongs to the relation. If I has a winning strategy, work in the cylinder determined by its first move. There is a comeager set of inputs there each compatible with that strategy and **any** prescribed output. At each finite play following I and each candidate next output, require of the input that if it extends the current prefix after I's move, then it permits a block by II and the prescribed answer from I still along that input. This is a dense open requirement by making II's block long enough to extend any proposed longer prefix. There are countably many requirements. On such an input choose one output in the relation and play accordingly, a contradiction. Thus II has a winning strategy. Impose the analogous dense open requirements after II's moves and at the start, allowing I a block followed by a compatible answer from II. At each step choose the first compatible block in a fixed enumeration. The choice is locally constant on the comeager domain because compatibility of each candidate is a finite prefix test. The resulting output is continuous there and uniformizes. This argument needs only determinacy for the indicated game.

When the table-name sort has an external surjection from the reals, one may apply the same game directly to names, coding them by reals, to obtain the lift $L$ on a comeager set. With the all-sets Baire property this gives §5 without a specified naming operation. In particular a proposed real-coded construction with every binary array admitted and externally well-founded well-orders at the proposition sort cannot have an internal well-ordered basis under these surrounding assumptions.

## 7. Verification and scope

[ArrayRows.lean](../lean/ArrayRows.lean) proves 16 lemmas for §1, including (1), the exact flip involution, the sparse-change rule and (2), with both repository checks. The category, determinacy and model consequences are mathematical proofs. The row relation is chosen so that it is an equivalence for **all** values of its parameters, permitting the use of its boxed equivalence laws. Neither the selector nor a particular assignment of names is necessitated.

The admission of all external binary arrays is essential to these applications. A countable Henkin model, even one with an internal infinite field and a countable external truth basis, need not realize all real arrays. Likewise C imposes no automatic regularity on an external assignment of names and their chosen outputs. These conclusions exclude certain proposals for a separation and say nothing by themselves against such countable Henkin models.
