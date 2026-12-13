# Eventual agreement on types over a countable model

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

Work over a countable model $M$ of C and unboxed RC in the first-order typed algebra presentation, with actual equivalence $E$ at type $\sigma$. All uses of definability below allow parameters in $M$. Let $T$ be an admitted field at that type. Call it **positive** if no admitted partial transversal meets all classes touching it. The representatives in this definition can lie anywhere. We use the ideal and elementary hull arguments in [fixed-fields](fixed-fields.md) §§2–3. In particular nonpositive fields are closed under admitted unions indexed by an internally well-ordered field.

Here is a dichotomy for every positive $T$. The two outcomes are not asserted to be exclusive.

* There is a positive $D\subseteq T$ on which, modulo nonpositive pieces, every old true condition separates every two distinct points by their $E$-rows. There is a new $a\in D$ in an elementary extension fixing every old well-ordered field, for which **every** other member $b$ of $D$ equivalent to $a$ has row agreement with $a$ unrefinable by any old truth. Such a $b$ exists in the extension and the assertion about all other members persists in further elementary extensions. There cannot be a well-orderable basis of truths in $M$.
* There is a continuous injection of Cantor space into the complete types over $M$ in $T$, on which eventual equality $E_0$ is exactly the relation of being realizable together with row agreement under some old true condition. The types individually generate elementary extensions fixing all old well-ordered fields. Every one avoids the classes of every old partial transversal. Each $E_0$-class has a joint realization in a single such elementary extension, with all its members interdefinable over $M$.

Under a well-orderable basis of truths (BWO) the second outcome holds on every positive field. Then on this copy of Cantor space eventual equality is also exactly realizability as $E$-equivalent elements together in some elementary extension fixing **the basis alone**. There is no assumption that the old internal well-orders are well-founded externally.

## 1. Quotients of the space of types

Write $Q(x,y)$ for $\forall z(E(x,z)\leftrightarrow E(y,z))$. For an old proposition $p$ put
$$
           F_p(x,y)=\Box(p\to Q(x,y)).
$$
This is necessarily an equivalence by K. At a true $p$ it refines $E$ at the evaluation point. Write $q\le p$ for necessary implication, so $F_p\subseteq F_q$ when $q\le p$. These are computations with rows. Equivalence of $E$ is assumed only at the point.

On the compact metrizable Stone space of complete types in one $\sigma$-variable over $M$, write $u\sim_p v$ when the types have realizations together related by $F_p$ in an elementary extension. This relation is the kernel of a continuous function into the same type space. Fix a membership selector $K$ in $M$ and put $s_p(x)$ equal to its unique output for $F_p(x,-)$. For actual entities
$$
                  F_p(x,y)\quad\Longleftrightarrow\quad s_p(x)=s_p(y).
$$
Indeed $F_p(x,y)$ implies identity of these requests by 4 and Intensionality (Protected.exchange). For the reverse implication use the common instance. This argument works in elementary extensions too. Take the map $u\mapsto(s_p)_*u$ on types, continuous by definability of the graph. If two output types agree, one can realize both input types with a **common** output. For finite fragments of both types require of the output that it have a preimage satisfying the first fragment and one satisfying the second. Each such existential belongs to the same output type. Compactness gives the assertion. The converse follows at once from the equation.

The union $\sim$ of the $\sim_p$ over true $p$ of $M$ is an equivalence. Take the successive finite conjunctions of an external enumeration of truths to obtain an increasing sequence of these closed equivalences with the same union. In descriptive set theoretic terminology this makes $\sim$ hypersmooth. When BWO holds, realizability of $u,v$ as $E$-equivalent elements in an extension preserving the basis implies $u\sim v$. Indeed $Q(x,y)$ is then true, and a basis member refining it must be old. The converse for arbitrary types is not needed.

## 2. Refinement and splitting inside the model

Given $D$, for $x\in D$ ask $K$ for one member of
$$
                   \lambda z.\,(D(z)\land F_p(x,z)).
$$
Call the field of answers $V_p(D)$. Equivalently, it is the field of $x\in D$ chosen on their own request. The identity of requests for $F_p$-related inputs follows from Protected.exchange followed by applying the same intersection term. Thus $V_p(D)$ contains exactly one point per $F_p$-class touching $D$. For true $p$ it meets every $E$-class touching $D$, so is positive if $D$ is.

Put
$$
 L_p(D)=\{x\in D:\exists y\in D\ (x\ne y\land F_p(x,y))\}.
$$
When this is positive and $p$ true, put $A=V_p(D)\cap L_p(D)$. This is positive since it meets every $E$-class touching $L_p(D)$. We have two definable injections $e_0,e_1:A\to D$ with disjoint ranges. Take $e_0(a)=a$ and take $e_1(a)$ using $K$ on the request for another member of $D$ in the same $F_p$-class. This lies outside $V_p(D)$ and determines $a$ by uniqueness there. Both values are $F_p$-related to $a$. The two ranges are positive and touch exactly the same $E$-classes as $A$. This step uses only current functionality of the graphs.

## 3. What happens when splitting fails

Suppose there is positive $D\subseteq T$ such that $L_p(D)$ is nonpositive for every true $p$. For every well-orderable $B$ of propositions, removing all $L_p(D)$ with $p$ true in $B$ leaves a positive field by the ideal property. In it two distinct members $x,y$ must be equivalent, since otherwise this field would be its own partial transversal. The truth $Q(x,y)$ has no true refinement in $B$. This proves failure of BWO.

The members of $D$ alone in their $E$-class within $D$ form a partial transversal. Remove their classes. Apply [fixed-fields](fixed-fields.md) §3 to find a new $a$ in what remains, avoiding the classes of every old partial transversal, in a singleton hull $M(a)$ preserving the old well-ordered fields. In particular $a$ avoids each $L_p(D)$ by its old covering partial transversal. It has an $E$-equivalent mate in $D$ in this hull. Even in a further elementary extension, if $b$ is any such mate distinct from $a$, then $F_p(a,b)$ is false for every old true $p$. This proves the first outcome.

For the rest of the note suppose every positive $D\subseteq T$ admits a true $p$ with $L_p(D)$ positive. We may impose any extra true upper bound on $p$ in the refinement order, by taking a conjunction. The field of collisions can only increase.

## 4. A binary tree with common domains

Enumerate the true propositions of $M$ as $p_0,p_1,\ldots$. At level $n$ keep one positive field $D_n\subseteq T$ and injections
$$
            f_s:D_n\longrightarrow T,\qquad s\in 2^n,
$$
with disjoint ranges and $E(f_s(a),a)$ throughout their domain. Start at $D_0=T$ with the identity. Each level will have a true $q_n$ with $q_n\le p_n$, decreasing for $\le$, and
$$
                  F_{q_n}(f_s(a),a)\qquad(a\in D_n).
 \tag{1}
$$
At level zero take $q_0=p_0$.

Perform the following finite shrinkings of the common domain. They may all be done in $M$.

1. At every node of this level decide the next test in an enumeration of unary formulas over $M$, by restricting to a positive part of its pullback along $f_s$. Also handle the next pair of a definable total function of one argument and an old well-ordered field of the output type. Restrict so that the value at $f_s(a)$ either stays outside the field or is fixed at one old label. This uses the well-ordered cover property applied to the pullback after deciding membership. Use one such requirement per level at every node, running through all requirements. Finally remove from the common domain every class meeting the next old partial transversal. This excludes those classes from all images because the maps preserve the class of their input.
2. In the resulting positive field keep the representatives for $F_{q_n}$ of §2. Write $H_n\subseteq D_n$ for this positive domain. We have
$$
         a,b\in H_n,\quad F_{q_n}(a,b)\quad\Longrightarrow\quad a=b.
 \tag{2}
$$
3. Choose $r_n\le q_n$ true with $L_{r_n}(H_n)$ positive. Form $D_{n+1}=A$ and $e^n_0,e^n_1:D_{n+1}\to H_n$ as in §2. Define $f_{si}=f_s\circ e_i^n$ and $q_{n+1}=r_n\land p_{n+1}$. Since $q_{n+1}$ refines $q_n$ and $r_n$, transitivity of the fragments gives (1) at the new level. Injectivity, disjointness and containment in parent images follow by the construction.

Here is the point of the common domain. For **any** two strings $s,t$ of length $n$, any $a,b\in D_{n+1}$ and unequal bits $i,j$ one has
$$
                    \neg F_{q_n}(f_{si}(a),f_{tj}(b)).
 \tag{3}
$$
Otherwise (1) gives $F_{q_n}(e_i^n(a),e_j^n(b))$, contradicting (2) and disjoint ranges. All these universally quantified statements remain true in elementary extensions.

## 5. Reading off the types

For $x\in 2^{\mathbb N}$ take the nested images of $f_{x|n}$ on $D_n$. These nonempty sets specify a unique complete type $u_x$ since every test is decided. The map $x\mapsto u_x$ is continuous and injective by the same decisions and the disjointness of images. Its values avoid all old partial transversals in the sense of §3. Every realization generates a singleton elementary hull preserving all old well-ordered fields by the stabilization requirements and the definable Skolem functions of [fixed-fields](fixed-fields.md) §2.

In fact for all $x,y$ and $n$,
$$
            u_x\sim_{q_n} u_y
            \quad\Longleftrightarrow\quad
            x(k)=y(k)\text{ for every }k\ge n.
 \tag{4}
$$
If the bits differ at $k\ge n$, use (3) there, noting $F_{q_n}\subseteq F_{q_k}$. Conversely fix a realization $a$ of $u_x$ and let $a_n$ be its unique preimage under $f_{x|n}$ in $D_n$. This belongs to $M(a)$ and
$$
                    a_n=e^n_{x(n)}(a_{n+1}).
$$
For any $y$ with the indicated agreement set $b_y=f_{y|n}(a_n)$. It has all the required image memberships for $u_y$, because $f_{y|m}(a_m)=b_y$ for every $m\ge n$. It is $F_{q_n}$-related to $a$ by (1), and recovers $a_n$, hence $a$. This realizes the entire eventual equality class simultaneously in $M(a)$, independently of the choice of a sufficiently large $n$. The exact tests (4) hold on every pair in this joint realization, using their common preimage as soon as their tails agree. Since the $q_n$ are coinitial, this proves the second outcome.

As a consequence, $\sim$ on the indicated types cannot have a Baire measurable complete invariant in a second countable Hausdorff space. Pull one back along the displayed injection. Every inverse image of a basic open set is invariant under finite bit changes and has the Baire property. Each is meager or comeager, since a nonmeager one is comeager on a cylinder whose finitely many bit translates cover the space. Thus all basic membership decisions agree on a comeager set, forcing a constant value there. No single eventual equality class is comeager.

## 6. Verification and limit

[TwinFields.lean](../lean/TwinFields.lean) proves 19 lemmas with both repository checks for the fragment calculations, the two injections, positivity, the well-ordered elimination and the implication from BWO to the existence of a split. The countable construction and type argument are external mathematical proofs. They require no admission of infinite external arrays.

The new equivalence on types is a countable union of increasing closed equivalences even before the construction. A copy of eventual equality is consistent with precisely that complexity. Passing to countable products of the embedding would be a different matter. In particular arbitrary tuples of realizations each preserving old well-orders in its own hull need not preserve them in the joint hull, and one cannot assume a continuous choice of a joint type classifying such tuples. These results alone do not settle the implication.
