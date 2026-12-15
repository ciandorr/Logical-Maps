# A tower independent of the failed equivalence relation

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

This is a supplement to *Persistent chains and Relational Choice in C* and *Recursion along modal predecessor relations in C*. It combines their conclusions. The argument is mathematical, in action models. The general tower construction and the recursion result also have separately checked parts. The new application to orders in this supplement has not been formalized.

## The restriction

Suppose that at a point of a model of C there is a membership selector $K$ for the properties of a type $\sigma$. If $\sigma$ cannot be well-ordered there, then, given **any** true proposition $p$ at that point, there is a tower of labels satisfying all four conditions below.

1. The definition uses just $K$ and $p$. It gives an internally well-ordered set of entities of type $\sigma\sigma t$. The labels persist, and the order is preserved by transport in the weak sense. The strict predecessor relation on this set supports modal induction in the sense of the recursion note, at every reachable point.
2. Call a point active if $p$ holds, $K$ is still a membership selector, and $\sigma$ still cannot be well-ordered, using the transported values. At each active point the tower has no last element. It admits an internal order-isomorphism to a well-ordered subset of $\sigma$ there.
3. Every arrow between active points induces a strict order embedding. From **each** active point some such arrow has its entire tower image strictly below a single target label.
4. At the starting point, given any failed equivalence relation $E$ on $\sigma$ and any partial transversal $B$, one can simultaneously choose new representatives along this entire tower as in §3 of the recursion note. One may even use a separately specified cover of the quotient at each label, provided the covers are given as one relation. The enlarged partial transversal still misses a class.

If a particular $E$ on $\sigma$ has no transversal then $\sigma$ cannot be well-ordered, since the $E$-class minima under any well-order give a transversal. In particular (1)–(3) give restrictions **independent of any definability or support of $E$**.

## Well-order stages

Use the longer tower of the persistent-chains note. Use reflexive orders $a$ with field $D_a(x):=a(x,x)$, requiring every pair in the order to have both endpoints in its field. A well-order here is an internal linear order in which every nonempty admitted subset of the field has a least element. This includes the empty order. Use the guard
$$
 g=p\land\mathrm{Selector}(K)\land\neg\mathrm{WO}(\sigma).
$$
Take $X(a)$ to require necessarily that $a$ well-orders its field and $D_a(x)\to g$ for all $x$. Put $a\le b$ if necessarily $a$ is an initial segment of $b$, including equality. The local initial segment condition is inclusion of fields and agreement of both predecessor sets for each element of the smaller field, including the element itself. This gives a persistent partial order on $X$, by Intensionality for antisymmetry.

For a stage $a$, apply $K$ to $V_a:=\lambda x.\neg a(x,x)$. Let $N_a(y)$ say $g\land V_a(y)\land K(V_a,y)\land\forall z(K(V_a,z)\to z=y)$. Use the term
$$
  f(a)(x,y):=a(x,y)\lor\big(N_a(y)\land(D_a(x)\lor x=y)\big).
$$
This appends the new element on top whenever the guarded selection succeeds. It satisfies $X(a)\to X(f(a))\land a\le f(a)$ everywhere. At an active point every candidate misses an element of $\sigma$, so the step adds exactly one point there. No equation involving the actual truth of $K$ is transported as an assumption.

The tower $M$ and the assertions of Lemmas 1–3 in the persistent-chains note apply. In particular it contains the empty order, is closed under $f$ and is persistent. Put
$$
 J(x,y):=\exists a\,(M(a)\land a(x,y)).
$$
At any point this union is a linear order by comparability, and every stage is a local initial segment. In detail, if $x$ occurs in a stage $a$ and $y$ precedes $x$ in a stage $b$, then by comparability $y$ precedes $x$ in $a$, whether $a$ or $b$ is longer. If an admitted subset of the union field contains $x$, its restriction to $D_a$ therefore has a minimum which works for the whole subset. This proves $X(J)$ because the argument works at every point. Persistence of $M$ shows that every stage is a **necessary** initial segment of $J$.

At active points the map sending $a$ to the unique new point in $f(a)$ is an admitted graph. For $a<b$ in $M$ we have $f(a)\le b$. Hence the point appended to $a$ lies strictly below the point appended to $b$ in $J$. This gives the order-isomorphism in (2) onto the image of the graph. It does not assert that a selected point is carried to the selected point by every arrow.

If $\Box L(M,J)$ were to hold at any active point, closure under necessarily local suprema would give $M(J)$ and then $f(J)\le J$, impossible. The path argument applies with one minor change. At a point where some upper bound $U$ fails $J\le U$, there is a further point at which $J$ fails to be a local initial segment of the transported $U$. This point is active since an empty order is always an initial segment. Some stage $c$ there fails to be a local initial segment of the transported $U$, since a union of initial segments of one order is an initial segment. Every original stage transports to an initial segment of that $U$, so comparability gives the strict bound $c$. Transport is strictly increasing between active occurrences by $a<b\Rightarrow f(a)\le b$ and strict progress at the target.

## Modal induction on the tower

At all points use the relation
$$
 r(b,a):=M(b)\land M(a)\land b<a.
$$
Write $A$ for the modal accessibility predicate $A_r$ from the recursion note. We need two facts.
* $A(a)$ implies $[r]A(a)$. Indeed $[r]A$ is progressive, since $[r][r]A(a)$ implies $[r]A(a)$ by progressivity of $A$ at the further points. Now use the definition of $A$ at the current point.
* $M(a)\land A(a)$ is a persistent predicate $Y(a)$, and $\Box D(Y)$ in the notation of the longer tower. For the successor step suppose $Y(c)$. At every further point each tower member below $f(c)$ is at or below $c$ by the pivot test. Each therefore has $A$ by persistence and the first fact. By progressivity $A(f(c))$. For the limit step let $\Box(Z\subseteq Y\land L(Z,s))$. This implies $M(s)$. At any further point, if $b$ is a tower member below $s$, it fails to bound the local $Z$ by local leastness. So $b<z$ for some $z$ with $Y(z)$, which gives $A(b)$. Progressivity gives $A(s)$.

Lemma 1 now gives $M\subseteq A$ everywhere. Any label outside $M$ **at the current point** also has $A$: necessarily all its predecessors lie in $M$, so use progressivity. We have therefore proved $\Box I(r)$ including for the whole label type, without presuming that labels outside $M$ stay outside. Apply the recursion note to get (4).

## Consequences for one-object frames

Use a one-object action model where arrows act on a base set $A$ of individuals, and assume only that a single selector $K$ for $\sigma$ is pinned by a finite $P\subseteq A$. That is, arrows with the same restriction to $P$ transport $K$ identically. For $p$ take pairwise distinctness of the individuals of $P$. If the arrow monoid contains all finite permutations, any strictly bounded arrow from the root can be corrected by a finite permutation as in the persistent-chains note. The corrected arrow fixes $P$ pointwise, so it yields a strict bounded self-embedding of the tower. Every arrow in that stabilizer acts by a strictly increasing injection. This is impossible for the full self-map monoid, the monoid of finite modifications, or the full surjection monoid on an infinite well-orderable base, by the respective cancellation proofs in that note.

Thus in any of those frames **one finitely pinned membership selector at $\sigma$ entails a well-order of $\sigma$**, even if the remaining domains are arbitrary Henkin domains and none of the other parameters are pinned. If the selector is invariant, take $p=\top$, and the base may be external to the sorts. The proof only needs the stated conditions on the abstract monoid.

## Boundary

I have not derived a contradiction from (1)–(4). For example, (4) adds representatives indexed by the tower to the representatives already appearing in a partial transversal. It does not force that tower to be maximal among all admitted well-orders. Also modal induction is over represented predicates. It cannot by itself be invoked on the external image of a transport or the complement of the well-founded part of a nonstandard order.


## Connecting the two Lean arguments

The checked file `TowerRec.lean` proves a variant for the shorter tower of partial transversals. Use $T$ from the shorter construction with the original necessary inclusion order, and set
$$
 r(b,a):=T(b)\land b<a,\qquad W(a):=\Box T(a)\land A_r(a).
$$
Neither $T$ nor $r$ needs to persist. The conjunction $W$ persists. Its successor closure under the step function follows since, at every further point, every $T$-predecessor of $f(a)$ is at or below $a$. Accessibility then follows from heredity and progressivity. If $\Box L(W,s)$ then $\Box T(s)$ by local closure of $T$ at every further point, and also $A_r(s)$. Indeed, at each such point every $T$-predecessor $b$ of $s$ fails to bound $W$, and hence is below some accessible $T$-member by linearity. Heredity applies to $b$ and progressivity to $s$. The theorem `safeLimit` proves precisely this. This argument does not claim accessibility of all the members of $\Box T$.

Apply this to the partial-transversal step for $Q$, the equivalence of rows of an arbitrary relation $R$. Write $U$ for the union of $W$. Assume that $Q$ has no transversal. The following two conclusions hold simultaneously at the point.
* When the guard is true and the step selector works, $\neg\Box L(W,U)$ (`noPersistentLub`). Consequently the bounded-image argument applies to $W$ when the guard includes those active hypotheses.
* Given the one local RC instance to the underlying type, it is possible to select one **additional** member of a new $Q$-class for each $W$-stage. Every class so selected is disjoint from $U$ and from all the others so selected. The joint enlargement still misses a class (`missedDespiteUnion`).

In particular, one cannot assume that every simultaneous selection built by modal recursion over $W$ already occurs inside $U$. The file passed both repository audits for all 14 theorems. The checked application here uses partial transversals and depends on $R$, unlike the order application above.
