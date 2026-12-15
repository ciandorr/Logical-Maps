# When an image class escapes all the old names

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

Use the action and fibre terminology of [paired-transports](paired-transports.md) and the Skolem functions from the unboxed RC schema. This gives a stronger dichotomy for protected failures of TC. It also separates two finiteness tests which place the finite disjunction on different sides of necessity.

## 1. One protected class

Start with a countable model $M$ of C with unboxed RC and failure for the equivalence $E$ on $Y$. Assume a protecting assignment for $E$ as in [patching-classes](patching-classes.md), with outputs taken before entering a modality. The following preparation works over any such $M$.

Take a countable elementary extension $M_1$ and a single graph $G$ over $M_1$ with a unique true output $p_y$ at every $y$. Require
$$
        E(y,w)\quad\Longrightarrow\quad
             \Box(p_y\land p_w\to Q(y,w)),\qquad
        Q(y,w)=\forall z(E(y,z)\leftrightarrow E(w,z)).
$$
We can also require, in further elementary extensions, that **every** arrow retaining $p_y$ be elementary on the actual Skolem hull $M(y)$ taken in the source. More precisely for every definable propositional output $u$ of $y$ over $M$, whenever it is true we have $\Box(p_y\to u)$. These are first-order schemes over $M$. A finite part is obtained by thinning the protecting assignment via RC and conjoining its value with the true outputs of finitely many specified graphs. Take each graph value before forming the conjunction, using $\top$ when an output is not unique or not true. A single graph of the resulting values exists by abstraction. Compactness gives the full scheme. The assertion about elementary transport follows by using each formula term on the hull and its negation. This does not require that $G$ belong to $M$.

Additionally, if desired, restrict the input to a field on which failure persists and which decides every formula over $M$ on its elements. For a finite fragment partition by the finitely many formulas and use the finite union lemma for partial transversals. In doing this use failure of **coverage**, allowing representatives outside the field. No finite union of covered fields can be the whole sort. Name the resulting field in the compactness argument by requiring noncoverage and uniformity on it for each test. Use the equivalence $E'$ with the other points singletons. It lacks a transversal. To protect it conjoin the actual field membership on the field and the equivalence law to each old protecting guard, using the default $\top$ off the field. Thus in this version all points of the invariant class constructed below have the same type over $M$. The restriction and new equivalence are parameters of $M_1$. When normalizing the target, identification with the source must respect these parameters if the statement calls for a fixed $E'$. For the main argument we use the original $E\in M$ without this optional refinement.

Apply [tight-shifts](tight-shifts.md) over $M_1$ to obtain the countable elementary extension $L$, the invariant class $C$ and the model $B$ fixed pointwise by the rational reindexings. Thus $M\preceq M_1\preceq B\preceq L$ and $C$ misses $B$. Put $g=\operatorname{Equiv}(E)$, a truth in $B$. We shall let $b$ range over truths of $B$ implying $g$ necessarily. At the source the class can be specified by $E(a,-)$ for any $a\in C$. Interpret it this way in further extensions.

Here and below we may realize the term fibre within an elementary extension supplied with an action presentation. Only the elementary diagram on the named fibre and the box clause are used. All further diagram extensions preserve the distinguished source and the named data by elementary inclusion. In particular a finite satisfiability argument over $L$ using a nonzero predicate or a diamond in $L$ applies also when the presented initial source already properly extends $L$.

For every such $b$ there is **no** join in $L$ for the predicates
$$
                b\land p_y\land E(y,-),\qquad y\in C.              \tag{1}
$$
Indeed a join is fixed by all the reindexings since they preserve the family as a set of entities. It would have extension $C$ by protection and true guards. Its selected member would then belong to $B\cap C$.

## 2. The finite tests

For $P$ a predicate on $Y$ write $A(P,y)$ for $\forall z(Pz\leftrightarrow E(y,z))$. A list of predicates $P_1,\ldots,P_n$ over $L$ is a cover at $b$ in the first sense if for each $y\in C$,
$$
               \Box\left(b\land p_y\to
                             \bigvee_{j=1}^n A(P_j,y)\right).       \tag{2}
$$
In the second sense require for each $y\in C$,
$$
                \bigvee_{j=1}^n\Box(b\land p_y\to A(P_j,y)).        \tag{3}
$$
The finiteness in these external tests is standard. In (2) the matching index can vary across arrows, even for the same $y$.

One can require every $P_j$ in (2) to agree with $C$ here. Fix $a\in C$ and use $E(a,-)$ in place of $P_j$ where $p_a$ holds, keeping the original predicate elsewhere. On $b\land p_y\land p_a$ this agrees by protection, so the replacement preserves (2), and also (3) if that holds. This uses no choice of $a$ uniformly in the class.

**Reduction to propositions.** For a cover in the first sense, consider for every $j$ the family of propositions
$$
            d_{j,y}= b\land p_y\land A(P_j,y),\qquad y\in C.       \tag{4}
$$
After the replacement all are true. A join $S$ in (1) would yield the supremum
$$
       (\exists z\,S z)\land\forall z(P_j z\leftrightarrow S z)
$$
of (4). In fact $S$ must agree with $E(y,-)$ throughout $b\land p_y$ since $b\land p_y\to E(y,-)$ is an upper bound for (1). The proposition $\exists z\,S z$ is a supremum of the $b\land p_y$, by reflexivity and testing constant upper bounds. This proves the displayed supremum formula by testing the implication from $\forall z(P_j z\leftrightarrow S z)$ to any proposed upper bound for (4).

Conversely if all (4) have suprema $q_j$, then
$$
                      \bigvee_{j=1}^n(q_j\land P_j)
$$
is the join in (1). Upperness follows from (2). For leastness, if $U$ bounds (1), each $d_{j,y}$ implies $\forall z(P_j z\to U z)$ necessarily, so $q_j$ does too. [FiniteLift.lean](../lean/FiniteLift.lean) checks this equivalence even for internally strongly finite lists. The checked construction inducts on the list, including the existence of all required propositional suprema as an antecedent. It uses weak inextensibility of the finite list for upperness. No operation selecting the suprema at later points is used.

Consequently, for some **one** $j$, the family (4) still has no supremum on restriction by **any** true $s$ of $B$. Otherwise pick one working restriction per index and conjoin them with $b$. Intersecting any existing supremum with an additional condition gives the supremum for the restricted family by the Boolean implication test. So this would give the join in (1) at the new restriction, a contradiction.

This conclusion also gives a missing propositional supremum on a false region. Fix any one member $d_{j,w}$, restrict the other members to $\neg d_{j,w}$, and use binary disjunction with $d_{j,w}$ to see that no supremum exists for them there. This argument still works after each restriction from $B$.

## 3. If no finite disjunction works

When no $b$ admits (2), there is a countable elementary extension of the source, an arrow $k$ elementary on $B$, and $y$ in its extended class $C$, with $p_y$ true along $k$, such that
$$
              [k(y)]_{k(E)}\ \cap\ \mathrm{dcl}_{\rm target}(kL)
                     =\varnothing .                                \tag{5}
$$
Here definability is in the language of the fibre, including its actual truth predicate. In particular the target contains the transported selectors in $kB$, and the displayed definable closure is an elementary Skolem hull. The class escapes **all** objects of that hull.

To see this impose all old truths of $B$ at the target and require $\neg A(kP,k(y))$ for each old $P$ of $L$. Each finite fragment is realized by failure of (2) at the conjunction of the given truths with $g$. The current $y$ and guard are taken in the source and the target requirements placed under the diamond. This gives the desired diagram by compactness. If a member were uniquely defined over $kL$, the term abstracting its entire equivalence class by existentially quantifying the unique value would be a predicate transported from $L$. This violates the requirements. Conversely if $A(kP,k(y))$ for some $P$ of $L$, the transported selector at $Y$ yields a definable member. This also proves that an arrow as in (5) rules out (2) at every $b$. The disjunction is finite and the universal assertion for $y$ persists under elementary extension of the source.

There are **infinitely many different image classes of the very same $y$** with agreement on $L$. For detail, the type of $k(y)$ over $kL$ can be realized in arbitrarily many different $k(E)$-classes together in a further extension. Otherwise some finite conjunction in this type would have an extension meeting at most a finite number of classes. That is a first-order assertion over $kL$. By the definable membership selector choose one point in the set, exclude its equivalence class, and repeat until the finite bound is reached. With an arbitrary default upon exhaustion these are all definable points over $kL$ and some one of them is in the class of $k(y)$, contradicting (5). Compactness now gives the realizations. Use partial elementary maps on the target fixing $kL$ and taking $k(y)$ to each realization. Extend them simultaneously to automorphisms of the target in a further extension by the back-and-forth construction of [paired-transports](paired-transports.md), retaining the whole action diagram in each step. Postcomposing $k$ with these automorphisms gives the assertion after identifying target fibres. This statement about postcompositions does not assert infinitely many distinct named accessibility arrows of any fixed presentation.

To obtain endomorphisms, extend the partial elementary identification of the target with the source matching $k(u)$ to $u$ for all $u\in M(y)$, using §1. One can dovetail this with the other back-and-forth requirements. After identification there are maps $k_i$ carrying necessary truths to truths and preserving all term operations. They agree on $L$, fix $M$ pointwise, are elementary on $B$ and on $M(y)$ separately, one fixes $M(y)$ pointwise, and the $k_i(y)$ are pairwise inequivalent under $E$. It is legitimate to fix $M(y)$ this way since $E$ is in $M$. It is not required that the maps also fix $B$ pointwise.

## 4. The pure supremum failure if (2) holds

Take $P=P_j$ for the fixed index of §2 with no supremum on any restriction from $B$. There is a pair of maps $k_+,k_-$ agreeing on $L$, elementary on $B$ and fixing $M$, and a new $y\in C$ such that
$$
 \begin{aligned}
 &k_+\text{ fixes }M(y)\text{ pointwise},\quad
       k_+(p_y)\text{ holds},\qquad A(k_+P,y),\\
 &\text{for every }w\in C\text{ in the enlarged source},\qquad
             k_-(p_w)\ \Longrightarrow\ \neg E(k_-w,y).
 \end{aligned}                                                     \tag{6}
$$
In particular **the same old predicate $P$ names the original class $C$ again** after either map, whereas the negative map has no surviving guarded point of that class reaching it. All occurrences of $E$ in the common fibre use the original parameter. Here $C$ in the common extension still means the class of the original $a$, and $y$ belongs to it.

Indeed apply the Boolean ultrafilter argument of [paired-transports](paired-transports.md) §1 directly to propositions, with the principal pieces (4). In more detail the ideal $J$ consists of all propositions necessarily disjoint from every $d_{j,w}$ in the family. A true $s$ of $B$ cannot be covered by a member of $J$ and a member of $J^\perp$ since that would give the missing supremum under $s$. Take an ultrafilter containing the truths of $B$ and missing both ideals. Every finite conjunction from it meets a piece and also meets a member of $J$. Thus by compactness there are two arrows from a common extension with identical decisions on old propositions, the first retaining a piece $d_{j,y}$, the second retaining a proposition disjoint from all such pieces even as evaluated in the extension. As in that earlier argument, match the targets on transported old parameters and identify with the source, choosing to fix $M(y)$ for the first map. In view of $k_+P=k_-P$, if $k_-w$ were equivalent to $y$ and $k_-(p_w)$ held, the negative side would realize its piece $d_{j,w}$. The old $b$ is true under either map. This proves (6).

For coextension on $Y=\sigma t$ the statement about $P$ can be expressed at $Y$ itself. Use the old predicate
$$
                    U(z)=\exists X(PX\land Xz).
$$
As $P$ currently names one coextension class, $U$ belongs to it. The same calculation after either map, using the identity of the transported $P$ and (6), gives $k_+U=k_-U\in C$. All old guarding values in the class must fail under both maps. Otherwise by protection on the positive side a retained old member would map into the class of $y$, thence into that same class on the negative side, which is impossible. In particular $U$ is transported back into the class while losing its original true guard. A formula newly selecting the guard of the transported $U$ need not read off its original guard.

## 5. Keeping the source witness fixed in a comparison

Test (3) has a distinct interpretation. Suppose it fails for every $b$. We claim that in a further elementary extension two transports can agree on all of $L$, both retain the original guard of the **same** new member $y\in C$, both be elementary on $B$ and on $M(y)$ separately, and send $y$ into different classes after identification of the targets. Conversely any such pair excludes (3). When (2) holds with $n$ names there can be at most $n$ different classes attainable with the same transported old parameters, even allowing the witness to vary.

Here is the proof of the claim. For each $b$, take all witnesses $y\in C$ in $L$ and all arrows retaining $b\land p_y$ with an arbitrary target argument $z$ of sort $Y$. Record two types of tests.

* The current truth of every old predicate on $y$ at the source.
* The truth at $z$ of the transport of every old predicate on $Y$.

Also record the sign of the target assertion $E(y,z)$ on the transported data. The target tests include constant predicates coding all old propositions. When an elementary enlargement is used to realize a possibility, the finite calculation below can equally be made with witnesses in that enlargement. In fact each finite pattern requires only existence of a current $y$, the graph output, and a diamond with an existential quantifier on the target argument.

For any finite lists of both types of tests, there must be matching patterns with opposite signs. Otherwise, for each source pattern the positive target patterns are disjoint from the negative ones. Make a predicate of $L$ by disjoining the corresponding conjunctions of signed target tests for the positive patterns, using the always empty predicate if needed. For every $y$ in that source pattern it agrees with $E(y,-)$ throughout $b\land p_y$. Necessity follows because any failure would have an arrow, an argument and one of the recorded finite patterns. These finitely many predicates give (3).

Require the opposite signs together with agreement on all those tests in a common source-and-arrows diagram with two current witnesses $y_+,y_-$. Also require both arrows to retain the appropriate guards and all truths of $B$. Finite satisfiability follows by choosing the corresponding $b$ and using the preceding pattern argument. The two existential diamond statements with a prescribed pattern may be witnessed independently at the same source by ordinary conjunction. By compactness, $y_+,y_-$ have the same complete type over $L$ at the source and the two target arguments have the same complete type with the indicated matching of the images of $L$. Extend the partial elementary map $y_+\mapsto y_-$ over $L$ to an automorphism of the source and extend the target matching to an isomorphism, in further elementary extensions of the diagram. Precompose the negative map by this automorphism. Thus we can use the single $y=y_+$, with the correct guard since the source automorphism fixes $G$. The two evaluations differ on the same target argument and $E$ is an equivalence there, so the two images are inequivalent. As before one may then fix $M(y)$ pointwise by the positive identification. This proves the claim. If (3) holds, the index for this $y$ would have to work on both sides, a contradiction. The bound from (2) follows because any one target predicate can be the extension of at most one class.

## 6. Verification and remaining issue

[FiniteLift.lean](../lean/FiniteLift.lean) checks the finite predicate cover and the reduction to suprema of propositions in §2. The construction of the homogeneous source and the arguments with compactness, types and maps are mathematical arguments. No guard has been treated as a term giving the same answer after transport.

These tests yield a dichotomy without assuming a well-order on truths. In the first case a single new point can be transported elementarily on its individual hull to infinitely many inequivalent images, with the maps agreeing on the entire original model $L$. In the second there is a pure failure of a propositional supremum and an old predicate returning to the correct class without any surviving preimage there on one side. The second case may also exhibit a bounded number of inequivalent images of one point, according to (3). Neither the existence of one returning predicate nor agreement of the maps on $L$ has so far excluded the cases.
