# Patching protected classes on incompatible conditions

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

Use C with the unboxed membership selectors. All families, well-orders, existential witnesses and joins in this note are internal. A join of predicates means a least upper bound for **necessary inclusion** among all predicates of their type. A join of propositions is for necessary implication. The families to be bounded are their members at the starting point, so quantifying the family inside a box would change the problem.

## 1. An alternative to a well-ordered basis

Let $E$ be an equivalence on $Y$ with no transversal. Use protection as in [protected-classes](protected-classes.md). On the full field this means a relation $G(y,p)$ giving at least one true proposition per $y$, with
$$
 E(y,w),\quad G(y,p),p,\quad G(w,q),q
 \quad\Longrightarrow\quad
 \Box(p\land q\to Q(y,w)),\qquad
 Q(y,w)=\forall z(E(y,z)\leftrightarrow E(w,z)).
$$
The version with $E$ in place of $Q$ gives this one by adjoining the equivalence law to the guards. Here no well-ordered truth basis is assumed.

**Theorem.** If $E$ is protected, then below every true $g_0$ there is a well-ordered family of possible, currently false, pairwise incompatible $d_i$ with an admitted assignment $i\mapsto y_i$ of members of a **single current class** such that
$$
              \lambda z.\ d_i\land E(y_i,z)                       \tag{1}
$$
have no join. Throughout each $d_i$, $E$ is an equivalence. Every strict initial segment of this list of predicates has a join. The list has no last element. The $y_i$ may be required to be distinct. If desired $g_0$ can include any prescribed finite list of current truths. The two conclusions concerning strict segments and absence of a last element concern the order of the list, with no external foundation hypothesis.

In particular a failure of TC for a specified equivalence gives at least one of the following results.

1. The elementary splits of [elementary-splits](elementary-splits.md), including the homogeneous array over a countable model.
2. The incompatible conditions and the failure in (1). This is a failure already on a single region $c$ false here, with every $d_i\le c\le g_0$. It takes the more specific form in §4 below. This second result is needed as an alternative only when the basis condition BWO is absent.

These alternatives concern the specified equivalence. A proof excluding just one does not resolve the general problem.

## 2. From protection to a missing join

Put $g=g_0\land\operatorname{Equiv}(E)$. In this and later calculations use RC at $t$ to thin $G$ to a graph selecting **one** true $p_y$ per $y$, by applying a selector to its true outputs. The selected proposition is used as an entity before entering any box. For $x$ consider the family
$$
        Z_x=\{\,\lambda z.\ g\land p_y\land E(y,z): E(x,y)\,\}.
$$
Its extension as a family is constant on a class. The join, if it exists, is **the same entity** for every member of the class. This follows from antisymmetry by Intensionality. A join $S$ agrees currently with the class of $x$. Indeed its lower bounds include the member contributed by $x$, and
$$
                    \lambda z.\ g\land(p_x\to E(x,z))
$$
is an upper bound by protection. The two bounds coincide here.

If every class gave a join, taking the membership selector at $Y$ on this entity would give a transversal. Existentially quantify the input and the join in the output definition. Every chosen member belongs to the requesting class, and any two requests on the same class are identical. Thus some $Z_x$ has no join. All those classes for which the join exists are covered by a single partial transversal by the very same proof. The set of points in classes without a join therefore cannot be covered by any partial transversal.

Fix such a class $C$, any $x\in C$, and put $c=g\land\neg p_x$. Restrict all members of $Z_x$ by conjunction with $c$. If this family has a join $U$, then
$$
                   (g\land p_x\land E(x,-))\lor U
$$
is a join of the original family. For upperness use protection on $p_x$ and $U$ off $p_x$. For leastness any original bound covers the first summand and bounds the restricted family. Hence the restricted family has no join. In particular $c$ is possible. The conclusion holds for **every** choice of $x\in C$ for that same bad class.

Use the notation $c_y=c\land p_y$, $P_y=E(y,-)$ for $y\in C$. We have a family of masks $c_y\land P_y$ without join and
$$
                 \Box(c_y\land c_w\to Q(y,w)).                     \tag{2}
$$
All indices and masks are given by admitted graphs. In formulas such as $c_y\land P_y$ the predicate argument is implicit.

## 3. Producing incompatible conditions

Fix the original class and all parameters of §2. At a stage having a join $S$ for the predicates chosen so far, there must be $y\in C$ with
$$
                  c_y\land P_y\ \not\le\ S                        \tag{3}
$$
as long as all predicates so far are each bounded by a member of the family of §2. Otherwise $S$ would be a join for the whole family. Take $y$ by the fixed selector at $Y$ on the request (3). This request depends on the past **only through the entity $S$**, with the other parameters fixed. Take as next condition and predicate
$$
  d=c_y\land\exists z(E(y,z)\land\neg S(z)), \qquad d\land P_y .
$$
Condition $d$ is possible by (3). It contradicts every previous condition $d'$ belonging to an earlier choice $w$. Indeed $d'\le c_w$ and $d'\land P_w\le S$. On $d'\land c_y$ the two rows agree by (2), so the existential for $d$ is impossible. Also
$$
                c_y\land P_y\ \le\ S\lor(d\land P_y).              \tag{4}
$$
For a member missing from $S$, use that member as the witness in $d$. Therefore this $y$ can never be used again at a later stage, since any later join bounds both the previous join and this new predicate. These observations require no persistence of the actual sequence or the selected graph.

Here are details establishing the iteration in C. Use the $y$'s themselves as labels, a strict well-order on a field of those labels, and a currently functional graph of conditions on the labels. Require at each label that the preceding predicates have a join, that the label is the selected answer to (3) on this join, and that its condition is the indicated proposition as an identity. Require also that the predicates use the displayed form, with the conditions below $c_y$. These requirements on an attempt are expressible by quantification over relations of fixed types. They do not ask for a join of the attempt as a whole. The empty attempt qualifies.

Any two attempts agree as far as the shorter goes. To see this call a label matched if it lies in both with the same predecessor field and the same assigned condition. If neither is initial with matching assignments, take the first unmatched point in each. All predecessors of either are matched and occur before the other first gap. Otherwise the other gap would be one of those matched predecessors, or would belong to the predecessor field of a matched predecessor and so be matched by minimality. The two predecessor fields thus coincide, including the assigned condition at every point. The earlier predicate families have the same current members as entities, so their joins are identical. The requests, answers and new conditions now agree as entities, contradicting that these are gaps.

Take the union by existential quantification over attempts. Every point has its original predecessors and assignment. The comparison is a well-order since any nonempty subset has a member in some attempt, and a least member in that attempt works in the whole union by initiality. Thus the union is itself an attempt. If it has a join, (3) supplies a fresh point by (4). Appending that point with its specified condition gives an attempt contradicting the definition of the union. This proves (1) with all proper segments below labels having joins. The empty family has bottom for join. A last member would allow a join by binary disjunction. Therefore the order is a nonzero limit.

This argument uses determinacy of the next label from the existing join. Unrestricted dependent choice on a currently well-founded relation is unnecessary. It is essential that the input class and the entire graph $G$ remain fixed parameters over the course of an attempt. No selector on coextensive requests for different choices of these parameters has been used.

## 4. Two precise ways the join can fail

Let $d_i,y_i$ be any admitted family as in (1), with $\Box(d_i\to\operatorname{Equiv}(E))$. Instead of incompatibility it suffices that overlapping conditions force row agreement. Then the following are equivalent.

* The predicates (1) have a join.
* The $d_i$ have a propositional supremum and there is a single predicate $P$ that throughout each $d_i$ has at least one member and has only members of the class of $y_i$.

For the first implication let $S$ be the join. It agrees with $P_i=E(y_i,-)$ throughout $d_i$, since it is bounded below by $d_i\land P_i$ and above by $d_i\to P_i$. This last predicate is an upper bound by agreement on overlaps. Thus one can use $P=S$. The proposition $\exists z\,S(z)$ is a supremum. Each $d_i$ implies it necessarily using the witness $y_i$. For any upper bound $q$ of the $d_i$, the constant predicate with value $q$ bounds the predicates, so the proposed supremum necessarily implies $q$.

Conversely, saturate $P$ under $E$ by the term
$$
                  U(z)=\exists w\,(P(w)\land E(w,z)).
$$
This agrees with $P_i$ throughout $d_i$. Denote the propositional supremum by $q$. Then $q\land U$ is the required join. For any upper bound $V$ of the predicates, each $d_i$ necessarily implies $\forall z(U(z)\to V(z))$. By leastness $q$ necessarily implies this proposition too, giving the desired necessary inclusion. This calculation also explains why the possible arrival of new arguments presents no difficulty for the implication.

Consequently at the first failed limit in §3 either the conditions have no supremum or **no one predicate can pick even a nonempty subset of each required class on its respective condition**. Every strict initial segment has a supremum of conditions and such a predicate, by the forward argument. No support claims are needed at regions outside the union of these conditions.

As one application, suppose there is a true $g_0$ such that any well-ordered incompatible family of possible false propositions below $g_0$ has a supremum and admits simultaneous interpolation of predicates at $Y$. Interpolation here permits an arbitrary admissible graph supplying an entity $P_i$ of type $Yt$ for each condition, with the conclusion that some predicate agrees with each $P_i$ in extension throughout its condition. Then protection suffices for TC at $Y$. It suffices to assume the existence of the joins in (1) for the incompatible families of the theorem. In particular completeness for well-ordered families of predicates supported on one region $c\le g_0$ false here, for every such $c$, suffices. This is a completeness hypothesis on necessary inclusion, separate from whether those predicates can themselves be well-ordered.

## 5. Verification

[PatchJoin.lean](../lean/PatchJoin.lean) verifies the fixed-class criterion and confinement to a false condition. [MixJoin.lean](../lean/MixJoin.lean) verifies the fresh condition, incompatibility calculation and both directions of §4 including the class-saturation step. Both use the repository's logic and type audits. The comparison of attempts in §3 is a mathematical proof following the argument of [TruthBasis.lean](../lean/TruthBasis.lean) with recorded conditions. The theorem remains conditional on protection, and the claims are for admitted data only.
