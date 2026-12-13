# A model combining Barcan, eventual decisions and growth under every guard

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

External construction in ZFC. This tests an approach to the unboxed choice problem. **Both RC and TC hold in this model.** In particular the construction shows a limit to arguing by contradiction just from movement of natural numbers, even with substantial additional modal conditions.

## 1. Claims

There is an action model of C with all of the following properties.

* All transports are surjective at every type and bijective on individuals. All the Barcan instances, including their relative versions, hold. There are coherent membership selectors at all types. Every root extension at every relational type is admitted.
* At every point, for all propositions $b$,
  $$
     \Diamond\Box b\to\Box\Diamond b,\qquad
                    \Diamond(\Box b\lor\Box\neg b).
  $$
  These are directedness in the **modal** sense and the McKinsey condition used in [deciding-fields](deciding-fields.md). No amalgamation requirement on the actual arrows is asserted. Vicinity fails everywhere.
* A rigid linear order on the individuals has as its well-founded part an internally well-ordered proper initial segment $N$ with no last member, with no first member of the complement. Its current order at the root is literally the natural numbers. Membership in $N$ persists. Every fixed individual can enter $N$ from every point.
* Under **each true guard at each point**, an arrow keeping that guard true puts a member of $N$ strictly above the image of the whole preceding $N$. Moreover $N$ has $L_\top$ of [dense-uniformity](dense-uniformity.md) while even $\mathrm{DWI}_g(N)$ fails for each true $g$. At the root $N$ has no guarded singleton join for any such $g$.
* At the root each true guard $g$ gives exactly the finite positions in the current and stable heights of the forest on raw base $e$, in the sense of [colored-fronts](colored-fronts.md). This last assertion uses the existing forest laws without the extra endpoint hypotheses supplied by a failed equivalence.

The idea is to allow a first step to act on an initial interval of an order of ultrapower coordinates with no first coordinate. Each particular object has an initial interval it does not use. The remaining coordinates can still be made to carry the entire original structure. This combines features separated in [fronts](fronts.md) and [colored-fronts](colored-fronts.md). The first-step maps use a functor $F$ defined in §2. In particular it cannot simply be replaced in this proof by a single ordinary ultrapower.

## 2. Tests on ordered coordinates

Fix a nonprincipal ultrafilter $U$ on $\mathbb N$. For a countable linear order $I$ a test tree for $I$ is a well-founded tree of finite sequences of natural numbers. It contains the root. Each vertex either is a leaf or has all natural numbers as immediate successors and is labeled by a member of $I$. The internal labels increase strictly on every path. A tree may have just the root. Each tree $s$ has a filter $U_s$ on its leaves, principal at a single leaf and otherwise the $U$-sum of the filters below its children. By well-founded recursion this is an ultrafilter.

One may regard a tree as a procedure that queries the entries of an arbitrary function $I\to\mathbb N$ in strictly increasing order until stopping. Its next query is allowed to depend on the answers already received. A refinement must make all the old queries, with the same answers, on each input, possibly inserting extra queries. The projection of a leaf to its old leaf is well-defined. For example one may test any input extending the finite record at that leaf. The old path has to use just queries in the record and is thus fixed. All finite lists of trees have common refinements. Query the least next coordinate required by the unfinished procedures and advance all procedures asking for it. An infinite branch would advance one fixed procedure infinitely often along a single run of it. This is impossible. The resulting tree is well-founded and the labels increase strictly. Projections compose.

Projection from a refinement preserves the leaf ultrafilter. Indeed run the old procedure on the new tree, keeping its current state. At a skipped query the measure of the old decision below each answer is computed from the same old state. At a shared query use the $U$-sum of the decisions from the corresponding old children. Induction on the refinement proves preservation for all sets of old leaves. In applying this argument at a prefix on the new tree, the next old query if any must be at or after the next new query. Otherwise it could not be included on any continuation. The future old queries are strictly later than the last processed one and any skipped ones.

Define $F_I(X)$ by labeling leaves of any one test tree by elements of $X$, identifying two labelings when they agree almost everywhere in a common refinement. The preceding facts show that this does not depend on the refinement. Maps on sets, products, relations and diagonal embeddings $\Delta$ are given by the usual ultrapower rules in common refinements. In particular for any structure, $F_I$ preserves first-order truth on tuples by the leaf rule. This follows from the finite-tuple comparison, the ultrafilter laws and taking a witness at each leaf in the existential case. An existential witness supplied using a further refinement works in the reverse direction by projection of the truth of the existential. All structures used below have nonempty sorts. The argument also proves the rule for a predicate given by an arbitrary external subset. In particular if $A\subseteq X$, membership in $F_I(A)$ is equivalent to having a representative landing almost everywhere in $A$. Assignment of witnesses uses external choice.

Write $F=F_{\mathbb Q}$. Two properties will be used frequently.

1. Every element of $F(X)$ has a representative using only countably many elements of $X$. If a representative takes values satisfying some property on a large set of leaves, induction on an ordinal rank in the construction can always be restricted to that large set. In particular countably many countable ordinal ranks have a countable common strict bound.
2. Splitting a concatenation of countable orders gives a natural bijection
   $$
                    F_{I+J}(X)\ \cong\ F_I(F_J(X)).
   $$
   Cut a tree at the first query in $J$ along each path, or at its terminal leaf if none. Each remaining subtree gives the inner argument. Conversely graft representatives at the leaves. A graft is well-founded since a path must finish the outer tree before continuing in one attached tree. To compare two grafts, take a common refinement of the outer trees and then at each of its leaves a common refinement of the two corresponding inner trees. The filter rule on that graft is exactly the iterated filter rule, by induction. This proves well-definedness and injectivity. All these operations respect the finite-tuple rule.

A varying family of structures can be used in the same construction. Given an initial test tree $s$ and one structure $M_l$ for each of its leaves, take labelings over tests refining $s$, using the structure indexed by the projected leaf. Denote this structure by $F[s;M_l]$. All comparisons and formula rules are as above, now evaluated at each projected structure. Replacing $s$ by a refinement and repeating each $M_l$ there gives a canonical isomorphism, since the two systems of refinements have a cofinal common part. A constant family gives $F(M)$ up to this same isomorphism. A family of maps on the component structures respecting some specified operations induces a map of the $F[s;-]$ structures respecting those operations. Surjectivity and injectivity for specified sorts pass from all the component maps by the leaf rule.

## 3. Many decompositions and eventual reduction

For each integer $c$ choose an irrational $r_c\in(c,c+1)$. Split $\mathbb Q$ at $r_c$ into two intervals, each isomorphic to $\mathbb Q$. Choose order isomorphisms from them to $\mathbb Q$, requiring the one on the right to fix every rational at least $c+1$. To do this map the open interval $(r_c,c+1)$ onto the rationals below $c+1$, using countable dense orders without endpoints. By §2 for any set $C$ there are natural bijections
$$
             \delta_c:F(C)\longrightarrow F(F(C)).                \tag{1}
$$
Each $u\in F(C)$ satisfies $\delta_c u=\Delta u$ for all sufficiently negative integers $c$. Indeed either it has a single-leaf presentation or its first query is above $c+1$ for such $c$, and no inner coordinate then gets changed in the projection.

Use the following notion of reduction. Start with the constant labels $\Delta[C]$ at rank zero. At successive steps include elements $u$ for which some $c$ has $\delta_c u\in F(A)$, where $A$ is the set included so far. Take unions at limit steps. Every element is included by a countable stage. For a representative with any queries choose $c$ large enough that its first query is in the left interval. Each inner representative below the cut is from a proper subtree, up to order relabeling. Induction on tree rank applies. More precisely one uses the rank of the rooted well-founded tree, unaffected by relabeling. The inner subtrees at the countably many outer leaves have a common countable bound on their reduction ranks. This proves the assertion.

The individual sort at the root is $D=F(\mathbb N)$ with the maps (1). Use the $F$-extension of the natural order. The maps preserve and reflect the order by the splitting rule, where the target order is $F$ of this order on $D$. Each standard numeral goes to its diagonal. The nonstandard elements exist, for example the answers at the first query with the answer itself used as output. Every nonstandard element exceeds every numeral. Its immediate predecessor exists and is nonstandard by the order laws and the exact finite segments below standard numerals.


## 4. Relation objects

Here $C$ is a nonempty set of current tables. We construct $X(C)$ with observations and transitions
$$
       b:X(C)\to C,\qquad d_c:X(C)\to F(X(C)),\quad c\in\mathbb Z.
$$
Each state also has a label $r\in F(C)$ describing what happens after reduction. We need enough states for arbitrary heads, yet a separation rule ensuring identity of relations that always have the same tables.

Start with systems on sets $Y$ with maps $b,r,d_c$ of the indicated types, using $Y$ for $X(C)$. Require the following.

* $F(r)d_c=\delta_c r$ for every $c$, and $d_c(y)=\Delta y$ for all sufficiently negative $c$ depending on $y$.
* Some states are declared terminal. There $r(y)=\Delta b(y)$ and every $d_c(y)=\Delta y$.
* Every state is obtained by reduction as in §3 using the declared terminals at rank zero, and $d_c$ for the transitions. We require countable ranks only.

Take the disjoint union $Y$ of all countable such systems up to copies on subsets of $\mathbb N$. In a larger system every state belongs to a countable subsystem. Indeed choose countable representatives of the transitions for each color at each needed state and close under their entries. For the color witnessing a positive reduction rank, ensure the entries almost everywhere have smaller rank. This remains true after taking the subsystem. A diagonal equation or other equality of transitions is reflected by the inclusion because $F$ preserves injections. This observation will allow constructions on larger sets.

On $Y$ take the largest relation $\sim$ such that related states have equal observations $b$ and $F(\sim)$ relates their transitions for each $c$. It exists by taking the union of all relations satisfying those requirements. Here the lifting of a binary relation is by testing on a large set in a common refinement. The largest relation is an equivalence. Identity, inverse and composition of such relations have the same property, using three-way comparison for composition. For a quotient map $\pi$ its lifted map identifies exactly the pairs in the lift of the kernel, by the leaf rule.

**The label $r$ agrees on related pairs.** To see this first note that any two states can be reduced jointly to two terminal states. In this assertion reduction is on the product via $F(Y\times Y)=F(Y)\times F(Y)$. First reduce the first state. The second can always be reduced once the first is terminal, since every transition keeps a terminal fixed. Formally prove the result for a terminal first coordinate by induction on the second rank, then for all first coordinates by induction on the first rank uniformly in the second. Use the bound on countably many ranks in each step. The same argument works for arbitrary finite tuples. Now induct on joint reduction rank among related pairs. For terminals the two labels agree by their common observation. Otherwise choose a color witnessing joint reduction. In a common refinement almost every pair is related and of smaller joint rank, hence has agreeing labels. Thus $\delta_c r(y)=\delta_c r(z)$ and (1) is injective.

Take $X(C)=Y/{\sim}$ with induced maps $b,r,d_c$ and terminals the images of terminals. There is exactly one terminal $s(a)$ with each table $a\in C$, using the one-state system and comparison of two terminal states. Every state is reducible by passing from witnesses in $Y$ to their images. The separation law still holds on $X(C)$:
$$
 \text{if }R\text{ implies equal heads and }F(R)
      \text{ on every pair of corresponding transitions, then }R\subseteq {=}.
                                                                    \tag{2}
$$
Indeed pull $R$ back to $Y$. The same condition holds on this inverse image, by the leaf rule. Any system of the stated kind, of any set size, maps to $X(C)$ preserving observations, labels and transitions. Use countable subsystems as above. Different choices of subsystem give related copies of a common state, by comparison in the union of the two subsystems or by the relation identifying the copies on the intersection. Explicitly, within the countable union subsystem the graph of each inclusion has the comparison property, so both copies agree in the quotient. Uniqueness for maps preserving heads and transitions follows from (2) applied to the common-domain relation. The quotient system itself has all the required properties.

**Surjectivity of every $d_c$.** First obtain a map $s':F(C)\to X(C)$ from the system of §3. There use $r$ the identity, $d_c=\delta_c$, terminals the constant labels, and any head function recovering $a$ at $\Delta a$. Thus $r s'$ is the identity. For prescribed $u\in F(X(C))$ and color $c$, add a state $z$ with $d_c(z)=u$ and
$$
              r(z)=\delta_c^{-1}\big(F(r)(u)\big).
$$
At all sufficiently negative other colors use the loop, choosing the threshold so $\delta_j r(z)=\Delta r(z)$ there. At each remaining color $j\ne c$ use $F(s')(\delta_j r(z))$. Here all maps into the extended set include the old system by its inclusion. The state reduces via $c$ by the countable support property. Its head can be **any prescribed table**. Map this enlarged system into $X(C)$. It fixes the old system by uniqueness and gives the desired preimage.

## 5. Commuting terms

Set $X_e=D$ and use §3 for its transitions, terminals and labels ($r_e$ the identity). At the relational type $\tau=\alpha_1\cdots\alpha_k t$ take
$$
 C_\tau=\mathcal P\left(\prod_{j=1}^k X_{\alpha_j}\right),
                  \qquad X_\tau=X(C_\tau).
$$
For $k=0$, $C_t=2$. This recursion uses strictly smaller argument types. Terminal objects of each sort are identified with the corresponding sets $C_\tau$, taking $C_e=\mathbb N$. Use the observations as actual tables.

For any finite list of argument sorts and any prescribed operation $b_0$ from the product $T$ of those sorts to the table sort $C_\tau$ of a relation type, there is exactly one operation $f:T\to X_\tau$ with
$$
             b(f(\vec x))=b_0(\vec x),\qquad
              d_c f=F(f)d_c^T\quad\text{for every }c .           \tag{3}
$$
Here $d_c^T$ uses the product rule. Make $T$ itself a system of §4. Use its tuple transitions and its terminal tuples, the head $b_0$, and the label obtained by applying $F$ of the restriction of $b_0$ to terminal tuples to the tuple of input labels. The equation on labels is naturality of (1) and preservation of products. Terminal and loop laws hold, and joint reduction is the argument of §4. Map into $X(C_\tau)$ to get (3), with uniqueness by (2). In particular terminal inputs give terminal outputs. Empty products are allowed. Projections, even to individuals, commute with the transitions. Commutation is closed under composition.

Here are explicit semantics details connecting this construction to C. Interpret application by the remaining section of the actual table at the given first input, using (3). Interpret abstraction by taking the current table given by the body, including all remaining inputs if the body is itself relation-valued. The determination of this table uses the actual head membership operation and the previously interpreted term operations. Use (3) on the free context. For truth operations, quantifiers over the entire indicated sort, and identity of entities use their ordinary classical current clauses, again with (3), or use their curried constant tables. This gives the standard clauses including quantification over relation entities. Equality and identity of abstraction outputs are tested by actual equality of states, with (2) available to infer that equality. For instance the two sides of beta have the same current observation on every input and commute with every transition, hence agree by uniqueness, also for a remaining functional output. Eta follows in the same way. For an individual output the allowed terms are projections or parameters. In §6 we give the corresponding separating action category, to check that correct current clauses imply the full profiles and the actual Classicist Identifications.


## 6. The action category

Use a root structure $M$ consisting of all the sorts of §5, actual table membership, the term operations in context, and predicates marking terminals in each sort. Include two distinguished truth values given by the terminals for zero and one. Terminal predicates are auxiliary external relations. They are not new logical constants with a requirement of denotation. Build a set of structures and maps as follows.

* Start with $M$, $F(M)$ and the arrows $d_c:M\to F(M)$.
* Close under the construction $F[s;M_l]$ of §2 for countable test trees $s$ and previously constructed structures. Include the transport of families of previously constructed arrows along this operation. Include the canonical isomorphisms in both directions under repetition on refinements and constant-family identification. Include identities and compositions.

Take the union of stages up to $\omega_1$, using the preceding data at successors. Each operation uses at most countably many prior objects and arrows, so the result is closed. The structures can be tagged by their construction to distinguish presentations. There is no need for a proper class of objects or any size bound on the root domains. Every structure is elementarily equivalent to $M$ by §2. All arrows commute with the term operations and are surjective at each type and injective on individuals, by (1)–(3), the leaf rule and induction. They preserve terminal membership. They need not preserve actual membership in a relation when the arguments and relation are transported. Use the full subcategory on objects reachable from $M$ after the construction.

Here is the separation check. On a root relation sort put $a R b$ if for every constructed arrow from the root their two images have the same actual extension. This includes the identity arrow. For each $c$ one has
$$
                       F(R)(d_c a,d_c b).
$$
Otherwise take a common tree representative on whose leaves the two values fail $R$ on a large set. At each such leaf choose an arrow out of the root separating the two extensions, using identity elsewhere. The family gives an arrow out of the constant-family structure $F(M)$ by §2 and the canonical identification. Unequal extensions on the indicated leaves give unequal extensions in the target by the first-order leaf rule. Postcomposing $d_c$ gives the required contradiction. By (2) the relation is identity. At a derived object the same separation conclusion follows by induction on its construction. Represent the two distinct inputs on a common refinement of the defining test. At almost all leaves they are different, so use the separating arrow at that leaf's prior structure and combine. Repetition on the refinement allows an arrow from the original object, even when the inputs used queries beyond those defining the bundle. The induction may first be done in the whole category. A separating arrow with reachable source automatically has reachable target.

Thus relation states are literally representable by their profiles of extensions over outgoing arrows. Other objects can be identified with their profile presentation inductively in type. Commutation of term operations ensures the appropriate current clauses at **every** arrow. In particular abstraction at any arrow tests the body on all inputs of the target, since the head clauses transfer to that structure by first-order equivalence. Application is profile section because this is true at its head after each arrow. Logical operations have their prescribed profiles by the same observation. Identity tests equality of states, hence of profiles by separation. This verifies the action-model rules, including Logical Equivalence, without assuming free necessitation of pointwise hypotheses. For instance the terminal truth one has full profile by commutation for the logical constant, and $\Box b$ holds iff the state of $b$ is that truth, equivalently truth at all arrows.

## 7. Reduction and the modal laws

For a tuple of states in the root there is an arrow taking the tuple to terminals in the target. Use the joint reduction of §4, including the individual case of §3. At a nonzero rank choose the color decreasing the rank almost everywhere, represent the resulting tuple on one tree, choose the reducing arrows there by induction and combine them exactly as in the separation check. Use identity on the negligible remaining leaves. By the leaf rule the resulting tuple is terminal. Extend this existence result to every constructed object by induction using the same family operation as in §6.

A formula evaluated on a terminal tuple gives a terminal truth because the root term operations take terminals to terminals, a first-order fact on each specified operation. A terminal truth is one of the two distinguished constants, hence is settled on its whole cone. To see that no two arrows can bring one proposition to opposite decisions, include the sign $r:X_t\to F(2)=2$ as an auxiliary binary-valued test in each structure by the leaf interpretation. It is invariant along every constructed arrow since $F(r)d_c=\delta_c r$ and $\delta_c$ on this two-element set only gives the diagonal sign. It agrees with actual truth on the two constants. A decision $\Box b$ requires the positive sign, and $\Box\neg b$ the negative sign. By terminal reduction every proposition can reach a decision. In particular if it can reach $\Box b$, its positive sign allows a further positive decision after **every** arrow, giving $\Box\Diamond b$. This proves both stated modal laws, indeed the transported sign always agrees with eventual truth. The sign test has been used externally.

Surjectivity gives the relative Barcan formulas directly. In proving $\Box_g\forall x\,P(x)$ from $\forall x\,\Box_g P(x)$, every argument at an active target has a preimage at the source. For failure of Vicinity take any true $g$ at the root, and choose $c$ sufficiently negative for $d_c(g)=\Delta g$. By §4 take $q$ with true head and $d_c(q)$ the constant bottom. At the target of $d_c$ the guard holds but $q$ is impossible. Thus $g$ is no witness. The statement for all guards transfers by first-order equivalence. Every root relation table is available by the terminals. External choice therefore gives all TC and RC instances at the root. Each fixed schema sentence transfers to all points, and a terminal membership selector continues to work throughout because the assertion using it evaluates to a terminal truth.

## 8. The moving order

Take the terminal relations on $D$ with tables the order of §3 and the standard numerals, respectively $<$ and $N$. At the root $N$ is exactly the well-founded part. Every subset of the individuals is available, and the nonstandard members through any nonstandard point are nonempty without a least member. The test on a strict segment gives the same conclusion since each nonstandard argument has a nonstandard predecessor. These facts about internal well-ordering, the proper initial segment and the lack of a first omission transfer by the first-order rule. For this use take $<$ and $N$ as distinguished elements, interpreted diagonally on the bundles. They are transported correctly since they are terminals. Order and nonorder are preserved by all arrows on original inputs, by (1) on individuals and the construction of arrows. In particular distinct members stay distinct. Membership in $N$ persists since at every object its members are precisely the elements marked terminal in type $e$. Every argument can enter $N$ by §7.

At the root take a true $g$ and use a $c$ for which $d_c(g)=\Delta g$. All standard $n$ go to diagonal numerals in the target. The set $F(N)$ there has an element $m$ above every such numeral, by using a tree of one query with the answer as output. The single arrow $d_c$ proves the jump assertion at the root. This assertion also passes to all the constructed objects even though it mentions the entire image from the preceding object. Given a true guard there, choose a common tree representing it over the component objects. Take a jumping arrow and a new bound at each leaf where the guard is true, using the inductive assertion there. Use arbitrary outputs and identities elsewhere. Take the combined arrow and the element of its target given by those bounds. For **each** original member, take a common refinement with the tree of that member. Every comparison needed on the large set of leaves is true because the leafwise bound works for the whole earlier membership set there. Thus the combined bound is strict. It does not presuppose a uniform representative tree for all members.

At the root let $x$ be the preimage of $m$ under the individual bijection. It is outside $N$. For every current $n\in N$ we have $\Box_g(n\ne x)$. At the target $m$ is a member with equality to the transported $x$, precluding even dense inequality on that input. So $\mathrm{DWI}_g(N)$ fails. This also transfers by first-order equivalence. If a predicate $S$ were the join of the root singletons of the numerals with support on $g$, it would contain each original numeral and in particular include $N$ in **current extension**. Choose $c$ sufficiently negative for both $S$ and $g$. Then $m$ as above belongs to $d_c S$, but the upper bound $z\mapsto g\land z\ne x$ misses it. This precludes the join, including with any other present members permitted in $S$.

In contrast $L_\top(N)$ holds. Given a test $P$ at any point, reduce it to a terminal at a later point. At a terminal predicate on individuals, $\forall n\in N\,(\Box P(n)\lor\Box\neg P(n))$ holds by closure on terminal inputs. This entire assertion is itself settled on the cone there. Such a point can be reached from any successor, so simultaneous decisions hold eventually densely as in [deciding-fields](deciding-fields.md) §1, giving $L_\top(N)$. One can also apply the defining $L$ test directly, since under its premise no negative decision is then possible on a member.

## 9. The finite heights

For the forest with raw base $e$ use the raw order
$$
           r_g(m,n)=g\land N(m)\land N(n)\land m<n .
$$
Its necessary legality follows as for the guarded order of [colored-fronts](colored-fronts.md) §5. At the root, for all $g$, every ordinary numeral is modally accessible by external induction using the exact finite predecessor lists at all targets and persistence of accessibility. For a nonstandard label the same assertion does not follow from absence of predecessors here. Instead transfer the formula $\forall g\,\forall n\in N\, A_{r_g}(n)$ to all objects by first-order equivalence. Every edge source at every arrow belongs to $N$ there, so modal progressivity gives accessibility on the whole domain, necessarily. The remaining persistence and order laws follow from §8.

The rank terms $z_n=\operatorname{rank}_g(r_g,n)$ for ordinary $n$ have exactly the earlier such ranks as predecessors at all active targets, for each fixed $n$, by the forest rank rule and preservation of the finite lists. Hence they belong to $W_g$ for true $g$ and form an initial part of $H_g$. If the current $H_g$ has any more members, there is a least extra one since every extension is available at the root. Its cut $B$ has WI and consists currently of precisely these ranks.

Choose $c$ sufficiently negative for $g$ and $B$. At its target with the guard true, $B$ contains the rank of the new numeral $m$ from §8 by the diagonal rule on $B,g$ and the first-order assertion on all root numerals. Let $x$ be the individual preimage of $m$. Test WI on $B$ with
$$
         z\longmapsto \neg(N(x)\land z=\operatorname{rank}_g(r_g,x)).
$$
This holds necessarily at active points on each original $z_n$. Indeed whenever $x$ enters $N$, it remains distinct from each such $n$, whence the two ranks differ by linearity and strict increase on $N$. The test fails at the new rank at the indicated target, a contradiction. This uses the bijection on **individuals**, avoiding any assumption that two distinct rank objects at the root remain distinct outside their original ordered domain.

## 10. What this rules out

The construction is a mathematical model argument, without a Lean formalization of the functors. It exhibits all the indicated movement and failure of WI, in the presence of the two eventual decision laws, surjective transports and coherent choice. These properties by themselves therefore cannot give a contradiction in the general problem. The root has a constant-table presentation for **every** external subset. This also explains a limitation of the analogy with the earlier algebra of a separation. Here the stable tables include every conceivable root extension, so there is no obstacle to making a transversal by external choice. The construction supplies no separating example.
