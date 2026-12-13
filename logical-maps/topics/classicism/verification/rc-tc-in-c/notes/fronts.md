# An infinite model with a fixed order and a strictly growing well-founded part

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

External construction in ZFC. This answers a question raised by [directed-cuts](directed-cuts.md) and extends [finite-chains](finite-chains.md). It is a test model **with TC**. It rules out an inference from the moving well-founded part alone.

## 1. Claims

There is a directed modal model of C with surjective transports at every type, bijective transports on individuals and a rigid linear order of the individuals. At each point it satisfies the entire RC schema and the entire TC schema. If $P(x)$ says the segment through $x$ is well-ordered, then everywhere
$$
 \neg\forall x\,P(x),\qquad
 \forall x\,\Diamond P(x),\qquad
 \forall x\,(P(x)\to\Box P(x)).
$$
The present part is an initial segment with no greatest member and no least omission. It is well-ordered for the admitted predicates. From every point there is a point at which the well-founded part extends strictly beyond the image of the whole previous well-founded part. The individual order can be taken to satisfy all first-order laws of the usual strict order of natural numbers.

The idea is to use all well-founded trees of instructions for how many ultrapowers to take. Fixed finite numbers of iterations would miss some differences between entities and some labels of the individual order.

## 2. Fronts and their ultrafilters

Fix a nonprincipal ultrafilter $U$ on the ordinary natural numbers. Write $F(X)=X^{\mathbb N}/U$. Use trees of finite strings of naturals, containing the empty string and closed under prefixes, with every node either a leaf or having all natural numbers as immediate successors. A **front** is such a tree with no infinite path, also denoted by its leaf set. Thus every infinite path in the full tree meets precisely one leaf of the front. This is a set of possible trees. The unit $1$ is the tree with one node. A nonunit front is a sequence of fronts $t_i$ below its first edges.

On the leaf set of $t$ define $U_t$ by well-founded recursion. At $1$ use the principal ultrafilter. Otherwise a set of leaves belongs to $U_t$ just when the set of $i$ where its section belongs to $U_{t_i}$ belongs to $U$. Write $F_t(X)$ for the quotient of leaf labelings by agreement on $U_t$. These are ordinary ultrapowers. All relevant base sorts are nonempty.

Order the fronts by refinement, so $t\le s$ if $s$ is obtained by grafting a front $s_u$ at each leaf $u$ of $t$. This is a partial order with least element $1$. It is directed. Given two fronts use the later of the two stopping places along each path, equivalently the union of their trees. Grafting well-founded trees at all the leaves is well-founded because a path must first reach one original leaf and then terminate in the graft there. By induction,
$$
 A\in U_s\quad\Longleftrightarrow\quad
    \{u:\{v:uv\in A\}\in U_{s_u}\}\in U_t .
 \tag{1}
$$
In particular there are elementary maps from the ultrapower by $U_t$ to that by $U_s$ by repeating a labeling on all new leaves below each old leaf. These diagonal maps are used for the direct limit in §3. The actual arrows of the action model will be different.

## 3. Individuals

Form the direct limit $D$ of the orders $F_t(\mathbb N,<)$ with the diagonal maps. Explicitly a label is a natural-number labeling of the leaves of some front, and two such representatives are compared on a common refinement by repeating labels. Formula (1) makes comparisons independent of the refinement. Equality modulo this comparison is the direct limit equality. By Łoś and elementary directed unions the order $D$ is elementarily equivalent to $\mathbb N$ and contains it as a proper initial segment. For example the first nonunit front with immediate leaves has the label $i\mapsto i$, above each ordinary numeral by nonprincipality. Denote the standard initial segment by $N$.

There is an order isomorphism
$$
                 d:D\longrightarrow F(D).
$$
Split a representative into its immediate subtrees and take the $U$-class of their represented labels. For an ordinary numeral first repeat it on the one-step front. The comparison rule and (1) show that this preserves and reflects strict comparison and equality. Every sequence of labels of $D$ has representatives on a sequence of fronts, which can be grafted immediately below a new root. This proves surjectivity. On $N$ the map is diagonal.

By iterating $d$ down a front one obtains isomorphisms $d_t:D\to F_t(D)$. This follows by well-founded recursion, with $d_1$ the identity. An important exhaustion property is
$$
                 D=\bigcup_t d_t^{-1}[F_t(N)].
 \tag{2}
$$
A front representing the element with natural-number labels suffices. The right side is increasing under refinement by the diagonal property on $N$.

## 4. Relational sorts at the root

The following construction works for any nonempty set $C$ of possible actual tables. Consider the set of all labelings $A:\mathbb N^{<\omega}\to C$ of the **entire** tree. For each front $t$, write $A[t]$ for its leaf labels modulo $U_t$. Define
$$
 A\equiv A'\quad\Longleftrightarrow\quad
              \text{for all fronts }t,\quad A[t]=A'[t].
$$
Use $X(C)$ for the quotient. For a labeling $A$ write $A_i$ for the entire subtree after the first edge $i$. There is a bijection
$$
 X(C)\longrightarrow C\times F(X(C)),\qquad
 [A]\longmapsto (A(\varnothing),\, [i\mapsto[A_i]]_U).
 \tag{3}
$$
Here is the potentially delicate implication. Suppose $A\equiv A'$ but on a $U$-large set of indices $A_i\not\equiv A_i'$. At each such $i$ choose a distinguishing front $t_i$, using the unit elsewhere. Grafting these fronts gives a single front distinguishing $A,A'$, by (1). The converse and preservation of the root table follow immediately. Surjectivity follows by assembling representatives of the sequence below the requested root table.

Define root domains by induction on type. Use $X_e=D$. For $\tau=(\alpha_1,\ldots,\alpha_k)t$ set
$$
       C_\tau=\mathcal P\left(\prod_j X_{\alpha_j}\right),
       \qquad X_\tau=X(C_\tau).
$$
For $k=0$ take the two possible tables on the empty tuple. The first component of (3) is the actual extension map $b_\tau$. Denote the second component by $d_\tau:X_\tau\to F(X_\tau)$. For individuals put $d_e=d$. Every $d_\tau$ is onto. The sets and maps used here are ordinary sets and functions, with no type of all types needed internally.

## 5. Frames, extensions and arrows

Take the refinement order as the frame. At $t$ use sort $F_t(X_\tau)$. A relation holds of a tuple when the actual root-table membership of their representatives holds on a $U_t$-large set of leaves. Thus the many-sorted extension structure at $t$ is the ultrapower of that at the unit. In particular equality of two local extensions for a relation type means equality of its $C_\tau$-tables almost everywhere. In one direction use direct evaluation. In the other, different tables have distinguishing tuples, which can be chosen leaf by leaf, or use Łoś for the formula saying that the two relations agree on every input tuple.

For each type put $d_{\tau,1}$ equal to the identity, and $d_{\tau,s}:X_\tau\to F_s(X_\tau)$ equal to the iteration of $d_\tau$ down the front $s$. In the nonunit case, take a sequence representing $d_\tau(a)$, apply $d_{\tau,s_i}$ to its $i$th entry, and combine using (1). This is well-defined by (1) and onto by induction and choice of preimages. In the case of $X(C)$ this just evaluates at each leaf the class of the remaining entire subtree. In particular the extension after this transport is given by the $C$-labels on that front.

For $t\le s$ transport $[a_u]_{U_t}$ by applying $d_{\tau,s_u}$ to the $u$th entry and combining the resulting rows by (1). These are surjections, bijections at type $e$. The composition equation holds by grafting. Explicitly, iterating to $s$ directly or first to $t$ and then down the new fronts has the same effect by induction on $t$ and (1), and the same argument applies leafwise to any pair of consecutive refinements. If desired, use $d_t$ to identify all individual domains with $D$. All transports on $e$ then become identities.

**Profile separation.** If two elements of a relation sort at $t$ differ, choose tree representatives for their labels at each leaf of $t$. On a $U_t$-large set of leaves the corresponding two tree classes differ. Choose there a distinguishing front for their $C_\tau$-labels, and use the unit on other leaves. By grafting, the extensions after this arrow differ, by (1) and the membership observation at the start of this section. This works even when the elements agree at every fixed finite number of levels. By induction on type, we may therefore regard each relation element literally as its profile on all future tuples. Reindexing along the frame arrows agrees with the stated transports by composition.

## 6. Term closure

We spell out closure because the maps $d_\tau$ preserve operations on entities but need not preserve the truth of membership at the current point.

For any finite list of root argument sorts and any relation output type $\tau$, let $b$ be **any** map from the product of the argument sorts to $C_\tau$. There is a unique map $f$ from that product to $X_\tau$ with head $b$ and with
$$
        d_\tau(f(\bar a))=
        [i\mapsto f(\bar a_i)]_U,\qquad
        [i\mapsto a_i^j]_U=d_{\alpha_j}(a^j).
 \tag{4}
$$
To construct it, choose representative sequences for the finitely many coordinate maps $d_{\alpha_j}$ on each input. Starting with $\bar a$ at the root, expand each tuple using those sequences at its children, and label every node by $b$ of its tuple. This is ordinary recursion on the length of finite strings. The resulting full tree gives (4) by (3). For uniqueness, any other solution with the same head gives the same $C_\tau$-labels modulo $U_t$ on every front $t$, by (4) and well-founded induction on $t$. The separation defining (3) therefore identifies its value. In particular $f$ is independent of the chosen representative sequences.

An operation satisfying (4), interpreted at every $t$ by its ultrapower, commutes with **all** the frame arrows. Induct on a front for the arrow out of the root, using (1) at the induction step, then apply the result leafwise. Coordinate projections commute, including projections with output $e$. Composition of operations commuting with transport commutes with transport.

We can now define denotations by induction on typed expressions in a context. Variables are projections. For a relation-producing expression, use its required **current extension** as $b$ and apply (4). At every $t$ the resulting ultrapower operation has the required local extension by Łoś, as follows.

* For an abstraction whose body is a formula, the root table tests the body with inputs appended. The local table at $t$ therefore tests that same body with inputs appended, by the already defined body operation and the ultrapower membership rule. When the body is itself relation-valued, append the remaining arguments too and use the body table. This defines the full extension.
* For application, take the corresponding section of the current function table at the current argument. The same section law holds in the ultrapower on all local arguments. At every future point the function and the argument have been transported by the induction hypothesis. Consequently the resulting profile is exactly the application profile. This works also for partial application and for final output $t$. No application in the relational type system has output $e$.
* For the logical constants, the empty-context construction is the constant full tree with the required actual table. At every $t$ their extensions are the local logical tables by Łoś, including identity of entities, classical truth operations and quantification over the **entire local sort**. For instance the root universal test is the first-order assertion that all entries of the predicate hold. Łoś for that assertion yields precisely the local universal test.

Equivalently one may define the formula formers directly from their local first-order truth clauses and use (4) at each step. Each table clause is a first-order formula in the many-sorted structure with previously defined operations. Commutation and profile separation imply that local correctness at every point gives the exact intensional denotation required by the action semantics. In particular the truth of $\Box p$, defined by $p=\top$, amounts to truth at all refinements by separation, rather than an additional assertion imposed on the ultrafilter. Arbitrary needed nonlogical constants can be given root elements and transported. This proves term closure.

## 7. Verification of the claims

We have a model of C by the action-model criterion. Every extension at every relation type at the unit is admitted by (3). Thus ordinary external choice supplies all instances of RC and TC there. By Łoś the same first-order assertions in the many-sorted extension language hold at every $t$. Even a particular root selector table can be taken as a constant tree, in which case it remains a selector throughout. Surjectivity gives Barcan at every type. The frame is directed.

Take the constantly labeled binary tree for the order of $D$. Its transport has extension the ultrapower order at every front, agreeing with the original order under $d_t$. At the unit, because all extensions are available, the well-founded part is exactly $N$. Every nonstandard label has an immediate predecessor also outside $N$. The nonstandard labels at or below it are a nonempty subset without a least element. At $t$ the well-founded part is exactly $F_t(N)$ by Łoś. It is proper at every point. This part has no greatest member and its complement no least member. Its internal well-ordering follows either by Łoś or by using a segment through one member of an inhabited subset.

Persistence follows from the fact that $d$ sends a standard numeral to its constant sequence, and thus all later images remain in the corresponding ultrapower of $N$. Eventual membership from the root is (2). For an element at $t$, on each leaf choose an exhausting front for its representative and graft all these fronts. This gives eventual membership for the element at $t$. For the strict jump, take the same nonstandard $a$ of $D$ on every leaf at $t$. It lies above every member of $F_t(N)$. Move to a point where it enters the well-founded part. Strict comparison persists, which gives the required strict bound on the whole earlier part.

No application of the model to the negative answer for RC versus TC is justified. For example the root even has a proposition true just at the unit, by the tree with the single true label at the empty string. This gives Vicinity there. The result shows that a permanently proper but individually exhaustible well-founded part, even with directedness and all the Barcan formulas, is consistent with C and the full choice schemas. A stronger feature of a failed-transversal model would be needed to infer a contradiction.


## 8. Removing Vicinity simultaneously

The following modification preserves all statements of §1 including surjectivity at every type, and achieves failure of Vicinity at **every** point. Use an action category. The order of refinement still controls a family of arrows, with a second operation available between successive steps. The common-continuation condition concerns actual composites of arrows as needed for directedness. One may also unravel for the modal conclusions.

Let $M=\mathbb N^{(\mathbb N)}$ be the commutative monoid of sequences of natural numbers zero away from a finite set, under addition. For a set $C$ take $B(C)$ to be the set of functions $f:M\to C$ depending on just finitely many coordinates. Define
$$
                   (h_J f)(K)=f(J+K).
$$
Every $h_J$ is onto. For a desired output $f$, take as input $K\mapsto f(K\mathbin{\dot-}J)$, using coordinatewise truncated subtraction. Every $f$ is fixed as an entity by adding a vector supported outside its finite set of relevant coordinates.

Use the same $D$ and $d$ as before, with $h_J$ the identity on individuals. For each relation type now put $X_\tau=X(B(C_\tau))$ with $C_\tau$ still the full table set on the new lower domains. In (3) we have a head **function** and an ultrapower tail. Let $h_J$ act on the head function by translation and leave the tail unchanged. In particular
$$
              d_\tau h_J=d_\tau .
$$
For individuals the same equation holds. Actual extension $b_\tau$ evaluates the head function at zero.

A morphism $t\to s$ exists for $t\le s$ and specifies a vector $J_v\in M$ at each final leaf $v$ of $s$. Transport is the former refinement transport followed at each such leaf by $h_{J_v}$. With another morphism to $r$ specifying $K_w$ at each final leaf $w$ of $r$, the composite's vector is $J_w+K_w$ if $w$ is also a leaf of $s$, and $K_w$ otherwise. A proper split erases previous translations by the preceding equation. These rules are associative since precisely the translations since the last split are added. Zero vectors give the identities on unchanged fronts. All transports are surjective. For two arrows out of a common object first take the common refinement of their targets and then split **every** leaf once more. The zero-vector continuations to this final target have identical composites. This implies the directedness condition used in [directed-cuts](directed-cuts.md).

To distinguish two different relation elements, first choose a refinement distinguishing their $B(C_\tau)$ labels on a large set as in §5. Then choose at each differing leaf a vector where the two functions differ, taking zero otherwise. After that arrow their extensions differ by the membership observation of §5. Thus profiles still separate all entities.

For term closure the construction of (4) with desired table $b(\bar a)$ now uses the head function
$$
                     J\longmapsto b(h_J\bar a).
$$
Every finite tuple $\bar a$ is fixed by translations outside some finite coordinate set, and $h_J\bar a$ depends only on those coordinates of $J$. This makes the function admissible whatever $b$ is. Build the full tree as before with this prescription at every node. The operation commutes with $h_J$ as well. Indeed the head functions agree by addition, and the two tails are equal by (4) and $d_\tau h_J=d_\tau$ on the inputs and result. This verifies the equality using (3). Commutation with arbitrary leafwise translations follows by computing on representatives. The entire check of §6 now applies. Logical constants can use constant head functions at every node. The same applies to $<$, which gives exactly the previous order at all points. The membership, order and quantifier arguments of §7 are unchanged. In particular every actual extension at the root remains available, and all choice instances hold everywhere. Nonlogical constants meanwhile can be carried along the designated paths, or assigned invariant constant head functions where appropriate. Only the logical language and the indicated coherent order parameter are required.

To see failure of Vicinity at the unit, take any true proposition $p$. Choose a coordinate $i$ outside the support of its head function. There is a true $q$ whose root head tests that coordinate $i$ is zero and whose entire tail is false. Translate by the vector with a single unit at $i$. This fixes $p$ and sends $q$ to bottom, hence to a proposition false at all successors. At an arbitrary $t$ do this leafwise on representatives of $p$, with separate coordinates allowed and with each root test true at zero. The resulting $q$ holds there, while a single morphism $t\to t$ preserves $p$ and kills $q$ permanently. This is precisely the failure of the witness test for $p$ in Vicinity.

**Limitation.** The model has a true proposition $b$ at the unit whose head is constantly true and whose tail is constantly false. Its active arrows out of the unit consist of the translations only. They do not enlarge the well-founded part of $D$. Therefore the growth in §1 does not remain available relative to every true restriction. In contrast, in a separation the canonical tower argument can be restarted with any true strengthening of an active guard, possibly changing the tower. This distinction and availability of all actual extensions at the unit are material obstacles to obtaining a separation by this method.
