# Missing joins at every true guard in a model with TC

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

This model is separate from [fronts](fronts.md) §§1–8. It uses a branching frame, with many choices of first step, to address the issue raised at the end of that note. The metatheory is ZFC. The proofs here are mathematical, with the formalizations of the forest laws used as background.

## 1. Properties

There is an action model of C satisfying the following simultaneously.

* The entire RC and TC schemas hold at every point. There is a fixed coherent selector at each type. Vicinity fails at every point.
* For **every true guard** $g$ at the root, the guarded singletons of the individuals do not have a join in the order of necessary inclusion. The same holds for every infinite family of labels satisfying the support and separation conditions in §4.
* In the canonical universal forest with raw base $e$, at the root for every such $g$, the height $H_g$ of [current-height](current-height.md) and its stable part $W_g$ both have exactly order type $\omega$. Each of their proper segments has a guarded singleton join, while their entire common field does not. These assertions on order types are external at the root.
* At every active point, an active arrow bounds the entire transported stable order strictly below one stable position at the target. This assertion quantifies externally over arrows and source elements. The same result works for the individual order.

The $H_g$ statement concerns the forest definition independently of any failed equivalence. There is no claim of the universal endpoint principle for this model. The assertion at the root in §1 can also use raw base $et$ by coding each individual by its haecceity, as in §5. The example has new individuals and does not satisfy Barcan on individuals.

## 2. Adding colors to the fronts

Use the well-founded fronts and ultrafilters $U_t$ of [fronts](fronts.md) §2. Give each **nonleaf** of a front a color from a countably infinite set $C$. When refining a front retain its assigned colors and color the grafts arbitrarily. This gives a rooted partially ordered frame. Incompatible color assignments need not have a common refinement. The ultrafilter still uses the natural numbers on the outgoing edges and ignores the colors. Fix one nonprincipal $U$ throughout. Let $F$ denote its ultrapower functor.

Use the ordinary natural numbers $X_e=\mathbb N$ at the root with, for each color $c$, the map $d_{e,c}:X_e\to F(X_e)$ equal to the diagonal. For each relation type $\tau=\bar\alpha t$, let $B$ be the set of all tables on the product of its root argument domains. For zero arguments take the two possible truth values.

Here are precise details of the tree-class construction for $B$. A labeling is a full tree with one $B$-table at each finite sequence of pairs $(c,n)$ of a color and a natural number. Write $A_{c,n}$ for the subtree after the indicated first edge. A colored front tests a labeling by following the colors specified at its nodes and reading off the leaf tables modulo $U_t$. Use equivalence of labelings under **all** such tests. By the distinguished-front argument of [fronts](fronts.md) §4, classes of all labelings, before restrictions, are characterized by a head table and the family of tails
$$
                  d_c[A]=[n\mapsto [A_{c,n}]]_U .
$$
Indeed if two tails differ at one color use that color at the first node and pick a distinguishing front separately at each index where the corresponding subtree classes differ.

Admit a labeling if, at every node including its root, for all but finitely many colors the immediate subtrees in that direction are literally the same as the labeling starting at the node, for every $n$. Repetitions of a whole labeled tree here are equalities between functions on finite strings. They can be specified by a self-loop in a system of states with an initial table and state transitions, since any finite string requires only finitely many transitions. Let $X_\tau$ be the set of equivalence classes having an admitted representative. For each $x\in X_\tau$, its head is its extension $b_\tau(x)$, its tails are in $F(X_\tau)$ by the subtree condition, and
$$
                   d_{\tau,c}(x)=\Delta(x)
             \quad\text{for all but finitely many }c ,
 \tag{1}
$$
where $\Delta$ is the diagonal into the ultrapower. Equivalence as classes of unrestricted labelings gives the same equality here since we only take the subset of classes with admitted representatives.

In particular one may freely specify a head table and the tails on any **finite** set of colors. At these colors use representative sequences of admitted trees, and at each remaining color use a loop back to this new root. The resulting labeling is admitted. Taking all loops gives the constant labeling for any table. We do not need uniqueness of solutions to arbitrary systems involving cycles. Equality is the front test defined above.

## 3. Semantics

At each front $t$ use domains $F_t(X_\tau)$ and the ultrapower of the head membership structure. The arrow to a refinement acts at each old leaf by iterating the maps $d_{\tau,c}$ along the graft, using each internal node's color to choose the map. Equation (1) of [fronts](fronts.md) on iterated ultrafilters gives the coherence and composition equations, and a distinguishing front at each leaf where two classes differ gives profile separation as in that note. Precisely, after transporting a root labeling along a front, its representatives are the classes of the remaining subtrees at the leaves, by well-founded induction. Unequal classes at a later point therefore have unequal extensions on some refinement.

The term construction of [fronts](fronts.md) §6 still works. For a required head operation $b(\bar a)$, give each tuple state $\bar a$ that head table. For a color at which every input has diagonal tail, take the tuple itself at every next index. For any other color use representative sequences of the input tails. There are only finitely many exceptional colors at each state. The expansion of these states gives an admitted tree by the literal loop rule. Its class defines an operation $f$ commuting with each $d_c$, since the class of the subtree at every child is the operation on the corresponding tuple. Use the same specified transitions each time a tuple occurs. This choice is legitimate in the external construction, and equality on all fronts gives uniqueness. The ultrapower operations then commute with all grafts by induction, and the same local table clauses for application, abstraction, logical constants and quantifiers apply by Łoś. This gives an action model of C.

The unit has every extension and hence TC and RC. Their truth at every front follows from Łoś. Constant trees for the selector tables give coherent selectors. Every true proposition at the unit has a color with diagonal tail. Take $q$ with true head and constant bottom tail at this color. The one-step front with this color preserves the given truth and makes $q$ permanently false. At a general front do this separately at each leaf on representatives. This refutes Vicinity everywhere. At a one-step front the individual domain includes nonstandard labels outside the diagonal copy. To see failure of Barcan itself take a predicate with true head and with one exceptional tail $[n\mapsto T_n]$, where $T_n$ is constant with extension the numbers strictly below $n$. Each standard number satisfies the predicate necessarily, by induction on the testing front. At a root with the exceptional color use cofiniteness of the indices above that number, and elsewhere the induction hypothesis. Yet $[n\mapsto n]$ fails it at the one-step front of that color.

## 4. No join at any true guard

Let $A$ be any infinite external set of root objects of one type $\beta$. Suppose there is a finite set $C_0$ of colors such that
$$
       d_{\beta,c}(a)=\Delta(a)
                  \quad (a\in A,\ c\notin C_0)
$$
and assume $\Box_g(a\ne b)$ for distinct members of $A$. Here $g$ is any true root proposition and $\Box_g p=\Box(g\to p)$. Then the predicates $\lambda y.(g\land y=a)$ for $a\in A$ have no join among admitted predicates, under necessary inclusion. This applies to the full individual domain using $C_0=\varnothing$.

Suppose $S$ is the join. Add the finite exceptional colors for $S,g$ to $C_0$ and take a color $c$ outside the resulting set $C_1$. Choose distinct $a_n$ in $A$. At the first step with color $c$ the individual tuple of parameters $g,S$ goes to the diagonal. Hence $S$ holds at the target of $y=[n\mapsto a_n]$, since $S(a_n)$ holds at the root for every $n$.

Construct $P$ with universal head, with constant universal tail at each color in $C_1$, and at color $c$ with tail represented by
$$
                   P_n=\lambda y.\,y\ne a_n.
$$
All remaining colors loop to $P$. Each $P_n$ is the indicated **term**, so at every future point it tests inequality to the transported $a_n$. At the color-$c$ one-step target $P$ fails on $y$. But every original $a\in A$ satisfies $\Box_g P(a)$:

* At the unit this is true by the universal head.
* At any front beginning in $C_1$, the transported predicate has the universal extension.
* At a front beginning with $c$, the parameters $g,a$ become diagonal after the first step. For all but at most one first index $n$, $a\ne a_n$ necessarily at $g$-points, so $g\to P_n(a)$ holds on the continuation chosen at that index. Apply (1) of [fronts](fronts.md).
* At every other first color all three parameters $P,g,a$ become diagonal, so use the same argument inductively on the child fronts.

This well-founded induction proves that $P$ is an upper bound and $S$ is not necessarily included in $P$, impossible. The common finite exceptional set for $A$ is used in the last case. Individual finiteness of the sets of exceptional colors would not by itself justify this step.

## 5. Exact height of the canonical forest

Use the definitions and forest laws of [universal-forest](universal-forest.md) before the extra separation hypothesis for arbitrary branch endpoints. Let the raw base type be $e$. Use the constant order table on $\mathbb N$. For each root proposition $g$, including a false one, the relation
$$
                  s_g(m,n) = g\land m<n
$$
is legal for that forest. The order laws and persistence on $g$ follow from the constant order and the arrow action. Every root $n$ is modally accessible for it. Externally induct on $n$. At any future point the predecessors of its transport are among the images of the finitely many smaller numerals. This is Łoś for the exact list below the diagonal $n$. The accessibility assertions obtained by induction persist, so modal progressivity applies.

For clarity, the needed accessibility law also holds at every front for **every** local number, including nondiagonal ones. At the root we just proved the formula $\forall g\,\forall n\,A_{s_g}(n)$, quantifying over all propositions. Modal accessibility is itself a formula of the typed language, using $\Box p=(p=\top)$, and its term operation and local truth transfer by §3. Apply Łoś to this universal statement. The same reasoning applies to the other laws for arbitrary $g$. Consequently the necessary legality test holds for every root $g$.

For a true $g$ put $x_n=\mathrm{rank}_g(s_g,n)$, a term of the forest type. The exact predecessor rule for legal raw orders gives the current predecessors of $x_n$ as exactly the earlier $x_m$. At every future active point the same is true on the transported list for each **fixed standard** $n$ because the labels below $n$ are unchanged in the preceding sense. At inactive points the forest edges are empty. It follows directly that $C_{x_n}$ has weak inextensibility on $g$ here and at each active successor. Indeed every member at any further active point is an image of one from that finite list. Thus $x_n\in W_g\subseteq H_g$. The nodes are strictly ordered, and their distinctness persists on $g$. Since they are terms of parameters with a common finite set of exceptional colors (the order and the numerals have none), all $x_n$ have a common finite set as in §4.

The set of these $x_n$ is an initial part of $H_g$. Suppose it is proper. By availability of every extension at the root the remainder is admitted and has a least member $x$ in $H_g$, by the current-height theorem on the order. Since $H_g$ is initial, the present predecessors of $x$ are precisely the $x_n$. The predicate $C_x$ is supported on $g$, has persistent membership on $g$ and has weak inextensibility here. It is therefore the guarded singleton join of the $x_n$ by [current-height](current-height.md) §2. This contradicts §4. We have proved $W_g=H_g=\{x_n:n\in\mathbb N\}$ in actual extension and the exact height and join assertions of §1.

For raw base $et$, use the code $\lambda y.\,y=n$ for each numerical label. Define the relation by existentially unpacking the codes of the two coordinates with the guarded comparison above. The codes are injective at all points. All predecessors of a current code have precisely the indicated form, so the same proof applies. Accessibility of noncodes as edge sources is unnecessary. The statement needed by Łoś quantifies over $g$ and numerical labels.

## 6. Bounding the entire image at every active point

At a front $t$ represent its true guard by $[u\mapsto g_u]$. For the stable order $W$, its local members on a large set of leaves are the $x_{n_u}(g_u)$ by the universally parameterized computation at the root, §3 and Łoś. More explicitly, the defining test for $W$ at the front is the ultrapower test. Each successful entry with $g_u$ true has the stipulated form for an ordinary integer $n_u$ depending on the leaf. Alternatively apply Łoś to the root formula saying every member of $W$ is the rank of some number at each true guard.

On each leaf choose a color on which $g_u$ has diagonal tail, and split the leaf once with that color. The new guard is true. On that leaf every earlier numerical label $n_u$ transports to the constant sequence at $n_u$. The new label $[i\mapsto i]$ is strictly above the constant sequence at **each** ordinary $n_u$. The terms for rank commute with transport, so the node for this new label is in the new stable part and strictly above each old image. Combining these labels on all the leaves gives a single strict bound in the refined stable order, using precisely the iterated-ultrafilter rule of [fronts](fronts.md). The color choices were independent of the earlier member being bounded, and the exceptional null set can vary with that member. The same proof without the rank terms works for the individual order.

## 7. What this does and does not explain

Universal availability of extensions and omission of a singleton join are compatible, even at every active guard with canonical well-order growth. An extension listing earlier labels says nothing by itself about leastness under necessary inclusion. Domain growth in this example is at the level of ultrapowers, and individual comparisons on the old numbers never change. The descent of all genuine terms through the colored maps is what allows a single exceptional tail to defeat any proposed join while keeping the choice schemas intact.

The model has arbitrary head tables. It supplies no reason for the failure of a transversal at any type. In fact it has an extra property not required by C. Every external subset $A$ of a root sort is represented by a predicate with a constant table on the entire colored tree. The **table** is fixed. On an argument whose intension changes after a color, membership can still change. No unrestricted identity between actual coextension and identity of the representing entities is being claimed.
