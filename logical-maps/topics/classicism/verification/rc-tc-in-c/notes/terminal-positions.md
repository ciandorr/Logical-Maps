# Exact positions in a model with countable reductions

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

This gives necessary conditions for adapting [interval-fronts](interval-fronts.md) to a separation. The test model itself has both choice schemas. No verification in Lean of the external model theory is intended.

## 1. Assumptions

Use the functor $F$ and root $M$ formalism of [interval-fronts](interval-fronts.md). In this note the root tables admitted can be restricted. Assume an action model of C with all term operations in the root first-order language, and the following additional conditions.

1. There are distinguished external subsets $B_\alpha$ of terminal elements, closed under the term operations. At $t$ they consist of the two constant truths. $M$ has all RC instances, with terminal witnessing selectors, and for the conditional results it has a failed equivalence with a terminal parameter. Take guard $\top$ throughout. The failure and choices then hold throughout, since all formulas on terminal arguments have settled truth.
2. Each sort has a surjective map $r_\alpha:M_\alpha\to F(B_\alpha)$ taking terminals to diagonal copies. On every formula $\phi$ require
$$
       M\models\Diamond\Box\phi(\vec x)
           \ \longleftrightarrow\ F(M)\models\phi(r\vec x),       \tag{1}
$$
using the inclusion $F(B)\subseteq F(M)$ sortwise. Also require modal directedness throughout. In particular $\Diamond b$ and $\Diamond\Box b$ agree on persistent $b$.
3. There is an elementary extension $F(M)$ by the diagonal, with arrows $d_c:M\to F(M)$ surjective on each sort, where for any finite tuple one can take $c$ sufficiently negative to make these particular elements all go to their diagonals.
4. For every predicate $P$ it is possible to reach an object at which $P$ is terminal in the auxiliary predicates of that object, which satisfies the same first-order sentences as $M$ in this expanded language. For the use below, this is also required above every reachable point including for new $P$ there. The terminal selectors, failed relation and other distinguished parameters used in the sentences are to be carried along.
5. The root's internal finite positions in the forest at $\top$ are externally standard. More precisely a node whose predecessor order has no nonzero limit position, including the node itself in that test, has just finitely many predecessors. This holds for example with actual well-foundedness of all internal well-orders at the root. It also suffices to have external standardness of the internally natural-number segment. These are extra hypotheses on the root alone.

For clarity about 2 in the example, $r$ commutes with the term operations by (3) and its construction in [interval-fronts](interval-fronts.md) §5. For terms applied to the terminal arguments this uses the actual operations on the full structure, including its quantifier operations. On propositions $r$ is the sign of §7 of that note. This proves (1). The auxiliary terminal predicates never have to be represented by entities.

A few general facts explain the relevance of these assumptions. A persistent instantiated predicate with terminal parameters has a terminal instance. Reduce an instance, retaining the predicate, then use elementary equivalence with the terminal predicates. Hence the terminal algebra qualifies as an earlier algebra over the atom $\top$. One can form the elementary submodel of outputs of terminal names by the selector construction of [truth-tests](truth-tests.md). For explicitness, on parameters given by terminal names, take any existential query. Use the term for its defining predicate on the outputs by quantifying over the name rows, and apply the terminal selector there. With a default this gives a new terminal name for a witness. Closure under term operations on the outputs is obtained by the same computation with the graph of the operation. Thus the ordinary witness criterion applies. Each predicate of this submodel has an actual coextension in $B$ by flattening. Two coextensive members of $B$ agree as entities by settlement and Intensionality. Consequently the terminal marker at the type of the failed row predicates **cannot be represented in the submodel**. Even a predicate in that submodel whose restriction to the submodel picks out just these terminals would give a transversal there, by selecting at the unique representatives. Admitting an arbitrary representative of the marker only in the larger root does not justify this argument.

## 2. Collapse at the finite positions

In the universal forest for the failed data and raw base $\sigma t$ use $H,W,Z,G$ as in [current-height](current-height.md), [dense-branch](dense-branch.md) and [dense-uniformity](dense-uniformity.md). Write $N$ for the predicate of finite positions of §1. These can equivalently be defined by restricting to $H$ and taking its discrete initial part. The finite nodes exist with cuts given by the successive finite lists, by the endpoint construction starting from the empty branch and adjoining the next node. Each is a term on the terminal parameters. Any other node with a finite list of predecessors need not have a permanently fixed list, so **use the definition restricted to $H$**. Indeed in $H$ the finite lists are fixed as entities by WI. In $Z$ the analogous assertion for finite current lists follows by DWI and persistence of the comparisons. For detail, if the predecessors of $x$ are currently $u_0,\ldots,u_{n-1}$, apply DWI to the predicate $z=\!u_0\lor\cdots\lor z=\!u_{n-1}$. This or its dense version alone might permit new arguments later merging with one of the original ones. Here however at any later point $z<x$ and each $u_i<x$ are on a rigid chain. Inequality on the chain persists. Thus the list is exact throughout. Induction on $n$ and forest extensionality give the $n$th constructed label. This proves that $N$ at the root is exactly the ordinary list of these labels in either $H$ or $Z$. The statements of standardness need only apply on the chains considered here.

I claim that as current extensions at the root,
$$
                           H=W=Z=N .                              \tag{2}
$$
If $H$ has other members, the admitted complement of $N$ there has a least member $y$, with current predecessors precisely $N$. The same argument works in $Z$ since that field too is an initial chain and contains all the finite positions. In either case $B'=C_y$ passes DWI now. Take $d_c$ diagonal on $B'$ and the forest data. The extension of $d_c B'$ at the target contains a member $m$ strictly above every diagonal numeral. For example label the leaves of a one-query test by the successive numerals. Take an original preimage $x$ of $m$ by surjectivity. For every original numeral $i$, the comparison $i<x$ is now possible, hence possibly necessary by persistence. It follows by directedness that $\Box(x\ne i)$, since any identity reached would persist. But the predicate $z\ne x$ then contradicts DWI on $B'$ at the target, where $m$ belongs to $B'$ and is identical to the transported $x$. The same argument applies to any candidate persistent rigid chain with this current extension and the diagonal and surjectivity properties. This proves (2).

Since all of $H,W,Z,N$ are given by terms on terminal parameters, (2) holds throughout. Their predicates are identical as entities. In particular $N$ is a branch. This reasoning uses external standardness only at the one root, and never at the target $F(M)$.

## 3. The next old position is forced

At the root, every terminal test $P$ on the node sort satisfies
$$
                 \forall n\in N\ (\Box P(n)\lor\Box\neg P(n)).
$$
This is because every such $n$ is terminal. This sentence with the terminal predicate restricting $P$ transfers to the expanded target structures. Each resulting instance, after reduction of $P$, is settled by closure of term operations on terminal inputs there. That closure transfers for each particular term, and the output truth at a terminal tuple is one of the two constants. By assumption 4 reduction is always possible anew. This gives the simultaneous eventual decision test of [deciding-fields](deciding-fields.md) and in particular $L_\top(N)$. Alternatively, if the premise of $L$ holds, a negative decision on a member is then impossible at any reduction. From every later point we can thus reach a necessary positive universal assertion.

Take the endpoint $a=s(N)$. It is terminal, $C_a=N$ as entities and $a\in G$. In particular on the ordered trace of $B$,
$$
                  \mu=\delta=\omega<\kappa.                       \tag{3}
$$
Indeed the old common positions and old $Z\cap G$ positions are just the ordinary numerals by (2). The finite cuts satisfy $L$ and $a$ is exactly next in the old $G$ order. That old order is linear by dense comparison and settlement. In particular the case $\kappa=\omega$ is excluded under these assumptions.

## 4. The entire order of possible positions

For $S=N$ or $S=G$ take the raw labels satisfying $\Diamond S(x)$ modulo possible equality there, with order by possible strict comparison there. For $G$, use dense comparison, or simply use (1) since membership, identity and the comparisons persist. On $I_S=B\cap S(M)$ the strict forest order is linear, again by settlement. The result is an external isomorphism of linear orders
$$
                 \{\text{possible positions in }S\}
                            \ \cong\ F(I_S),\qquad [x]\mapsto r(x).
                                                                    \tag{4}
$$
Indeed (1) gives the domain condition, equality and order by the leaf rule, and surjectivity of $r$ gives every indicated value. In the case $S=N$ the present part is the standard copy of $\omega$ in $F(\omega)$. The identification of the quotient uses no choice of one representative of each equivalence class internally. The underlying classes have unique codes as in [directed-cuts](directed-cuts.md).

There are many actual nodes in $G$ with current cut exactly $N$. In fact **every** nonstandard position $m\in F(\omega)$ has a canonical representative of this form. The following intrinsic construction gives the stronger result.

## 5. A section for positions on a branch

This part works more generally in C with directedness throughout $g$, a true guard with the forest endpoint hypothesis. Let $S$ be a persistent branch, $V(x)=\Diamond_g S(x)$ and
$$
  R(x,y)=\Diamond_g(S(x)\land S(y)\land x<y),\qquad
  Q(x,y)=\Diamond_g(S(x)\land S(y)\land x=y).
$$
These tests are settled on current inputs and $R$ linearly orders the $Q$-classes of $V$, by the finite joint occurrence argument of [directed-cuts](directed-cuts.md). No Barcan premise is needed here. For $x$ in $V$ use the terms
$$
         D_x(z)=S(z)\land R(z,x),\qquad b_x=s(D_x).
$$
Membership is persistent, and initiality follows by transitivity at a joint occurrence. These facts hold throughout $g$, so $D_x$ is a branch. At any occurrence of $S(x)$ one has $D_x=C_x$ as entities. On the chain, a possible strict comparison agrees with the actual comparison, since either alternative would persist. This works also for all future arguments, and the predicates vanish off the guard. Thus $b_x=x$ at every such occurrence, so $Q(b_x,x)$ holds initially. If $Q(x,y)$ then $D_x=D_y$ by the order laws applied throughout $g$, giving identity of $b_x,b_y$. Conversely identity implies $Q(x,y)$. In particular this is an **actual term section** on the admitted codes of the positions. Given the code $c(x)=\lambda z.(g\land Q(z,x))$, one can replace $R(z,x)$ in the definition by $\exists y(c(x)(y)\land R(z,y))$. This is equivalent throughout $g$ by using $x$ itself and the order laws.

The map into branches orders the positions exactly by necessary inclusion. In fact $R(x,y)$ implies $D_x\sqsubseteq D_y$ by the laws at active points, and strictly so by reaching $S(x)$ and $S(y)$ simultaneously and testing membership of $x$. There is also a greatest representative property. If $B$ is a branch necessarily contained in $S$, and $Q(s(B),x)$, then $B\sqsubseteq D_x$. At any active point and $z\in B$, keep the edge $z<s(B)$ and reach a joint occurrence identifying $s(B)$ with $x$ in $S$. Thus $R(z,x)$ holds at the point of the test.

If $L_g(S)$, all the $b_x$ are in $G$ by inclusion of their cuts. In §4 for $S=N$, any nonstandard $m$ is strictly above every numeral, so its canonical branch has current extension exactly $N$. Distinct nonstandard positions give distinct cuts as entities, although all agree currently and the associated endpoints are pairwise incomparable now. There is even a strictly decreasing sequence of these cuts under necessary inclusion by taking iterated immediate predecessors of a nonstandard position. This orders the cuts differently from the forest order on their endpoints.

The section handles the equivalence of **possible equality on a persistent branch**. It uses settlement of both signs of each position comparison. There is no corresponding settlement of arbitrary current coextension. The model restrictions in §§1–4 are additional hypotheses, with no deduction of them from a separation in general.
