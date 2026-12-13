# Indexed trees of choices and a comparison obstruction

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

Background is C in the relational types of Logical Maps, with RC at the evaluation point. This concerns attempts to separate RC and TC by making all maps between two large fields have small range, as suggested by the separation over H. No transfer of the H countermodel to C is assumed. The results here give restrictions and an explicit example illustrating a gap. They do not settle the implication.

## 1. Two meanings of listing

Fix $I:\iota t$, a field of indices. All lists, sets, relations and quantifiers are admitted unless called external. A field $D$ at type $\beta$ is **listed** by $I$ if there is a relation $J(i,y)$ with at most one output at each current $i\in I$, including the entire field in the range. One may ignore unused indices. For an equivalence $E$ on $\beta$ require only that every member be $E$-related to some output. Call $D$ large modulo $E$ if this is impossible. For a well-ordered $I$, listing modulo $E$ at the full sort would give a transversal by first occurrences. This last inference concerns listing with outputs in the relevant field.

If $D$ consists of predicates on $\iota$, a stronger condition is that some $H:\iota\iota t$ satisfies
$$
              \forall T\in D\,\exists i\in I\quad H(i)=T.
$$
These are identities of **rows as entities**. The graph $J$ in the first condition need not give this. Taking the union of each row of $J$ supplies the required extensions. It need not give the identities. Section 6 exhibits the failure of this inference even with TC, no new individuals and the ordinary natural numbers.

First, here is an elementary constraint not involving boxes. Suppose $A,B$ have admitted maps $R:A\to\iota t$, $S:B\to\iota t$ each realizing, up to actual agreement on $I$, every predicate on $I$. With a selector at the type of $B$, there is a graph $f:A\to B$ whose image cannot be listed by $I$, even modulo the equivalence of having the same $S$-trace on $I$. Choose $b\in B$ with $S(b)$ agreeing there with $R(a)$, by the selector on this exact request. The outputs still represent every trace. If $J$ lists them modulo agreement, consider
$$
                    X(i)=\neg\exists b\,(J(i,b)\land S(b,i)).
$$
An output representing $X$ is represented in turn by some entry at $i$. Since all entries on that row give the same truth value at $i$, this is impossible. This works even with several entries per row if they agree on $I$. See [CrossCodes.lean](../lean/CrossCodes.lean). If $I$ is represented by disjoint nonempty cells $U_i$ on a field $C$, and $A$ codes all predicates on $C$, it codes all predicates on $I$ by testing intersection with $U_i$. For $P$ on $I$ use the code of the union of the cells with $P(i)$. No rigidity is needed here.

## 2. A choice coloring of a single predicate type

Here the aim is to map into $B$ using only a source of predicates on $I$, without assuming any names for the subsets of $I$ in $B$. Let $z$ be an index. Let $L(i,w,v)$ code the pair $(i,w)$ by $v$. Write $\mathrm{Pack}$ for the current conditions that $z\in I$, every pair in $I^2$ has a code in $I$, no code there represents two different pairs and none equals $z$. Multiple codes per pair are allowed. Fix any guard $g$ and write $p=g\land\mathrm{Pack}$. Assume $p$ and $\forall i\in I\,\Box_p I(i)$ here, where $\Box_p q=\Box(p\to q)$. A standard example is a natural-number presentation with $g$ ensuring closure under the successor term and membership of zero. Use induction on current numbers for persistence and any usual pairing bijection onto the nonzero numbers.

Let $B$ be large modulo $E$ and let $K$ be a membership selector at its ambient type. The following graph on a definable class of trees is a consequence. Its outputs belong to $B$. For every term list $H$ of trees, a new tree has an output outside all the classes of outputs on that list. In fact one and the same graph separates parent from child on **every** edge between the trees. This argument works at an arbitrary guard. No assumption is made that the selection or largeness premise persists.

A tree code $T$ has type $\iota t$. Define
$$
\begin{aligned}
 C_i(T)(w)&=p\land I(w)\land\exists v\in I\,(L(i,w,v)\land T(v)),\\
 r(Y,T)&=\exists i\in I\,(Yz\land Y=C_i(T)),\\
 \mathrm{safe}(T)&=\Box\forall w(Tw\to p\land Iw)\land A_r(T),\\
 \mathcal T(T)&=Tz\land\mathrm{safe}(T).
\end{aligned}
$$
Here $A_r(T)$ is modal accessibility as in [modal-recursion](modal-recursion.md). In particular safety persists by 4. For $H:\iota\iota t$, define $U(H)(v)$ by
$$
 p\land I(v)\land\left(v=z\lor
   \exists i,w\in I\,\big(L(i,w,v)\land\Box_p I(i)
       \land\mathrm{safe}(H_i)\land H_i(w)\big)\right).
$$

For any $i$ satisfying $\Box_p I(i)$ and $\mathrm{safe}(H_i)$, one has $C_i(U(H))=H_i$. At every point in question, a positive bit on the left must use the nonzero option in $U$. Pair separation gives the right bit. A bit on the right is on $I$ at $p$, so use existence of the pair code for the reverse inference. The two hypotheses persist, so Intensionality applies. At **any** point a child of $U(H)$ must be such an $H_i$, since a positive bit at $z$ in the decoded child forces both hypotheses by the same argument. Thus all children at all later points are accessible, proving accessibility of $U(H)$. Support follows from the definition. At the starting point $U(H)\in\mathcal T$, and whenever $i\in I$ and $H_i\in\mathcal T$, $r(H_i,U(H))$.

Apply the modal recursion theorem to $r'(Y,T)=r(Y,T)\land A_r(Y)$, which supports necessary induction. At each $T$ use the operator selecting from the property
$$
             Bx\land\forall Y,y\,
       (\mathcal T(Y)\land r'(Y,T)\land G(Y,y)\to\neg E(x,y)).
$$
Specifically use the intersection of this property and the selector row for this **property entity**. The operator factors through the masked history of [modal-recursion](modal-recursion.md). Its locality holds necessarily. The result $G$ satisfies the recursion equations as identities. Here every row has at most one output, since having any output implies the request is inhabited. The excluded outputs at $T$ are listed by the indices $i$ with $Y=C_i(T)\in\mathcal T$ and $G(Y,-)$ inhabited. Largeness gives a point of $B$ outside their classes, so $G(T,-)$ has an output. On $\mathcal T$ this is the claimed graph, with $U(H)$ witnessing the escape from $H$. [Fold.lean](../lean/Fold.lean) and [PredChoice.lean](../lean/PredChoice.lean) check this calculation.

## 3. A dichotomy and a sufficient closure test

Let $D\subseteq\mathcal T$ be nonempty. Suppose every admitted graph assigning a member of $D$ to each current $i\in I$ has its entire image among the immediate children of a **single** member of $D$. With RC on predicates on $\iota$, the image of $G$ on $D$ is large modulo $E$.

Indeed, given a proposed partial listing $J$, for each $i$ choose a member of $D$ whose output is equivalent to the entry at $i$ if possible, any member of $D$ otherwise. This is a graph obtained by a selector. The hypothesized common parent has some output, which in turn must be covered by an entry of $J$. But its chosen child at that index would have an equivalent output. This contradicts the edge condition. The same argument externally needs no definability of $D$ if **every external family of at most $\kappa$ members of $D$** has a common parent in $D$. In that case the number of output classes there exceeds $\kappa$ externally, using ordinary external choice to select one tree per class if there were at most $\kappa$. This conclusion still assumes the internal largeness used for totality of $G$ in §2. It follows in particular if $|I|\le\kappa$ externally and $B$ has more than $\kappa$ classes externally.

For $D=\mathcal T$ we obtain the following disjunction. Either the image of $G$ on $\mathcal T$ is large modulo $E$, or there exists an admitted graph from $I$ to $\mathcal T$ whose values cannot all be recovered among the rows of **any** $H:\iota\iota t$, even allowing repetitions, reordering and extra rows. Indeed, any such $H$ would put the entire range among the children of $U(H)$. [ListLift.lean](../lean/ListLift.lean) and [ClosedTrees.lean](../lean/ClosedTrees.lean) check the internal versions. The first disjunct refers to this particular choice graph relative to the specified $K$.

In the other direction, if $A$ has a graph onto a family $D$ as above, composing that graph with $G$ gives a graph from $A$ to $B$ with image large modulo $E$. Neither an arbitrary coding of the current extensions of the trees nor the coding of those trees using a parameter which may vary with the tree is by itself such a surjection.


## 4. One closed family

Assume in addition to §2:

1. For each $v\in I$ different from $z$ there are $i,w\in I$ with $\Box_p L(i,w,v)$.
2. $I$ satisfies weak inextensibility $\mathrm{WI}_p(I)$ here. For every $P$, from $\forall i\in I\,\Box_p P(i)$ infer $\Box_p\forall i\in I\,P(i)$.
3. Every binary predicate on $I$ has a representative agreeing on $I^2$ now, whose entries on all current pairs are settled. Settled means $\Box_p q\lor\Box_p\neg q$.

Take $D$ to consist of the members of $\mathcal T$ with settled entries on the current $I$. A graph of $T_i\in D$ has a realization by exact rows. Use 3 for the actual bits $T_i(w)$ to obtain $P(i,w)$. Put $H(i,w)=p\land I(w)\land P(i,w)$. For each fixed $i\in I$, on each current $w\in I$ the two answers $P(i,w)$ and $T_i(w)$ agree necessarily at $p$, by settlement and present truth of $p$. Use 2 for their equivalence and support of $T_i$ to get $H_i=T_i$.

Furthermore $U(H)\in D$ whenever each current $H_i\in D$ on $I$. Its bit at $z$ is always positive at $p$. Any other current $v\in I$ has a pair as in 1, so the bit of $U(H)$ at $v$ is equivalent at every $p$-point to $H_i(w)$ by persistence of safety and the pair laws. The starting tree $U(\lambda i w.\bot)$ is also in $D$. For its negative bits use 1 to ensure those labels remain different from $z$. Thus §3 applies. These proofs, including the conclusion that the graphs $D\to B$ cannot all have $I$-listed ranges, are in [FixedTrees.lean](../lean/FixedTrees.lean).

## 5. Arbitrary index fields

There is a second version without pair assumptions on $I$ or label persistence. Let $W$ be a field on a separate type $\tau$, $z\in W$, and suppose $L(i,w,v)$ packs $\iota\times W$ into $W$ with $z$ omitted and unique decoding at present. Take $p$ to be precisely the conjunction of those requirements. A tree $T$ now has type $\iota\tau t$. Put
$$
 C_i(T)(j,w)=p\land W(w)\land\exists v\in W\,(L(j,w,v)\land T(i,v)).
$$
A child is $C_i(T)$ for $i\in I$ with $T(i,z)$. Goodness means support on $p\land W(w)$ necessarily and modal accessibility for this relation. Give $U(H)(i,v)$ support $p\land W(v)$ and the test
$$
  (v=z\land \mathrm{good}(H_i))\ \lor\
        \exists j\,\exists w\in W\,(L(j,w,v)\land H_i(j,w)).
$$
The second part ensures exact decoding whenever $H_i$ is supported, independently of membership of $i$ in $I$. The first part gates actual child status. This gives the same escape theorem for lists of the new type by the argument of §2. For example, use finite words with increasing markers and the extension-by-a-letter relation of [regular-cut](regular-cut.md) §2. The empty word is unavailable as an extension. [Crowns.lean](../lean/Crowns.lean) and [TreeChoice.lean](../lean/TreeChoice.lean) check the conditional construction. [SetChoices.lean](../lean/SetChoices.lean) supplies word packing given a nonempty strict transitive order of markers without a last element.

## 6. A model with unassemblable lists

Here is an **action model of C with RC and TC**. It refutes one tempting proposed lemma, even on good trees. This is an external proof using the action model definition in the public framework.

Use two objects $o,d$ with their identities and countably many parallel arrows $h_n:o\to d$, $n\in\mathbb N$. Both individual domains are the ordinary natural numbers, with identity transport. At $d$ take full types. For a type ending in $t$, at $o$ take every profile consisting of:

* an arbitrary actual extension on the argument domains at $o$,
* a sequence of extensions at $h_n$ on the argument domains at $d$, **constant outside a finite set of indices**.

This includes $t$, with zero arguments. Interpret transport by the indicated coordinate. This is a premodel, and term closure follows by induction. In a context of finitely many parameters, their transports to $d$ are jointly constant away from a finite set. The extension of any abstraction there is therefore constant away from this same set, on the whole tuple domain at $d$, by evaluation of a single formula with those fixed parameters. This applies also with higher-order quantifiers since the terminal object and its domains are fixed. At $o$ arbitrary actual extensions are allowed, so the abstraction is admitted. Application also preserves eventual constancy by projecting the arguments and function at each coordinate. The logical constants use the ordinary action interpretations with fixed terminal coordinates. Thus these are the requisite domains for a model of C. At either point every extension of every relational type is available, so external choice gives all instances of TC and RC.

Use $I=e$ in the sense of the universal property of individuals, ordinary pair coding onto the nonzero naturals everywhere, $z=0$, $g=\top$. Each $T_n$ is the predicate with actual extension $\{0\}$ whose extension at $h_k$ is $\{0\}$ if $k=n$ and empty otherwise. Each has no children now or later, so is safe and a good tree now. The graph $n\mapsto T_n$ exists at $o$ by unrestricted actual extensions. Yet if $H:eet$ is a binary predicate there is a finite set outside which **the whole binary table** at $h_k$ is constant. All row sequences have this same exceptional set because individuals transport identically. A row equal to $T_n$ requires $n$ to belong to that set. Thus no $H$ catches the entire list, even after reordering.

Here $I$ has weak inextensibility by the constant individual action, and there are rigid representatives of every binary relation on it. Section 4 applies, using a smaller family. In particular failure to assemble one list does not imply that the image in §3 can be small. The example also explains why restricting to settled trees and checking the root operation there are substantive steps.


## 7. Recovering a graph from its predecessor information

This is a separate use of modal recursion. Work with a true guard $g$ at which the chosen selector and equivalence at $\sigma$ witness the separation whenever $g$ holds, as in [current-height](current-height.md). Write $U_g$ for the canonical forest, $C_x$ for its predecessor predicate, $H_g$ for the actual initial well-order of nodes with weakly inextensible cuts. For a field $A$ write $J_g(A,S)$ for
$$
 \forall a\in A\,\Box_g S(a),\qquad
 \forall P\big((\forall a\in A\,\Box_g P(a))\to\Box\forall b(S(b)\to P(b))\big).
$$
When this holds, $S$ is the unique singleton join on $g$ of the **present** members of $A$. In particular $J_g(C_x,C_x)$ for $x\in H_g$. There is no join of $H_g$ itself. Let $s$ be the endpoint term of [universal-forest](universal-forest.md), with $s(C_x)=x$ for $x\in U_g$.

Allow a relation $M(i,x)$ between arbitrary labels and nodes. Suppose there are two binary relations $D,r$ on labels with the following properties for each current $M(i,x)$ with $x\in H_g$.

* The image of $D_i$ presents the predecessors of $x$ in both directions. Every $j\in D_i$ is related by $M$ to at least one $y<x$ and every $y<x$ is so represented by some $j\in D_i$.
* $J_g(D_i,r(-,i))$.

The checked version assumes the two properties whenever $M(i,x)$ holds. Restrict $M$ to $x\in H_g$ first if needed, which preserves the first property by initiality.

**Recovery theorem.** There is an actual term function $F$ on labels satisfying $F(i)=x$ as an entity whenever $M(i,x)$ and $x\in H_g$. The term uses $r$ and the parameters for the endpoint operation. It need not use $M$ or $D$. Repetitions are allowed, and the current values of the relation $M$ need not be preserved at later points.

Use
$$
   r'(j,i)=r(j,i)\land A_r(j),\qquad
   F(i)=s\big(\lambda y.\exists j\,(r'(j,i)\land F(j)=y)\big).
$$
Modal recursion on $r'$ gives the term because necessarily agreeing on the predecessor outputs makes the displayed image predicates identical. The endpoint operation is a term on all inputs. Its law is used only after the argument has been identified as $C_x$.

Induct on $x$ for the simultaneous assertion of $A_r(i)$ and $F(i)=x$ whenever $M(i,x)$, $x\in H_g$. Given such an $i$, every $j\in D_i$ satisfies $A_r(j)$ by the hypothesis on a matching $y$, and this persists. The join property gives $\Box\forall j(r(j,i)\to A_r(j))$, proving $A_r(i)$ by modal progressivity. Also $r'(-,i)$ is still the singleton join for $D_i$ since all original members remain in it at $g$ and it is below the previous join. The current $F$-values on $D_i$ give exactly $C_x$ in current extension, by the two matching conditions and induction. A term image of a singleton join is the singleton join of the images. Indeed test any upper bound $P$ with $j\mapsto P(F(j))$. Thus the argument to $s$ is identical to $C_x$ by uniqueness of this join. This finishes the induction.

Consequently no field of such labels admitting a singleton join can map onto $H_g$. Even **strict cofinality** is impossible on a field with a join if each of its labels represents some $H_g$-node. Apply the boundedness theorem of [current-height](current-height.md) §4 to $F$. The clauses about $D_i$ need not require $D_i$ to be included in this proposed cofinal field. These results are in [Recover.lean](../lean/Recover.lean), including the implication from a graph to exact term values, and the last bound uses [CurrentRegular.lean](../lean/CurrentRegular.lean).

## 8. One forbidden binary table and two large fields

Let $I$ be any field having a singleton join $S$ on $g$. This allows extra members of $S$ even here. Suppose $M:I\to H_g$ is an admitted functional surjection, as a graph. Put
$$
       O(j,i)\quad\Longleftrightarrow\quad M(j)<M(i)
$$
on $I$, read via the graph. There cannot be any predicate $P(j,i)$ agreeing with $O$ on current pairs in $I$ whose entries there are settled relative to $g$.

Suppose there is such a $P$. Set $D_i(j)=I(j)\land P(j,i)$, $r(j,i)=S(j)\land P(j,i)$. For $i\in I$ the second predicate is the singleton join of the first. For containment use the positive settled entries. For leastness test a proposed upper bound $Y$ with $j\mapsto(P(j,i)\to Y(j))$. On each current $j\in I$ the negative settled case makes this conditional automatic at $g$, while the positive case gives the required bound. Apply the join of $I$. The two predecessor matching conditions follow from the definition of $O$ and surjectivity. Section 7 now supplies the impossible term image. [OrderCopies.lean](../lean/OrderCopies.lean) verifies this result including the obstruction to settled binary comprehension on $I$.

In particular, if $I$ has a singleton join and settled copies of all binary predicates, then $H_g$ is too large to be listed by $I$. A partial listing could be restricted to outputs in $H_g$ and given default outputs there. The field $H_g$ is nonempty since the empty field has a join. This size conclusion requires no pairing operation on $I$ and no hypothesis on whether $I$ itself has a well-order.

**Application to two non-well-orderable fields.** Under RC and a failure of TC at any type, each of two non-well-orderable fields $A,B$ at arbitrary types admits an injection from $H_g$. Indeed $H_g$ is initial in the accessible forest, so dependent choice applies at any output type. Request a member of $A$ outside all earlier values if possible and any member of $A$ otherwise. Should the request ever run out of fresh members, the earlier labels surject onto $A$. Ordering the values by their first occurrences would well-order $A$. Thus the graph is injective, and likewise for $B$. Compose the inverse of the first injection on its image with the second injection and give a fixed default elsewhere. This graph $A\to B$ has image including a copy of $H_g$.

Therefore a uniform bound by $I$ on the images of all graphs $A\to B$ forces a failure of at least one of the following for **each** true active $g$.

1. The singleton join of $I$ on $g$ exists.
2. Every binary table on $I$ has a copy settled on current pairs relative to $g$.

When the join exists, the specific table obtained from the resulting listing of $H_g$ fails 2. Indeed a listing of the image of the constructed graph restricts and pulls back along the second injection to a partial listing of $H_g$. An internal bound by a fixed $I$ is a real assumption. An external bound in the metatheory, or a list in an auxiliary ground structure, need not provide this graph in the evaluation model. Also absence of surjections between two fields alone need not give a uniform bound. The last application uses the verified modal recursion theorem and ordinary mathematical reasoning with graphs. It is separate from the tree-coloring result and does not require the list-lifting hypothesis of §3.

## 9. Scope of verification

The ten new Lean files from CrossCodes through OrderCopies contribute 68 checked theorems. Both repository audits pass, with the types restricted to the relational system. The example in §6, the applications to external families and the ordinary comparisons using arbitrary non-well-orderable fields are mathematical arguments. There is no result here deriving the extra join, settled comprehension or coding assumptions from RC.
