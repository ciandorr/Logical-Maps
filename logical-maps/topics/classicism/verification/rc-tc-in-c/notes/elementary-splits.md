# Elementary transport on two sides of a split

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

Use the first-order term structures and conventions of [tight-shifts](tight-shifts.md). This gives a stronger version of the indiscernibles when protection fails. It also shows exactly what the existence of a pair of elementary transports breaking a class would mean. All instances of RC remain at the original point of the relevant model.

## 1. A local ideal

For an actual equivalence $E$ on $Y$ say a field $D$ is protected if there is a graph $G(x,p)$ with at least one true output $p:t$ per input such that
$$
  x,y\in D,\quad E(x,y),\quad G(x,p),\quad G(y,q),\quad p,\ q
  \quad\Longrightarrow\quad\Box(p\land q\to E(x,y)).               \tag{1}
$$
The condition coincides with that of [protected-classes](protected-classes.md) for the full field. To use coextension of $E$-rows in place of $E$ inside the box one may conjoin the proposition that $E$ is an equivalence to each output. The direct comparison in (1) is more convenient here.

Protected fields are hereditary and closed under finite unions. They are closed under taking the union of the classes meeting a field. Indeed for a point $x$ in that union use as its outputs all
$$
     \operatorname{Equiv}(E)\land E(x,z)\land p,\qquad
          z\in D,\quad E(x,z),\quad G(z,p).
$$
Use truth itself as default off the union. For true outputs at equivalent $x,y$, the corresponding $z,w$ are equivalent here, so (1) for the original witnesses and the two new masks give the required necessary implication. For unions take the first applicable assignment on the saturations. Any field on which a transversal exists is protected by using the comparison with the chosen representative, together with the equivalence law. Conversely if BWO holds, protected fields have transversals by the least eligible guard argument in [protected-classes](protected-classes.md) applied to the restricted equivalence, including membership in the field in the masks. Therefore under BWO a failed equivalence on the whole field always fails protection. Without BWO the argument below assumes failure of (1). It does not infer this from arbitrary TC failure.

Write positive in this note for **not protected**. For an arbitrary total assignment $G$ of true guards, call $x\in D$ blocked if some true $r$ precludes
$$
               \Diamond(r\land q\land\neg E(x,y))
$$
for every $y\in D$ equivalent to $x$ and every true $G(y,q)$. These points are protected by the conjunction of any witnessing $r$ with any guard at the point. Remove all classes touching them. If $D$ was positive, the remainder $A\subseteq D$ is still positive and
$$
 \forall x\in A\ \forall r\,
   \big(r\to\exists y\in A\ \exists q\,
     (E(x,y)\land G(y,q)\land q\land
                          \Diamond(r\land q\land\neg E(x,y)))\big).    \tag{2}
$$
This follows by negating the blocked condition, since any $y$ from the removed classes would put $x$ there too. [Protection.lean](../lean/Protection.lean) checks the ideal and (2), with no basis assumption and no need to necessitate a current hypothesis.

## 2. Two elementary pieces

Fix a countable $M$ as before and a positive $D$ definable over it. There is an elementary extension $N$ with $a,b\in D$ in one class and, in an action presentation enlarged if necessary, a single arrow separating $a,b$ whose transport is elementary on $M(a)$ and on $M(b)$ separately. Equivalently one may use first-order constraints on $N$ saying that
$$
             \Diamond(r\land s\land\neg E(a,b))
$$
for every pair of true propositions $r\in M(a),s\in M(b)$. The existence of the arrow for all such pairs at once can require a further elementary extension of the whole diagram. Necessity and its dual here refer to the actual C semantics. The target is not required to agree on formulas on the joint tuple.

For a finite fragment take a total assignment giving, at a possible input, the conjunction of the true propositions obtained by the finitely many required Skolem expressions on that input. Conjoin $D(x)$ and the equivalence law for inputs in $D$. At the current point the expressions use unique values given by graphs, and these values are taken **before** forming the conjunction. A false proposition makes a vacuous contribution. The graph is admitted by finite case distinction. With (2) take one member $a$ and then $b$ using the guard for $a$ as $r$. This meets the finite fragment. For arbitrary formulas use the proposition terms stating their truth or their negations on the indicated values. Commutation with term evaluation gives elementarity. First-order compactness and the action-model box clause give the claimed realization, since finite sets of true propositions on either side can be conjoined on that side.

Conversely if (1) holds over $M$, either of the above split conclusions is impossible. Both $M(a)$ and $M(b)$ have witnesses to their respective true $G$-outputs by elementarity. Their conjunction would imply $E(a,b)$ at the arrow. Thus the obstruction is exact.

## 3. Simultaneous finite trees

A forest of choices of $a,b$ without coherence is insufficient for a large system. The point of (2) is that it can be iterated on entire tuples. Here are the details.

Use arbitrary standard finite rooted trees with ordered children, and one variable of type $Y$ at each leaf. At each internal node and each noninitial child prescribe finite lists of formulas over $M$ on two groups of leaves. The left group consists of the leaves of all preceding children of this node. The right group is the leaves of this child. A prescribed formula can mean a test of the truth of a Skolem expression or a formula on several values of such expressions. At each indicated split require one possible arrow on which

* each group retains its full internal equivalence, and the two groups belong to different classes,
* each listed test has its current truth value on its group's transported arguments.

Require now that all leaves lie in $D$ and in the same $E$-class. The different splits can be witnessed by different arrows. One may include assertions about the possibility of a previous split among the tests. All the finite requirements are formulas, using graphs for values taken outside the modalities when necessary.

For trees of a fixed finite height with identical children subtrees at each level and arbitrary fixed finite branching, the possible **first leaves** form a positive field. It suffices to use these trees, since any finite shape can be expanded by repetitions of branching and padding by single children. For each level put all desired test patterns for all copies together. Prove the claim by induction from the leaves. At a leaf the first-leaf field is $D$. Suppose the set $D'$ of possible first leaves of a child subtree is positive. For each $x\in D'$ allow outputs $q$ from witnessing tuples beginning at $x$. Such an output is the conjunction for the child's required right-hand tests and for the equivalence of all its leaves to $x$. Include the equivalence law for $E$. Keep each relevant formula or its negation according to its **current** truth. If its arguments are current values computed by graphs include those values as variables in the definition of the output graph. This yields an admitted total guard assignment with a default off $D'$.

Apply (2) to obtain a positive remainder $A\subseteq D'$. Start with any child tuple with first leaf $x\in A$. Whenever some children have been chosen, take as $r$ the conjunction for all prescribed tests on that whole earlier group, the equivalence law, and the assertion that every earlier leaf is equivalent to $x$. This is true at that step. Take $y,q$ by (2), and the child tuple yielding $q$. The diamond in (2) produces the split between the entire earlier group and this new child, preserving all the specified tests on the two sides. All earlier diamonds remain assertions at the original point, so do not have to have a common witness with the new one. All the children are in a single class here. The first leaf could be any $x\in A$, proving the inductive claim. Distinctness of different leaves follows from the split at their first divergence and necessity of identity together with equivalence at the target.


## 4. A rational array of indices

Use as indices the finitely supported sequences $s:\mathbb Z\to\mathbb Q$, equal to zero outside a finite set. For a tuple of indices record the weak order of its digits at each level, listed in order from larger to smaller levels, **omitting all levels on which the tuple has just one digit value**. The resulting list is finite. In a countable elementary extension over $M$ one can require simultaneously

1. All $a_s$ are distinct, are in $D$ and are mutually $E$-equivalent.
2. Tuples with the same list have the same complete type over $M$.
3. At a level $k$, fix the digits strictly above $k$. Given a digit $d\in\mathbb Q$ at $k$, take as left indices all those with that fixed higher part and digit less than $d$, as right indices all those with that higher part and digit $d$. In the Skolem hull $N$ of the array write $N_L,N_R$ for the subhulls over $M$ on the indicated sides. Given a leaf on each side and **any** true propositions $p\in N_L,q\in N_R$, there is a possibility of $p\land q$ with the two leaves inequivalent. One may also require their membership in $D$ and the equivalence law at the target.

For finite satisfiability of 1 and 3 use §3, with levels ordered from largest to smallest and a leaf per digit sequence. Subtuples on the left can omit earlier children, since any of their tests is one on that whole group. Impose the indicated finite test patterns for every possible placement of the relevant tuples at each split. This finite set can include all necessary substitutions of variables and arguments. This establishes 3 in its formula version using Skolem expressions as in §2. When they are part of the finite test list, their output propositions are denoted by variables taken before the diamond. The possibility can also preserve all equivalences within the finite groups by including them as tests.

Here is an elementary thinning proof of 2 compatible with this. For any finite set of requirements, let $d$ bound the number of levels needed for all the varying digits on the finitely many indices involved, including the levels of all requested splits. Let $m$ bound the arities of the tests for indiscernibility and fix a sufficiently large target alphabet size for all these placements. First plan a much larger finite depth $h$ by the ordinary finite Ramsey theorem on subsets of levels, as explained below. Take the finite tree of that depth with sufficiently large finite ordered alphabets. Color each ordered tuple of leaves of each arity at most $m$ by its finite list of truth values in the model. On fixing an exact weak-order pattern at each of the $h$ levels, such a coloring is a coloring of a product of families of increasing subsets of the respective alphabets. Each subset chooses the distinct digits at that level. By the finite product Ramsey theorem, successively for the finitely many patterns, reduce to the target alphabet size in each level so that the color depends only on the patterns. The product theorem follows by repeated ordinary Ramsey. For two factors first bound the size of a first factor for the desired final reduction. Then homogenize the second factor for the vector of colors at all choices from that finite first factor. Apply the first reduction, and iterate for more factors.

There is just one constant-digit pattern at each arity. For each $l\le d$ color subsets of $l$ levels by the vector of the resulting colors for all sequences of $l$ nonconstant patterns of the relevant arities, putting the constant pattern at every other level. The color bounds are independent of $h$. Choose $h$ initially to allow thinning simultaneously for these finitely many colorings to at least $d$ levels. Fix a common digit at all discarded levels. On the resulting grid the colors depend only on the list in 2. Map the finitely many required levels into these levels in order and put the required digits into their alphabets in order, with common values at the unused levels. All previously imposed split requirements still hold there. This gives finite satisfiability. Compactness, followed by taking the Skolem hull, proves 1–3. Additional levels on which a displayed tuple is constant do not affect its type.

As in §2 one can realize simultaneous elementary transport on both subhulls for **one** such split in a further elementary extension of an action diagram. Using separate arrows gives the same result for all the splits by compactness. No assertion says all the separations hold along the same arrow.

## 5. A shift with no fixed member

The subhulls $N_L,N_R$ have no common member of the class $C$ of the array. Otherwise include in $p,q$ the respective assertions that the two leaves are equivalent to this member, and require the equivalence law at the split. Both assertions survive, contradicting 3.

Every permutation of the index family preserving the lists of §4 induces an automorphism of $N$ over $M$. These include increasing bijections at a single digit level, independently of the other levels. They also include
$$
       (hs)(j)=s(j-1)+[j=0],
$$
where the bracket denotes the rational $1$ or $0$. Indeed at each level the common translation preserves the weak order, and shifting all levels changes no list. The inverse also takes finitely supported sequences to finitely supported sequences.

**No member of $C$ is fixed by $h$.** Suppose such a member is given by an expression on finitely many indices. Pick $k\ge0$ larger than all levels used by these indices. The indices all have digit $0$ at $k$ and the same higher digits. The subgroup of increasing bijections of the digit order at $k$ fixing $0$ fixes the value. By applying $h^n$ for sufficiently large $n$ we obtain another expression for that value with all digits at $k$ equal to $1$, since
$$
             (h^n s)(k)=s(k-n)+[0\le k<n].
$$
Thus the increasing bijections at $k$ fixing $1$ also fix the value. One of the latter sends $0$ to $1/2$. Applying it to the first expression gives the same class member now in the hull with the same higher digits and digit $1/2$. This contradicts the disjointness on $C$ just proved, using $d=1/2$. No relation on the indices has to be admitted in $N$ for this argument.

This construction strengthens the automorphism obstruction for any equivalence failing protection. It does not require that any of the formulas giving witnesses in a subhull are necessary graphs of functions. The current witnesses are evaluated before invoking possibility. The general implication would follow if the splittings could be excluded under BWO and the remaining case without a well-ordered truth basis could be resolved. Neither step is proved here.
