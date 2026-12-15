# From an unrepresented equivalence to shifts of truths

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

Assume C and all instances of unboxed RC. The result is conditional. It removes the well-ordered truth-basis assumption from one reduction in [profile-cells](profile-cells.md) by adding an explicit alternative of a different kind. There are also consequences just from the failure of a finite coloring. Throughout, fields and graph properties are at the designated evaluation unless specified otherwise. Integers, intervals, enumeration and finiteness in the internal arguments are internal.

## 1. Statements

Fix $T$ positive for an actual equivalence $E$ on type $\sigma$, so no partial transversal meets all classes touching $T$. Assume each individual $T\cap[x]_E$ can be well-ordered. At least one of the following holds.

1. Every actual well-order of every type injects into a partial transversal in $T$.
2. For some well-orderable field $B$ the predicates on its sort admit no transversal for agreement on $B$.
3. There is an admitted field within $T$ with an admitted free action of the integers by a permutation $f$ moving points only within their $E$-classes. The graph $x\mapsto f(x)$ has **no proper three-coloring**. It has no proper coloring at all by a well-orderable field, or even by the admitted subsets of any one well-orderable field, with colors compared in current extension.

The third alternative entails the following, independently of assumptions 1 and 2, without a basis hypothesis.

* The integer-orbit equivalence fails TC. Each class separately admits an enumeration without repetitions by the integers.
* For every true $g$, consider the two-sided injective sequences of true propositions necessarily implying $g$. Even the shift graph on these sequences lacks a proper three-coloring, where colors must be invariant under presentations of the same current sequence. **Translation equivalence on names of these sequences fails TC**, allowing different names of the same sequence to be equivalent.
* There is no extensional selection of one member of each countably infinite subset of the truths necessarily implying $g$. In particular coextension on the predicate names of these countably infinite sets has no transversal.
* In an elementary extension there is an automorphism acting on one orbit by a unit shift and fixing its old parameters. Its fixed elements form an elementary substructure. Every admitted well-order with fixed data is fixed pointwise. There is a truth with no true refinement in the fixed substructure.

Here and below existence of the integers as an actual label field uses only the usual number argument under separation, e.g. [pressing-down](pressing-down.md) §1. Use two copies of the numbers for the integers with the negative copy indexed by $-1-n$. The order by alternating labels from the two copies can be used for a well-order. We use ordinary iteration of functional graphs, obtained by current deterministic recursion or intersection of inductive relations. Internal induction and the uniqueness of iterates suffice for the group law.

## 2. Coloring partial bijections by tests

A partial bijection is an admitted directed relation $R$ with at most one incoming and at most one outgoing edge at each vertex. Use the undirected adjacency obtained by adjoining reversed edges. Suppose $R$ has no loops in a field $X$. A proper coloring by subsets of a well-ordered field $I$ amounts to a table $P$ such that each edge inside $X$ has endpoints with differing profiles $P(x,-),P(y,-)$ on $I$.

**Claim.** This suffices for an admitted proper coloring of $X$ by three colors. Conversely three colors give such profiles on two points.

For any $x\in X$ with successor in $X$ take the first $i$ at which their profiles disagree and record also the bit $P(x,i)$. The vertices with a given $i$ and given recorded bit form an independent set. Otherwise two adjacent points with the same record would contradict the disagreement at the first point's successor. The remaining vertices without successor in $X$ are independent.

From a well-ordered cover by independent sets obtain a maximal independent subset $S$ of $X$. Read the sets in order, admitting all members with no previously admitted neighbor. This is deterministic recursion with earlier rows used only in their current extension. There is no conflict within a row, and any point outside the result has a neighbor in it. One can process the two values of the bit successively on the same order, then use the vertices without successor. The proof works on every subfield of $X$. Apply it again on $X\setminus S$ to give $V$. Two distinct remaining adjacent points would give the first one three distinct neighbors, one in $S$, one in $V$, and the second point. Thus $S,V,X\setminus(S\cup V)$ suffice.

The fields on which three colors suffice form an ideal closed under admitted unions indexed by well-orderable fields. Choose the three-colorings by RC on predicates, e.g. pick a first color class that can be completed then a second one completing it. The union can be colored by the pair of the least index containing the point and the color there. Both parts together range over a well-orderable field. Apply the claim again. The same proof handles overlapping fields. This argument uses a bound of three independent of the number of fields.

## 3. Reduction to partial bijections

Assume 1 and 2 fail. Take a well-order $A$ too long to inject into an $E$-partial transversal in $T$. By [profile-cells](profile-cells.md) §4, pass to a positive $X\subseteq T$ with a single well-orderable field $J$ bounding the class sizes there. For each $x\in X$, use RC on binary graphs to choose an injection
$$
                 \pi_x:X\cap[x]_E\longrightarrow J.
$$
There is no requirement of coherence for distinct choices of $x$. For $i,j\in J$ put
$$
  R_{ij}(x,y)\ \longleftrightarrow\
   x,y\in X,\quad x\ne y,\quad E(x,y),\quad
                    \pi_x(y)=i,\quad \pi_y(x)=j .
$$
This is a partial bijection by injectivity at each vertex. Every ordered pair of distinct equivalent elements belongs to one of these relations.

Suppose all the $R_{ij}$ can be colored by three colors. Choose the colorings by RC on predicates as in §2. Read each coloring by two bits, the first and second membership tests. The family of first bits has one pattern on $J\times J$ occurring on a positive part of $X$, by [profile-cells](profile-cells.md) §§2–3. Indeed every strict cut of $A$ times $J\times J$ is well-orderable and hence has representatives of its subsets by failure of 2. Thus $\mathsf S(A,J\times J)$ holds. Apply concentration again on that positive part to make the second pattern constant too. Two equivalent distinct points in the result would have an edge of some $R_{ij}$ and equal colors there. So the result covers itself, a contradiction.

More precisely the argument only needs $\mathsf S(A,J\times J)$, or one admissible coding of the pair indices into a field supporting that principle. Thus it works also when representative failure elsewhere is allowed. No well-order on the propositions or basis of truths has been used.

## 4. Removing all finite cycles and endpoints

Take an uncolorable partial bijection $R$ obtained above. Work within $X$. Every vertex having a finite directed path from a vertex with no predecessor has a unique such distance, by tracing backwards. If two distances differ, the shorter starting vertex has a predecessor on the longer path. Adjacent vertices both in this field have consecutive distances. It is therefore colorable. Likewise the field with a finite directed path to a vertex with no successor is colorable.

A vertex on a cycle has a least strictly positive return time. Its iterates before that time are pairwise distinct, exhaust the cycle and give an internally finite field. The cycle has a strongly finite predicate giving exactly its members, by induction adjoining one point at a time. Such a predicate is unique as an entity by the persistence and weak inextensibility of strongly finite fields, as in [finite-covers](finite-covers.md) §2. Hence all members of the cycle yield the very same predicate and one membership selector gives a common origin. Color by the distance from the origin taken before the return time, then use §2. This applies to all cycles together and requires no bound on their lengths. The absence of loops matters at the return edge.

Delete these three fields. The complement is still uncolorable by the ideal argument and is closed in both directions, since any edge reaching a deleted component puts its other endpoint in that component as well. Both predecessor and successor exist everywhere on the complement. No positive iterate returns, so iteration in both directions gives a free integer action there. This proves the trichotomy.

In what follows write $X$ for the resulting field, $f$ for its permutation and $O$ for its orbit equivalence with singletons off $X$. A transversal of $O$ would color $X$ by the unique integer displacement to the representative. Adjacent displacements differ by one. By §2 this is impossible. The same proof works for partial transversals meeting all classes touching any uncolorable field.

## 5. A guard test for coloring

For the orbit equivalence use
$$
 Q_O(w,v)=\forall z\,(O(w,z)\leftrightarrow O(v,z)),\qquad
 F_p(w,z)=\Box(p\to Q_O(w,z)).
$$
At true $p$ the latter refines the orbit relation. At a pair satisfying $F_p(w,v)$ one has **identity of predicate entities** $F_p(w,-)=F_p(v,-)$ by 4 and Intensionality, as in Protected.exchange. No boxed hypothesis on $O$ is needed.

Here is a sufficient condition for coloring an arbitrary $D\subseteq X$. Suppose that on well-ordered indices $b\in B$ there are partial functional graphs giving pairs $(w_b(x),p_b(x))$ of a vertex and a proposition. Require that for each edge $x,y=f(x)$ in $D$ some $b$ gives values at both ends with
$$
 w_b(x)\in[x]_O,\qquad p_b(x)=p_b(y)=p,\qquad p,\qquad
                      F_p(w_b(x),w_b(y)).
 \tag{1}
$$
Using a membership selector $K$ at the vertex type give $x$ the following profile on $B\times\mathbb Z$. Mark $(b,k)$ if the pair is defined and $K$ on the predicate $F_{p_b(x)}(w_b(x),-)$ selects $f^k x$. This is an admitted test, expressed using the graph of the pair and that of iteration.

Under (1) the two selector requests are identical. The common selected point is in the orbit of $x$, by the truth of $p$ and T. It is some $f^k x$. It cannot be $f^k y$, since translation is injective and $x\ne y$. Thus the two profiles differ. By §2 there is a proper three-coloring. The calculation permits different guards for different edges and does not require the graph witnessing the pairs to persist.

## 6. The shift of truth sequences

Fix any true $g$. Give each $x\in X$ the sequence
$$
          u_i(x)=g\land Q_O(f^i x,f^{i+1}x)\qquad (i\in\mathbb Z).
$$
Each entry is a true proposition implying $g$ necessarily. The sequence is given by an actual functional graph. Quantify the two iterates and use identity with the displayed proposition term for the graph output. Thus $u_i(fx)=u_{i+1}(x)$ as entities, by the group law at the evaluation. This asserts no future behavior of the iterates.

For $i<j$ use the infimum under necessary implication
$$
            p_{ij}(x)=\bigwedge_{i\le k<j}u_k(x).
$$
This is an entity defined by a graph. Internally finite meets exist, are unique and are true if all the inputs are true. Induct on the interval length, starting with top and taking the binary conjunction with the next value. The defining property is being a greatest lower bound for the present list. At a successor it follows from the binary conjunction laws for necessary implication. Induction on the current labels does not necessitate any fact about their enumeration.

Consider the field $D$ of points having a repetition, $u_i(x)=u_j(x)$ for some $i<j$. At such a point
$$
             p_{ij}(x)=p_{ij}(fx).
$$
Indeed the second interval drops $u_i(x)$ and adds $u_j(x)$, leaving exactly the same set of current entities. By uniqueness of greatest lower bounds the meet is unchanged. It is true and necessarily implies $Q_O(f^i x,f^i(fx))$. This supplies (1) with $b=(i,j)$, $w_b(x)=f^i x$ and $p_b(x)=p_{ij}(x)$. The index set is well-orderable, using the well-order of the integers mentioned earlier and the lexicographic product. Hence $D$ is colorable. This argument handles repetitions at arbitrary internal positions.

Having a repetition is invariant under shift. The remaining field $Y=X\setminus D$ is invariant and still uncolorable. On it $u(x)$ is an injective two-sided sequence of truths below $g$. The same proof works with any admitted assignment of true propositions $v(x)\le Q_O(x,fx)$ and $u_i(x)=v(f^i x)$. Here and below $\le$ means necessary implication.

Consider all table names of such injective sequences below $g$, i.e. graphs on the integer field giving a single true proposition below $g$ at each integer and different values at distinct indices. A color assignment invariant under current agreement and proper for the one-step shift would pull back on $Y$ to a proper coloring by using the graph of $u(x)$ at each $x$. The graph can be assembled by a single abstraction in $x$. Thus three colors are impossible. Equally impossible are colors by subsets of any well-orderable field.

On these names take the actual equivalence of equality after translation by an integer in the arguments, with singleton classes elsewhere. A transversal would select one table name from the class of $u(x)$. There is a unique integer displacement to that table, by injectivity of the sequence. It changes by one from $x$ to $fx$, again giving a forbidden coloring. So this specific equivalence fails TC. It is an equivalence on entities even though its definition ignores the presentation of each sequence.

An extensional selector on countably infinite sets of truths below $g$ would choose a common proposition from the ranges of $u(x)$ and $u(fx)$. Its index is unique and again changes by one. Therefore even this selection is impossible. A transversal for agreement of names of these sets would give the selection by applying a membership selector to the chosen representative. This concerns predicate names of countably infinite sets on the proposition sort. The domain field of all truths below $g$ need not be countable.

## 7. An automorphism of a one-generator extension

The following alternative presentation works externally from any countable evaluation model $M$ with the free uncolorable permutation. Use the first-order language of the typed algebra with its truth evaluation. Choose membership selectors over $M$ at each type to give definable Skolem operations as in [fixed-fields](fixed-fields.md) §2.

For the type of a prospective generator inside $X$ use positive to mean that the defined field does not admit a proper three-coloring of its induced graph. By §2 every partition of a positive field by an admitted family indexed by a well-orderable field has a positive cell. Carry out the countable construction of [fixed-fields](fixed-fields.md), deciding all unary formulas and ensuring that every function over $M$ into an old well-ordered field has constant output on some field of the type whenever its value lies in that field. Each decision is by shrinking to a positive subfield. Compactness and the elementary diagram give $a$ realizing the resulting complete type. In $N=M(a)$ every old well-ordered field has exactly its old members.

For any unary formula $\phi$ over $M$ the field
$$
        \{x\in X:\phi(x)\not\leftrightarrow\phi(fx)\}
$$
is colorable by the bit $\phi(x)$ alone. Hence $a$ and $f(a)$ have the same complete type over $M$. Sending $a$ to $f(a)$ induces an automorphism $h$ of $N$ over $M$, since the inverse permutation is definable and the two elements therefore generate the same elementary hull. In particular
$$
                  h(f^n a)=f^{n+1}a
              \qquad\text{for every internal integer }n.
$$
The integers are old and their graphs of action are over $M$.

Put $M_*=\operatorname{Fix}(h)$. This is elementary in $N$ by the witness criterion, since the chosen Skolem operations are over $M$. We claim that **every well-order given over $M_*$ has its entire field in $M_*$**. More generally $h$ fixes every position of any admitted prewellorder whose field and comparison are preserved in current extension by $h$.

Indeed for a point $b$ of the field write $b=V(a)$ by a total function definable over $M$. In $N$ put $b_i=V(f^i a)$. This is an admitted list with $h(b_i)=b_{i+1}$. The predicate on integers saying that $b_i$ belongs to the field is invariant under successor and holds at zero, hence everywhere by internal induction in both directions. Likewise the comparison of $b_i,b_{i+1}$ is independent of $i$. If strict in either direction, the admitted range of the list would have no minimum, since the integers have neighbors on either side. Thus $b,hb$ are tied and are identical in a well-order. This proof does not apply external well-foundedness to a possibly nonstandard order.

If $M_*$ has $\operatorname{Reps}(B)$ for a field with all members fixed in $N$, then no new subsets of $B$ in extension occur in $N$ over $M_*$. Indeed a representative field in $M_*$ still works in $N$. For a representative $P$, the predicate $hP$ agrees with $P$ on every point of $B$ and belongs to that same field, so $hP=P$. This applies in particular to all well-orderable $B$ over $M_*$ under failure of alternative 2.

Finally no true $p\in M_*$ can refine $Q_O(a,fa)$. If one did, $h$ would fix the predicate $F_p(a,-)$ as an entity, since its image would be $F_p(fa,-)$ and the two are identical. The selected point would be fixed and in the orbit of $a$, contrary to the shift formula above. The same holds for every edge of that orbit. Thus $M_*$ is an elementary substructure whose truths fail to refine all the truths of $N$. It cannot supply a well-orderable basis, since all its well-ordered fields stay fixed.

## 8. All internal translations act freely outside the fixed substructure

In §7 the single external automorphism extends to an action of the full group $\mathbb Z^N$ of internal integers by automorphisms $h_n$ of $N$ over $M$, with $h_1=h$. For each formula $\phi$ over $M$, the set of $i$ with $\phi(f^i a)$ is admitted in $N$. It is invariant under successor because $h$ fixes the formula parameters and each integer. Internal induction in both directions shows that it is empty or the whole integer field. Thus $f^n a$ realizes the same complete type as $a$ even for nonstandard $n$, and generates the same hull, since $n$ is old. This gives $h_n$. The group law follows on the generator, and hence everywhere.

For every $b=V(a)$ the whole list $h_n b=V(f^n a)$ is an admitted graph in $N$. This is a separate assertion at each parameter, and gives no graph of $h$ on a whole sort. The stabilizer of $b$ is either trivial or the full group. To prove this, suppose $h_m b=b$ for some $m>0$. The range of $h_i b$ for $0\le i<m$ is internally finite, by induction, so has a unique strongly finite presentation. The image of its extension under $h$ is the same field, since the endpoints agree. The presentation itself is therefore fixed by $h$. A fixed membership selector chooses an $h$-fixed member $h_j b$ of this field. Applying $h_{-j}$ and commutativity gives $hb=b$. Finally $hb=b$ implies $h_n b=b$ for every $n$, by internal induction on the admitted list or again by invariance under successor of the equality test against $b$. A negative period reduces to a positive one by inversion. Thus the common fixed substructure is exactly $M_*$ and the action on its complement is free.

In particular every true $p$ below $Q_O(a,fa)$ has an injective admitted list of translates. Even for an arbitrary true $p$ with no true refinement in $M_*$, the meet of its translates over any inhabited internally finite set of positions has the same property, since it refines a translate of $p$. If all translates of $p$ have a true lower bound, they **cannot** have an infimum among proposition entities. Such an infimum would be true and fixed by uniqueness and invariance of the range. Equivalently the complements are a countably indexed family of currently false events with a currently false upper bound and no supremum. If there is no true lower bound, the translates themselves are a countably indexed wide family.

## 9. Checks and remaining cases

[PathColor.lean](../lean/PathColor.lean) checks the degree bound, construction of maximal independent sets and three-coloring from profiles. [PathLabels.lean](../lean/PathLabels.lean) checks the partial bijections, the two profile restrictions and the obstruction on one partial bijection under the stated size, length and dependent choice assumptions. [ShiftMask.lean](../lean/ShiftMask.lean) checks the offset test under (1) and the equality of meets on moving an interval past equal endpoints. These files add 22 declarations passing both checks. The current integer arithmetic, removal of endpoints and cycles, reductions on sequence names and elementary extension arguments are mathematical.

This does not prove that a free uncolorable permutation is possible with C and RC. Nor has the hypothesis on individual class parts been removed. The case in which all well-orders fit partial transversals, and failures on subsets of well-orderable fields, remain independent problems for this argument.
