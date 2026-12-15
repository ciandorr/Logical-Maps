# A shift confined to a false interval

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

Work in C with all unboxed RC instances. Use the notation of [shift-truths](shift-truths.md) and [parity-joins](parity-joins.md). Throughout this note a proper coloring of a shift on sequences gives equal colors to any two graphs presenting the same current sequence. In particular it does not merely color the graph entities by treating representations independently.

## 1. A local obstruction

Suppose there is a loop-free partial bijection on some type with no proper three-coloring. Suppose also that some admitted well-orderable field $B$ of truths is wide, i.e. has no common true lower bound under necessary implication. For **each** true $g$ there is a currently false $c\le g$ such that all of the following hold for the Boolean interval $[0,c]$ of **propositions**.

1. The unit shift on injective two-sided sequences in the interval has no proper three-coloring, even allowing colors by the subsets of any one well-orderable field.
2. Equivalence on graph names of those sequences up to integer translation has no transversal.
3. No choice from countably infinite subsets of the interval respects current agreement on the names of the subsets. In particular there is no transversal for agreement on those names.
4. No table of tests indexed by a well-orderable field separates the elements of this interval. In particular the interval is not well-orderable.

The last item follows directly from the first since the tests on the zeroth entry would give a coloring. The first three are failures on descriptions or selections involving propositions. They do not by themselves imply failure of TC for an equivalence *on the proposition entities*.

The hypothesis on $B$ can be weakened for a given $g$. It suffices that $B$ be well-orderable, consist of truths and satisfy
$$
     \forall v\ (v\to\exists b\in B\quad g\land\Diamond v\not\le b).
     \tag{1}
$$
Indeed $g\land\Diamond v$ is true whenever $v$ is true. The conclusion can then use either $c=g\land\neg b$ for a $b\in B$, or $c=g\land\neg\Diamond q$ for some true $q$. Thus when $B$ consists of possible propositions of the form $\Diamond p$, the false interval can always be supported on a condition persistent between $g$-points.

## 2. The two projections

Use the automorphism presentation $M\prec M_*\prec N$ of [shift-truths](shift-truths.md) §§7–8, from the free uncolorable permutation obtained there. Start with countable $M$ containing $g,B$, their asserted data and the permutation, reducing by elementary substructure if needed. Let $a$ be the generator and $h_i$ the action of the internal integers, with unit $h$. Its fixed field $M_*$ is elementary. Every member of $B$ in $N$ is fixed, since its well-order is fixed. A well-order with parameters in $M_*$ also has all its members fixed. The $h_i$ fix the integers individually, their orbit list at each single entity is an admitted graph in $N$, and that list is injective unless the entity is fixed.

There is a true $x\le g$ with $hx\ne x$. Take $g\land Q_O(a,fa)$ from the orbit equivalence of the permutation $f$. A fixed such truth would make the selected member of the $x$-fragment of the orbit fixed, contradicting the action of $h$ on the orbit. Here and below the use of the selector is at the evaluation point.

For $x,y\le g$, $x\ne y$, put
$$
    d(x,y)=g\land\neg(x\leftrightarrow y),\qquad
    z_b(x,y)=g\land\Diamond d(x,y)\land\neg b .
$$
The distinction implies $\Diamond d(x,y)$ by Intensionality on propositions. Use (1) on $v=g\land\Diamond d(x,y)$ and axiom 4. There is $b\in B$ with $\Diamond z_b(x,y)$.

Apply this with $y=hx$. If $z=z_b(x,hx)$ moves under $h$, the interval below the fixed false $g\land\neg b$ contains a moving element. If $z$ is fixed, $\Diamond z$ is a fixed truth. By failure of Vicinity in $M_*$, choose a **fixed** true $q$ with
$$
                       \Diamond(\Diamond z\land\neg\Diamond q).
$$
Vicinity would give TC with the selector instances, and failure for $O$ already holds in $M$. The displayed formula transfers from $M_*$ to $N$.

Now put $c=g\land\neg\Diamond q$. We have
$$
                        c\land x\ne c\land hx .
$$
Otherwise $d(x,hx)\le\Diamond q$. By 4 this gives $\Diamond d(x,hx)\le\Diamond q$. Since $z\le\Diamond d(x,hx)$, applying 4 again gives $\Diamond z\le\Diamond q$, contradicting the display. Thus $c\land x$ moves under $h$. This second argument needs only $z\le\Diamond d(x,hx)$ and the diamond display, independently of the origin of $z$.

In either case $c$ itself is fixed. This is why a single interval works. An interval obtained just by bounding the individual entries could change with the starting point. [LocalShift.lean](../lean/LocalShift.lean) verifies the modal calculations, including a uniform form of the second step for every pair with the same projected $z$.

## 3. Descent to the original model

Take the moving element $w\le c$ given by §2, and $w_i=h_i w$. It is an injective two-sided list in $N$ in the sense of current graph existence, since $c$ is fixed. At a name of the sequence the action of $h$ gives a name of its shift. If $M_*$ asserted existence of a proper coloring as in §1, choose it in $M_*$. It still works in $N$ by elementarity. A color given by a subset of a fixed well-orderable field is unchanged in extension by $h$ because the field is pointwise fixed. This contradicts properness, using invariance under changing the name. Three colors are a special case.

For a transversal chosen in $M_*$ the unique selected graph in this translation class would be fixed as an entity. Such a graph must have fixed output at zero. No element of the sequence is fixed. For an extensional choice on names of countably infinite subsets use the range of the sequence in $N$. Its shift preserves that range in extension. A choice over $M_*$ would give a fixed member, again impossible. A transversal on the subset names would yield such a choice by applying a selector to the chosen predicate entity.

These arguments show that in $M_*$ the **same** $c$ has all the stated failures. They can be asserted at any specified finite list of types for the well-orderable test fields. For transfer to $M$ it suffices to impose the first assertion just for three colors with the other finite assertions. Indeed if a table of tests separates the interval, reading the tests at entry zero gives a coloring by subsets. The ordinary degree-two reduction to three colors works directly on current sequences modulo presentation. Details are given in §4. Equivalently one can include the nonexistence of a coloring at each desired fixed type in the finite conclusion, using compactness for a simultaneous choice of a parameter. No such compactness is needed with the reduction in §4.

## 4. Colors on sequences

Write $s\sim t$ when two names agree as sequences. A shift name exists by existential abstraction over the addition graph on the integer indices. This only specifies it up to $\sim$, which is sufficient. Assume a test table on a well-ordered field $I$ is invariant on names up to $\sim$ and distinguishes each sequence in the domain from its shift. Compare a sequence with its forward shift. Give it the label consisting of the first index of disagreement and the bit of the sequence at that index. This assignment is definable on graph names and unchanged by $\sim$. Two adjacent sequences have different labels since a common label would contradict the bit test between them.

Run the deterministic construction of [PathColor.lean](../lean/PathColor.lean) on the names using adjacency given by the shift in either direction, allowing arbitrary names of both endpoints. At each label take all points of that label with no previously taken neighbor. This uses CurrentRec.solve on the well-order of labels with rows on names. The test is unchanged by replacing a name by an equivalent one, since labels and neighbor fields in extension are unchanged. This gives an independent union of $\sim$-classes, and every remaining point has a neighbor in it. Repeat on the remaining field. Two adjacent points left after both steps would give one of them neighbors in three different $\sim$-classes, though it has only two neighbors modulo $\sim$. Thus three colors suffice. No choice on sequence classes occurs here.

This proves in the original model all the consequences in §1 with $c$ satisfying the three-color assertion and the two other fixed failures. In particular a well-order on $[0,c]$ itself would give the equality tests with that index field.

## 5. Consequences for positive fields

For an arbitrary equivalence $E$ on $\sigma$, suppose $T$ is positive in the sense of [profile-cells](profile-cells.md) and each class part $T\cap[x]_E$ is well-orderable. If a well-order $A$ is too long to inject into $T$ with pairwise inequivalent values, a well-ordered wide family of truths exists. Otherwise the proof of [false-regions](false-regions.md) §§2–3 applies with the partial transversal initially empty and the request restricted to $T$. Whenever a partial transversal is given, positivity leaves a fresh class meeting $T$. This request therefore supplies the forbidden injection by modal accessibility and choice.

It follows from [shift-truths](shift-truths.md) that in this length case either $\mathrm{Reps}(D)$ fails for a well-orderable $D$, or **for every true $g$ there is a false $c\le g$ with all the failures in §1**. In particular well-ordered separating tests on each of the false intervals suffice to eliminate the permutation case. There need not be one common type or uniform graph for these tests, since a single $c$ with no such tests is produced. There is no premise here on all the predicates supported in a false region.

If there is no well-orderable wide family, the original shift argument still applies under every true $g$, with no guarantee of a fixed false interval. Independently in this case [event-order](event-order.md) supplies, below a false $c\le g$ that may vary with the length, a chain of possible events of every specified well-order length. In particular in **both** cases of the wide-family question, an uncolorable permutation forces some infinite Boolean interval below a false $c\le g$ for every true $g$. In either case there is also an admitted countably infinite disjoint list there. In an infinite Boolean interval start with the full interval and at each step retain a proper infinite subinterval with the same zero, recording the nonzero difference. Such a split always exists by splitting the top into two nonzero pieces, since a product of two finite intervals is finite. Choose the continuing piece using the membership selector at $t$ and iterate. This excludes using only a finite-cofinite Boolean algebra with the cofinite ultrafilter for the uncolorable permutation case.

## 6. Verification boundary

Five declarations in [LocalShift.lean](../lean/LocalShift.lean) pass the two repository checks. The elementary extension, the action of the internal integers, descent and the coloring and length arguments are mathematical proofs, using the results cited above. The transfer is conditional. Neither the existence nor the impossibility of the uncolorable permutation follows from it.
