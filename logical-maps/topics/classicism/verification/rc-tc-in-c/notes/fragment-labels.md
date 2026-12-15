# Labels on small classes

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

Use the unboxed RC schema in C. A field of labels $J$ can be at any type $\iota$. Initially it need not be well-orderable. Let $E$ be an actual equivalence at type $\sigma$ and $T$ a field at that type. Use the notation and convention of [perfect-types](perfect-types.md) for $Q$, the fragments $F_p$ and positivity. In particular, covered means that an admitted partial transversal meets every class touching $T$.

## 1. A coloring condition at the label type

Let $B$ be a field of truths. Write $p\le q$ for necessary implication. Consider admitted graphs of functions $f:B\to J$. Off-domain behavior does not matter in the following tests. Say that $f,g$ agree cofinally if
$$
      \forall u\,\big(u\to\exists p\in B\,
                      (p\le u\land f(p)=g(p))\big).
$$
Negation means there is a true $u$ below which the functions always differ, which we call eventual difference. When $B$ is a basis these are complementary tests even on representatives of the same function in extension, with agreement automatic there.

Consider the condition

* There is an admitted cover of the graph names by fields indexed by some well-ordered field such that any two names in a single field agree cofinally.

The cover may overlap and the fields need not be invariant under coextension. This is equivalent to a proper coloring of the graph of eventual difference on names by a well-ordered set, by taking first occurrences. Here is one sufficient condition for a basis $B$. All admitted functions on $B$ with values in $J$ have a list, up to current agreement on $B$, by a well-ordered field. Use as each field in the cover all representatives agreeing with the listed function. The hypothesis here requires actual labels for the list. A well-order on a quotient by itself is not used as a list.

**Theorem.** Suppose that for every $x\in T$ and every $p\in B$ the field
$$
                     U_{p,x}=\{y\in T:F_p(x,y)\}
$$
admits an injection into $J$. The coloring condition implies that $T$ is covered. In particular if each individual $E$-class injects into $J$ and the coloring condition holds then $E$ has a transversal. Only a separate injection for each class is hypothesized, with no single graph chosen on the quotient.

## 2. Proof

Write $U_{p,x}$ as the predicate entity given by the displayed formula. For $F_p(x,y)$ these two requests for $x,y$ are identical, since the fragments are equal as entities by Protected.exchange and $T$ is the same parameter. This holds without assuming that $E$ remains an equivalence elsewhere.

At type $\sigma\iota t$ take a membership selector. Give it the predicate of graphs assigning each member of $U_{p,x}$ one value in $J$, with no two members assigned the same value. Values outside the input field are irrelevant. For clarity one can forbid assignments of a second value outside $J$ at each argument of the field. This predicate is obtained by a fixed term from $J,U_{p,x}$. Therefore $F_p(x,y)$ implies that the **same injection graph** is selected for $x,y$ in $T$. Let $c_x(p)$ be its value at $x$. This defines an admitted family of function graphs by existential quantification of the selected injection. No function type returning individuals is used.

We have the exact implication
$$
             x,y\in T,\quad F_p(x,y),\quad c_x(p)=c_y(p)
                       \quad\Longrightarrow\quad x=y
  \qquad(p\in B).
 \tag{1}
$$
For $x\ne y$ in $T$ with $E(x,y)$ take $u=Q(x,y)$, a truth. Every $p\in B$ below $u$ satisfies $F_p(x,y)$. Thus $c_x,c_y$ are eventually different.

Pull back the cover from §1 along $x\mapsto c_x$, using the particular names given by abstraction. Each field obtained inside $T$ is $E$-single by (1), so covered. Combine by CoverLift.combine using RC at $\sigma t$. One can equivalently keep the unique member at the first index hitting each class. Ordinary well-ordered leastness suffices. In the last assertion of the theorem take the whole sort for $T$, using $U_{p,x}\subseteq [x]_E$ by truth of $p$ and T. The construction never necessitates an instance of choice.

## 3. Consequences

Whenever $T$ is positive with the local size bound of §1, its label graphs are an admitted family on which the graph of eventual difference has no coloring by **any** admitted well-order, even if the coloring can use the full names or extra parameters. The same conclusion holds if one restricts the family of graphs to the images of an arbitrary positive subfield of $T$. For a well-ordered family of alternative local bounds one can also partition the domain and apply the theorem piecewise. More precisely if $T$ is covered by such an indexed family of subfields, each satisfying the conclusion of §1, then CoverLift.combine applies.

For example suppose there is a descending coinitial sequence of truths indexed by the internal natural numbers and all the $E$-classes inject separately into that number field. Allow a sequence with repetitions. Use the index $n$ to read $c_x$ at the $n$th condition. This gives functions from numbers to numbers, and distinct equivalent arguments eventually have distinct entries at **every** sufficiently large index. A coloring of the eventual difference graph on such functions by any admitted well-order suffices to get TC for $E$, by the same proof. In particular a well-ordered list of the admitted subsets of the numbers in current extension suffices, using an admitted pairing of natural numbers to code a function graph. For example one can use the usual triangular enumeration on a Peano system with the ordinary current recursion and induction laws. This conditional result uses no assumption of standardness for the natural numbers. If instead each $F_p$-piece in the hypothesis injects into a fixed finite set of $k$ labels then each $E$-class within $T$ already has at most $k$ members for a basis, by refining all pairs of any $k+1$ members at once.

There is a useful equivalent description of the size premise when $B$ is a well-ordered basis and $J$ is well-ordered, allowing an enlargement of the bound. Each $E$-class in $T$ injects into $B\times J$. Indeed for a fixed member $a$ use the first $p$ with $F_p(a,x)$ for each $x$ of the class, and $c_x(p)$ as the second label. This is injective by (1). Conversely a uniform bound for the individual classes is always a bound for the pieces. Even in the forward argument there is no uniform selection of $a$.

## 4. Reading a binary tree by a single list of old tests

Use now a countable model $M$, a positive $T$, a well-ordered basis $B$ and a well-ordered $J$ as in §1. Work externally with a fixed choice of the graphs $c_x$ of §2. The following strengthens [perfect-types](perfect-types.md).

One can choose there a continuous Cantor family of types $u_z$, a descending coinitial list $p_n\in B$ and distinct labels $j_s\in J$ at each fixed level $n$ for $s\in 2^n$, so that
$$
                 u_z\models c_x(p_n)=j_{z|n}.
 \tag{2}
$$
All the conclusions on eventual equality, avoidance and elementary hulls there are retained. The list and the finite decoding tables are external. One can arrange this simultaneously for any countable external list of admitted assignments of functions, on the same $B$ with possibly different well-ordered label fields, satisfying (1). The assertion for assignment number $k$ then holds at every level $n\ge k$ with its own finite decoding table. One can also interleave countably many lists of labels indexed by different well-ordered bases by making the refinements successively.

To see this, at level $n$ take the old guard $q_n$ with the synchronization property (1) of [perfect-types](perfect-types.md). Choose $p_n\in B$ refining $q_n$ and the preceding $p_{n-1}$, using their conjunction and omitting the latter requirement at zero. For each $a\in D_n$ the points $f_s(a)$ are in one $F_{p_n}$-class by synchronization, and distinct by disjoint ranges. So their labels at $p_n$ are pairwise distinct. For each $s$ and each of the finitely many assignments being handled shrink $D_n$ so the label is constant. This is exactly the well-ordered cover property on the pullback of the label graph. Subsequent shrinkings and compositions keep that decision for all descendants. Perform the other requirements of the construction as before. This proves (2), with coinitiality inherited from the $q_n$. No selection of functions or of witnesses varying by type has been added to the language.

This works on **every** positive subfield of $T$. In the elementary hull for $z$ all of $B,J$ stay fixed, so $c_x$ of a realization is an actual graph between the old sets. For the particular labels of §2 it cannot be the same current function as any name in $M$. In fact the old field of arguments $x\in T$ giving that function would be $E$-single by (1) and coinitiality, and its classes are avoided. Thus there are continuum many different new functions in the respective hulls. Even a subsequence of the tests with unbounded indices suffices to recover the branch, so the codes of distinct branches disagree eventually on this external list, irrespective of their eventual equality as binary sequences.

## 5. A further restriction on joint realizations

Under the same assumptions, for each $a\in T$ the members of its $E$-class within $T$ admit a uniform enumeration by $B\times J$ relative to the parameter $a$, by the first-occurrence rule of §3. If $a$ lies in any elementary extension fixing $B,J$ then **every** $b$ in the extension in the same class within $T$ belongs to $M(a)$. Each is uniquely determined over $a$ by the two old labels. In particular two such arguments generate the same hull and this class cannot grow in any further extension fixing the two fields.

For any finite number of rows with entries in $T$, a tuple of replacements in the same respective classes belongs to the hull of the tuple in such an extension. Moreover a finite conjunction of old conditions witnesses fragment agreement in all rows, since the basis stayed fixed. The same assertion about a common condition holds for two **admitted** graphs on an old field $I$ that stays fixed, provided they are everywhere functional and pointwise $E$-equivalent there, using the formula that says just this for the two graphs. It concerns the rows as given by the graphs at each future evaluation. It does not ensure a single condition pins the original individual values of all rows.

For an infinite external tuple, the coordinatewise definability statement persists. The listing of the particular pairs of old labels for all the replacements is not supplied by this argument as an admitted graph in the smaller hull. In general a sequence of individually definable objects need not be definable. If a listing is available in that hull one does get the replacement graph **in extension** by rowwise decoding. The possible different graph names and the need for an admitted listing both matter.

## 6. Checks

[FragmentLabels.lean](../lean/FragmentLabels.lean) proves nine theorems with both repository checks. These include the local bound, the identical-injection argument, the cofinal agreement test, the covering and transversal statements and the sufficient condition using a list of functions. The tree, size and elementary extension arguments are mathematical. The coloring hypothesis has not been derived from RC, and large classes need not satisfy the specified bound.
