# Pressing down on the comparison of lengths

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

This note proves a normality property for the positions $\Omega$ of [no-long-order](no-long-order.md) and strengthens the elementary extension construction of [fixed-fields](fixed-fields.md). In particular one can obtain a **least new position** in a countable elementary extension preserving every old field bounded for $\Omega$. The proof needs finite histories as entities and uses the whole unboxed Relational Choice schema. It does not assume any uniform way of choosing a label for each position.

## 1. Background and types

Assume RC at the evaluation point, failure of TC for an equivalence on $\sigma$, and that every admitted well-orderable family of true propositions has a common true refinement. Take $H$ to be the field of codes on $\sigma$ from [no-long-order](no-long-order.md). Write $|x|$ for the position of a code. All inequalities of positions are by admitted initial embeddings. The proper initial part below $|x|$ is presented by the well-ordered field of $x$. Each position there is the length of a strict cut of $x$. Use the restriction **term** on $x$ and the cutting point. By [false-regions](false-regions.md) §§2–3 every actual well-order has a length represented in $H$. The union of the order types of any well-ordered display of positions has an upper bound, by a well-ordered sum of the displayed orders with extra points. Strictly increasing sequences have least upper bounds by taking least positions among bounds. Any nonempty definable collection of positions has a least one. See [no-long-order](no-long-order.md) §§1–2. These are all current results. As usual, a field $D$ of any type is bounded for $\Omega$ if every admitted partial single-valued map on $D$ into $H$ has a strict bound on the positions in its image. The same condition handles maps single-valued only up to position, by RC.

Use a fixed internal Peano system $\mathbb N$ with its current induction and order laws, available as in [reordering-and-cofinality](reordering-and-cofinality.md) §4. Equivalently one can use the finite initial part of the persistent tower of [well-order-tower](well-order-tower.md). That tower has a first member, unique successive members and no last member at the starting point. Take the intersection of subsets containing the first member and closed under taking the next. Ordinary induction gives an initial segment, with injective successor missing zero and with every nonzero member a successor. It is a subfield of an admitted well-order. By the recursion argument for ordinary graphs in [product-levels](product-levels.md) one can add indices and form tails. In particular the indices following $j$ are enumerated in order by $n\mapsto j+1+n$, with the ordinary initial-segment and interval identities by induction.

Use sequences of **codes**, retaining their identities as entities. For a sequence $x$ on the numbers, each initial history $x\upharpoonright n$ has a unique strongly finite presentation of its graph on numbers $<n$. Code an ordered pair of a number and a code by its equality predicate on a pair of arguments. By induction on $n$, start with the empty strongly finite predicate on pairs and adjoin the next pair by binary union with its singleton. Existence works for an arbitrary current single-valued sequence graph. Strong finiteness here is the formula of [finite-covers](finite-covers.md) §2. Two such finite predicates with the same extension are identical by persistence of membership, weak inextensibility and Intensionality. Thus an initial segment is presented by one **entity**, even if several predicates present the same infinite graph. The same applies to a finite sequence taken from any interval of indices and shifted to start at zero. Every suffix and every prefix of the finite graph is obtainable by an admitted graph of this fixed type. No uniqueness of infinite presentations is used. Indeed in any formulas involving infinite sequences, only the extension of a sequence graph is used.

The code sort, number sort, sorts of graphs, history predicate sort and rule sort in §2 can all be fixed once. The choice of $D$ or of a relation used to apply the result does not affect the history or rule type.

## 2. The test on increasing sequences

A rule $F$ assigns one code to each finite history, by an admitted graph. Values on nonhistories can be arbitrary. A play passing the rule is an admitted strictly increasing sequence of positions presented by codes $x_n$ such that
$$
                 |x_n|>|F(x\upharpoonright n)|\qquad(n\in\mathbb N).
$$
Write $C_F$ for the collection of positions that are least upper bounds of passing plays. This is shorthand for the admitted, position-invariant predicate on codes, since the existence of a play and the least upper bound condition are both expressible. Each term of a strictly increasing play is strictly below its upper bound. Every smaller position is strictly exceeded by some term, and deleting any initial segment of finite length gives the same least upper bound.

Each $C_F$ is nonempty. At any finite history choose a code above the required value and the previous last position, using RC on the code type. Iterate the resulting functional step on histories by ordinary recursion and extract the new entries. This gives an admitted play. Alternatively apply the current-history dependent choice of [false-regions](false-regions.md) §2 on $\mathbb N$, with a default on invalid histories. The output request is extensional in the earlier rows by uniqueness of the finite predicate. Take the least upper bound as in §1. The same construction with a constant extra bound shows that $C_F$ is cofinal.

Call a field of codes **positive** here if the lengths of its members meet every $C_F$. It need not contain all codes of any given length. We use this explicit test without identifying it with any other notion of stationarity. The whole code field is positive. A field with bounded lengths is not positive, by a constant rule. The following two properties will be needed.

* If an admitted family of nonpositive fields is indexed by a field bounded for $\Omega$, then its union is nonpositive.
* If a positive field $A$ has an admitted regressive assignment of positions, then some one position is assigned on a positive subfield. Regressive means strictly below the position of the input.

For the first, choose a witnessing rule $F_i$ for each index $i$ by RC on rules. At each finite history $h$, the positions of the outputs $F_i(h)$ have a strict bound by the hypothesis on the index field. Choose one bounding code, again by RC, to define $G(h)$. Every play passing $G$ passes each $F_i$. Hence $C_G$ avoids the union. In particular finite partitions of positive fields have a positive cell. Positivity here is upward closed.

## 3. Pressing down

Write $f(x)<|x|$ for the regressive position. Suppose no fibre is positive. For each code $z$ choose by RC a rule $F_z$ for which $C_{F_z}$ misses the positions of all $x\in A$ with $f(x)=|z|$. This is a graph on **codes**. We impose no agreement between $F_z$ and $F_{z'}$ for equal positions.

For a finite history $h$ of length $n$, consider the following collection of positions:
$$
 \left| F_{\,h_j\!\upharpoonright i}
       \big(h[j+1,n)\big)\right|
 \qquad(j<n,\quad i\text{ a point of the field of the order }h_j).
 \tag{1}
$$
The subscript is the particular code for the strict cut at $i$. The argument is the suffix beginning just after $j$, with its indices reset to start at zero. The indexing field of (1) is well-orderable by the sum order. The dependence of the codes and the finite suffixes on the data is single-valued in entity identity. Choose a strict bound for (1) at each $h$ by RC, obtaining one rule $G$. The empty collection creates no constraint.

By positivity there are a play $x$ passing $G$ and $a\in A$ with
$$
                          |a|=\sup_n |x_n|.
$$
Take $j$ such that $|x_j|>f(a)$. Use the point $i$ of the displayed order $x_j$ whose strict cut has length $f(a)$. Fix the code $z=x_j\upharpoonright i$. The tail starting at $j+1$ passes $F_z$. In fact at stage $n=j+1+m$ the history on this tail of length $m$ is **identical** to the argument of (1) on $x\upharpoonright n$ for our particular $j,i$. In each such application the same code $x_j$ occurs and therefore the subscript is exactly $z$. The play bound implies the required strict inequality. The tail has the same supremum $|a|$, contradicting the choice of $F_z$. This proves the second property.

There are two places where identity matters. The table of rules may distinguish equivalent codes, which is why (1) remembers the point cutting an earlier **displayed order**. And the argument of a rule is an intension for a finite history, so the equality of the two finite histories in the tail calculation needs the strong finiteness calculation. A rule on arbitrary coextensive presentations without that restriction need not pass this argument.

One can equally index prospective generators by an arbitrary field $D$ with a map $\rho$ into positions. Call $A\subseteq D$ positive if $\rho[A]$ meets every $C_F$. Both proofs work unchanged, using $f(a)<\rho(a)$ in §3. All plays, even then, are on the original sort $H$.

## 4. A least new position

Work now in a countable model $M$ with its first-order language on the fibre. Suppose $A\subseteq D$ over $M$ is positive for $\rho$ as above. Then in a countable extension $N=M(a)$ one can require all of the following.

1. $a\in A$, and $\lambda=\rho(a)$ is strictly above every position represented in $M$.
2. **Every position strictly below $\lambda$ in $N$ has a representative in $M$.**
3. Every old field bounded for $\Omega$ keeps precisely its old members. In particular every old well-orderable field stays fixed.
4. $\lambda$ is the least upper bound of a strictly increasing internal $\mathbb N$-sequence of positions in $N$.

Use [fixed-fields](fixed-fields.md) §2 with the present positivity notion. Always narrow to a positive definable field. Decide all unary tests over $M$. Pass above each old length, using nonpositivity of bounded sets of positions. For each old bounded index field and each definable function into its ambient sort, either put the output outside the field or fix its value to one old member. The first property of §2 permits this. For each definable function into codes, decide whether it supplies a code of length below the generator's position. On the positive case apply §3, fixing the **length** of that output to an old position, with no demand that this particular code be old. One can additionally restrict to the lengths in $C_F$ for any given rule $F$ in $M$, since its complement is nonpositive. Include even all the old rules in this countable construction. This gives 4.

The requirements are countable externally. Finite satisfiability and the elementary diagram give a realization. Use the hull under definable Skolem functions, available by the membership selectors from $M$. All positions in the hull have presentations obtained by some function over $M$ on the generator, proving 2. These are applications of compactness to the ordinary first-order term language. We use no internal ultrafilter axiom and make no assertion that the resulting hull is closed under taking arbitrary external sequences.

A useful check on 4 is that it does not give a sequence in $M$. Since the number field stays fixed, each index of the new sequence is old, and each of its values as a position is old by 2. Their collection is cofinal in the old comparison. By §1 no such admitted sequence existed in $M$. Coextensiveness with some single old sequence is therefore impossible. The particular representing codes need not be old either.

Inside $N$ choose any presentation of $\lambda$. Every point of its field corresponds to one old position, in order. For any bounded field over $M$ the extension of each old partial graph on it with unique outputs is unchanged, using elementarity on the old inputs. More generally every map of positions into positions definable over $M$ maps the part below $\lambda$ into itself. Indeed evaluate it on an old code of each such position and use invariance of its output position. This last assertion can fail for a map on **codes** which depends on their intensions.

## 5. What is definable from the first new position

Continue with $M\prec N$ and $\lambda$ from §4. Treat $\lambda$ as a position, i.e. allow the class as a parameter in the individual variables by a predicate for membership, or use some label with the requirement that the definition be invariant over all labels of that position. Every entity of any original type **uniquely definable over $M,\lambda$** in this sense belongs to $M$.

Indeed for a formula using a representative variable one can require it to have the same unique output over every label of the same position. This gives a partial assignment on positions over $M$. The field of possible outputs of this assignment is well-orderable in $M$. Order by the first position producing each output, using least positions and uniform definability of this test. Distinct outputs have distinct first positions. No position needs to be chosen as a particular label. The field is fixed in $N$ by §4, so the specified output is old. The same argument applies to any finite tuple of position parameters, using lexicographic least realizations (successive minimization for each coordinate). It applies to an externally finite invariant set of outputs too. Its unique strongly finite predicate is definable from the parameters, hence old, and its field cannot have acquired members. If the finite size only holds in $N$ in the sense of strong finiteness, the same conclusion holds using uniqueness of the strongly finite coextension and elementarity.

In particular in $N$ the class of labels of $\lambda$ is definable with the position parameter but has no predicate **uniquely specified as an entity** over $M,\lambda$ with that extension. If there were one, it would be in $M$, have an instance there by elementarity, and thereby give a representative of $\lambda$ in $M$. This is a special case of a general principle: an $M,\lambda$-definable nonempty set disjoint from $M$ cannot have a name of this kind. Nor can it be a subset of a field well-ordered by an $M,\lambda$-invariant definition at this position, since its first member in that order would then be uniquely specified.

In the case $D=H,\rho(x)=|x|$, write $a$ for the generating code. There is a further extension containing arbitrarily many copies $M(a_i)$ of $N$ over $M$, with all the $a_i$ naming this same position, and pairwise intersections of the singleton hulls **exactly** $M$. One may take a rational sequence of order indiscernibles over $M$ with these properties. To verify this, in a sufficiently saturated homogeneous extension every nonold output of a term or Skolem operation on the given $a$ has infinite orbit under automorphisms fixing $M,\lambda$. A finite orbit would give an externally finite definable set over these parameters by the finite-type argument in [tight-shifts](tight-shifts.md). For each term with a nonold output on $a$, require it on any one generator to differ from each specified term on any other generator. Require also the singleton type of $a$ on each generator. A finite part is realized by taking conjugates successively, avoiding the finitely many previous outputs for all the listed nonold values by the group avoidance lemma of [tight-shifts](tight-shifts.md). One may first realize an infinite sequence with the singleton constraints and pairwise inequalities by compactness and then use Ramsey and compactness to make it indiscernible. The inequalities are universal on distinct generator indices. The Skolem hull test gives the intersection assertion.

The singleton hulls have $\lambda$ as their least new position and the desired preservation. In the *joint* hull there may be additional positions below $\lambda$ or new members of old bounded fields. Also no conclusion about intersections of hulls of two arbitrary disjoint **blocks** follows from this particular argument. The claim about singleton intersections uses that all the nonold outputs on a single generator were identified in advance.
