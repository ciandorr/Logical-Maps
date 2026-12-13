# Characterizing transversal choice by a single automorphism

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

Work in the ordinary many-sorted first-order presentation of C with the operations of its terms and the predicate of current truth on propositions. Put $E$ an actual equivalence on a type $Y$ in a countable model $M$ of C with all the unboxed membership selectors. The parameters and chosen selectors of $M$ will be fixed pointwise. The proof is model-theoretic. Automorphisms preserve actual truth as well as all term operations. They are not the accessibility arrows.

## 1. The criterion

The following are equivalent.

1. There is no admitted transversal for $E$ in $M$.
2. In some countable elementary extension over $M$ a single automorphism fixes $M$ pointwise and preserves an $E$-class setwise while moving **every member of that class**.
3. In some countable elementary extension over $M$ there is a sequence $(a_i)_{i\in\mathbb Q}$ of distinct order indiscernibles over $M$, all in one $E$-class $C$. The extension is the elementary Skolem hull of this sequence over $M$. For any disjoint separated finite index blocks $I<J$, the two hulls $M(a_i:i\in I)$ and $M(a_j:j\in J)$ have no common member of $C$. Every increasing bijection of the indices without fixed points induces an automorphism moving every member of $C$.

The result applies also to a failed restriction by extending the equivalence with singletons outside the designated field. The class in 2 or 3 automatically lies inside that field.

For $2\Rightarrow1$ a transversal in $M$ would remain one in the extension by elementarity and have its unique representative in the invariant class fixed by the automorphism. For $3\Rightarrow 2$ one can use $i\mapsto i+1$. The substantive assertion is $1\Rightarrow3$. It is essential that the extension contain no additional elements of the class fixed by the shift, including outputs of functions of several parameters. A sequence of distinct equivalent indiscernibles by itself would not give this conclusion.

## 2. Obtaining a class with infinite point orbits

Each formula $\phi(z,x)$ over $M$, with $z,x$ ranging over $Y$, and each positive standard integer $n$ give an invariant domain of classes as follows. At $x$ form
$$
                         D_x(z)=E(x,z)\land\phi(z,x).
$$
Require that all $D_y$ for $E(x,y)$ have the same current extension as $D_x$ and that this extension have between one and $n$ members. These are first-order tests. Their domain is a union of classes. It has an admitted partial transversal. Indeed form the unique strongly finite coextension of $D_x$ and choose a member by the fixed selector at $Y$. Existence here needs only the finite disjunction of equality predicates, and uniqueness follows from [FinPower.lean](../lean/FinPower.lean) by weak inextensibility. The finite coextension is specified by an actual graph, so the resulting choice is invariant on the domain. Finite unions of such domains still have partial transversals, by taking the first applicable one.

Let $A$ be the imaginary for a new class avoiding all these domains. Formally use a constant $a$ in the original sort and impose the negation of every displayed domain test at $a$ alongside the elementary diagram. Every finite part is satisfiable by failure of TC, so this is realized in a countable elementary extension. Write $A=[a]_E$. There is **no nonempty externally finite subset of this class definable over $M,A$**, also in further elementary extensions. Indeed a parameter for the imaginary only permits tests on its class. In the original language they have a formula $\phi(z,x)$ over $M$ invariant in extension on the class of $a$. One can equivalently work with a predicate symbol interpreted as $E(a,-)$, substituting $E(x,-)$ for it in each formula. Taking $n$ equal to the size contradicts the imposed conditions. Singletons with parameter from $M$ show in particular that the class misses $M$.

We may arrange a common elementary extension $L$ in which the group $G$ of automorphisms fixing $M$ and preserving $A$ has infinite orbit at each member of $A$. Here are details avoiding a saturation assumption on a countable model. In the language naming $M$ and the class predicate, the type of each member over the named data has infinitely many distinct realizations in further extensions by compactness. Otherwise some finite conjunction of its formulas would define a nonempty finite subset of the class. For any required number of images take those realizations and the partial elementary maps giving the images. Extend each map to an automorphism in a further countable elementary extension by back and forth. For one step take the type of the new argument over the domain, transported by the partial elementary map. Finite satisfiability follows by elementarity. Realize it in a further countable extension and enlarge the map. Use inverse maps for the reverse requirements. Existing partial maps are still elementary for the underlying language. Dovetail all the requests for further images of every member as well as the domain and range requirements for each of the countably many maps. In the union they are total automorphisms preserving the class and fixing $M$, and every member has infinitely many images. The class predicate is always the original $E(a,-)$ with quantification in the current model. One can carry $a$ as a parameter of the elementary diagram for extensions without fixing it in the partial maps.

Fix the membership selectors in $M$. As in [fixed-fields](fixed-fields.md) §2 all first-order Skolem functions can be given by definable graphs over those parameters, including a default in the absence of a witness. They are therefore equivariant under $G$. The hull below uses just these, the term operations and constants of $M$. The extra automorphisms just constructed will not be included in the Skolem language.

## 3. Finite separation of blocks

We first give the underlying group argument. For finite $D,F\subseteq A$ a $g\in G$ exists with $gD$ disjoint from $F$. For a proof take the closed convex hull in $\ell^2(A)$ of the indicator vectors of $gD$. It has a unique minimum-norm point. Indeed the parallelogram identity makes a sequence of norms tending to the infimum Cauchy in the vectors, and the same identity gives uniqueness. Thus the point is invariant, hence zero since all the orbits are infinite. If every translate met $F$, its inner product with the indicator of $F$ would be at least one, also on the closed convex hull, impossible. Iteration gives arbitrarily many pairwise disjoint translates of any one finite set.

Take finitely many $M$-definable functions of finite tuples of elements of $A$, each with values in $A$. A term which may give values outside $A$ is handled by giving the first argument as default in that case, using the class predicate. This convention is only for the group argument. The resulting functions are $G$-equivariant. Include the identity. For each ordinary finite $m$ we can arrange $a_1,\ldots,a_m$ in $A$ such that **all** the following inequalities hold for the given functions:
$$
         f(a_{i_1},\ldots,a_{i_k})\ne g(a_{j_1},\ldots,a_{j_l}),
          \qquad i_1<\cdots<i_k<j_1<\cdots<j_l.                     \tag{1}
$$
Repetitions of variables, unused variables and permutations within either block may be included in the formulas for the functions in advance. Nullary functions with values in the class are unnecessary since it misses $M$.

To prove this fix $u\in A$ and plan to use $a_i=h_1\cdots h_i u$ for group elements $h_i$, composing on the left. Let $b$ be greater than the number of inequalities in (1). Choose finite lists of $b$ possible transformations for each position, from right to left. At position $j$ the later lists have been fixed. For all right blocks beginning at $j$ and all allowed choices of the later transformations, take the finite set of possible values
$$
        g(u,h_{j+1}\cdots h_{j_2}u,\ldots,h_{j+1}\cdots h_{j_l}u).
$$
Choose the $b$ transformations at $j$ so that their translates of this set are pairwise disjoint. If it is empty use any list of length $b$. Now vary the choices independently through these finite lists. For each inequality, after fixing all choices except the one at $j=j_1$, the left side is fixed. The right side is $h_1\cdots h_{j-1}h_j$ applied to the corresponding value in the displayed set, by equivariance. At most one choice can give equality. Thus the fraction of assignments violating any one inequality is at most $1/b$. The union bound leaves a simultaneous solution.

Crucially there is a separate variable at the start of the right block. A construction merely taking the successive images of a tuple and asking them to have disjoint supports would not control functions of mixed tuples.


## 4. Indiscernibles and arbitrary supports

Impose a sequence of constants indexed by $\mathbb Q$, order indiscernible over $M$ in the Skolemized language, pairwise distinct and $E$-equivalent. For every pair of terms on separated finite index blocks require (1) if both values lie in their common class. These requirements use ordinary tests with an indiscernible in place of the class parameter. With the elementary diagram of $M$ they are finitely satisfiable. Take the finite list of term functions required, normalized as in §3. Use (1) for a sufficiently long finite sequence. Thin it by the ordinary finite Ramsey theorem for each of the finitely many formulas and tuple lengths in the fragment. The separation property survives passage to a subsequence. This gives the finite fragment.

By compactness and passage to the Skolem hull obtain an elementary extension $N$ generated by the sequence. By indiscernibility each increasing bijection of the rational indices acts as an automorphism, and each increasing injection gives an elementary embedding. Write $C$ for the common $E$-class in $N$. Every entity $b$ of $N$ has a finite support, meaning a finite set of indices whose pointwise stabilizer fixes $b$ under this action. One such set consists of the indices of any expression for $b$ over $M$.

Here is a direct proof of the least support fact. For a finite support $S$ and $i\in S$, if another finite support $T$ omits $i$, vary $i$ a little in the open interval about it avoiding $(S\setminus\{i\})\cup T$. A change fixing the latter set fixes $b$. The group fixing $S$ acts transitively on positions in the gap immediately to the right of $i$ up to the next member of $S$, and likewise on the left. Conjugating the small changes by this group gives changes sending $i$ to any position in the gap of $S\setminus\{i\}$ and fixing $b$. Any other change fixing $S\setminus\{i\}$ with the same image of $i$ differs by an element fixing $S$. Thus $S\setminus\{i\}$ supports $b$. This proves closure under pairwise intersection and existence of a least finite support $\operatorname{supp}(b)$. It transforms by the action, and an automorphism induced by an increasing bijection fixes $b$ iff it fixes this least support pointwise. For the forward direction it must preserve that finite set, so fix its elements in order.

No $b$ in $C$ has empty support. Otherwise any increasing bijection moving an expression for $b$ strictly to the right of its indices gives a disjoint separated expression with the same value, contrary to (1). The same argument handles an expression with no indices by $C\cap M=\varnothing$, which can be required explicitly in the scheme, or follows by using a constant term with an unused argument on each side of (1). Thus every fixed-point-free increasing bijection moves every member of $C$. Also, the two hulls on **any disjoint sets** of indices have no common member of $C$, by the intersection result. This completes the criterion.

The fixed points of the action form an elementary submodel $M_*$ containing $M$, by definable Skolem closure. It need not coincide with $M$. The class $C$ misses $M_*$, and in fact misses every actual partial transversal in $M_*$ in its extension to $N$. Otherwise the representative there would be fixed under the entire action. Parameters of $M_*$ can be used in the indiscernibility assertion because all increasing bijections fix them and realize every finite change of indices preserving order.

## 5. Restrictions from C

Use $Q(x,y)$ for coextension of the two $E$-rows, $F_p(x,y)=\Box(p\to Q(x,y))$ and $s_p(x)$ for the member chosen by the fixed selector on $F_p(x,-)$. At the evaluation point $Q$ agrees with $E$. By the fragment calculation of [Protected.lean](../lean/Protected.lean), $F_p(x,y)$ implies $s_p(x)=s_p(y)$. For true $p$ and $x\in C$, $s_p(x)\in C$.

If $x,y\in C$ have disjoint least supports, no true $p$ fixed by the action can satisfy $F_p(x,y)$. Indeed the support of the common chosen point would lie both in the support of $x$ and in that of $y$, by equivariance. More generally whenever $p$ is true and $F_p(x,y)$,
$$
       \operatorname{supp}(s_p(x))
          \ \subseteq\
          \operatorname{supp}(p)\ \cup\
                 (\operatorname{supp}(x)\cap\operatorname{supp}(y)).
                                                                    \tag{2}
$$
In particular for every $i\ne j$ the true proposition $Q(a_i,a_j)$ has no true refinement in $M_*$. The same conclusion holds for the refinement of any finite conjunction of comparisons including one of these. Consequently **every old basis of truths acquires new members** in this extension. More strongly each basis given by a parameter of $M_*$ contains a new point, since some true basis member must refine $Q(a_i,a_j)$. This is compatible with an internally well-ordered basis acquiring new points.

If $D$ is an admitted field contained in $C$ and its predicate is fixed by the action, it must be empty when the selector is fixed. Otherwise the selected member would also be fixed. This conclusion concerns the entity representing $D$. For each $x\in C$ the predicate $E(x,-)$ instead has invariant extension and support included in $\operatorname{supp}(x)$. Similar reasoning at any other type with the selector fixed shows that the *entire family* of names of the class cannot itself have a fixed name, and so on up any fixed finite number of types.

The argument of §§1–4 uses logical equivalence only for the finite coding step and ordinary first-order methods otherwise. It therefore leaves the substantive issue of excluding, or realizing, this kind of indiscernible configuration under all of C. In particular the extension is constructed **assuming a separation**. A structure with the displayed automorphisms has not been built independently.
