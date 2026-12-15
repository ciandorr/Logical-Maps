# Protecting labels for classes

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

This separates internal and external obstructions to countermodels using the colored fronts of [colored-fronts](colored-fronts.md), including versions where actual extensions at the root are restricted. The internal lemma is in C with the indicated local choice instances.

## 1. Label sets at another type

Let $R$ be an equivalence on $\sigma$ and $K$ a membership selector at that type. Let $A$ be any field of labels of type $\iota$ and $L(i,z)$ a predicate. Write
$$
              N(i,x)=A(i)\land\forall z\,(L(i,z)\leftrightarrow R(x,z)).
$$
A label for one element of a class is a label for every element of it. Require for some true $p$
$$
  N(i,x)\land N(j,x)
    \quad\Longrightarrow\quad
  \Box(p\to\forall z\,(L(i,z)\leftrightarrow L(j,z))).
  \tag{1}
$$
The label field need not persist. Some labels might name no class. Define
$$
       T(y)=\exists i\big(N(i,y)\land K(\lambda z.(p\land L(i,z)),y)\big).
$$
This is a partial transversal meeting every class with a label. Indeed on that class all the displayed requests are the same entity by (1) and Intensionality. Their common extension is the class, so the selector provides an output in the class, and the naming condition ensures its admission to $T$. Two outputs there must be equal.

One use starts with an arbitrary graph $J(i,y)$, for which it suffices that for each class some row at $i\in A$ is nonempty and included in that class. Use
$$
                  L(i,z)=\exists y\,(J(i,y)\land R(y,z)).
$$
Then each class has a label. This allows $J$ to be multivalued, to change at later points and even to have arbitrary other rows. The condition (1) is about the saturated rows. There is no need for a choice of one label per class in advance, nor for a selector at $\iota$.

More generally take a well-ordered index field and admitted families $A_a(i),L_a(i,z)$. For each $a$ suppose a true condition satisfying (1) exists, with no prior uniformity. With RC at $t$ select one such condition per $a$ via its membership selector. This yields a graph. Form the partial transversal at each index by existentially quantifying the unique current guard in that graph. If every class has a label somewhere, take its output at the first index with a label. The first index is independent of the member of the class used to find it. Comprehension yields TC for $R$. [ClassLabels.lean](../lean/ClassLabels.lean) checks these arguments in 12 lemmas. The last assembly assumes a minimum principle and asymmetry on the index order.

## 2. What counts as a common guard in the colored model

Suppose a model has the following data, using the terminology of [colored-fronts](colored-fronts.md). Every entity $a$ has a finite set of exceptional colors
$$
          S(a)=\{c:d_c(a)\ne\Delta(a)\},
$$
and the root transports commute with all terms as in that construction. For each finite set $F$ of colors suppose the model has a proposition $q_F$ given by a true head, bottom tail on every color in $F$ and its own diagonal tail at all other colors. Or just take a true proposition which necessarily implies this event. In the full construction use the tree with those transitions at the root. The requirement on masks is an additional assumption when one restricts the model.

For each actual truth $b$ with $S(b)\subseteq F$, one has
$$
                          \Box(q_F\to b).
 \tag{2}
$$
Induct on the testing front. At a first color in $F$ the mask becomes permanently false. At a first color outside $F$ the two inputs are diagonal, and the induction hypothesis applies at every child front. The same proof for an implication to the event applies with the weaker requirement on available masks. Since term operations commute with each $d_c$, the exceptional set of any expression on parameters lies in the union of those of the parameters.

Consequently if all $i\in A$ have $S(i)\subseteq F_0$ for the same finite $F_0$, condition (1) holds with $F=F_0\cup S(L)$ and $p=q_F$. The true comparison in (1) uses only $L,i,j$ as parameters. No assumption on the labels' outputs is needed. In particular a restricted model with this behavior cannot have a failed equivalence admitting any such system of labels. For example, if $d_c$ on all individuals is diagonal for every color as in [colored-fronts](colored-fronts.md), then RC implies TC for all equivalences on individuals, even if the root admits far fewer predicates than in the full construction. It also implies TC for any equivalence all of whose classes can be named by one graph on individuals as in §1.

The same holds for any field labelable in well-ordered pieces of this kind, provided the hypotheses of §1 concerning the admitted families hold. External countability of the colors by itself provides no admitted sequence of the fields of labels with bounded exceptional colors.

## 3. The surrounding universe

A proposed route to separation begins with a universe $N$ of set theory in which $D$ carries an equivalence $R$ with no transversal. It seeks to build in $N$ an action model whose individuals are $D$, and a membership selector in that model, leaving the failure of TC to follow because every actual extension is a set in $N$. The following obstruction uses only computations *available in* $N$. It does not assume that a typed formula can quantify over the family of all supports.

Assume that in $N$ we have sets for the relevant domains and relations, an evaluation of terms, $K,R$ and the relevant mask data, and a well-ordered family of true propositions $p_a$. Suppose we have a family in $N$ of collections of labels $A_a$ and relations $L_a$ represented by admitted elements of the typed model. More precisely the **relation** $L_a$ must be admitted, but the **collection** $A_a$ can be any set in $N$. Assume (1) at each $a$ and coverage of all classes by the family. Then $N$ has a transversal.

For each equivalence class, use its first naming index. At that index the term $\lambda z.(p_a\land L_a(i,z))$ is independent as an entity of the choice among the class's labels. Take the selector on this term. Its output is therefore uniquely specified by a formula of set theory with the given data, and lies in the class. Separation or Replacement in $N$ produces the transversal, without any external choices for the different classes. This argument does not assert admission of the resulting set by the typed model.

In particular, suppose the color set is well-orderable **in $N$**, the sets $S(i)$ are finite there and available as a function, and masks $q_F$ as above are given uniformly in $N$. Well-order the finite subsets by length and then lexicographically by increasing lists. Take $A_F=\{i:S(i)\subseteq F\}$ on the individuals, $L_F=R$, and $p_F=q_{F\cup S(R)}$. This yields the forbidden transversal in $N$. No choice of a well-order external to $N$ suffices. Nor is an ultrafilter on the ordinary natural numbers automatically available in a choiceless universe. The conclusion is conditional on the indicated structure and term laws actually having been constructed there.

A related obstruction requires neither well-ordered colors nor masks. If in $N$ there is a **specified** function taking every actual class of $R$ to an admitted property with exactly that extension, evaluation of $K$ already gives a transversal. The class of constant trees in the unrestricted construction supplies such a function. Simply taking all tables available in a choiceless universe is therefore insufficient when the correspondence with a fixed tree is retained. In contrast, knowing in $N$ that every class has some representative does not give the simultaneous function.

## 4. Verification boundary

Only §1 is formalized here. Sections 2 and 3 prove conditional restrictions on proposed models. An arbitrary action model of C need not carry the colored maps, the diagonal support property, available masks, or a well-ordered family of usable fields.
