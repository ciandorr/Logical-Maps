# Reduction to families of incompatible ideals on the truth basis

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

Continue with [product-levels](product-levels.md), including its unboxed RC assumptions, the countable refinement condition in the serial-field form of §1 there, and the local well-order condition. **Drop the list of tests.** No well-order of the truth basis $B$ is required. For instance one can take all true propositions. Write $D\alpha=\alpha t$.

## 1. A fixed obstruction

Call a predicate $I$ on predicates on the truth sort a suitable ideal if it has these properties in current extension.

* Its membership test on $A$ depends only on $A\cap B$ in extension. It omits $B$ and is downward closed on this domain.
* It contains each subset of $B$ that is not cofinal under refinement.
* It is closed under admitted unions indexed by narrow fields. In particular it is closed under finite unions, and under sequences when the internal natural-number assumption of [product-levels](product-levels.md) §1 is used.

The last property can be stated separately for each index type. The argument is valid for any desired finite list of types. Alternatively consider all instances externally in a model. Two suitable ideals are incompatible if for some $A$ the first contains the relative complement of $A$ and the second contains $A$. Thus no proper ideal can extend both.

If $T$ is positive for $E$, there is a failure of TC for **coextension at the fixed type $D(D(Dt))$**, even when the only names that need to be covered are an admitted field of the following particular families.

1. The family is nonempty. Its members are suitable ideals on $B$.
2. Each member occurs with all its coextensive descriptions.
3. Any two members not coextensive are incompatible.

In fact the failing field is a specific uniform image of a subfield of $T$. When the original $E$-classes in $T$ individually admit well-orders, each family in this field can be listed up to coextension by some well-ordered field. Different families may use different lists. If the original classes separately inject into a fixed well-ordered field $J$, every list can use a subfield of $J$.

## 2. Rank ideals

Take $W_p$, $\lhd$, the level comparison $\preceq$ and the constant rows $x_C$ of [product-levels](product-levels.md). Define
$$
   I_x(A)\quad\Longleftrightarrow\quad
      \neg\big(B\cap A\text{ is cofinal}\ \land\
                     x_{B\cap A}\preceq x_B\big).
$$
Thus $I_x$ is the ideal of negligible sets for $x$, with the noncofinal sets included. A cofinal restriction cannot lower rank, so a cofinal set belongs to the ideal just if the restriction strictly increases rank. Extension invariance, properness and containment of noncofinal sets follow directly. Downward closure follows from the simulation for restriction.

Here is the stronger partition fact used for closure. For an admitted partition $U_i$ of the domain of a row $X$ with cofinal domain, indexed by a narrow field $J$, there is $i\in J$ for which the restriction $X|U_i$ has cofinal domain and rank at most that of $X$. The indexed sets only have to partition on the domain of $X$.

Induct on $X$ under $\lhd$, keeping the indexed fields fixed. If the conclusion fails, write $X_i=X|U_i$. For every $i$ with cofinal piece there is $Y_i\lhd X_i$ with $X\preceq Y_i$. For a noncofinal piece take $Y_i=X_i$. In both cases the domains of $Y_i,X_i$ agree, and there exists a true $u_i$ such that on true $p\le u_i$ each value of $Y_i$ precedes each value of $X$ for $W_p$. For a noncofinal piece use a cone of truths disjoint from its domain. In particular no global choice of a default element at empty pieces is needed.

Use RC on rows to choose $Y_i$ with these properties, then RC at propositions and narrowness to get a common true refinement of the witnessing conditions. Merge the $Y_i$ by union. The resulting $Z$ has the original domain, with $Z\lhd X$. Its restriction $Z|U_i$ agrees in extension with $Y_i$ for each $i$. This uses the disjointness on the domain. Induction now gives a cofinal piece with
$$
                   X\preceq Y_i\preceq Z|U_i\preceq Z\lhd X,
$$
a contradiction. Extension agreement here gives comparison of ranks without requiring that the row entities coincide.

For closure under an arbitrary admitted cover of $B\cap A$ indexed by $J$, suppose $A$ is nonnegligible. Use RC at the index type to assign one covering index to each member of $B\cap A$, giving a disjoint refinement. Apply the partition fact to $x_{B\cap A}$. Its rank equals that of $x_B$. The resulting cell is nonnegligible and so is the original covering set containing the cell. This proves closure, including when the indexing field itself is not well-orderable.

## 3. Transferring the failure

Let $M$ be the subfield of $T$ consisting of all those points with minimum rank of $x_B$ within their class in $T$. It meets every required class. For distinct equivalent $x,y\in M$, the partition in [product-levels](product-levels.md) §6 gives
$$
                   I_x(\neg A),\quad I_y(A),\quad \neg I_x(A)
$$
for $A=\{p:W_p(x,y)\}$. Thus the ideals are incompatible and distinct in extension.

Use the following admitted family name for $x\in M$:
$$
             P_x(I)\quad\Longleftrightarrow\quad
                   \exists y\in M\, (E(x,y)\land I\equiv I_y).
$$
Here $\equiv$ denotes coextension of predicates on the indicated type. These families have properties 1–3 of §1. They have the same current members for equivalent $x$. When the class in $T$ is well-orderable, use its subfield in $M$ as a list, mapping each $y$ to the formula defining $I_y$. This justifies the assertion about lists.

If any admitted partial transversal of coextension covered the family names, let $R_x$ be the unique member in it coextensive with $P_x$. For equivalent $x$ the **entity** $R_x$ is common. Give $R_x$ to a membership selector at the ideal type. The output is a member $I$ of $P_x$, so coextensive with $I_y$ for some $y\in M$ in the class. This $y$ is unique by the distinction above. Thus the resulting field of points is a partial transversal meeting every class touching $T$. This proves the transfer by contradiction.

This last argument is general. Any assignment $x\mapsto G_x$ of predicate names that distinguishes different members of the same class by current extension allows one to transfer failure to coextension on names for the families of those extensions. The additional content here consists of the ideal laws, incompatibility and the fixed type, independent of the type of $x$.

## 4. A weaker sufficient condition for TC

Instead of a list of all tests, suppose a well-ordered list of collections of subsets of $B$ is given, each collection containing no complementary pair, such that **each suitable ideal is included in one listed collection**. Inclusion here is in extension on subset names. One can weaken the coverage to just the realized rank ideals. Then within the minimum-rank field, all the points whose ideals are included in one listed collection are $E$-single, by incompatibility. CoverLift.combine applies and gives a partial transversal as before. A list of proper ideals cofinal under inclusion among the suitable ideals would suffice as well. The hypotheses on this list have not been shown to follow from RC.

There is a related direct proof when there exists an admitted countably complete ultrafilter extending the cones, in [product-levels](product-levels.md) §8. That argument does not require inclusion of every rank ideal in the dual ideal of the one ultrafilter.

## 5. Proof checks

[ManyLevels.lean](../lean/ManyLevels.lean) has nine checked lemmas on arbitrary narrow partitions and merging, [ClassProfiles.lean](../lean/ClassProfiles.lean) has seven on the general transfer and its application to the mutually incompatible tests, and [ClosedIdeals.lean](../lean/ClosedIdeals.lean) has five on the ideal laws, disjoint refinement and closure. LevelTests.opposing gives both sides of the rank partition. Both repository checks passed. The indexing and size consequences and the list variant of §4 are mathematical arguments. This reduces a failure subject to the stated hypotheses to a particular failure at a fixed type. It supplies no such family in an actual countermodel.
