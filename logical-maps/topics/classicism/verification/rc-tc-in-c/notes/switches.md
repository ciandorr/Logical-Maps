# Coextension under transport and a criterion for Vicinity

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

This argument uses only C until its application to RC. We write $X\sim Y$ for actual coextension on a type of properties $\sigma t$. The formula
$$
 \mathrm{Vic}=\exists p\,(p\land\forall q(q\to\Box(p\to\Diamond q)))
$$
is Vicinity. Under the stated failure of TC with RC the Logical Maps Vicinity theorem gives $\neg\mathrm{Vic}$.

## 1. One change for every class

If $\neg\mathrm{Vic}$, for every current truth $p$ there exists a current truth $q$ with $\Diamond(p\land\neg\Diamond q)$. Set
$$
 F_q(X,Y)=\lambda x.\,(q\land Xx)\lor(\neg q\land Yx).
$$
Then
$$
 \forall X,Y\,(F_q(X,Y)\sim X),\qquad
 \Diamond\big(p\land\forall X,Y\,F_q(X,Y)=Y\big).
$$
The second assertion follows because $\neg\Diamond q$ entails $\Box\neg q$, so the necessary coextension needed by Intensionality holds there. Even the quantifiers over new inputs at that point are legitimate: the identity is a theorem conditional on $\neg\Diamond q$.

For a family $Y_i$ of properties whose extensions are pairwise distinct whenever $p$ holds, all $F_q(X,Y_i)$ are coextensive with $X$ now and they become pairwise inequivalent at one common later point. Their identities now must already be pairwise distinct by necessity of identity. In particular any fixed finite list of distinct target extensions may be used by including their pairwise distinctness in $p$. For later labels the displayed formula is stronger than preservation of just the original list.

## 2. A consequence for every term or admitted function

Suppose $A$ is a property of predicates with $\forall Z(AZ\to\Box AZ)$. If $A$ contains all current representatives of **one** coextension class, then, assuming $\neg\mathrm{Vic}$, $A$ contains every predicate. For if $\neg AY$, use §1 with $p=\neg AY$. The predicate $F_q(X,Y)$ belongs to $A$ now and continues to belong to it when identical to $Y$, a contradiction.

In particular suppose $f$ is any admitted function on predicates (with an admitted result type) and $f(Z)=f(X)$ for every $Z\sim X$. If $f(Y)\ne f(X)$ for even one $Y$, then
$$
 v=(f(Y)\ne f(X))
$$
itself witnesses Vicinity. Indeed for any true $q$, $f(F_q(X,Y))=f(X)$ is an identity now, so is necessary. At any point with $\neg\Diamond q$ this entails $f(Y)=f(X)$. Thus $\Box(v\to\Diamond q)$. No congruence rule for mere coextension was used.

Consequently a function taking a canonical, coextensive representative as its **entity value** would entail Vicinity. The same reasoning does not apply to a graph with one output only at the current point: agreement of the selected outputs does not give identity of the two rows of that graph.

## 3. Which relation is covered

From any failed equivalence $R$ on $\sigma$ and the membership selector at $\sigma$ one gets failure of TC for coextension on $\sigma t$. Otherwise replace each row of $R$ by its unique representative in a transversal of coextension, then use the membership selector there. Rows for members of the same class get the very same property, so the range is a transversal. This uses the representative **graph** only at the current point. Thus a putative separation can be studied using a failed relation with the full simultaneous behavior of §1. The relation and potentially the type have changed. Pairwise possible separation of arbitrary images under the original $R$ does not by itself imply simultaneous separation.

In the boundary-point note choose the failed relation to be coextension before applying the construction. A class missed by all original partial transversals now has the behavior in §1 in the extension. For any given truth $p$ one can create arbitrarily many copies separating together, with the target extensions distinguished under $p$ as above. If $p$ is strengthened to ensure the distinctions, the separating point still satisfies the original $p$.

`Switches.lean` checks ten theorems including the two quantifier placements in §1, the persistence criterion, and the explicit witness in §2. Both repository audits pass.
