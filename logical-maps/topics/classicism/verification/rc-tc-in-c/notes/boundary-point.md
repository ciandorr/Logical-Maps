# Adding a point at a missing join

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

This uses the earlier-elements and truth-tests notes. All extensions below are relative to an assumed failure of the implication. In particular the construction does not itself supply a counterexample.

## 1. A point over an ultrafilter

Use the old algebra $B$, guard $v$ and the truth algebra $A$ below $v$. Write $L$ here for the interval of old predicates on $\sigma$ necessarily contained in $v$. For any external ultrafilter $V$ on $L$ put
$$
 U=\{p\in A:(\lambda z.\,p)\in V\}.
$$
This is an ultrafilter on $A$ since the constant map is a unital Boolean homomorphism.

Repeat the truth-tests construction with one extra input $z:\sigma$. A family $N(z,x)$ is now an old term value necessarily empty off $v$, with a unique $x$ for every $z$ at every active point. Formula values are predicates
$$
 z\longmapsto v\land\exists\bar x\,(\bigwedge_iN_i(z,x_i)\land\phi(\bar x)).
$$
Interpret equality by coincidence in $V$, and truth by membership in $V$. This gives a model $M_V$ of C. All the term identities and truth clauses of the preceding construction work with the extra argument carried throughout. In particular, given the current $z$ and input tuple, the fixed selector applied to the requested property with a default gives a single family attaining the Boolean value of an existential formula. There is no choice of a family made independently at different points.

The embedding from $M_U$ by constant families is elementary. Every formula on those inputs has value the constant family of its old truth value. The new element $c$ of type $\sigma$ is given by $N(z,x)=v\land x=z$. It satisfies
$$
 M_V\models a(c)\quad\text{if and only if}\quad a\in V
 \qquad(a\in L)
$$
where $a$ is the constant old parameter. Thus any consistent filter of old conditions on a point can be realized in such an elementary extension over its projected ultrafilter. No statement is intended about the type of $c$ over arbitrary further parameters.

## 2. A two-sided boundary

Let $T$ be the tower of §4 of the earlier-elements note. All quantifiers in defining the following families are those of the trace structure:
$$
 H=\{b\in L:\forall a\in T,\ a\le b\},\qquad
 D=\{d\in L:\forall b\in H,\ d\le b\}.
$$
The absence of a join is exactly $D\cap H=\varnothing$. The family consisting of all $b\in H$ and all relative complements of $d\in D$ has the finite intersection property. Indeed a finite meet of upper bounds is in $H$, and a finite join of elements of $D$ is in $D$. If the former were below the latter, it would itself be in $D$.

Extend this family to an external ultrafilter $V$ of $L$. The point $c$ of §1 is in every old upper bound and outside every old element of $D$, including all the original stages. For every $P\in V$:

* Some stage meets $P$ in the algebra. Otherwise the complement of $P$ is an upper bound.
* Some upper bound omits part of $P$. Otherwise $P$ belongs to $D$.

This describes the point by a genuine two-sided obstruction. Replacing $D$ here by just $T$ could give a spurious witness even where the join exists. We have not shown $c$ is outside the image of $M_U$ in all cases. For example the obstruction might concern the truth values along a single name.

## 3. Localizing the obstruction

For a nonzero old truth $p\le v$ and an old predicate $P$ which is a partial transversal throughout the active region, one can arrange a missing join entirely below $p$ and entirely outside the $R$-saturation of $P$. Restrict the candidate domain to predicates supported in
$$
 h(z)=p\land\neg\exists y(P(y)\land R(y,z))
$$
which are necessarily partial transversals for $Q$, the equivalence of rows. At $p$-points, $Q=R$. For each candidate $a$ use the original membership selector to pick a point in a class missed by both $P$ and $a$. Their union is a partial transversal and cannot cover, by the uniform active hypotheses. Add the selected point only at $p$-points. The operation is an old term taking candidates to candidates, strictly progressive under necessary inclusion. Even if $p$ is currently false, its being nonzero guarantees an active point witnessing progress for every candidate. The candidate test and comparison are settled old formulas.

The pivot and no-join arguments now apply unchanged. The support predicate $h$ bounds the tower. The proof that an ambient least upper bound would still be a candidate simply uses $h$ in place of the constant upper bound. Thus there is a boundary ultrafilter containing $h$. In particular its projection contains $p$, and the point omits the classes met by $P$.

## 4. A prescribed old phase with a class avoiding all old choices

Fix **any** ultrafilter $U$ on $A$. The tower in §3 can depend on the finite conditions supplied to it. The following simultaneous version uses an elementary enlargement.

Enlarge the entire named diagram with the old sorts, the valuation, the maps and guards, the trace interpretation and the term operations in a countable many-sorted language. One can use a predicate for each old sort inside $M$ and its first-order induced structure. Only the elementary properties of §§1–4 of the earlier-elements note will be needed. We do not require the enlarged old sorts to be external unions of images. In particular the conditional witness principle, recurrence, the representation results and the fixed selector requirements all transfer as first-order sentences or schemes.

Use compactness with the elementary diagram to obtain a nonzero $p^*\le v$ below every original $p\in U$ and a new old predicate $P^*$, partial throughout the active region, whose saturation contains the saturation of every original uniformly partial old $P$, at every active point. The finite satisfiability check is immediate for $p^*$ by intersections. For $P^*$ combine a finite list in order, keeping from each successive predicate only the points whose classes have not yet been reached, all restricted to $v$. This is one old term, necessarily partial and with the desired finite coverage.

Use §3 in the enlargement with $p^*,P^*$ and then §§1–2. Denote the enlarged old structure by $B'$ and the projection of the boundary ultrafilter by $U'$. Its restriction is $U$ because $p^*\in U'$. The embedding $M_U\to M_{U'}$ defined by the original names is elementary: every formula on these inputs has its original Boolean value, tested by the same ultrafilter on that value. Composing with §1 gives an elementary extension with a point $c$ satisfying both the boundary description for the enlarged tower and the following property:
$$
 \text{No partial transversal belonging to } M_U\text{ meets the class of }c.
$$
To verify the last statement take a name for such a partial transversal in $M_U$. Flatten it to the old predicate
$$
 Y(x)=v\land\exists S\,(N(S)\land Sx).
$$
At every active point this predicate agrees in current extension with the property named by $N$. Restrict further by the proposition that $Y$ is currently partial for $R$. The resulting old predicate is uniformly partial and still agrees with the original one in $M_U$. This agreement in extension transfers by elementarity, and the saturation of the restricted predicate is covered by $P^*$. The new point was required to be outside that saturation. The same reasoning proves that $c$ cannot belong to the original embedded model, by testing its singleton if it did.

In the extension, no member of the class of $c$ is definable over the original model together with the class as an imaginary. Here is a direct formulation avoiding imaginary sorts. Suppose a formula $\psi(z,y)$ with original parameters picks the very same unique member $y$ of the class whenever $z$ belongs to it. The property of a class that this succeeds is definable over the original parameters. The set of all resulting unique members on all classes where it succeeds is therefore an original partial transversal by comprehension, and it meets the class of $c$ in the extension. This contradicts the displayed conclusion. Even a nonempty finite set of class members defined uniformly this way is impossible: turn the finite set into a canonical intension by the finite disjunction of identities and apply the original selector. The assertion here is for an externally fixed finite size, so only an ordinary finite formula is needed.

The mere existence of a class missed by all original partial transversals also follows by elementary compactness alone. The extra conclusions here are the boundary property and the uniform location outside the original choices throughout a nonzero region of an enlarged truth algebra.


## 5. A single family across all ground truth assignments

There is a further uniform consequence, independent of the boundary construction. Use $B'$ and $P^*$ from §4. The following is possible in a further elementary enlargement $B''$.

There are names $X_i$ for $i<\omega$ of type $\sigma$ such that for **each** ultrafilter $W$ on the enlarged truth algebra, with $U$ its restriction to $A$, the model $M_W$ is an elementary extension of $M_U$ under the original names, and:

1. All $x_i=[X_i]_W$ belong to one $R$-class $C$ missed by every partial transversal from $M_U$.
2. For every proposition $q$ in $M_U$ true at this choice of phase, and every distinct $i,j$,
$$
 M_W\models \Diamond(q\land\neg Q(x_i,x_j)).
$$
This assertion includes propositions represented by **variable** ground names. The diamond is the original unguarded modal operator. Taking $q$ to include $v$ ensures that the separating point is active. No simultaneous separation of several pairs by a single arrow is asserted.

Here is the proof. First take a single name $X_0$ in $B'$ which uses the fixed selector to choose outside the saturation of $P^*$ at each active point. This is possible because the partial transversal $P^*$ continues to miss a class at every active point. Its output in each quotient has property 1 by the flattening argument of §4.

For a proposition $q$ put
$$
 E_q(y,z)=\Box(q\to Q(y,z)).
$$
It is always an equivalence. Where $q$ is true at an active point it refines $R$ and has a transversal by the original selector applied to its rows. Indeed if $E_q(y,z)$ holds then the two rows agree necessarily by 4 and the necessary equivalence laws for $Q$. The selector therefore gives a single output on the whole $E_q$-class, by Intensionality. At an active point with two arguments in the same $R$-class, failure of $E_q$ is exactly the splitting assertion in 2.

In any quotient, for each true **ground** $q$ there must be infinitely many $E_q$-classes in the $R$-class of $x_0$. Otherwise for some ordinary positive integer $n$ the ground $E_q$-transversal cuts this class in exactly $n$ points. One can select canonically from that finite set and do the same on all $R$-classes where this succeeds, using the finite disjunction of identities as in §4. All parameters are in the original model, including the chosen $E_q$-transversal, so this contradicts 1. This argument is about all standard finite bounds and does not need external correctness of internal arithmetic.

Now specify a finite list $H_1,\dots,H_m$ of original proposition names and an integer $k$. At each active point take the conjunction of the **currently true outputs** of this list, taking $\top$ if none. The formula for the condition is a finite disjunction of cases on the truth values, using in each case the conjunction of the selected proposition variables. This formulation does not use a material conditional inside a box to freeze a current truth. The resulting conjunction, in each quotient, is an element of the original embedded model. By the preceding paragraph the class of $x_0$ has at least $k$ distinct $E_q$-classes for this conjunction. Thus one can keep $x_0$ and find $k-1$ more members separated pairwise in the sense of 2 for each currently true output. Failure of $E_q$ for the conjunction implies failure for each conjunct.

The existence just proved holds in every quotient of $B'$ and therefore throughout the active region in the underlying diagram. Equivalently, the associated Boolean value is the top value. Use the fixed selectors on the finite existential formula to produce names for these witnesses in $B'$ itself, successively selecting a coordinate admitting a completion. This gives finite satisfiability of the assertion on the names. More explicitly, for each ground $H$, the clause includes
$$
 \Box_v\forall q,x,y\big((H(q)\land q\land X_i(x)\land X_j(y))
      \to\Diamond(q\land\neg Q(x,y))\big).
$$
Add the clauses for each $i,j$ and every original $H$, the name conditions and the common-class requirements to the elementary diagram and apply compactness. The assertion in every quotient follows by the truth-tests construction. If desired the new sequence after $X_0$ can be order-indiscernible over the base diagram by Ramsey thinning of finite lists of formulas before applying compactness.

There is a useful distinction about this statement. The term
$$
 C_i(z)=v\land\exists x(X_i(x)\land R(x,z))
$$
is **the same entity** for every $i$, since its pointwise definition uses the changing outputs of the names and those outputs are always equivalent on the active region. Thus the fixed selector applied to $C_i$ does select a member of the class in the enlarged structure. It is not generally an original parameter. In contrast, transporting the *currently chosen individuals* in 2 can separate them under any original true guard. Confusing these two forms of transport would yield an invalid contradiction.
