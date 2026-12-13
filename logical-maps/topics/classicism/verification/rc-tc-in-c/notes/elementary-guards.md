# An elementary submodel under one truth and a failure within one type

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

This continues [finite-covers](finite-covers.md) under the same hypothesis of a separation. All references to the actual first-order language mean the BBK language with operations for the typed terms and a truth predicate on propositions. An elementary map preserves and reflects every formula of this language on its source. Every such formula on a fixed list of variables translates into a typed formula, and parameters may be used in its abstraction.

## 1. The assertions

In the specially constructed model $M$ there is a proper elementary submodel $N\prec M$ satisfying C, the full RC schema, and failure of TC for the specified $R$. The following hold simultaneously.

1. Each sort of $N$ is contained in a set which is finite in $M$ in the strong sense of [finite-covers](finite-covers.md). There are actual ordered lists in $M$ at each sort respecting the nested elementary parts $N_s$ defined below.
2. There is a **single true proposition** $p$ of $M$ such that every arrow from this point at which $p$ holds restricts to an elementary embedding on $N$ into the target. Additionally for every finite tuple of extra objects one has a true proposition with this conclusion for the elementary hull of $N$ and the tuple under the chosen Skolem functions. For each fixed tuple of types the latter guards are given by one admitted graph as the tuple varies.
3. At the type $\sigma$ of the failed equivalence, there is a predicate $D$ in $M$ such that all its members have **the same complete one-variable type over $N$**, and the restriction of $R$ to $D$ still has no transversal in $M$. Every member of $D$ lies outside $N$. The predicate can be chosen so that, at every reachable point, every current $D$-member has this same type over the transported parameters, in the sense made precise in §5.

These are relative conclusions. In particular we do not infer that the truth $p$ in item 2 belongs to $N$. That inference would give an immediate contradiction by Vicinity in $N$.

## 2. Taking the actual elementary hull

Write $B_s=B^{<s}$ as in [finite-covers](finite-covers.md) and take $s\le0$ rational. Define $N_s^\tau$ to consist of all the unique current outputs of predicates $U:\tau t$ in $B_s$ which are currently singletons. Set $N=N_0$. Then $B_s\subseteq N_s$, by the singleton terms. The subalgebra $B_s$ is closed under the original terms since their arguments can be transported from one common index strictly below $s$.

For the elementary submodel assertion take any actual formula $\phi(y,\bar x)$ with parameters $\bar x$ given by such predicates $U_i$. Form the predicate on $y$ given by
$$
  \exists \bar z\,\left(\bigwedge_i U_i(z_i)\land\phi(y,\bar z)\right).
$$
It belongs to $B_s$ and defines the right set at the starting point. Whenever instantiated, applying the fixed membership selector at the output type gives a singleton row in $B_s$ choosing a witness. The selector is in $B_s$ because it is a coherent section. The same argument for the formula defining a term value gives closure under the operations. Thus $N_s\prec M$ by the first-order witness criterion. The distinguished parameters all belong to each $N_s$. Equivalently one obtains $N_s$ by taking the elementary Skolem hull of $B_s$ under the local choices of the diagram. A unique current output of a predicate in $B_s$ is definable over that predicate, and the argument above gives the reverse inclusion. We have $N_s\prec N_t$ for $s<t\le0$ by the inclusions and elementarity in $M$.

## 3. Finite lists of variable outputs

For each type $\tau$, consider the finite predicate $H_i^{\tau t}$ on **names**, that is, predicates on the output sort $\tau$, after transport to $0$. Keep those with exactly one current instance and take their set of current outputs. This set has a unique finite coextension $J_i^\tau$ in $M$. To see existence, use finite induction on a field of names $H$, asking that the predicate
$$
    \exists U\in H\,\big(Ux\land\forall y\,(Uy\to y=x)\big)
$$
have a finite coextension. In the adjoining step, if the extra name is currently a singleton add its one output. Otherwise keep the earlier result. Uniqueness is by (2) of [finite-covers](finite-covers.md). Only current outputs are in this definition, so $J_i^\tau$ need not be transported from $M_i$.

For $i<s$ every current member of $H_i^{\tau t}$ belongs to $B_s$ by (6) of [finite-covers](finite-covers.md). Consequently every member of $J_i^\tau$ is in $N_s^\tau$. Conversely every object in $N_s^\tau$ is the output of some such name at some $i<s$ by (1) of that note. Therefore
$$
 N_s^\tau=\bigcup_{i<s}|J_i^\tau|,\qquad N^\tau\subseteq |J_0^\tau|.
 \tag{1}
$$
Also $J_i^\tau$ itself belongs to $N_s$ for $i<s$ by its unique definition from $H_i^{\tau t}$, which is an earlier parameter.

Order the members of $J_0^\tau$ by the least $E_0^{\tau t}$-tag of a singleton name with that output. Such least tags exist by §2 of [finite-covers](finite-covers.md). The sets $|J_i^\tau|$ are initial in this order by the initiality of the corresponding name lists. The order chosen here is in $M$. This proves item 1 and also shows that any current equivalence in $M$ has a partial transversal meeting each class with a member in $N_s$ inside $N_s$, simultaneously for all $s$. Choose the least listed member of each class meeting the list. The same device, with an ordinary selector as fallback, gives a membership selector respecting all the $N_s$ whenever an instance there exists. There is no claim the new selector belongs to $N$.

At the failed type $N\ne M$. Otherwise the list $J_0^\sigma$ would contain the entire sort and the preceding partial transversal would be total. In fact the failed equivalence has classes disjoint even from this whole list.

## 4. Truth guards and elementary transport

First take the list $J_0^t$. By [FinPower.lean](../lean/FinPower.lean) the subset of currently true propositions on that list has a finite coextension $T$. Use
$$
     p=v\land\forall q\,(T(q)\to q).
$$
This is true. Any true proposition of $N$ belongs to $T$ here, and its membership persists by (2) of [finite-covers](finite-covers.md). Thus its transport holds at each $p$-arrow. For any formula on parameters from $N$ the formula term, and its negation, are themselves in $N$. One of them is true. Commutation of term interpretation with transport at the target gives full elementary preservation and reflection. In particular distinct ground objects remain distinct at these arrows. This does not claim elementary preservation on all of $M$.

There is a uniform version for extra parameters. Start with one type $\alpha$ and the finite field $H=J_0^{\alpha t}$. For $a$ of type $\alpha$, take the unique finite predicates $P_a,Q_a$ coextensive with
$$
       \{Y\in H:Y(a)\},\qquad\{Y\in H:\neg Y(a)\}.
$$
The relations assigning these predicates are current single-valued graphs by [FinPower.lean](../lean/FinPower.lean). The assignment
$$
 p_a=p\land\forall Y(P_a(Y)\to Y(a))\land\forall Y(Q_a(Y)\to\neg Y(a))
 \tag{2}
$$
also has a single-valued graph. It is true, and at any $p_a$-arrow every formula on $a$ with parameters from $N$ retains its truth value. Indeed its abstraction belongs to $N^{\alpha t}$ and hence occurs on the list. The finite predicates retain each of their current members. The two lists of signs avoid any inference to persistence of nonmembership.

Represent a fixed finite tuple by its equality code at a relational type and apply this result. Each formula on a tuple can be tested by an abstraction on its code by existentially unpacking the coordinates, since they exist and are unique on actual tuple codes at every point.

To extend this assertion to the **actual transport** of the elementary hull one needs a stronger guard. Preserving uniqueness of an output on the input tuple does not imply that the transported earlier output is still chosen. Let $L=J_0^{\alpha t t}$, where $\alpha$ is the tuple code type. For $a$ take all current outputs $q:t$ of currently singleton rows $F(a,-)$ with $F\in L$. This is a finite field up to coextension. In the proof of §3, run the same induction on the finite family of $F$, testing the row at $a$ when one element is adjoined. Take the unique finite coextension $S(a)$ of the part of this output field consisting of true propositions. The graph $a\mapsto S(a)$ is admitted and single-valued. Use
$$
                 p_a^*=p_a\land\forall q\,(S(a)(q)\to q)
$$
where the right hand side specifies a graph on $a$ and the resulting proposition, taking the current values of both graphs before forming the proposition. This is a true guard.

Indeed every proposition $q$ in the elementary Skolem hull of $N$ and the tuple is uniquely definable over the tuple and finitely many parameters from $N$. The coherent selectors defining the local Skolem operations are in $N$. Abstracting the defining formula on the tuple code and the proposed output gives $F\in N^{\alpha t t}\subseteq|L|$, with current output $q$. Thus if $q$ is true then $S(a)(q)$, and this membership persists by (2) of [finite-covers](finite-covers.md). Every true proposition of the hull itself remains true under transport to a $p_a^*$-point. Applying this to the formula term or its negation on any tuple of elements of the hull proves preservation and reflection for their actual transports, as in the first paragraph of this section. This proves item 2. In subsequent uses the unary guard (2) by itself only guarantees the formula tests on the given tuple over $N$.

If $p$ belonged to $N$, the assertion $\forall q(q\to\Box(p\to q))$ would hold there. For each true $q$ of $N$ it holds in $M$ with that parameter and would transfer to $N$ by elementarity. Thus $p$ would give Vicinity there and RC would imply TC. In particular the distinction between a parameter of the larger model and one of the earlier elementary part is substantive.

## 5. Retaining failure in one cell

For a field $A$ of $\sigma$-objects call it good if there is a predicate $T$ contained in $A$ with exactly one point in every $R$-class that meets $A$. All assertions in this definition are actual. In particular goodness of the whole sort says TC for $R$. The following use only the equivalence laws, comprehension and the finite induction rule.

* Two good fields have good union. Take the first transversal and the points of the second whose classes are missed by the first. The same argument for a finite family uses induction on the predicate of indices. The induction conclusion is conditional on goodness of all the indexed fields. In the adjoining step this holds for the previous family and the new index, and binary union applies. The indexed field formula can have arbitrary parameters.
* For any finite family of predicates one can take a single partial transversal meeting the classes met by all members of the family which are themselves partial transversals. Apply the previous argument to the indexed field which is the given predicate if it is partial, empty otherwise.
* If $T$ is partial and a field $A$ is the whole sort with the saturation of $T$ removed, goodness of $A$ would give a transversal for $R$. For the corresponding assertion on a subfield $D_0$, one should use only partial transversals contained in $D_0$. Then goodness of the remainder of $D_0$ gives goodness of $D_0$.

Apply the second assertion to $H=J_0^{\sigma t}$ and choose such a partial $T$. Let $A$ be the part outside its saturation. It is not good. For each $U\in\mathcal P_f(H)$ take the field
$$
 A_U(x)=A(x)\land\forall Y\,(H(Y)\to(Y(x)\leftrightarrow U(Y))).
$$
These fields cover $A$ by the finite restriction theorem, and there are internally finitely many of them by the finite power result. If all were good, $A$ would be good. Choose one $U$ where goodness fails, and choose $V$ the unique finite coextension of the relative complement of $U$ in $H$. At this point define
$$
 C(x)=A(x)\land\forall Y(U(Y)\to Y(x))\land
                       \forall Y(V(Y)\to\neg Y(x)).
 \tag{3}
$$
It has exactly the same extension as $A_U$. Thus it is inhabited and has no transversal for the restricted relation. For a fixed formula $\phi(x,\bar z)$ with parameters from $N$, its abstraction is a member of $H$. It is in exactly one of $U,V$. Membership there persists at all later points. Consequently either $\Box\forall x(C(x)\to\phi(x,\bar z))$ or $\Box\forall x(C(x)\to\neg\phi(x,\bar z))$, with the sign given by the current value on any member of $C$. Every predicate of $N$ which is partial for $R$ is on $H$ and the classes it meets are omitted. These include all the singletons of $N$.

For precision about avoiding the earlier partials at later points, replace $C$ by the following stronger predicate:
$$
 D(x)= C(x)\land
   \forall Y\big((H(Y)\land \mathrm{Partial}_R(Y))\to
                 \neg\exists z(Y(z)\land R(z,x))\big).
 \tag{4}
$$
It is coextensive with $C$ here, by the construction of $T$. Let
$$
                  w=p\land\neg\mathrm{Good}_R(D).
$$
At every $w$-point the transported $R$ is still a failed equivalence, the restriction to $D$ still fails, and the transported $N$ is an elementary submodel. Every original member of $H$ persists as a member since this finite predicate uses the unique finite coextension of the name outputs computed at the initial point. The earlier partial transversals still satisfy their partiality by elementary transport. Thus **every class meeting $D$ avoids all transported earlier partial transversals**, and the formula decisions just proved hold on the whole field at these points. In particular (3)–(4) give one complete type over the elementary part, with the same decisions at every such arrow. This proves item 3 with the additional guard and avoidance conclusions.

## 6. Iterating inside the same model

One may carry out the argument from $N_s$ to $N_t$, with $s<t\le0$, using $J_s^\tau\in N_t$ in place of $J_0^\tau$. It contains every member of $N_s^\tau$ and is finite in $M$. Its finiteness also holds in $N_t$ by elementarity. All required choices, including the truth subset, the joint partial, the failed cell and the two signs in (3), are expressible by finitely many formulas with these parameters and can be made inside $N_t$. The results of these formulas still hold in $M$. There is no use of an internal predicate for $N_s$.

In particular take a strictly increasing rational sequence $s_i<0$. Start with the entire field $D_0$ at $N_{s_0}$. Inductively, given any field $D_i$ of failed restriction in $N_{s_i}$, in $N_{s_{i+1}}$ first combine the partials from the list $J_{s_i}^{\sigma t}$ that are contained in $D_i$. Then apply the failed-cell argument to the part of $D_i$ outside their saturation, using the full list for the sign decisions. Conjoin $D_i$ explicitly to the resulting field $D_{i+1}$. In the clause for avoidance at all later active points require partiality and inclusion in $D_i$ before requiring avoidance. This gives fields whose inclusions hold necessarily. For the new guard take the previous guard, the truth guard for $N_{s_i}$, and the assertion of failure on $D_{i+1}$. The conjunction is true, belongs to $N_{s_{i+1}}$ and necessarily implies the previous guard.

At each step the new field is disjoint from all the classes of members of $N_{s_i}$ lying in the preceding field, by testing singletons. Its restriction continues to fail while it realizes one complete type over $N_{s_i}$. These assertions hold also on the later guard, with parameters transported. The sequence here is constructed externally for ordinary indices. There is no assertion that a predicate of $M$ enumerates its stages or that the infinite intersection is inhabited. A common guard at the limit has not been proved.

## 7. What is missing

For each earlier part the argument supplies a guard over that part from the larger structure. On $D$, knowing every one-variable formula with earlier parameters does not imply that all **pairs** agree on their $R$-value. Equality itself illustrates the issue with repeated and distinct arguments. The proof gives no canonical intension distinguishing exactly the members of each one of the remaining classes. Nor does item 2 give one truth that controls all true propositions of $M$.

## 8. Checks

[FailedCell.lean](../lean/FailedCell.lean) checks 17 theorems. They include finite union of good fields, simultaneous avoidance, the extraction of a failed restriction within one cell, the two necessary sign conditions and the result for the whole field (theorems `extract` and `uniform`). This part requires only C given the finite test list, its relation and failure of TC. [FiniteGuard.lean](../lean/FiniteGuard.lean) checks 7 theorems for collecting singleton outputs, freezing truth, and existence, uniqueness and conditional preservation for the guards of (2). Both files passed the two repository audits. The elementary submodels, interpretation of the guards on all formulas and external iteration are mathematical arguments. The actual choice schema is used in the diagram and elementary hull, not as a necessitated premise of a finite induction.


[HullGuard.lean](../lean/HullGuard.lean) subsequently added eight verified theorems for the strengthened guard in §4. The image of the finite family under row evaluation is finite. Its current singleton outputs can therefore be collected, with the true part represented by a unique finite predicate. The resulting graph exists, is single-valued and gives a true proposition forcing all the stated signed tests and the truth of each originally true proposition so obtained. The final statement is `HullGuard.keepsStrong`. The metamathematical application to elementary hulls uses the abstraction argument of §4.
