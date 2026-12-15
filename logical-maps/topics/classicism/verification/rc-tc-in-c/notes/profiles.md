# An S4 algebra with countably directed truths and bounded well-orderable subsystems

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

This is an order-theoretic test of the argument in [moving-guards](moving-guards.md). The algebra has strong refinement properties and the two small-image properties in §1. It also exhibits why a decreasing sequence of accommodating guards cannot simply be assumed to exist. Its assigned heights below are auxiliary order data. We do not identify them with actual modal accessibility heights in a C model. The companion note [missing-corner](missing-corner.md) shows an obstruction to realizing even the underlying propositional algebra in certain C models.

## 1. Data and the algebra

Consider two linear orders $A,B$ with least elements denoted by zero. The following properties suffice.

* $A$ is a presentation of $\omega_1$. Each proper initial part has a specified enumeration by the internal natural numbers, using empty rows when necessary.
* $B$ is a linear order with a strict bound on every countable subset. It has no well-order, and every well-orderable subset of $B$ is countable. There is an injection of the internal natural numbers into $B$, and finite lists in $B$ can be coded injectively in $B$.
* Both orders have immediate successors. The finitary calculations use ordinary natural induction and finite products. The usual consequences of countable choice for explicitly given fields are used for countable unions.

For the list coding on $B$, project ground pairing into $B$. Distinct pairs remain distinct by the projected inverse operations. Use one tag for the empty list, another for adjoining to a preceding code, with the tags supplied by distinct elements of $B$. The resulting recursion is deterministic and list uniqueness follows by induction. The first $\omega$ positions defined by iterating successor embed the naturals into $B$, regardless of whether $N_b$ is well-founded. The same coding works in $A$.

Put $D=A\times B$. For $i=(a,b)$ and $j=(a',b')$, let
$$
                   i<j\quad\Longleftrightarrow\quad a<a'\ \land\ b<b'.
$$
Take as points the upward closed subsets $S$ of $D$ under this strict comparison. The distinguished point is $D$. The point $S$ sees all upward closed $S'\subseteq S$, including itself. For $i\in D$ the generator $u_i$ is true at $S$ just if $i\in S$. Let $L$ consist of the **finite** Boolean combinations of generators, identifying equal truth sets on these points. Write $p\le q$ for inclusion of truth sets. Then $u_j\le u_i$ just if $j=i$ or $j<i$. The principal upset of $j$, including $j$ itself, tests the reverse implication.

For any finite support $F$ the realized patterns on $F$ are exactly the upward closed subsets of the induced order on $F$. Extend such a pattern by taking its upward closure in $D$. At any point $S$ the patterns available below it are exactly those patterns on $F$ contained in $S\cap F$, by the same argument. Thus $\Diamond$ is a finite Boolean operation on any prescribed table, given by upward closure of its accepting patterns under inclusion. Dually $\Box$ is given by universal quantification over subpatterns. These satisfy S4 by the reflexive transitive semantics. At the root $\Box p$ holds precisely when $p$ is top as an entity.

These calculations use only finite tables. When working inside a model, all lists, graphs and orders are internal. A point can be described by any upward predicate on $D$, tested extensionally. A finite Boolean table can be coded by its sorted support and its finite list of accepting patterns. There is a unique smallest support. Indeed if two supports give the same event, a coordinate in the first and absent from the second is inessential in the first. For two upward patterns on the first support differing only in this coordinate, extend them to the union of supports by closing the smaller upward and adding all strict successors of the changed coordinate to both. The larger pattern also adds the coordinate itself. The two extensions agree on the second support, so the truth values agree. For a pattern after deleting the coordinate, all its possible extensions to the first support therefore give the same value. Deleting the coordinate works. Iterate this finite deletion. Hence no choice of a name for an infinite equivalence class is needed to present $L$ with real identity. All downward and upward test calculations can also be phrased on finite supports, even if one does not fix a sort of points. Inside a nonstandard model the word finite has its internal meaning.

## 2. Refinements

Every countable family of truths has a common true refinement. Take the union of their supports and choose both coordinates strictly above all coordinates used. The generator at this new pair implies every generator on those supports. Thus all the specified truths hold wherever it does.

There is no Vicinity. A true $p$ has a finite support $F$. Choose a coordinate $i$ with first coordinate strictly below none of the first coordinates in $F$ and second coordinate zero, with $i\notin F$. The upward closure of $F$ realizes $p$ and omits $i$. No subset of this point can make $u_i$ true. Since $u_i$ was true at $D$, this excludes $p$ as a witness.

For a truth $p$ define $I(p)$ by the condition that **every extension by inclusion** of the point satisfies $p$. This uses the reverse direction from $\Box$. It is an operation on tables in the ambient calculation. The available superpatterns on a support $F$ are exactly the upward patterns extending $S\cap F$, witnessed by adding their upward closures to $S$. In particular $I(p)$ is the largest upward event contained in $p$, is true at the root, and is monotone in $p$. No representation of this operation as a C term is assumed.

A nonempty upward event $I$ has a unique antichain $\mathcal C(I)$ of finitely generated minimal points. It consists of the upward closures of the inclusion-minimal accepting patterns. Each such point is represented by its unique finite antichain $C$ of minimal generators. This includes $C=\varnothing$ for the minimal point of the top event. Write $[C]$ for the generated point. Therefore
$$
 I'\le I\quad\Longleftrightarrow\quad
    \forall C'\in\mathcal C(I')\ \exists C\in\mathcal C(I)
                                   \quad [C]\subseteq[C'] .        \tag{1}
$$
For the remainder apply this to $I(p)$ and use $\mathcal C(p)$ as shorthand.

## 3. A countable image on well-orderable families

Associate to each minimal point $[C]$ the finite multiset of second coordinates in $C$, retaining multiplicities. Call it $s(C)$. Order these multisets by comparing multiplicities at the **largest** coordinate where they differ. Larger multiplicity makes the multiset larger. Finite supports make this a linear order without a well-foundedness assumption on $B$.

If $[C]\subseteq[C']$, then $s(C)\le s(C')$ and equality requires $C=C'$. Look at the highest second coordinate occurring in either antichain. Every entry at that coordinate in $C$ must occur identically in $C'$, since it can only be generated from a strictly larger second coordinate or itself. If the counts agree, remove that identical top part. No remaining entry of $C$ was generated by that part, by the antichain condition in $C$. Continue by induction on the number of coordinates.

Now let $s(p)$ be the finite multiset of these profiles $s(C)$ for $C\in\mathcal C(p)$. It has an injective code in $B$ by sorting and using the list coding twice. We claim
$$
          q\le p\quad\land\quad s(q)=s(p)
             \quad\Longrightarrow\quad I(q)=I(p).                 \tag{2}
$$
Use (1). At the **smallest** profile now occurring, every point on the $q$ side has a point on the $p$ side contained in it. By minimality of the profile and the first paragraph, they must be identical. The counts agree so these two groups coincide. A remaining $q$ point cannot use any of those removed $p$ points for the inclusion, by the antichain condition on the $q$ side. Repeat. This proves (2).

Let $J$ be any nonempty well-orderable family of truths in which every countable subfamily has a common refinement in $J$. The image of $s$ on $J$ is well-orderable by first preimages and hence countable by its coding in $B$. Some profile occurs cofinally in $J$ under strengthening. Otherwise take one cutoff excluding each profile and refine the countably many cutoffs in $J$. All members of that cofinal profile have the **same** $I$ by (2), since any two have a common refinement in the profile. This $I$ is true and refines every member of $J$.

Thus every such $J$ has a common true refinement in the whole algebra. On the other hand the entire truth field is countably directed and has no common true refinement.

## 4. The height and the simultaneous avoidance test

For nonempty $C$ put $k(C)$ equal to the greatest first coordinate in $C$, using zero for the empty case. Put
$$
                       h(p)=\min_{C\in\mathcal C(p)} k(C).
$$
This is monotone increasing under strengthening by (1), and $h(u_{(a,b)})=a$. For every truth $p$ and $a\in A$ some refinement has height greater than $a$, by conjoining a sufficiently high generator. The preceding section shows that no well-orderable countably directed family has unbounded height. This conclusion also follows for a well-orderable decreasing sequence along $A$.

Treat $\xi<h(p)$ as the access test on $A$. The relation on allowed pairs being tested is
$$
             (\eta,q)\prec(\xi,p)\quad\text{if}\quad
                             \eta<\xi,\qquad q\le p .
$$
There is even an assignment $F(\xi,p)\in B$ taking different values on every such comparison, on **all** true guards at once. Encode by a pair the profile $s(p)$ and the first natural number which the specified enumeration of the segment below $h(p)$ sends to $\xi$. Coincidence on a comparable pair forces equality of the $I$ events by (2), hence equality of heights and then of the two ordinal labels. This is the claimed contradiction for a strict comparison. A fixed value works off the allowed pairs.

For each $\xi$ no single value of this graph recurs cofinally. Given one occurrence at $p$, first strengthen to a guard of height greater than $h(p)$. No further refinement can have that profile, by (2). Thus even the avoidance conclusion of the variable-guard construction could in isolation hold without recurrence. It is important that the diagram here supplies the displayed comparisons and this one coloring. It does not supply the dependent choice of GuardRec for arbitrary requests, or a realization of $h$ by a particular relation in a model of C.

## 5. Scope

The argument is a finite-algebra and order calculation using the size premises in §1. It leaves open which algebras arise with the actual quantifiers, selectors and transport laws required in the question. In particular it cannot be promoted just by assigning all propositions at the other points to be restrictions. See [missing-corner](missing-corner.md) for a specific obstruction.
