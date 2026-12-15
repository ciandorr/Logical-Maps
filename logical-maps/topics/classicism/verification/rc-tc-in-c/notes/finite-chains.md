# Finite chains in which a fixed order becomes well-founded

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

This tests the obstacle in [directed-cuts](directed-cuts.md) in the action semantics of *Classicism*, with classical set theory in the metatheory.

## 1. The result

For every ordinary natural $n$ there is a model on the linear frame $0\le1\le\cdots\le n$, with the following properties.

* Individuals form the same set $D$ at every point, with identity transports. There is a single binary predicate with one fixed extension $<$ at every point. This linear order satisfies the first-order laws of the ordinary order of $\mathbb N$.
* The transports at **every type** are onto. All RC and all TC instances hold at each point.
* Writing $P_i$ for the set of elements of $D$ whose initial segment through that element is well-ordered at $i$ using its admitted predicates, we have
$$
        P_0\subsetneq P_1\subsetneq\cdots\subsetneq P_n=D.
$$
At each point $P_i$ is an admitted initial segment. If proper it has no largest element and its complement has no least element.

In particular, witnesses to ill-foundedness of a fixed order can disappear even with the stated strong conditions. In the two-point case the initial order really admits a descending sequence through its externally nonstandard part, while the terminal object sees the whole order as well-ordered.

## 2. Adding a predecessor

Start with any model on a nonempty finite linear frame with first point $a$. Assume constant individuals with identity transport. Adjoin a new first point $b$, the same individuals and the same transport at that type. At a relation type $\tau=\bar\alpha t$ including the zero-place case $t$ take all pairs
$$
         (X,T)\in\mathcal P\big(\textstyle\prod_k b^{\alpha_k}\big)
                   \times a^\tau.
$$
Give them extension $X$ here and transport $T$ at $a$, with all other coordinates specified by composition. There is no problem of identifying different pairs. Equality of profiles entails equality at $b$, and equality of the remaining profiles entails identity of the tail elements. This is a definition by type, with lower types available when the product is taken.

Closure under terms at $b$ holds by the following check. A term of relation type has an actual extension at $b$ by ordinary evaluation of the body, and its profile on the remaining points is precisely the tail profile of the term evaluated at $a$ with the transported parameters. At $a$ the domains, their future profiles and the interpretation of the term have not changed. Therefore the required pair is admitted. For partial application the second coordinate is application at $a$ and the first is the corresponding section at $b$. Logical constants have the old tail values. The actual individual assignment is unchanged. These are exactly the requirements for an action model. All extensions at $b$ are present, so external choice supplies the schemas there. Transport to $a$ is surjective even for a prescribed extension at $b$, and later surjections compose.

## 3. Elementary extensions on a fixed finite frame

The entire action structure on *one fixed finite chain* is described in a many-sorted first-order language with a sort for each point and type, one common individual sort, symbols for transport, extension membership at each sort and evaluation of typed terms. Include the order as a coherent parameter. The profile separation condition at a fixed type and point is first-order. It compares membership at every remaining point for all local input tuples, a **finite conjunction**. Composition and the usual term clauses are first-order schemes too. In particular the membership clauses defining abstractions apply at each point and commute with transport. By induction on type, an elementary extension is again an action model on this same finite chain. Interpret its relation objects as their actual profiles, using separation for injectivity and the transport clauses for agreement. This does not require external fullness to transfer.

The assertion of well-ordering of an initial segment is first-order in this language, quantifying over the admitted unary predicates at the corresponding point. So are strict increase of the $P_i$, their initiality, the two choice schemas instance by instance, coherence of $<$ and all the surjections.

## 4. Iteration

Start with a full model on one point with individuals $\mathbb N$ in their usual order. Given an example of any finite length with first point $a$, take an elementary extension of its diagram in which $P_a$ contains a label strictly above every standard finite position. Concretely add a constant in $P_a$ above each of the first $m$ labels for every external natural $m$. Each finite requirement is realized in the starting model since every finite initial segment is well-ordered. Apply compactness with the elementary diagram. The resulting structure has all the properties that transferred in §3. A proper $P_i$ cannot have a last member, since well-ordering a segment continues to hold after adjoining one new greatest element. Every nonzero element has an immediate predecessor, so the complement of a proper $P_i$ cannot have a least member.

Use §2 on this enlarged chain to add a predecessor $b$. Give $<$ the same actual extension there. Because every subset of $D$ is now allowed as an extension, $P_b$ consists exactly of the externally standard finite positions. Indeed the elements which are not standard finite positions, up to and including any one of them, form a nonempty set without a least member, by closure of this part under the predecessor operation. The added constant therefore belongs to $P_a$ and lies outside $P_b$. This proves the strict increase at the new step. None of the other points has changed. Repeating this ordinary finite construction proves §1.

## 5. What the construction does not give

In each model with $n>0$ we have at the first point both
$$
 \forall x\,\Diamond P(x),\qquad
 \neg\forall x\,P(x),
$$
where $P$ is the internal test just defined. The extra condition $\Box\neg\forall x\,P(x)$ fails at the last point. Taking $g$ to exclude the last point does not work, since the last remaining active point has no further active successor where its missing labels enter.

Compactness for local diagrams gives chains with all the finite successive comparisons if the comparison of entire profiles is omitted. It does not justify the inference to an action model. For example, in a sequence of the finite models of unbounded lengths, take the proposition saying the entire order is well-ordered. It differs from falsity in every finite diagram. But it is false at each fixed finite index on a tail of that sequence. In a nonprincipal ultraproduct retaining only the sorts at ordinary finite indices, that proposition and falsity are distinct at the root with precisely the same visible profile. Quotienting such duplicates would change identity and may change formulas at the retained points. Keeping the nonstandard terminal indices also keeps a counterinstance to the required universal condition. No infinite example follows from this argument.
