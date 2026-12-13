# Recursing on positions without choosing representatives

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

Continue [false-regions](false-regions.md) and [no-long-order](no-long-order.md). All choice assumptions are the unboxed schema at the evaluation point. A field is an admitted predicate in its current extension. All maps and well-orders in the argument are admitted. Write $\mathrm{TC}[D]$ for TC for all equivalences on the ambient type with singleton classes outside $D$. Say $D$ is covered for $E$ if a partial transversal of $E$ meets every class intersecting $D$, allowing its representatives to be outside $D$.

## 1. Statement

Let $E$ be an equivalence on $\sigma$ and let $T$ be a field that is not covered for $E$. For $g$ true put
$$
 S_T(g)=\{X:\Box\forall x(Xx\to T x\land g)\},\qquad
 I_g(T)=\{X\in S_T(g):\neg\exists x\,Xx\}.
$$
Use $I_g(\sigma)$ for the case of the whole type. Let $(A,<)$ be any strict prewellorder, i.e. a well-founded strict order of positions allowing multiple labels of one position. Write $i\equiv j$ if the sets of labels before them agree, equivalently neither precedes the other. Suppose each strict initial segment below a label has its positions represented by a well-orderable subfield of the labels. A well-orderable subfield meeting those positions is enough. It need not be chosen simultaneously.

Then at least one of the following holds.

1. $\mathrm{TC}[I_g(T)]$ fails.
2. An admitted partial function from the $E$-classes meeting $T$ onto the positions of $A$ exists. Explicitly, it is a graph on $T\times A$ invariant under changing either argument within its class. It reaches every position, and assigns at most one position to each class.

Thus the consequence is stronger than just having arbitrarily long sequences in the original field, and involves no actual quotient type.

## 2. Proof

Assume $\mathrm{TC}[I_g(T)]$. Let $K$ be the selector graph on predicates of $\sigma$ provided by RC at $\sigma$. Solve the equations at the point
$$
 \begin{aligned}
 X_i(x)&= T x\land g\land\neg\exists j\in A\,\exists y\,
                         (j<i\land H_j(y)\land E(y,x)),\\
 H_i(x)&\ \longleftrightarrow\
 X_i(x)\land\exists Y\in S_T(g)\,
                (Y\sim X_i\land K(Y,x)),
 \end{aligned}
$$
where $\sim$ means agreement of actual extensions. The first line defines the request as a term of the table, including away from the point. The second line is an ordinary recursion on all labels in $A$. If the prior rows agree in current extension then the requests agree in current extension, so the set of qualifying $Y$ stays fixed. This is the substitution condition of CurrentRec.solve. Briefly, any two attempts on downward closed subfields agree on their overlap by induction. Union by existential quantification works by that same substitution condition. Its domain contains every label by induction, since a missing label whose predecessors are present could be appended with its prescribed row. This construction uses no invariance of $K$ under coextension. After solving, $i\equiv j$ gives coextensive $H_i,H_j$. Outputs at strictly different positions belong to disjoint sets of $E$-classes by the exclusion in the first line.

Each $H_i$ is covered for $E$. Let $\Delta$ denote pointwise exclusive or. For $Z\in I_g(T)$ use as graph outputs the chosen instances of $X_i\Delta Z$. The graph is partial and single-valued. A witness $Y$ in the second line gives $Z=X_i\Delta Y\in I_g(T)$ since the request itself lies in $S_T(g)$. The identity $X_i\Delta(X_i\Delta Y)=Y$ follows by necessary pointwise equivalence and Intensionality. Hence the graph reaches each $x$ of that layer. On its active domain pull $E$ back by its outputs, and give all other elements singleton classes. A transversal supplied by the assumption on $I_g(T)$ pushes forward on the active domain to give the required partial transversal.

All earlier layers together are covered for $E$. Use a well-orderable family of labels meeting the earlier positions and the fact that layers agree on positions. For each such label use RC at $\sigma t$ to choose a witnessing partial transversal, then take the representative at the first label whose transversal meets each class. This works even if the family includes extra labels. If $X_i$ were empty here, every class meeting $T$ would meet the earlier layers, a contradiction. Hence $X_i$ is inhabited and using the term $X_i$ itself as $Y$ shows $H_i$ inhabited.

The graph $F(x,i)$ saying that $x\in T$, $i\in A$ and $x$ is $E$-equivalent to a member of $H_i$ now has all the promised properties.

## 3. Ordinal comparison

Assume no internal well-order at any type is too long to inject into $\sigma$. Use the comparison $H_\sigma$ in [no-long-order](no-long-order.md) §1, with positions denoted by $\Omega$. This particular $A$ satisfies the hypotheses of §1. In fact the successive restrictions of one code provide labels for all positions strictly below it. These restricted codes form a well-orderable field by the ordering of the cuts. No simultaneous choice of the original code at each position is available.

Call a field bounded if every admitted partial single-valued map into $H_\sigma$ has strictly bounded lengths. This is the definition in [no-long-order](no-long-order.md) §2. It excludes the second alternative of §1 for $A=H_\sigma$, since RC can choose a code on each active input from the qualifying codes. In particular

* if $T$ is bounded and some equivalence is not covered on $T$, then $\mathrm{TC}[I_g(T)]$ fails for every true $g$,
* if all $\mathrm{TC}[I_g(\tau)]$ hold at one true $g$, over all types $\tau$, then $\mathrm{TC}[T]$ is equivalent to boundedness at every type.

For the second conclusion use inheritance by subfields for $I_g(T)$, then apply the first conclusion to an equivalence with singleton classes off $T$. The converse is [no-long-order](no-long-order.md) §2. It follows under this hypothesis that $\mathrm{TC}[T]$ is closed under admitted unions of fields satisfying the same condition indexed by such a field, by the boundedness argument there.

In fact an unbounded field has a partial surjection onto the positions. To see this take a cofinal map and restrict $H_\sigma$ to its image $V$. Compare the two prewellorders on positions. The usual initial comparison works with saturated relations in place of bijections of labels, single-valued both ways up to equivalent position. Agreement on overlaps follows by induction on positions, and first missing positions on both sides extend the union by a rectangle of labels. If the comparison exhausted $V$ first with a remainder in $H_\sigma$, the matched positions of $H_\sigma$ would be represented by a well-ordered list by restriction of one code. Using RC, select matching labels of $V$ on this list. That yields a cofinal map into $H_\sigma$ from an actual well-order, impossible by [no-long-order](no-long-order.md) §2. Thus comparison matches every position of $H_\sigma$. The inverse comparison composed with the original map gives the desired partial surjection.

## 4. Coding through a false region

Say a field of truths is wide if no true proposition necessarily implies each of its members. Assume no well-orderable wide family. Also assume failure of Vicinity, as follows from a separation via the Logical Maps Vicinity theorem. Fix any true $g$.

For any well-orderable field $T$ and $X\in S_T(g)$ there is a true $p$ which fixes all present entries on $T$. For each current $i\in T$, take the true one of $Xi,\neg Xi$. This defines an admitted graph. Its image is well-orderable by least preimages, so some true $p$ refines all the chosen truths. This step also works whenever that particular graph has a common true refinement.

Take a possible currently false $c$ with $\Box(c\to p)$. Such a $c$ exists since $p$ cannot witness Vicinity. For some true $q$ use $c=p\land\neg\Diamond q$. Define
$$
 Y(i)=c\land X i,\qquad L(Y)(i)=T i\land g\land\Diamond Y(i).
$$
Then $Y\in I_g(T)$ and $L(Y)$ agrees with $X$ now. Indeed $c$ is possible and each original true entry on $T$ is true throughout $c$, while every original false entry on $T$ remains false there. The other entries are excluded by restriction to $T$. Consequently
$$
 Z=L(Y)\Delta X\in I_g(T), \qquad L(Y)\Delta Z=X
$$
as an identity of entities in the last equation. There is no need to pass $c$ as an extra input to the decoding term.

Code $Y,Z$ as a single currently empty predicate $W$ on labels of type $t\sigma t$ by using the marks $\lambda b z.(b=\top\land z=i)$ and $\lambda b z.(b=\bot\land z=i)$ for their respective arguments. The marks are necessarily injective and disjoint by application. Membership at them recovers the two predicates by Intensionality. Thus a single term on $I_g(t\sigma t)$ has in its image **all** entities in $S_T(g)$.

If all empty fields at this guard have TC, so does $S_T(g)$ by pullback along that term. Under no long order this makes $S_T(g)$ bounded. Both conclusions apply also to the part of $S_T(g)$ on which a suitable $p$ exists when $T$ is arbitrary.

## 5. Application to the next cardinal

Under the assumptions of §4 with $\mathrm{TC}[I_g(\tau)]$ for all types, every well-orderable field $T$ admits a strictly larger well-ordered cardinal. More precisely the lengths of all well-orders on subsets of $T$ are represented once each by a well-ordered field of codes.

Use the field of pairs from $T$ with lexicographic well-order, coded by $\lambda a b.(a=i\land b=j)$. Each reflexive code on $T$ from §3 can be represented in current extension by a predicate necessarily supported on this pair field and $g$, by including the field condition and $g$ in its definition. Conversely any such predicate representing a well-order in extension gives the corresponding binary code by application at pairs. By §4 there is a transversal for the equivalence of equal length on these eligible predicates, with singleton classes elsewhere. Restrict to the eligible representatives. They are well-ordered by length, and cannot inject into $T$ by the proper initial segment contradiction in [no-long-order](no-long-order.md) §1. A well-ordered field of smaller cardinal would inject into $T$ by comparison. This is the ordinary Hartogs argument here with a justified transversal.

## 6. Verification

[QuotientBlocks.lean](../lean/QuotientBlocks.lean) proves 14 lemmas including the recursion, coverage, quotient and bounded obstruction. [EmptyPairs.lean](../lean/EmptyPairs.lean) proves 15 including the coding and pullback. Both repository checks pass. The applications to $H_\sigma$, ordinary comparisons, closure and next cardinals are mathematical arguments. These do not show TC on the empty fields themselves.
