# Coding a predicate on one class and a local Cantor argument

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

This continues [switches](switches.md). All comparisons of sizes are internal, using currently admitted relations. Until §6 no RC instance is needed. Write $D=\sigma t$, and $X\sim Y$ for actual coextension on $\sigma$. Let $v$ range over propositions.

## 1. The conclusions

Assume failure of Vicinity,
$$
  \neg\exists v\,[v\land\forall q(q\to\Box(v\to\Diamond q))].
$$
This assumption is necessary in a countermodel to the unboxed RC to TC implication by the Vicinity theorem of Logical Maps. The following hold at every type $\sigma$.

* Given any $A\in D$ and any true $g$, the field
$$
       C_g(A)=\{Y:Y\sim A\ \land\ \Box(\neg g\to Y\sim A)\}
$$
cannot be listed using $\sigma$ as index. In particular **no single coextension class** can be listed by $\sigma$. A list here can be a completely arbitrary admitted binary relation $F(x,Y)$ with each desired item appearing as the unique output of some row. Other rows can be multivalued or empty.
* There is a relativized result for any field $T$ on $\sigma$. Even using all of $T$ as index one cannot list the predicates $Y$ with
$$
        Y\sim 0,\qquad \Box\forall x(Yx\to Tx\land g).
$$
Thus these predicates must be empty now and supported on the given field and guard throughout all arrows. No stability of $T$ is required.
* With one RC instance, if pairs from $t\times T$ can be coded in $T$, then **for some true $b$** the predicates with
$$
             \Box\forall x(Yx\to Tx\land g\land\neg b)
$$
alone cannot be listed by $T$. They are supported on a region which is false here. A fixed field $T$ of finite lists at the type $t\to t\to t$ always suffices. There is no need to assume a well-ordered basis, countable basis or an individual type with any particular size.

A conclusion about subsets of $\sigma$ in their extension alone would make the first two statements false. All the items in the first list have the same extension. The list must reach the distinct predicates as entities. The selector required in the third statement needs to choose lists only in the present evaluation.

## 2. Why evaluations on a class suffice

Failure of Vicinity gives, for every true $r$,
$$
                   \exists q\;[q\land\Diamond(r\land\neg\Diamond q)].
\tag{1}
$$
Use $M(q,X,Y)(z)=(q\land Xz)\lor(\neg q\land Yz)$. Then $q$ entails $M(q,X,Y)\sim X$, and $\neg\Diamond q$ entails **identity** $M(q,X,Y)=Y$, by necessary coextension. In particular any predicate $P$ on $D$ satisfies
$$
 P(X)\quad\longleftrightarrow\quad
 \exists r\,\left[r\land\forall q\left(q\to
   \Box((r\land\neg\Diamond q)\to P(M(q,A,X)))\right)\right].
\tag{2}
$$
For the forward implication take $r=P(X)$. For the converse if $r\land\neg P(X)$ holds, use (1) on that conjunction and the identity just noted. Formula (2) uses more than the current truth values of $P$ on the class of $A$. Its tests inspect the truth entities of those applications inside boxes.

The next step makes actual truth of a suitable predicate on that class sufficient. It is important that it is allowed to be a *different* predicate from $P$.

## 3. A marker

Fix $a\in\sigma$. Write
$$
 \pi(X)(z)=(z=a\land A a)\lor(z\ne a\land Xz),\qquad
 m(Y)=\neg(Ya\leftrightarrow A a).
$$
For $d=r\land\neg\Diamond q$ use the predicate
$$
 L(X,r,q)(z)=
 (z=a\land \neg(d\leftrightarrow A a))\lor(z\ne a\land M(q,A,X)(z)).
$$
Thus the bit at $a$ is flipped just on $d$. These are formulas of C. At each evaluation we have
$$
 m(L(X,r,q))\ \leftrightarrow\ d,\qquad
 \pi(L(X,r,q))=\pi(M(q,A,X)).
$$
The identity follows by Intensionality. In particular $d$ entails $\pi(L(X,r,q))=\pi(X)$. These are theorems with arbitrary inputs and apply inside the modal tests below.

When $q$ is true we have $L(X,r,q)\sim A$. When $\Diamond d$ the code differs from $A$ as an entity, since identity would persist at a point with $d$. An additional true guard $g$ can be imposed. Put
$$
  B_g(X)=M(g,X,A),\qquad J_g(X)=\pi(B_g(X)).
$$
Consider just the codes $Z=L(B_g(X),r,q)$ with $\Box(r\to g)$. They necessarily agree in extension with $A$ off $g$. Indeed at such points $d$ is false, so the marker is unchanged, and both alternatives for the other bits agree with $A$. Consequently if also $q$ and $\Diamond d$, these codes belong to $C_g(A)\setminus\{A\}$. The projection $J_g$ is idempotent as an entity operation, by its pointwise description at all points. Currently it retains every bit of $X$ except possibly at $a$.

For an arbitrary predicate $P$ on $D$ form the following sample and decoder:
$$
 \begin{aligned}
 S_P(Y)&=(Y\sim A)\land Y\ne A\land\Box(m(Y)\to P(\pi(Y))),\\
 D_g(W,X)&=\exists r\,[r\land\Box(r\to g)\land
     \forall q((q\land\Diamond(r\land\neg\Diamond q))
       \to W(L(B_g(X),r,q)))].
 \end{aligned}
$$
The following are the two facts needed:
$$
 \begin{aligned}
 D_g(S_P,X)&\ \leftrightarrow\ P(J_g(X)),\\
 W|_{C_g(A)\setminus\{A\}}=V|_{C_g(A)\setminus\{A\}}
        &\ \Longrightarrow\ (D_g(W,X)\leftrightarrow D_g(V,X)).
 \end{aligned}
 \tag{3}
$$
Restrictions in the last display mean equality of current extensions on the indicated field. The second fact follows from the codes tested. For the first take $r=g\land P(J_g(X))$ in the right-to-left direction. For each requested code $\Box(m(Y)\to P(\pi(Y)))$ follows from what $d$ implies at every point. Conversely if $r$ works but $\neg P(J_g(X))$, apply (1) to $r\land\neg P(J_g(X))$. At the resulting point $d$, $\neg P(J_g(X))$, $m(Y)$ and $\pi(Y)=J_g(X)$ all hold. This contradicts the boxed clause of the sample, using this $q$ in the request at the starting point.

There is no claim that coextensive $P$ have the same samples. The **decoder** is extensional in its sample on the current test field.

## 4. Diagonalization

Suppose $F(x,V)$ is a list as in §1 of $C_g(A)$. Since $A$ belongs, choose $a$ at which the unique output is $A$. Use exactly this $a$ for the marker in §3.

Put $H(Z,V)=\exists x(Zx\land F(x,V))$. For every predicate $W$ on $D$ there is a $Z$ such that
$$
        J_g(Z)=Z,\qquad
        H(Z,V)\leftrightarrow W(V)\quad(V\in C_g(A)\setminus\{A\}).
 \tag{4}
$$
In fact take $Z=J_g(\lambda x.\forall Y(F(x,Y)\to W(Y)))$. A hit on a tested $V$ cannot use $a$, since its only output is $A$. Therefore the hit implies $W(V)$. Conversely if $W(V)$ choose a row with unique output $V$. It is again away from $a$ so its index belongs to $Z$, as required. This is why setting the bit at $a$ causes no loss, including if $A(a)$ is true.

Define $P(X)=\neg D_g(H(X,-),X)$. Take $Z$ from (4) for $W=S_P$. By (3) and (4),
$$
      D_g(H(Z,-),Z)\ \leftrightarrow\ D_g(S_P,Z)
         \ \leftrightarrow\ P(J_g(Z))\ \leftrightarrow\
               \neg D_g(H(Z,-),Z),
$$
a contradiction. This is a typed diagonal argument in C. It uses comprehension with $F$ as a parameter and requires no way of iterating the selector or solving an equation for a new term.

## 5. A subfield as the alphabet

For the second assertion of §1 take $A=0$, meaning the everywhere empty predicate. Assume a list as there. Take $a\in T$ whose row lists $0$. Use $h=g\land T(a)$ as the guard for the decoder in §3. For inputs $X$ satisfying $\Box\forall x(Xx\to Tx)$ all the codes it tests satisfy
$$
       Y\sim 0,\quad Y\ne 0,\quad \Box\forall x(Yx\to Tx\land g).
$$
At the marker a positive value requires $r$, hence $g\land T(a)$. At any other input it requires $h\land Xx$. This verifies the display even for new inputs.

Restrict the existential in $H$ to $x\in T$. In the construction of $Z$ in §4 use $J_h$ applied to $\lambda x.(Tx\land\forall Y(F(x,Y)\to W(Y)))$. Then $Z$ is necessarily included in $T$ because $A=0$. It is a fixed point of $J_h$ and has the same hits as required. Thus all the codes that matter in the diagonal are now in the correct field. Apply the same contradiction. This proof does not require an index if $T$ is empty, since the supposed list would itself supply one.

## 6. Drawing a large piece from a false region

For a proposition $c$ let
$$
  \mathcal S_T(c)=\{Y:\Box\forall x(Yx\to Tx\land c)\}.
$$
Say $c$ is large relative to $T$ when no relation can list $\mathcal S_T(c)$ using indices from $T$. This is a formula. Let $T\subseteq\sigma$ admit a relation coding $(b,x)$ in $T$ for $b:t$, $x\in T$. Multiple codes for the same input are permitted, provided a code used for one pair cannot be used for another.

Fix any true $g$. Suppose for each true $b$ there is an admitted relation $F$ listing $\mathcal S_T(g\land\neg b)$ via $T$. Use membership choice for the type $\sigma\to(\sigma t)\to t$ on this request, obtaining a graph with one such $F$ per true $b$. There is a single list made from all of these. At an index coding $(b,x)$ take the outputs of row $x$ of the chosen $F$. The code identifies both inputs uniquely, and the selection graph is single-valued at every requested $b$. No requirement is imposed on other indices. The resulting list covers the field of §5. Indeed for a desired $V$ take $b=\forall z\neg Vz$, true here. Necessarily $Vz$ implies $Tz\land g$ and also $\neg b$, so $V$ has an index in the relevant list. This contradicts §5 and proves the large-piece result.

There is also a version with no restriction of outputs to $T$. If $B$ is a basis of truths, meaning every true $p$ admits a true $b\in B$ with $\Box(b\to p)$, and pairs from $B\times\sigma$ can be indexed by $\sigma$, then for some true $b\in B$ the collection
$$
                 \{Y:\Box(\neg(g\land\neg b)\to Y\sim A)\}
$$
cannot be listed by $\sigma$. Otherwise choose all those lists and combine them as before. Every $V\in C_g(A)$ would be listed by taking $b$ refining $V\sim A$. In particular this version also applies to $A$ with nonempty extension.

## 7. A fixed type and disjoint regions

For $T$ take the field of words of type $\sigma=t\to t\to t$ from [regular-cut](regular-cut.md) §2, with letters of type $t$. The marker field now consists of true propositions with $i<j$ meaning $\Box(j\to i)\land\neg\Box(i\to j)$. It is transitive and irreflexive and has no maximal element. Given true $i$, use (1) to choose $q$ with $\Diamond(i\land\neg\Diamond q)$ and use $j=i\land q$. There is a starting marker $\top$. Therefore appending a letter at a new higher marker supplies the coding in §6. This uses the actual equality of earlier word entities in the last-letter argument of [SetChoices.lean](../lean/SetChoices.lean). It does not require a choice of a marker as a term.

For nonempty $T$ any large $c$ is possible. Otherwise only $0$ is supported there by Intensionality, and it can be listed by one row. Thus for the word field, using just the indicated selector, inside every true $g$ lies a possible, false, large $c=g\land\neg b$. Replace $g$ by $g\land b$ and repeat. For each ordinary finite length this yields pairwise necessarily disjoint large regions inside the original $g$, all false here. With RC at $t$ one may specify a single graph selecting the next $b$ for every true $g$. An actual internally countable sequence follows given the earlier dependent choice theorem for the natural number order. There is no need to claim that the sequence is a term with those values at other points.

## 8. Verification and limitations

[MaskTest.lean](../lean/MaskTest.lean) has 15 theorems on the marker, recovery and diagonal at the whole class. [LocalMask.lean](../lean/LocalMask.lean) adds 7 on the local form with the prescribed true guard. [MaskBasis.lean](../lean/MaskBasis.lean) adds 3 for a basis of truths. [Support.lean](../lean/Support.lean) has 9 for subfields, assembly and the large piece. [GateWords.lean](../lean/GateWords.lean) has 7 for the truth order, coding, and existence and possibility of a large piece. Both repository checks passed on all 41. The iteration remark in §7 is mathematical.

The possibility of large spaces of predicates supported away from the current evaluation is consistent with both choice principles. For example full current extension models without Vicinity also satisfy these conclusions. In particular a size bound like external countability of a Henkin structure cannot supply a list in the sense needed here. The diagonal excludes an admitted list. The proof neither constructs a countermodel nor supplies the missing invariance of sample codes on coextensive requests.


## 9. External countable bases and a topological test

Here only, suppose the current true propositions have an **externally** countable cofinal basis under necessary implication. Use ordinary external mathematics with dependent choice. The basis and sequences in this paragraph need not be internal. The hypothesis of no Vicinity remains in force.

There are true propositions $b_i,q_i$ for natural $i$ with $b_i$ decreasing and cofinal under necessary implication, $q_i$ decreasing, and
$$
        c_i=\neg\Diamond q_i,\qquad d_i=b_i\land c_i,\qquad\Diamond d_i.
$$
Indeed use finite meets of the basis and use (1) at $b_i$, conjoining the newly found truth with earlier ones. Conjoining still permits its loss at the point supplied by (1). Thus $c_i$ increases under necessary implication. For every fixed proposition $p$ in the domain, if $p$ is true then $\Box(d_i\to p)$ holds eventually. Otherwise $\Box(d_i\to\neg p)$ holds eventually. Here and below eventually means for all sufficiently large ordinary integers.

On any sort $\tau$ define external equivalences
$$
              x\equiv_i y\quad\longleftrightarrow\quad
                              \Box(c_i\to x=y).
$$
They become finer with $i$. For distinct $x,y$ the proposition $x\ne y$ is true, so the $d_i$ test gives failure of $x\equiv_i y$ eventually. The partitions therefore give a metrizable topology, using their cells as a basis. One metric assigns distance $2^{-i}$ at the first index of disagreement and zero to equal inputs. Equivalently one may use the discrete coordinates $\lambda z.(c_i\land z=x)$, since equality of these predicate entities is exactly $x\equiv_i y$ by Intensionality and evaluation at $x$.

Every admitted predicate $P$ has extension simultaneously $F_\sigma$ and $G_\delta$ in this topology, and the corresponding assertion holds on finite products with the product topology. In fact $U_i=\{x:\Box(d_i\to Px)\}$ and $V_i=\{x:\Box(d_i\to\neg Px)\}$ are both clopen, being unions of cells. For each argument, exactly the correct one of these two answers holds for all sufficiently large $i$. Thus the extension is $\bigcup_n\bigcap_{i\ge n}U_i$ and the complement has the same description with $V_i$. The argument for tuples uses the same index in every coordinate.

Suppose a subset $S$ of the sort has all its externally countable subsets admitted in current extension, or just admitted on restriction to $S$. There can be **no homeomorphic copy of Cantor space in $S$** in the indicated topology. Otherwise on that copy take a countable dense subset. It is a relative $G_\delta$ by the preceding paragraph. As a dense $G_\delta$ it is comeager there, yet it is meager since the copy has no isolated points. This contradicts the Baire theorem. The same argument rules out any nonempty separable Baire subspace without isolated points.

In particular, if each of the partitions on $S$ has a countable set of cells, embed $S$ in Baire space by numbering these cells coordinatewise. If its image has the perfect set property, $S$ is countable. An uncountable such $S$ is impossible in a surrounding universe with dependent choice in which all sets of reals have the perfect set property. This last conclusion is conditional. The number of cells at a single coordinate may already be uncountable. Also, external countability of the whole Henkin model does not ensure the admission of its countable subsets. These are semantic arguments, separate from the internal size bounds.
