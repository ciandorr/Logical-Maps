# Coding rows on a narrow index set

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

Work in C at the designated evaluation with ordinary RC at the needed types. A field is narrow if every admitted partial single-valued map on it to truths has a common true refinement of its outputs. We use $p\le q$ for $\Box(p\to q)$ and $\Box_p b$ for $\Box(p\to b)$. Say a field $B$ is covered for $R$ if some partial $R$-transversal meets all classes intersecting $B$. A field without such a cover is positive. The representatives can be outside the field. The notation $I_g$ and $\mathrm{TC}[I]$ is from [repeated-tests](repeated-tests.md).

## 1. Names and the result

Let $A$ be narrow on type $\iota$, $T_i$ current fields of possible outputs on $\sigma$, and $E_i$ a relation at each coordinate. We can take $E_i$ to be equality, or agreement for a particular test. A name $F$ is a graph with a unique $f_i\in T_i$ in each row $i\in A$ in the current evaluation. It need have no properties on other rows. Use $U(x,F)$ to assign names to labels of a field $B$ with actual equivalence $R$. Require that every label has a name and that any names of any two labels agreeing in the sense
$$
                  \forall i\in A\ E_i(f_i,f'_i)
$$
force the two labels to be $R$-equivalent. There is no uniqueness requirement for names. One can include membership in $B$ in $U$.

For $z\in T_i$ say $c$ separates $z$ at this coordinate if
$$
             \forall w\in T_i\;[\Box_c(w=z)\to E_i(z,w)].
$$
Say $z$ passes the test if below **each** true $p$ there is a presently false $c\le p$ separating it.

**Theorem.** Assume $\mathrm{TC}[I_g(\lambda)]$ for some true $g$ where $\lambda=(\iota\sigma t)t$ is the predicate type on the type of graphs. If each $x\in B$ has some name whose entries all pass the test, $B$ is covered for $R$. This uses only RC at $t$ and the label type in addition to the hypotheses.

For example, if every $z\in T_i$ has a true neighbourhood $v$ where it stays distinct from each current $w$ failing $E_i(z,w)$, the test holds assuming failure of Vicinity. For any true $p$ take a possible false event under $p\land v$. No single neighbourhood for the whole family of entries is prescribed. Another sufficient condition under failure of Vicinity, when $E_i$ is reflexive, is narrowness of the field of those $w$ failing $E_i(z,w)$ for each relevant $z$. Pin all the inequalities against that field by narrowness.

## 2. One code

Write $L(F,i,z)$ for $\forall w(F(i,w)\leftrightarrow w=z)$. For any name there is one true $p\le g$ with
$$
                 \forall i\in A\,\Box_p L(F,i,f_i).
 \tag{1}
$$
Use narrowness on the graph of propositions $L(F,i,z)$ for the current answers $z$ and intersect its bound with $g$. These propositions form a single-valued graph by uniqueness.

For any false $c\le p$ put
$$
 a_{iz}(H)=H(i,z),\qquad
 W_c(L)=c\land\exists i,z\,(F(i,z)\land L=a_{iz}).
$$
The labels $a_{iz}$ are injective in the pair, by evaluation at the predicate asserting both coordinates equal given ones. Hence $W_c(a_{iz})$ is necessarily equivalent to $c\land F(i,z)$. Also $W_c\in I_g(\lambda)$. For any $W$ say that a name $H$ fits $W$ when for each $i\in A$ its current answer $w_i$ satisfies
$$
                     \Box\forall z\,(W(a_{iz})\to w_i=z).
$$
By (1), $F$ fits $W_c$. Any name $H$ fitting $W_c$ has $\Box_c(w_i=f_i)$ for each original $i$. This uses the transported original $w_i$ in the box. It makes no prediction about the graph $H$ at later points.

For each $i$ where a false separating $c_i\le p$ exists, ask for a true $r_i$ such that $p\land\neg r_i$ separates $f_i$. This is possible by taking $\neg c_i$ and enlarging the region. Put no requirement at the remaining coordinates. Use RC on propositions and narrowness to obtain one true $r$ below the chosen $r_i$. Then $p\land\neg r$ separates at every coordinate admitting such a $c_i$, since it contains each $p\land\neg r_i$. Enlarging this region within $p$ preserves all these separations.

If all entries pass the test, take $c=p\land\neg r$. Every label having a name fitting $W_c$ belongs to the class of $x$. For each code $W\in I_g(\lambda)$ having some fitting label, use RC to select one such label. The partial graph of answers meets every required class. Pull back $R$ by the graph with singleton classes at unused inputs and use the assumed transversal on the codes, then take the selected labels at its active representatives. This proves the theorem.

## 3. Simultaneous alternatives

Suppose $B$ is positive and retain the assumption on $I_g(\lambda)$. There is a positive subfield $D$ of $B$ satisfying the following. Fix **any** $x\in D$, **any** name $F$ of $x$, and **any** true $p\le g$ satisfying (1). At this fixed $p$ call a coordinate secure if some false $c_i\le p$ separates its current $f_i$. For every truth $u$ there is a label $y$ outside the $R$-class of $x$ with a name $H$ such that
$$
 \begin{aligned}
  &\forall i\in A\ \Box_{p\land\neg u}(w_i=f_i),\\
  &\forall i\in A\;[\text{$i$ secure}\to E_i(f_i,w_i)] .
 \end{aligned}
$$
The alternatives may be required to lie in $B$ by the choice of $U$.

Indeed remove the labels $x$ having a code $W$ for which $x$ has a fitting name and all fitting labels are in the same $R$-class. These removed labels are covered by the last argument in §2, so the remainder stays positive. Obtain $r$ as in §2 on the secure coordinates and use $c=p\land(\neg r\lor\neg u)$. The code $W_c$ has the fitting name $F$. It therefore has a fitting label in a different class. The first assertion follows from $p\land\neg u\le c$, and the second from $p\land\neg r\le c$.

For each insecure coordinate where $E_i(f_i,f_i)$, the family of true propositions
$$
                p\land w\ne f_i,\qquad w\in T_i,\quad\neg E_i(f_i,w)
$$
is a basis of all truths. For a truth $u$ use insecurity on $p\land\neg u$. Thus the field of these competing $w$ is not narrow under failure of Vicinity. For instance if agreement outside an ideal of coordinates suffices for $R$ on the labels, the insecure coordinates of every name above must form a set outside that ideal. The two displayed assertions hold for one alternative across all coordinates, which strengthens the individual basis assertions.

## 4. Verification and limit

[RowImages.lean](../lean/RowImages.lean) and [Rivals.lean](../lean/Rivals.lean) check 25 lemmas through the simultaneous alternative, the basis assertion and non-narrowness. The sufficient conditions for passing the test and the consequence for an ideal follow by the stated mathematical arguments. The two checks passed for all 25 lemmas.

These results need a narrow domain, an appropriate system of names and the indicated TC on the empty predicates. In particular a well-orderable domain suffices for narrowness when no well-orderable family of truths is wide. Any extension of the argument to general names with many mutable entries must account for competing outputs that merge on every proposed false region. The uniqueness of the original row at the starting point does not exclude them.
