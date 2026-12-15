# Modal recursion with a guard at each argument

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

All hypotheses in this note are unboxed. Fields, comparisons, graphs, membership and orders without an explicit modal prefix are current. Section 4 uses extra hypotheses about the sizes of two fields. These have not been deduced from C.

## 1. A dependence relation on pairs

Let $r$ be **any** binary relation at a type $\iota$. Write $q\le p$ for $\Box(q\to p)$, $r_p(b,a)$ for $p\land r(b,a)$ and $\mathrm{Acc}_p(a)$ for the modal accessibility of $a$ for $r_p$. Thus with
$$
 [s]P(a)=\Box\forall b(s(b,a)\to P(b)),\qquad
 \mathrm{Prog}_s(P)=\Box\forall a([s]P(a)\to P(a)),
$$
the definition is $\mathrm{Acc}_p(a)=\Box\forall P(\mathrm{Prog}_{r_p}(P)\to P(a))$. Encode $(a,p)$ by $\lambda bq.(a=b\land p=q)$. Such codes are injective at every point. Put
$$
 (b,q)\prec(a,p)\quad\Longleftrightarrow\quad
 q\ \land\ q\le p\ \land\ r(b,a)\ \land\ \mathrm{Acc}_q(b).
 \tag{1}
$$
Only these pairs of codes are related.

**This relation necessarily supports modal induction on the whole label sort.** Take $P$ with $\mathrm{Prog}_\prec(P)$. For fixed $p$ put
$$
 D_p(a)=\forall q(q\le p\to P(a,q)).
$$
Then $\mathrm{Prog}_{r_p}(D_p)$. Indeed at any later point assume $[r_p]D_p(a)$ and let $q\le p$. At a further point, a predecessor $(b,u)$ of $(a,q)$ has $u\le q\le p$ by 4. It satisfies $u$, hence $p$, and $r(b,a)$. Thus $D_p(b)$ gives $P(b,u)$. This proves $[\prec]P(a,q)$ and progressivity gives $P(a,q)$. This reasoning establishes the asserted progressivity at every point required.

Consequently $\mathrm{Acc}_p(a)$ gives $D_p(a)$ and in particular $P(a,p)$. Use this argument also at later points, with arbitrary parameters there. All $\prec$ predecessors satisfy $P$ by the last clause of (1). One more application of progressivity handles every label. The proof is uniform in $r$.

By FutureRec.dependentChoice, unboxed membership choice at the output sort thus gives a single-valued solution of any serial request on the labels. It gets the history restricted by (1), as an exact predicate. In particular the present history at $(a,p)$ contains the results at all the currently active earlier pairs with stronger guard. There is no single guard common to all arguments in this inference, and $r$ need not itself support modal induction.

## 2. Avoiding earlier choices

Take fields $A\subseteq\iota$, $J\subseteq t$ and $T\subseteq\sigma$. Let $E$ be a binary relation on $\sigma$, usually an equivalence. Say $(a,p)$ is allowed if
$$
             A(a)\land J(p)\land p\land\mathrm{Acc}_p(a).
$$
Suppose every admitted partial function on $A\times J$ into $\sigma$ misses some $x\in T$ in the sense that $\neg E(x,y)$ for all its values $y$. There is a graph $F(a,p,x)$ with a unique output in $T$ at every allowed pair, such that for allowed pairs
$$
 b\mathrel r a,\quad q\le p
               \quad\Longrightarrow\quad
                       \neg E(F(a,p),F(b,q)).                     \tag{2}
$$
Here and below function notation describes an actual functional graph.

For the proof apply §1. Request an element of $T$ avoiding all $E$-contacts with all allowed entries of the supplied history. Accept any element if this request has no instance. The empty partial function in the hypothesis gives an element of $T$, so this modified request is serial even on arbitrary histories. But at the actual restricted history of the solution, the allowed entries are a partial function on $A\times J$. Hence the exception is never used there. This proves (2). The history is masked by (1) before testing it. There is no assumption that being an allowed pair persists.

If $A,J$ are well-orderable and no well-orderable subset of $\sigma$ meets every class touching $T$, the missing-output hypothesis holds by ordering a range by first preimages. When $E$ is equality this requires only that $T$ have no well-order. A failed equivalence on the entire sort also suffices, since one could use least representatives in any well-orderable cover.

## 3. Recurrence and an injection

Assume now that $A$ has an actual strict well-order $r$, and $J$ is a nonempty, well-orderable field of truths, in an arbitrary order for witnessing well-orderability. Retain the well-orderable cover obstruction of §2. Impose two more conditions.

* For every $a\in A$ and $p\in J$ there is a $q\in J$ with $q\le p$ and $\mathrm{Acc}_q(a)$.
* For each well-orderable $V\subseteq T$ every family of members of $J$ indexed by $V$ has a common refinement **in $J$**.

For the second condition, if a family is given by a multivalued serial relation one can choose by the well-order on $J$. For the first condition, if $J$ is directed, it is enough for each $a$ to have some $p\in J$ with $\mathrm{Acc}_p(a)$, by monotonicity under strengthening (ExtendGuard.keep).

**Then $A$ injects into $T$ with pairwise $E$-inequivalent outputs for an equivalence $E$.** Call $x$ recurrent for $a$ if
$$
       \forall p\in J\ \exists q\in J\
             (q\le p\land\mathrm{Acc}_q(a)\land F(a,q,x)).
$$
The range of the allowed row at $a$ is well-orderable by first preimages in $J$. If no $x$ in that range recurs, assign to each a witnessing $p_x\in J$ below which it never occurs on the allowed row. By the second condition take $p\in J$ refining them all, then by the first condition $q\le p$ giving an allowed pair. Its output is excluded by construction. Thus there is a recurrent $x$ at every $a$. Choose one by RC on $\sigma$.

For $b\mathrel r a$, take an occurrence of the chosen output for $a$ at $p$, then one for $b$ at $q\le p$. Apply (2). This gives the required injection for a reflexive $E$ and separation in both directions for symmetric $E$. Notice that the comparison uses two occurrences at **different** guards. In particular it uses more than the existence of separate assignments computed at each individual guard.

## 4. Countably directed families and the first uncountable ordinal

Suppose $A$ is a presentation of the first uncountable ordinal, each proper segment countable and $A$ regular, and $T$ is not well-orderable and has no injection from $A$ into it. Use $E$ equal to identity. Every well-orderable subset of $T$ is countable by well-order comparison. Therefore **no well-orderable countably directed $J$ of truths can accommodate every $a\in A$**, where accommodation means some $p\in J$ gives $\mathrm{Acc}_p(a)$. Indeed §3 would give the forbidden injection. More explicitly the accommodated labels form an initial segment since $p$ is true, and their lengths are bounded strictly below the first uncountable ordinal.

In particular there is no decreasing family $p_\xi$ of truths along $A$ with $\mathrm{Acc}_{p_\xi}(\xi)$ at every $\xi$. Its range is well-orderable by first occurrence. Given a countable family from the range, bound its first occurrences in $A$, and take the guard there. The same result applies to a decreasing family with merely unbounded accommodated labels.

Here is what follows if **every countable family of truths has a common true refinement**. By ordinary induction every $\xi\in A$ has *some* accommodating guard. As usual restrict $r$ to the field first. Choose guards of earlier labels by RC at $t$ and take a common true refinement $p$. By monotonicity all predecessors are accessible for $r_p$. The guard
$$
                   p\land\forall b(r(b,\xi)\to\mathrm{Acc}_p(b))
$$
is true and accommodates $\xi$ by ExtendGuard.step. RC at $t$ now gives a well-orderable family covering all labels. But by the preceding paragraphs **this family cannot be contained in any well-orderable countably directed family of truths**. In particular, under these hypotheses the well-ordered wide family of [false-regions](false-regions.md) cannot be reorganized this way.

If one has a single graph picking a common true refinement on countable families invariant under coextension of the family, the alternative just described is impossible. Indeed fix one accommodating guard per label. By deterministic current recursion along $A$, each time apply the graph to the set consisting of this guard together with all previously chosen refinements. These are countable sets. One may use a default outside the domain and induction to show it is never used. The result is exactly the forbidden decreasing family. Thus under the additional graph assumption a countable wide family exists. This graph is available for instance if every countable set of truths with a true lower bound has a greatest lower bound. Plain RC on descriptions of families need not give a graph invariant under coextension. Also, the existence of individual lower bounds in the entire algebra by itself says nothing about finding them in $J$.

## 5. Checks and limitations

[GuardRec.lean](../lean/GuardRec.lean) proves the modal induction theorem and the dependent choice application, in seven declarations. [RecColors.lean](../lean/RecColors.lean) proves (2), the extraction of recurrent values, and §3 through the theorem along, in eight more declarations. Both repository checks passed throughout. The internal ordinal and well-ordered recursion applications in §4 are mathematical consequences. The fixed-guard case follows by taking $J$ a singleton. The argument does not establish the missing closure or a general countable wide family, and existence of a countable wide family alone would not prove TC.
