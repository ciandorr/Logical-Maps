# The pair consisting of the current model and the earlier algebra

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

Use [joint-lists](joint-lists.md) with the same notation. The following is a model-theoretic consequence for a hypothetical separation. It does not expand the language of C for purposes of its semantics.

## 1. External orders and shifts

Consider the expansion $\mathcal P$ of the first-order structure $N$ by the following relations on each sort.

* The predicate for $B$.
* The strict order $<_B$ on $B$ given by the ordered lists $H_i$, $i<0$, taken in $M$ after transport.
* The strict order $<_N$ on $N$ given by the ordered lists $J_i$, $i<0$, in [elementary-guards](elementary-guards.md) §3. This orders outputs by the least tag of a singleton name.

These are unions of nested initial orders. Use no named parameters for the individual marks at particular dates. Put $\mathcal P_s=\mathcal P\!\upharpoonright\!N_s$ for $s<0$. Both orders restrict to initial parts on $B_s$ and $N_s$, since each of these is exactly the union of the corresponding lists of dates before $s$. Also $N_s\cap B=B_s$ by [generic-shifts](generic-shifts.md) §7.

**Claim.** $\mathcal P_s\prec\mathcal P$.

For $d=-s$ use the shift $j_d^*$ on singleton names of [generic-shifts](generic-shifts.md) §5. It maps $N$ onto $N_s$. For any finite tuple from $N$ take earlier names with all their supports strictly before $0$. The translation by $-d$ on this finite set of indices extends to an increasing bijection of the nonpositive rational indices fixing $0$. Reindexing gives an automorphism of $M$ fixing the coherent sections. It permutes the family of $H_i$ and their associated graphs, hence preserves $B$ and $<_B$. It also permutes the family of $J_i$ with their orders, preserving $N$ and $<_N$. On the tuple the action agrees with $j_d^*$ since the names are translated and their unique outputs recomputed at $0$. This proves elementarity for every formula of the expansion. The same argument allows further external relations invariant under these reindexings, although the bounded interpretation below has only been proved for the three displayed kinds of relations.

## 2. Bounded interpretation

Given a formula $\phi$ of the expansion, $s<0$, and parameters in $N_s$, there is an ordinary formula with some further parameters in $N$ agreeing with $\phi$ **on all inputs from $N_s$**. In fact a finite number of lists and graphs at dates between $s$ and $0$ suffice. Here and in this proof ordinary means a formula of the first-order language of the term algebra with its current truth test.

For an atomic formula on terms from $N_s$ use the fact that all term values are in $N_s$. For $s<t<0$, the predicate $H_t$ tests exactly membership in $B$ on these values. Indeed $H_t$ covers $B_s$ and all its current members are old by [finite-covers](finite-covers.md) §4. Read $<_B$ on this list and $<_N$ on $J_t$, which covers $N_s$. The orders are initial and the required parameters belong to $N$. Boolean operations cause no trouble. For a quantifier $\exists y\,\psi$ choose $s<t<u<0$. For inputs in $N_s$ every witness requirement true in the expansion already has a witness in $N_s$ by §1. Thus the quantifier may range over $J_t$, which contains $N_s$ and has all its current members in $N_u$. Translate the matrix by induction for $u$ in place of $s$. The restriction on the quantifier is now an ordinary formula using the list. This proves the claimed equivalence in both directions. In particular no negation is being commuted with a one-directional approximation.

Each ordinary formula has an abstraction in the typed language. Consequently, on any finite product of specified lists $J_i$ with $i<0$, each subset definable in the expansion with parameters has a finite coextension in $N$. Take a common $s<0$ above those dates and all parameter supports, use the interpretation just proved, and apply finite restriction and uniqueness to the product in $N$. For products of $H_i$ the unique finite coextension is **old**, by the absolute finite power result in [finite-covers](finite-covers.md) applied at $0$. The interpreted formula agrees in $M$ on the whole product, since the lists have no additional members there and $N\prec M$. The same proof works on products of bounded initial intervals for either order.

A useful strengthening is closure under definable maps on these bounded domains. Given a function in the expansion definable with parameters and a domain included in such a product, all its values are in some common $N_s$, by elementarity of $\mathcal P_s$ and uniqueness. Hence they lie on a common later $J_t$. Restricting the graph to the resulting product therefore gives its whole finite coextension in $N$. For old inputs and old outputs, use $N_s\cap B=B_s$ to obtain the old version using $H_t$.

## 3. Induction and choice for formulas of the expansion

Every nonempty definable subset of $N$ has a $<_N$-least member, and the same holds for $B$ under $<_B$. Choose a member, restrict to a list containing it, use §2 and the minimum property of a finite list, and use initiality to conclude. Thus both orders satisfy induction for all formulas of the expansion, with arbitrary parameters. Each nonempty definable bounded subset also has a maximum by the same argument.

For every actual equivalence relation there is consequently an external transversal definable in the expansion, using the $<_N$-least member of each class. All of its restrictions to individual lists are admitted in $N$, with a finite coextension there. The statement for an entire sort has a different status. For the failed equivalence, the transversal itself cannot be admitted in $N$. In this example a definable system of restrictions consistent on all these internally finite pieces fails to give a single actual predicate. This last observation uses the assumed separation, and cannot itself establish its consistency.


## 4. Sizes of the initial pieces

Use $D^0$ from [natural-cuts](natural-cuts.md). Every individual $H_i$, $i<0$, has length in $D^0$. Each $J_i$ has length at most that of the corresponding list of candidate names $H_i^{\tau t}$. Map an output to its first singleton name to obtain an actual injection. Thus the lengths of both kinds of lists are old. All their initial pieces have old lengths too.

Conversely suppose the full sort is internally infinite in $N$. For every old number $n$ take in $N$ an injection from its predecessors into the sort by ordinary finite induction on $n$. Work in a common $N_s$ containing the parameters, with $n\in B_s$. Every predecessor of $n$ is in $B_s$, by the finite predicate argument of [natural-cuts](natural-cuts.md) §1 with the earlier bound $s$, or by shifting that assertion and using initiality of the finite covers. The injection therefore has range in $N_s$ by elementarity and uniqueness, so its range is covered by one later $J_t$.

For the order on $B$ assume the old sort is infinite in the trace. The trace has an injection from the predecessors of each old $n$ by trace induction. Its range is trace finite and is represented by an old finite predicate, hence is covered by an $H_i$ for some $i<0$. These are separate hypotheses for the two orders.

On the respective infinite sorts, external rank by the length of the strict prior segment now identifies the two list orders individually with $D^0$. The rank graph is definable in the expansion. For instance quantify over a finite predicate with ordered field agreeing in extension with the strict prior segment and a bijection to the predecessor field of the specified old number, preserving the order. For the comparison on a finite initial piece one uses its actual list graph. Every smaller rank occurs because these are finite linear orders internally, and cofinality of lengths was proved above. Consequently the expansion admits induction for all its formulas on $D^0$, using for example the order of the old natural-label sort and this rank identification. This conclusion concerns induction in the expansion. Comprehension by a predicate in $N$ was proved only for bounded pieces.
