# Preserving predicted truths during descent

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

Continue [guarded-orders](guarded-orders.md) under the hypotheses of §§3–4 there. At the designated point RC holds, an equivalence on $\sigma$ lacks a transversal, and every well-orderable family of truths has a common true refinement. We have the forest $A=U_g$ with relation $r$ on nodes of type $\nu$ for a true active $g$. The positions of the height comparison are all actual well-order lengths. The field of true guards below $g$ and $I_g(\nu)$ are bounded for lengths. Write $\Box_p v=\Box(p\to v)$ and $p\le v$ for $\Box_p v$. Height is always evaluated by comparing the current predecessor orders, using admitted isomorphisms. The whole proof works with the indicated formulas for one fixed list of types.

## 1. Result

Let $G(x,v)$ be **any** admitted relation supplying at least one true proposition $v$ on each current node $x$. There exist one true $p\le g$, a field $B$ of nodes and an actual height bound $\beta$ with all the following properties.

* $B$ is initial for the forest order and contains nodes of every height.
* Every member of $B$ continues to be a member. Necessarily, at a $p$ occurrence each member $x$ of $B$ admits a $G(x,v)$ with $v$ true and $\Box_p v$. This includes entries that arise after transport. If an actual $G$ is single-valued in its true outputs, each resulting $\Box_p v$ for a current node concerns the original value.
* Fix a height $\alpha\ge\beta$, and put $T=\{x\in B:\operatorname{ht}(x)=\alpha\}$ in current extension. For every $x\in T$ and every true $u$ there exists $z\in T$ such that
$$
               \Box_{g\land\neg u}\,r(z,x).
               \tag{1}
$$
  In particular the truths
$$
          g\land\neg r(z,x),\qquad
          g\land(\operatorname{ht}(z)=\operatorname{ht}(x)),
               \quad z\in T,
               \tag{2}
$$
  give two bases of all truths, with $x$ held fixed. A basis here is an admitted family of truths with some member necessarily implying each given truth.
* No such $T$ is well-orderable. More strongly, $G$ cannot protect even this single height class in the sense that for every two of its members every pair of true output guards would force equality of their heights whenever both guards and $g$ hold.

The order of the quantifiers is important. The guard assignment comes first. The field and cutoff may depend on it. No assertion that every preassigned single height defeats every assignment is intended. Indeed for one fixed height one can use a fixed reference node of that height to choose conditions for agreement with the reference.

## 2. Proof of the cofinal field

Let $x\preceq y$ mean $x=y$ or $r(x,y)$. For any condition $p$ set
$$
  M_p(y)=A(y)\land\forall x\in A\,
       (x\preceq y\to\exists v\,(G(x,v)\land v\land\Box_p v)).
$$
This is monotone on strengthening $p$. Every node belongs to some $M_s$ with $s\le g$ true. In fact the closed lower cone of $y$ is a well-order. Use RC at $t$ to make the indicated choices of true outputs on it, and take a common true refinement of their image since it is well-orderable by least preimages. Intersect with $g$.

Without the persistence clause one could work with $M_s$ itself. Instead let
$$
              B_p(y)=A(y)\land\Box_p M_p(y).
$$
For $s$ as above, take $p=s\land M_s(y)$. At each $p$ occurrence we have $M_s(y)$ and $p\le s$, since the latter comparison is itself boxed. Thus $M_p(y)$ there. This proves $B_p(y)$ at the starting point. Membership in $B_p$ persists by 4 and persistence of $A$. If $r(x,y)$ holds with $B_p(y)$, that comparison persists throughout $p$, and transitivity makes $M_p$ initial at all points. Hence $B_p(x)$. These verifications give the claimed later tests also for new entries on the lower cones.

If all the $B_p$ for true $p\le g$ had bounded heights, use RC to select one bounding node for each. The graph on the bounded guard field has an upper bound in the forest by [guarded-orders](guarded-orders.md) §4. This contradicts coverage of all nodes by the fields. Fix $p$ with cofinal $B=B_p$. Initiality supplies all heights.

The height bound property for maps on $I_g(\nu)$ remains true with $B$ as target. Simply increase any bound to a strictly higher node in $B$. The predecessor-matching condition for positions is inherited by initiality. Apply the argument of [guarded-orders](guarded-orders.md) §4 entirely within $B$. Its single threshold gives $\beta$. For $x\in T$ apply the same-height predecessor result to $c=g\land\neg u$, a false proposition below $g$. This gives (1).

## 3. Consequences within one level

The two propositions in (2) are true at the starting point. In the forest a strict comparison forces distinct current heights wherever that comparison holds, by initial segment comparison. Thus each proposition in (2) implies $u$ necessarily for the $z$ in (1). This proves the basis assertions.

If $T$ were well-orderable the first family in (2) would have a common true refinement. It would imply all truths necessarily, contradicting failure of Vicinity. For the protection assertion, each $z$ and $x$ admits original $G$-outputs refined by $p$. A protecting family would make $p$ refine all propositions in the second family in (2), with the same contradiction.

In particular for every possible false $c\le p$, the strict relation $\Box_c r$ is serial downwards on $T$. The downward chain in an action model can be chosen entirely among labels whose designated tests were true here and hold at every $p$ occurrence. There is even an admitted graph at the original point choosing such a predecessor on $T$ by RC. Its persistence at $c$ does not follow. The definition of $T$ involves a comparison of current heights, and the new edges at $c$ themselves show that these old labels no longer all have the same height.

One can also arrange at the starting point a list of any well-ordered length whose successive conditions from the first family in (2) form a strictly decreasing chain under necessary implication. Given earlier entries, take a common true refinement of their associated conditions. Refine strictly by failure of Vicinity, and then use the basis. This is a current-history dependent choice request. For arbitrary histories use only unique outputs in $T$ on the earlier rows. The proof of EventOrder.dc applies with RC at the node type. Hence such lists need no common refinement chosen as a function of the whole class of positions.

## 4. Signed truth and graph tests

For an arbitrary predicate $P$ on nodes, use as output at $x$ the true one of $P(x),\neg P(x)$. On the $B$ produced in §2, necessarily at $p$ occurrences
$$
   P(x)\to\Box_p P(x),\qquad
   \neg P(x)\to\Box_p\neg P(x).
$$
For a graph assigning a unique value $a$ to each $x$ one can instead output the true proposition that the row is precisely the singleton of $a$. At $p$ points where the row may be undefined or nonunique, include an appropriate true default in the definition of the graph test for those cases. The test on an original $x$ preserves the entire singleton row, including against extra values at new points.

A finite collection of such tests can be combined by conjunction. One may also require persistence of all signed tests on comparable pairs, or on any fixed finite arity of tuples drawn from each closed cone. The cone and its finite powers are well-orderable. For each $y$ choose a common true refinement for the indicated tests on its cone, by RC on true guards, then use those refinements as the prescribed outputs. For example $P(a,b)$ can be required to keep its truth value on every pair from a current cone in $B$. The repeated pointwise test on $B_p$ also works later, since there the common refinement itself satisfies the defining requirements. This extension uses only a fixed finite number of sorts and formulas at a time.

## 5. Verification boundary

[CofinalPart.lean](../lean/CofinalPart.lean) verifies the cofinality argument with $M_p$, transfer to initial cofinal fields, and the uniform descent conclusion. [SettledField.lean](../lean/SettledField.lean) checks strengthening to $B_p$, persistence, inheritance, cofinality, and the signed test. [HeightBasis.lean](../lean/HeightBasis.lean) checks (1), the two bases, failure of well-orderability, and the obstruction to protection. Their 32 theorems passed both repository audits. As in [guarded-orders](guarded-orders.md), the hypotheses that height is a positional comparison, that strict order implies different heights, and the applications of boundedness come from ordinary internal comparison and the previously described mathematical arguments. The extensions to arbitrary lists and multiple graph tests in §§3–4 here are mathematical consequences.

The result only settles tests specified **before** $p,B,\beta$ are obtained. To turn it into a contradiction by modal induction one would need an admitted property that has predecessors satisfying that same property at later points wherever it holds. One cannot simply include membership of the eventual $T$ or the eventual descending graph in the input tests. Doing that with a previously obtained $T$ permits the next cutoff to exceed its height.
