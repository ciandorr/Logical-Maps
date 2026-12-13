# Long chains of possible events

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

Work with the relational types of C. Assume failure of Vicinity and no well-orderable wide family of truths. Thus for every true $u$ some true $v$ has $\Diamond(u\land\neg\Diamond v)$, and every well-orderable family of true propositions has a common true refinement. Assume RC at the starting point. Only its instance at $t$ is needed through §2. All order lengths and functions are internal unless explicitly described otherwise.

## 1. A fixed comparison on propositions

Write $p\le q$ for $\Box(p\to q)$ and put
$$
   x\prec y\quad\longleftrightarrow\quad
          (y\le\Diamond x)\land(x\le\neg\Diamond y).
$$
In this notation $x$ is earlier in the order. An occurrence of $y$ allows a further occurrence of $x$, and an occurrence of $x$ precludes any further $y$. The orientation in the first conjunct matters. Each comparison persists by 4. Transitivity follows from S4. On possible propositions the relation is strict, and comparable distinct elements are necessarily incompatible.

Fix a true $g$. For each true $b\le g$ put
$$
             D_b(x)\quad\longleftrightarrow\quad x\le g\land x\prec b.
$$
Each member is possible and lies entirely in the currently false region $c_b=g\land\neg\Diamond b$. Also $b\le\Diamond x$ for each member. Membership as an entity in the displayed field persists, and each strict comparison in the field continues to distinguish its original two labels throughout $b$.

**Theorem.** Every actual well-order on a field of any type is isomorphic to the restriction of $\prec$ to an admitted subfield of some $D_b$. The parameter $b$ can be chosen after the well-order is given. This is one raw comparison at type $t$, independent even of the type of the labels of the original well-order.

## 2. Construction

Let $(A,r)$ be the chosen well-order. By Reaching.realize there is a true $p$ for which all members of $A$ are modally accessible for $p\land r$. Use Blocks.fromAccessible at $t$ with this relation. Since $p$ holds, this gives ordinary dependent choice on $A$ for requests depending only on current agreement of the earlier rows. Neither the solution graph nor the choice principle is boxed.

Call $x$ eligible if $x\le g$, $\Diamond x$ and $x\le\neg\Diamond u$ for some true $u$. For each eligible $x$ some true $v$ satisfies $x\prec v$, for instance $v=u\land\Diamond x$. If $x\prec v$ and $z\le v$, then $x\prec z$ by monotonicity of possibility. For each true $w\le g$ there is an eligible $z\le w$, by taking $z=w\land\neg\Diamond u$ from failure of Vicinity.

Request at each position an eligible $z$ with $x\prec z$ for each unique eligible output $x$ of an earlier row. In this prescription use only rows that have exactly one output, which also passes the eligibility test. This makes the request meaningful for every proposed history. Its dependence on those rows is extensional.

For seriality, at each earlier position with such an output choose a true $v$ with $x\prec v$, and use a vacuous requirement on other rows. This is a current graph by the membership selector at $t$. Its image is well-orderable by least preimages, so there is a true $w$ refining all the chosen truths and $g$. Any eligible $z\le w$ works. After dependent choice every row has exactly one eligible output. Apply the same common-refinement argument once to all the rows and intersect with $g$ to obtain $b$.

The graph now maps $A$ to $D_b$ and preserves strict comparison. It is one-to-one, since equal labels cannot be strictly related as possible propositions. It reflects comparison by linearity of $r$ and asymmetry of $\prec$ on possible propositions. Its image has the required order. At every later $b$ occurrence all the old labels remain possible, pairwise distinct and in the same relative order. This last statement concerns the transported labels. It does not identify the extension of the transported image predicate.

## 3. Using boundedness of the guards

In particular $t$ itself admits copies of all actual well-orders, and so does the field of false propositions under each true $g$. By [no-long-order](no-long-order.md) §1 the comparison of lengths at base type $t$ has every ordinal position $\Omega$. One can even use **unary predicates on propositions** as the labels for these positions, by testing whether $\prec$ well-orders their current extension in the possible propositions. Each length occurs by §1. The equivalence of equal length on these predicates, with singleton classes off the eligible predicate field, has no transversal. Such a transversal would give an actual well-order of every length in sequence, which would itself have to occur as a proper initial segment of that order. Here one uses that the strict initial parts of an eligible field are themselves eligible and represent exactly the earlier lengths.

Suppose the field of true $b\le g$ is bounded in the sense of [no-long-order](no-long-order.md) §2. Then one $b$ works for **all** order lengths in §1. Otherwise for each $b$ there is an omitted length. By restriction to initial segments this is a strict bound on every length occurring there. Choose one bounding code for each $b$ by RC and take a common strict bound by boundedness. Section 1 applied to this last code is impossible. Equivalently this is the reasoning of CofinalPart.press with the comparison of lengths as the ambient prewellorder.

Now the length equivalence already fails on the predicates whose extensions lie in one fixed $D_b$ and are well-ordered by $\prec$. These are properties of propositions supported in $c_b$ as arguments. The properties themselves can have nonempty current extension. In particular there is no conclusion of failure on $I_g(t)$ from this argument.

## 4. Size even in the presence of TC on empty predicates

Continue with this fixed $b$. Suppose $I_g(t)$ is bounded for $\Omega$. This also gives boundedness of the field of true refinements of $g$ used in §3 by constant predicates of $g\land\neg h$. Then no well-orderable subfield of $D_b$ contains $\prec$-chains of all actual lengths. In particular, $D_b$ and the Boolean interval below $c_b$ are not well-orderable.

Indeed for well-orderable $T\subseteq D_b$, every predicate necessarily supported on $g$ and $T$ has the form $L(Y)\Delta Z$ with $Y,Z\in I_g(t)$ by [ranked-blocks](ranked-blocks.md) §4. This field of predicates is bounded by the product and image rules. If $T$ contained chains of all lengths these predicates would give them all in extension by intersecting any chosen predicate with $g$ and $T$. RC would assign codes for these lengths, contradicting boundedness.

A stronger conclusion holds if also $I_g(t t t)$ is bounded, with $t t t$ the type of the pair marks $\lambda a b.(a=i\land b=j)$ for propositions. No well-orderable field of possible propositions $Y$ is dense under necessary implication below $c_b$. In detail, for every such $Y$ there is a possible $d\le c_b$ with no $y\in Y$ satisfying $y\le d$. Otherwise fix any of the chains of §3. Choose a refining element of $Y$ for each of its members by RC. Distinct members yield distinct choices by incompatibility. Hence all actual well-orders inject into $Y$. Copying the well-orders via the injections gives actual lengths cofinal in $\Omega$ on subsets of $Y$. But the field of pairs from $Y$ is well-orderable, so the preceding two-empty-predicate argument on this field using $I_g(t t t)$ bounds all possible lengths of orders on subsets of $Y$. This contradiction proves the claim.

Density in the weaker relation $y\le\Diamond d$ from [false-regions](false-regions.md) §9 is not excluded by this calculation. In fact $b\le\Diamond x$ for every $x\in D_b$, even though those $x$ can include long pairwise disjoint sequences. The distinction prevents using ordinary disjointness to pass to the weaker density statement.

## 5. Verification

[EventOrder.lean](../lean/EventOrder.lean) proves 23 statements including the serial request, guard consolidation, injectivity, preservation of distinctness throughout $b$ and the comparison equivalence. Both repository checks pass. Sections 3 and 4 use ordinary mathematical arguments with the stated boundedness hypotheses and the earlier results. These conclusions apply conditionally to any separation in the case without a wide well-orderable family, since the published Vicinity implication excludes Vicinity there.
