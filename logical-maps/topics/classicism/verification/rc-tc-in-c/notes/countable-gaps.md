# Missing countable meets of truths

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

Assume the standing hypotheses of [pressing-down](pressing-down.md) §1. Suppose the **weak** assignment $b$ of [ordinal-bounds](ordinal-bounds.md) §1 exists, i.e. $b$ assigns positions to true propositions, and
$$
 \forall\alpha\ \exists p\quad
        p\land\forall q\,(q\land b(q)\le\alpha\to p\le\Diamond q).
                                                               \tag{1}
$$
Here $p\le q$ on propositions means $\Box(p\to q)$, while $\le$ on positions is ordinary comparison. As elsewhere all positions and bounds can be quantified by codes. We do not suppose that $b$ itself is defined on positions. The strong assignment implies (1).

## 1. Statement

There is an admitted, strictly decreasing sequence $u_0,u_1,\ldots$ of truths on the internal Peano system, each satisfying $u_n=\Diamond u_n$, with **no greatest lower bound even among all propositions**. It has a common true lower bound. Its complements are persistent, currently false, and increasing without a supremum. Taking successive differences gives a sequence of pairwise incompatible possible false conditions without a supremum, every finite prefix having a supremum. The whole sequence of differences lies below one persistent false proposition. The starting truth $u_0$ can be required to imply $\Diamond a$ necessarily for any prescribed true $a$, or simultaneously for any given family of truths whose $b$-values have a bound.

The cuts involved can be indexed by positions in a way independent of the particular sequences. We give the precise quantifiers below. No assumption of protection of length equivalence or visibility of false regions is used.

## 2. The cuts

Let $T$ be the field of true propositions satisfying $\Diamond u\le u$. They are exactly the currently possible propositions of the form $\Diamond p$ up to identity, by S4 and Intensionality. Each such $u$ is true. For each position $\lambda$ put
$$
 \mathcal U_\lambda=\{\Diamond q:q\text{ true},\ b(q)<\lambda\}.
$$
This is an actual field. The set of lower bounds has a true member by (1), and can be restricted to $T$ for finding a greatest one. Indeed for any lower bound $v$ we have $\Diamond v\le\Diamond q$ for all the indicated $q$, by 4. If $v$ is possible, $\Diamond v$ is in $T$. Impossible $v$ is bottom. Therefore a greatest lower bound in $T$ works in the full algebra. Conversely a greatest lower bound in the algebra is true because of the true lower bound and is equal to its own possibility.

**Claim.** There is a position $\gamma$ such that $\mathcal U_\lambda$ has no greatest lower bound for **every** $\lambda>\gamma$.

For if the positions where a meet exists were cofinal, form the graph of all existing meets by the order test in the proposition algebra. It is functional as entities, since mutual necessary implication gives identity. The field of values is well-orderable by first occurrence in the comparison of positions. In detail, each value has a least position realizing it, different values have different first positions, and every nonempty subfield of values has a least such first position by §1 of [pressing-down](pressing-down.md). These are admitted tests on the values by quantification over the codes. Thus the meets have a common true refinement $v$ by the standing assumption. For each true $q$, choose a position above $b(q)$ at which the meet exists. This gives $v\le\Diamond q$. Thus $v$ witnesses Vicinity, contradicting the implication with a single RC instance from Logical Maps. This proves the claim.

## 3. Countable coinitial subfamilies

For a position $\beta$ define
$$
 f(\beta)=\min\{b(\Diamond p): p\text{ true},\
                       \forall q\,(q\land b(q)\le\beta\to p\le\Diamond q)\}.
$$
The minimum exists by (1) and least positions. Its value as a position is independent of a code for $\beta$. Call $\lambda$ closed for $f$ if $f(\beta)<\lambda$ for each $\beta<\lambda$. Whenever $\lambda$ is closed for $f$ and has a strictly increasing admitted $\mathbb N$-sequence of positions $\beta_n$ with supremum $\lambda$, $\mathcal U_\lambda$ has a countable coinitial subfamily. Choose the witnessing $p_n$ for $f(\beta_n)$ by RC on propositions applied to the given sequence. Put $w_n=\Diamond p_n$. Then $b(w_n)=f(\beta_n)<\lambda$ and $\Diamond w_n=w_n$, so $w_n\in\mathcal U_\lambda$. For $q$ with $b(q)<\lambda$ choose $n$ with $b(q)\le\beta_n$. Then $w_n\le\Diamond q$. Hence the lower bounds of the sequence and of the whole family are identical.

There are many such positions. In fact for any initial threshold $\theta$ there is one rule $G$ in the sense of [pressing-down](pressing-down.md) §2 such that every $\lambda\in C_G$ is above $\theta$ and closed for $f$. At a nonempty finite history take as bound a position strictly above $\theta$ and all $f(\beta)$ for $\beta$ strictly below the last played length. Such a bound exists by the well-ordered field displaying the strict predecessors and RC on codes. Use RC to assign one bound code to each history, including a bound above $\theta$ at the empty history. Along a passing play, each $\beta$ below the limit lies below a played length. The next move strictly exceeds $f(\beta)$. This proves closure. In particular take $\theta$ at least $\gamma$ from §2, and at least any prescribed initial bound for $b$.

To make the sequence strictly decreasing, begin with any $w_n$ for which $\beta_n$ exceeds the prescribed initial bound. At each step with current value $w_j$ there must be a member of $\mathcal U_\lambda$ strictly below $w_j$. Indeed sufficiently late $w_m$ satisfy $w_m\le w_j$ by applying their defining inequality at $w_j$. If they were all equal to $w_j$ past that point, coinitiality of each tail would make $w_j$ the meet. Choose the first $m>j$ with $w_m<w_j$. Iterate this function by ordinary recursion. The new indices are unbounded by induction, hence the same coinitiality argument applies. This proves §1. A common true lower bound can be replaced by its possibility, so its complement is a single persistent false upper bound for all the successive differences. To get the differences including the initial complement, use $\neg u_0$ and $u_n\land\neg u_{n+1}$. One may start with $u_0$ strictly below $\top$ by dropping the first entry. The finite union through each index is exactly the complement at that index by induction, so these differences have no supremum.

This result also follows for some sequence by using the extension of [pressing-down](pressing-down.md) §4. Its first new position $\lambda$ is above $\gamma$ and closed under $f$ by elementarity on old codes, and has an admitted cofinal sequence. The internal construction gives a sequence in the extension, so the existential conclusion holds back in the original model. The proof with $G$ gives the sharper uniform statement in that model.

## 4. Recognizing the old filter at a first new position

Take $M\prec N$ with first new $\lambda$ from [pressing-down](pressing-down.md) §4. All parameters, including $b$, come from $M$. In $N$, for any proposition $s$,
$$
 \exists u\in\mathcal U_\lambda\ (u\le s)
   \quad\Longleftrightarrow\quad
 \exists v\in T(M)\ (v\le s).                                    \tag{2}
$$
The right-to-left implication uses $v=\Diamond v$ and $b(v)<\lambda$ on old $v$. For the other implication write $u=\Diamond q$ with $b(q)<\lambda$. Take a code in $M$ for $\beta=b(q)$, even when $q$ itself is new. Choose a witness $p$ in $M$ for (1) at this $\beta$. Elementarity makes the requirement on $p$ true **also for all new** $q$ with $b(q)\le\beta$. Thus $\Diamond p\in T(M)$ refines $u$.

This gives a definition over the imaginary $\lambda$ of the filter on the right of (2), even in cases where the old part itself is not definable. Dually the common lower bounds of $\mathcal U_\lambda$ are precisely those of $T(M)$. There are true lower bounds, by (1) in $N$ with $\alpha=\lambda$. No such truth can be uniquely definable in $N$ from $M,\lambda$, by [pressing-down](pressing-down.md) §5. An old truth refining all $T(M)$ would witness Vicinity in $M$. This is a second proof that the meet fails here. By §3 the right side of (2) has a coinitial internal countable sequence in $N$. This does not put an internal countable sequence of old **entities** in $N$, as the choice of an old refinement of an entry in the proof of (2) was external.

For the strong assignment there is an identical result with $q$ in place of $\Diamond q$ in the definition of $\mathcal U_\lambda$, and $F(M)$, the entire old truth field, in place of $T(M)$. In that version a true lower bound at the source guarantees an elementary transport on $M$ whenever retained. The weak version guarantees preservation of all old necessary and possible tests, hence also injectivity on old parameters by necessity of identity. To check this for possibility of any old formula, take its old value proposition $x$. If possible, $\Diamond x$ is an old member of $T$, and impossibility already persists.

The test (2) itself does not produce a canonically chosen truth in the filter of lower bounds. In particular applying a selector to a predicate obtained by using one label for $\lambda$ need not be invariant under replacement of that label.
