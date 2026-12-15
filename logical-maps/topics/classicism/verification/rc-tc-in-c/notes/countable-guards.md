# Countable guard refinements and external coding by reals

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

Work in an ambient universe of ZF with dependent choice, not necessarily the full axiom of choice. An action model of C and its evaluation operations are given there. Use the unboxed membership selectors at the designated point. Suppose the membership selector $K$ and a failed equivalence $E$ on $\sigma$ are fixed, and take a true guard $g$ throughout which that data works. The choice of $g$ is available as in [universal-forest](universal-forest.md). All ordinals and countability claims below are made in the ambient universe.

## 1. Result

Impose the following hypotheses on a proposed countermodel.

1. At every reachable active point, every countable subset of its $\sigma$ domain is the extension there of an admitted predicate. At the root also assume that every countable binary relation on that domain is admitted in extension.
2. There is no injection from $\omega_1$ into the root $\sigma$ domain.
3. At the root any countable family of true propositions below $g$ has a true common refinement. Refinement means necessary implication.

Then on the true guards $p\le g$ the ordinal function $p\mapsto h(p)$ giving the actual length of $H_p$ is monotone under strengthening, always countable, and unbounded in $\omega_1$ **below every true guard**. In particular the true propositions cannot have a countable cofinal basis under strengthening.

Assume also the membership selector at $t$, available by RC. There is a single defined function of the data sending $p$ to a true $q\le p$ with $h(q)>h(p)$. If there is in addition a specified operation choosing a true common refinement for every descending family of true guards indexed by a countable nonzero limit ordinal, there is an injection of $\omega_1$ into the truth domain. One sufficient condition for this last operation is existence of infima in the algebra of propositions for the indicated families, since by 3 such infima are true. No axiom of choice in the surrounding universe is needed to choose between multiple lower bounds in that case.

Consequently, in a universe with no injection of $\omega_1$ into the reals, if both the truth and failed domains inject into the reals, hypotheses 1 and 3 together exclude this extra operation. The same conclusion applies when the ordinary countable intersections of true guard events are represented by propositions. Without the extra operation, the injection conclusion is not established here.

## 2. Countability and natural-number labels

Use the universal forest of raw base $\sigma t$. At a reachable active point the current height $H_g$ is a nonempty internally well-ordered initial chain without a last element, by [current-height](current-height.md) §3. There is an admitted current graph injecting $H_g$ into the failed type $\sigma$. Use modal recursion on the forest, asking on $H_g$ for elements in fresh classes using the fixed $K$. The nonempty selected rows have distinct classes on this chain. Their union is a partial transversal, so some class is missed, and each row on $H_g$ is inhabited. This part uses comparability at the current point alone. The same construction works for $H_p$ at the root for each true $p\le g$.

If any of these well-orders is externally ill-founded, use dependent choice on a nonempty subset with no least element to obtain a strictly descending sequence. Its range of labels in $\sigma$ is an admitted set by 1. Pull it back by the graph, restricted to the chain. This gives an admitted nonempty set with no least member, a contradiction. Thus these are actual external well-orders. By 2 each $H_p$ at the root has countable length, via the injection just proved.

There is a single formula $N$ on nodes, using $g$, which throughout the active cone picks out exactly the first $\omega$ positions of $H_g$. Require that the node be in $H_g$ and that every member up to and including it have an immediate predecessor or be first. This uses external well-foundedness and the fact that the order is a nonempty limit. Moreover every active arrow carries the $n$th position exactly to the $n$th position.

For this last assertion, let $a_n$ be the $n$th position. Its cut $C_{a_n}$ is the singleton join on $g$ of the current $a_i$ for $i<n$. This join is just the finite disjunction of the guarded singletons, an identity holding as predicates. Therefore at the target the cut has exactly the transported earlier positions. These remain distinct by persistence of strict comparison. The transported node is still a forest member. Its cut has weak inextensibility at the target by the same finite identity, so it is in $H_g$ there and has exactly the asserted finite rank. This applies also for $n=0$. Hence the field $N$ has no new members at all along active arrows.

At the root every countable relation on positions of $H_g$ and $H_p$ is available in extension, by using the two admitted injections to $\sigma$, the countable binary relation hypothesis and pullback. Only relations between the indicated fields are meant, and the graphs of those injections need not stay fixed at later points.

## 3. The successor step

Let $p\le g$ be true. Take any bijection $f:N\to H_p$ at the root. Both orders have countably infinitely many positions by §2. Let $F$ represent its actual graph using that same section. For each $i\in N$ form the true proposition
$$
          p\land \forall x\,\big(F(i,x)\leftrightarrow x=f(i)\big).
$$
Here $f(i)$ denotes a fixed parameter, and the graph is chosen empty outside $H_p$ at the root. By 3 there is a true common refinement $q\le p$. At every $q$-point reached from the root the predicate
$$
           S(x)=q\land\exists i\,(N(i)\land F(i,x))
$$
picks out exactly the transported values of $f$, since each member of $N$ there is the transport of one of the original $i$. The displayed diagram truths ensure that each such row at the target has precisely its prescribed value. Thus $S$ is the singleton join of the current $H_p$ on guard $q$. It contains every prescribed value throughout $q$, and any predicate containing all the values throughout $q$ necessarily contains $S$, even off $q$ where $S$ is empty.

By [current-height](current-height.md) §5 we have $h(q)>h(p)$. That argument gives an actual order embedding with image bounded by a target node, so the strict comparison is valid externally as well. The non-strict comparison for any true strengthening is given in the same section.

If a selector at $t$ is fixed, use it on the predicate of $q$ defined by
$$
        q\ \land\ \Box(q\to p)\ \land\ I_{H_p}(q).
$$
The last condition asserts existence of the indicated singleton join, a typed formula. It does not mention our arbitrary external bijection. The selected $q$ is unique for each $p$, and gives a uniform successor in the ambient universe. Only the existence of a working $q$ was obtained using a particular bijection.

## 4. Limit steps

Unboundedness below a fixed true guard uses just the first three hypotheses and dependent choice. Induct on countable $\alpha$ to find some true refinement of height at least $\alpha$. The successor step is §3. For a nonzero countable limit choose one cofinal sequence of smaller ordinals and use countable choice to find refinements attaining those bounds. A common refinement by 3 works by monotonicity. This proves unboundedness without any fixed sequence of choices of length $\omega_1$. A countable cofinal basis is impossible since the supremum of countably many countable ordinals is countable under dependent choice.

For the injection conclusion, use the successor operation in §3 and the specified operation at limits. Starting at $g$, ordinary transfinite recursion through the countable ordinals gives $p_\alpha$ refining each earlier $p_\beta$. If $\beta<\alpha$ then $h(p_\alpha)\ge h(p_{\beta+1})>h(p_\beta)$. Thus this is the desired injection. Countable directedness alone was not used to assert that the choices at all limit ordinals can be made simultaneously.

## 5. Verification boundary

This is a semantic argument. It uses the existing forest, modal recursion and guard-height results. There is no assumption that C by itself admits all countable subsets, or that truth is closed under countable conjunctions. The application to a choiceless construction needs the injections coding the sorts and the indicated operation in that same universe. Merely giving a surjection from the reals onto each sort would be a different hypothesis.
