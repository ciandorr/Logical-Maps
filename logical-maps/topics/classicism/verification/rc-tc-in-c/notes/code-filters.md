# A second proof of pressing down with prescribed cofinality

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

Use the standing hypotheses, comparison $H$ and conventions of [pressing-down](pressing-down.md) §1. The rules and the positive fields defined below are different tests from those of that note. This argument avoids histories of finite length entirely. The new test permits choosing the cofinality of the first new position and is normal for the same kind of regressive maps.

## 1. Rules on well-orderable fields

A state is a predicate entity $D$ on the code type with well-orderable current extension contained in $H$. A rule $F$ is an admitted graph on states assigning one code $F(D)\in H$ to each. The whole argument allows the rule to distinguish coextensive states.

For a code $x$, let $C_F(x)$ mean there is an admitted, nonempty family $S$ of states satisfying

* $|F(D)|<|x|$ and $|i|<|x|$ for all $D\in S,\ i\in D$, with the first clause required even at an empty state.
* For any $D\in S$ and any $|z|<|x|$, there is $E\in S$ containing the current extension of $D$ and containing some $i$ with $|i|=|z|$.

This test depends on $x$ only through position. Fix any admitted field $A$ with an admitted map $\rho$ into positions. Call it positive here if for each rule $F$ there is an $a\in A$ with $C_F(x)$ at $\rho(a)=|x|$. This is an admitted test on $A$. Choosing one presentation per $a$ by RC is harmless. We may also use relations giving all the presentations. As before, bounded ranges are not positive, using a constant rule.

For a family $F_i$ indexed by a field bounded for $\Omega$, choose a rule $G$ strictly bounding all the $|F_i(D)|$ at each state. This is possible by boundedness and RC on codes. The same $S$ witnessing $C_G$ witnesses $C_{F_i}$ for each $i$. Thus a positive field covered by an admitted family of subfields with such an index set has a positive cell. Otherwise choose the $F_i$ witnessing failure by RC on rules and apply the bound construction. Finite partitions are included. Also the intersection of a positive field with the test $C_F$ remains positive, using the same argument for any two rules.

## 2. The diagonal step

Suppose a position $f(a)<\rho(a)$ is given at each $a\in A$, where $A$ is positive. If all fibres were nonpositive choose, **for each code $i$**, a rule $F_i$ avoiding the positions $\rho(a)$ with $f(a)=|i|$. At a state $D$ choose $G(D)$ strictly bounding
$$
                       |F_i(D)|,\qquad i\in D .
$$
The index $D$ is well-orderable and hence bounded for $\Omega$, even though the field of all states is not assumed bounded. Use RC again.

Take $a\in A$ and an $S$ witnessing the test for $G$ at $\rho(a)$. The second clause from §1 shows some member of $S$ contains a particular $i$ with $|i|=f(a)$. Now use
$$
                        S_i=\{D\in S:i\in D\}.
$$
It is nonempty. The second clause is inherited since the larger states contain all current members of the smaller one. And $|F_i(D)|<|G(D)|<\rho(a)$ throughout $S_i$. Thus this subfamily witnesses the test for $F_i$ at $\rho(a)$, a contradiction. The argument retains the same $D$ as an entity in the bounding inequality and the definition of $C_{F_i}$. It never needs invariance of the rule under replacing $D$ by a coextensive predicate.

## 3. Many positions pass each test

Fix any actual nonempty well-order $(J,<)$ without last member. For any rule $F$ and any initial threshold, there is a position $\lambda$ above the threshold with $C_F$ and an admitted strictly increasing map from $J$ into positions below $\lambda$ cofinal in $\lambda$. Thus the class of positions having such a map is positive. No regularity assumption is needed for this formulation.

Construct pairs $(D_j,x_j)$ for $j\in J$ by the current-history dependent choice along this order from [false-regions](false-regions.md) §2. A pair is coded by its equality predicate on the two inputs. Require $D_j$ to be a state containing each earlier $D_i$ in current extension and also the codes of all strict cuts of each earlier displayed $x_i$. Require $|x_j|$ to be above all earlier lengths, the initial threshold, $|F(D_j)|$, and the lengths of all entries of $D_j$.

Here are details checking seriality and the dependence on histories. On an arbitrary history, use only earlier indices with a unique pair output whose components are a state and a valid code. The chosen pairs are given as entities in the rows, so the family of their states is given by a functional graph. The union of those states is well-orderable now. Choose well-orders by RC where needed, form the well-ordered sum and use first preimages. This is also the well-ordered cover result of [OrderedCovers.lean](../lean/OrderedCovers.lean). The union of the strict cuts is well-orderable for the same reason, using the order on each $x_i$ and the term assigning its cuts. The union of those two fields has a predicate by existential abstraction. Permit **any** state containing these fields, with no instruction to use one particular abstraction as the argument of $F$. For this chosen state, the required lengths have a strict bound by well-orderability of its extension, the earlier index order and the bound on well-ordered images. So a next pair exists. The request thus uses the past only through its current rows, even if $F$ is sensitive to the intension of its input. The DC result applies, and all rows in the resulting solution have valid outputs.

Take the least upper bound of the $|x_j|$, available by bounding the well-ordered image. Each $|x_j|$ is strictly smaller since $J$ has no last element. Let $S$ be the actual field of entities $D_j$. For $D_j\in S$ and any position below the limit, choose $i>j$ with $|x_i|$ greater than that position and $k>i$. Then $D_k$ extends $D_j$ and contains a cut of $x_i$ at the required position. This proves the second clause of §1 and the first was arranged directly.

For $J=\mathbb N$ this recovers the cofinal sequence used in [pressing-down](pressing-down.md) §4. At an arbitrary $J$, use the field of codes having a strictly increasing cofinal $J$-sequence as the initial positive field for the countable construction of that section. Sections 1–2 give exactly its partition and regressive requirements. This yields the first new position with the prescribed cofinal sequence, while preserving all old bounded fields as before. In the ordinary internal sense it has the same cofinality as $J$. For example if $J$ is an infinite regular initial length, a shorter cofinal sequence in the new position would give a cofinal map into the old copy of $J$ by taking the least index above each of its terms. This contradicts regularity there by elementarity on $J$. No assertion of regularity of an external order is made.

## 4. Consequence for the missing meets

Assume in addition the weak assignment in [countable-gaps](countable-gaps.md). For any actual **infinite regular initial length** presented on $J$, that note's missing meet can be realized by a strictly decreasing sequence indexed by $J$ with no shorter coinitial subfamily. This is conditional on the given regular length. In particular it does not postulate any regular initial length above the internal natural numbers.

For a countable model take the extension just built at $J$, with $\lambda$ its first new position. Use $\mathcal U_\lambda$ from [countable-gaps](countable-gaps.md), given by open truths $\Diamond q$ with $b(q)<\lambda$. This family is coinitial in the upward closure of the old open truths by (2) of that note, and has no meet. Its coinitiality in the extension is exactly that of $J$, in the following sense.

Each $\beta<\lambda$ is old. Choose in $M$ a truth $v\in T$ strictly refining **all** $\Diamond q$ with $b(q)\le\beta$. Take a common open lower bound from (1) of [countable-gaps](countable-gaps.md), then strictly refine it inside $T$ using failure of Vicinity. In fact any $w\in T$ admits a smaller member of $T$, since otherwise its intersection with every member of $T$ would be itself, giving Vicinity. $T$ is closed under binary intersection by monotonicity of possibility. Now the displayed strict refinements by $v$ still hold in the extension, even on the new inputs satisfying the bound, by elementarity. Also $b(v)<\lambda$, so $v$ belongs to $\mathcal U_\lambda$.

If a shorter well-orderable family in $\mathcal U_\lambda$ were coinitial, use RC to choose witnessing $q$ at each index. The positions $b(q)$ have a bound $\beta<\lambda$, by regularity and the given cofinal $J$-sequence. The preceding paragraph gives a strict lower bound for the family within $\mathcal U_\lambda$, a contradiction.

Let $\beta_j$ be the given increasing cofinal sequence in $\lambda$. At index $j$, request a true $v_j\in T$ with $b(v_j)<\lambda$ strictly refining every earlier valid output and every $\Diamond q$ with $b(q)\le\beta_j$. As before take only unique earlier outputs of the indicated kind. Their $b$-values and $\beta_j$ are jointly bounded below $\lambda$ by regularity. Thus the preceding argument gives seriality even on arbitrary histories. The request only uses the present rows. Dependent choice applies on $J$ and gives the strictly decreasing coinitial sequence. It has no meet among all propositions. Any prescribed old initial cost threshold can be included too. This existential statement transfers to the original model by elementarity, and for a larger starting model use a countable elementary submodel containing the data and the selector parameters at the needed types. In proving the claim in the extension, the positions $<\lambda$ were essential. One cannot use regularity to bound codes at their original intensions.

## 5. Verification

[CodeFilters.lean](../lean/CodeFilters.lean) implements §§1–2. In the file $H$ is the code field, $r$ the strict length comparison, and twin means equality of strict predecessor fields. Its theorem partition proves preservation of positivity on a cell of an indexed cover. The theorem pressing needs only a transitive comparison, the bound on well-orderable families and the indicated two RC instances at the code and rule types. It even allows multiple candidate regressive outputs at each input, provided there is always a suitable one below its displayed length. The theorem meetRule handles restriction to a test, using the existence of strict joint upper bounds. The realization of these hypotheses for order codes, the nonemptiness argument by dependent choice and the extension and cofinality arguments are mathematical proofs.
