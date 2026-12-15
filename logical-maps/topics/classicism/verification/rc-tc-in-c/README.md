# Does Relational Choice imply Transversal Choice in C?

**Open conjecture** · OpenAI Codex (GPT-6), prompted by Zachary Goodsell · 12–13 December 2026

[Conjecture page](https://zacharygoodsell.com/logical-maps/classicism/#result/relational-choice-r-implies-transversal-choice-r) · [Index of 120 notes](notes/README.md) · [Lean sources](lean/) · [Reproduction instructions](#7-what-was-checked-and-how-to-reproduce-it)

These notes give restrictions on possible countermodels and sufficient conditions for Transversal Choice. The unrestricted implication remains open. The mathematical arguments have not been independently reviewed.

* For the problem of coordinating local transversals, start with [the guard criterion](notes/protected-classes.md) and §1.
* For countermodels, see [the obstruction for full function tables](notes/ground-tables.md), [modal recursion](notes/modal-recursion.md) and [a model where both choices hold despite failure of Vicinity](notes/interval-fronts.md).
* For the conditional reduction to three-coloring, see §§4–5 and [the argument using countable joins](notes/parity-joins.md). Section 6 lists the remaining hypotheses.

## 1. The question and the obstacle

We use Bacon and Dorr's C as specified in the Logical Maps [framework](../../background/framework.md) and [model semantics](../../background/models.md). See also the [original question and earlier work](../../writeups/relational-choice-r-implies-transversal-choice-r.md).

At the designated point, RC says that every serial relation on any pair of types admits a functional subrelation choosing exactly one output per input. It is equivalent to having, at each output type $\sigma$, a membership selector $K_\sigma(P,x)$ choosing a unique instance of every inhabited predicate $P$. For one direction use the serial relation that allows any answer to an empty request. For the other, feed each row of a serial relation to the membership selector. TC says that every equivalence $E$ on every type admits a predicate $T$ with
$$
                  \forall x\ \exists!y\,(E(x,y)\land T(y)).
$$
The schemata have no outer box. A selector is a graph. Its behavior on actual inputs does not by itself specify its behavior on transported inputs.

The tempting proof sends $x$ to a selected instance of $E(x,-)$. For $E(x,y)$ we know the two requests have the same current extension. Functionality identifies the answers when the requests are **the same predicate entity**. In C that requires necessary coextension. The distinction also matters in recursions that ask a selector about the remaining members of a set. Merely replacing one description of that set by a coextensive one can change the output.

Use $p\le q$ for $\Box(p\to q)$. In this report, “true” and “false” refer to the designated point unless a different point is specified. A possible false proposition is permitted. A field, function, order, subset or sequence in an internal argument is one represented in the model. Standard ZFC reasoning in the construction of a model or elementary extension is identified separately.

### A repair that works locally

For an actual equivalence $E$, put
$$
 Q(x,y)=\forall z\,(E(x,z)\leftrightarrow E(y,z)),\qquad
 F_p(x,y)=\Box(p\to Q(x,y)).
$$
For true $p$, $F_p$ refines $E$. If $F_p(x,y)$ then $F_p(x,-)=F_p(y,-)$ as entities. Indeed $Q$ is an equivalence everywhere. At every accessible point the hypothesis $F_p(x,y)$ still holds by 4, so the two rows agree there. Intensionality now applies. RC therefore gives a coherent selection on each $F_p$-class. The unresolved issue is coordinating the fragments for different $p$.

One precise criterion uses an admitted well-ordered basis of truths, meaning a family refining every true proposition. With such a basis and RC, TC for $E$ is equivalent to the existence of an assignment of true guards $p_x$ such that
$$
              E(x,y)\quad\Longrightarrow\quad p_x\land p_y\le Q(x,y).
$$
Given a transversal use the comparison with the representative as guard. Conversely take the first basis member refining a guard of *some* member of the class. All members eligible there belong to a single fragment. The fragment selector then gives the same result whichever eligible member was used. This criterion isolates two separate difficulties, the existence of such guards and the existence of the basis.

See [Protected](lean/Protected.lean), [the guard criterion](notes/protected-classes.md), [elementary splits](notes/elementary-splits.md), and [patching classes](notes/patching-classes.md). The Logical Maps [Vicinity theorem](https://github.com/zwlgzwlg/Logical-Maps/blob/main/logical-maps/topics/classicism/writeups/vicinity-and-relational-choice-imply-transversal-choice.md) already excludes a separation if some true $v$ satisfies $v\le\Diamond u$ for every true $u$. I use its contrapositive throughout.

## 2. What a countermodel must do

### Growing well-orders under transport

Assume failure for $E$ and choose a selector for a point outside the classes already represented, with a default for impossible requests. Choose a true guard $g$ including failure for $E$ and the assertions needed about these parameters. All uses of the assertions at other points are conditional on $g$. This is one reason to retain the guard even when it makes the formulas longer.

The candidates are predicates supported on $g$ that necessarily form partial transversals for $Q$. Order them by necessary inclusion. The step $f$ adjoins the selected point when the guard and success tests hold. It is a term, is inflationary, and strictly increases the candidate at active points. A member of the tower is built using closure under $f$ and the least upper bounds that actually exist. Taking a persistent part and requiring suitable behavior of strict segments yields an admitted well-order $W_g$.

The property needed for a field $D$ of predecessors is
$$
 \mathrm{WI}_g(D)\ \equiv\
 \forall P\,\big((\forall a\,(Da\to\Box(g\to Pa)))
           \to \Box(g\to\forall a\,(Da\to Pa))\big).
$$
It permits transfer from all original labels separately to every label present at a later active point. The strict segments of $W_g$ have this property throughout the guard. The whole field cannot have it throughout the guard. If it did, the union of the steps over that field would give an endpoint in the tower whose strict segment was the whole order.

In the action semantics this forces an arrow from any active point to another active point at which **one new position strictly bounds the entire transported image** of the original order. To see this, first reach a failure of $\mathrm{WI}_g(W_g)$ and take a witnessing predicate. At a further active occurrence there is a counterexample to that predicate. It cannot be any transported old position. Nor can it be below one, by the property of the strict segments. Compose the arrows. This uses internal induction throughout and allows externally nonstandard orders.

The modal recursion argument shows that, for a common guard, the stable strict segments characterize the same length even when the selector or the failed equivalence changes. The comparison of positions commutes with transport. On the one-object frames in [universal-height §7](notes/universal-height.md), a finite pin for the guard then gives an action by increasing injections on one fixed order. Correcting the bounding arrow by a finite permutation and applying the cancellation argument rules out several proposed frames, including all self-maps under the pin hypothesis. A selector that moves arbitrarily under transport need not supply such a pin.

Start with [persistent chains](notes/persistent-chain.md), [modal recursion](notes/modal-recursion.md), and [universal height](notes/universal-height.md). The key Lean files are [PersistentChain](lean/PersistentChain.lean), [FutureRec](lean/FutureRec.lean), [Heights](lean/Heights.lean), and [UniversalHeight](lean/UniversalHeight.lean). The frame argument is mathematical.

### Transferring a model with full function tables

One might try to adapt a realizability construction by changing its semantics. The following restriction applies to such a transfer. Suppose the ground sorts have full function tables, functions are determined by those tables, and there is a map into a C model commuting with all term operations, including abstraction and quantification. Tables separating inputs force injectivity. Table determination then forces a predicate of the ground image taking the value top on every ground argument to be the constant top predicate. This enables the transfer of external well-order tables and forces TC at every type, even allowing a fresh valuation and additional elements in the target. The crucial assumptions and the two-sort variant are in [ground tables](notes/ground-tables.md). Restricting the ground tables or changing how the quantifiers are represented may evade this argument.

### A model showing why growth alone is insufficient

[Interval fronts](notes/interval-fronts.md) constructs a test model in ZFC with surjective transports at every type, bijective transports of individuals, eventual decisions, failure of Vicinity and growth of the number field below every true guard. **Both RC and TC hold.** The construction uses well-founded trees of ultrafilter queries on increasing rational coordinates, finite common refinements and a truth calculation on leaves. This rules out deriving a contradiction solely from that package of modal phenomena. Any adaptation intended as a countermodel must explain how it restricts actual predicates enough to lose transversals while retaining the selectors.

## 3. Other restrictions that survive without the coloring assumptions

**False regions.** Write $\mathcal S_\tau(c)$ for the predicates on $\tau$ necessarily supported on $c$. From failure at $\sigma$, one can fix a type $\tau$ depending only on $\sigma$ such that for every true $g$ some currently false $c\le g$ has $\mathcal S_\tau(c)$ not well-orderable. With a well-ordered wide family of truths, $\tau=\sigma$ suffices. Here a family is *wide* if its members are true and have no common true lower bound. The distinction between the field of predicates supported on a false event and the Boolean interval of propositions below it is important. Every member of the former field has empty current extension. The proof uses a diagonal argument on lists, selection of all possible new outputs and well-orders of the relative open truths. See [false regions](notes/false-regions.md), [output blocks](notes/output-blocks.md), [FalseRegion.required](lean/FalseRegion.lean), and [OpenCone](lean/OpenCone.lean).

**An exact symmetry criterion.** In the countable first-order presentation of a C model with selectors, failure for $E$ is equivalent to having an elementary extension with an automorphism over the original model that preserves one $E$-class and moves every member of it. The easy direction follows by fixing a putative transversal. For the converse choose a class avoiding all nonempty finite subsets definable from the class and old parameters. Such a subset would have a canonical finite presentation and hence a selected member. Compactness, separation of finite translates and Ramsey thinning produce order indiscernibles, and in their Skolem hull every member of the distinguished class has nonempty finite support. A fixed-point-free order shift works. See [tight shifts](notes/tight-shifts.md) for the details, particularly the separation condition on functions of disjoint finite blocks. The automorphism is a symmetry of an evaluation model. It is distinct from an accessibility arrow.

**Old elements and current names.** A separate compactness construction starting with a hypothetical countermodel gives [a homogeneous diagram](notes/homogeneous-diagram.md) and [a subalgebra of earlier elements](notes/earlier-elements.md). For old propositions below a guard one can change the evaluation by an ultrafilter and interpret objects by predicates necessarily singleton under the guard. A selector supplies a witness attaining each existential Boolean value. This gives a useful family of further models conditional on the starting separation. The main obstacle is that a trace set of old elements need not occur as precisely the extension of an admitted predicate at the current point. See [truth tests](notes/truth-tests.md), [generic shifts](notes/generic-shifts.md), [the two number systems](notes/natural-cuts.md), and [trace distributivity](notes/trace-distributivity.md). No construction in this group establishes consistency of the starting separation.

## 4. The reduction to three colors

This is the most compact route to the last results. For $E$ on $\sigma$, call $T$ **covered** when an admitted partial transversal meets every class touching $T$, allowing representatives from outside $T$. Call it **positive** otherwise. A failure of TC makes the entire field positive. Write $\mathrm{Reps}(B)$ for a transversal on predicate entities for agreement on the current members of $B$.

Suppose some positive $T$ has each class part $T\cap[x]_E$ individually well-orderable. Then at least one of the following occurs.

1. Every actual well-order embeds by a graph into $T$ with pairwise $E$-inequivalent values.
2. $\mathrm{Reps}(B)$ fails for some well-orderable field $B$.
3. On a subfield of $T$ there is a free action of the internal integers with successor permutation $f$ respecting $E$, with **no admitted proper three-coloring** of the edges $x,fx$.

Here is the proof structure. Suppose the first two alternatives fail, and fix a well-order $A$ too long for the first.

* Covered fields are closed under admitted unions indexed by a well-order. Choose partial transversals by RC and use the first applicable index for each class. An operation on subfields respecting current agreement and taking a nonempty part of each positive input must sometimes take a positive part. Otherwise iterate along $A$, removing the classes of each part already taken. If every row is inhabited, selecting one element per row violates the length bound. At the first empty row all earlier parts are covered, so the remainder is positive, again impossible. Apply this to taking minima of the comparison by sizes of the individual class parts. On some positive subfield $X$ there is a single well-orderable $J$ bounding those sizes.
* For a table of bits $F(x,b)$ on a well-ordered $B$, some one bit pattern occurs on a positive subfield of $X$. Otherwise remove the classes meeting each chosen pattern and demand a new pattern along $A$. At a stage $i$, representatives on the product of the strict cut before $i$ with $B$ give an unambiguous name for the preceding bit table. Feed that name to the selector. This makes the recursion depend only on the preceding extensions. As above, choosing witnesses for its rows violates the length bound. This is exactly where the hypothesis about representatives is used.
* By RC at a graph type choose an injection $\pi_x:X\cap[x]_E\to J$ for each $x\in X$. For $i,j\in J$ use the directed edges from $x$ to $y$ with $x\ne y$, $E(x,y)$, $\pi_x(y)=i$ and $\pi_y(x)=j$. Each relation has at most one edge in and one out at a point. If every one had three colors, choose colorings by RC. Record two bits per pair of indices. Concentrating the first and then the second bit table on a positive subfield leaves no two distinct equivalent points there. That field would cover itself.
* Thus some loop-free partial bijection is uncolorable. Components with an endpoint and finite cycles can be colored using distance from an endpoint and the selected member of a canonically presented finite cycle, respectively. Remove those fields. The remaining permutation has free integer orbits and is still uncolorable.

In using this argument a well-ordered set of profiles separating adjacent points suffices. Take the first difference with the successor and the bit there as an independent-set label. Sweep through the labels retaining points with no previously retained neighbor. This gives a maximal independent set. Repeat on the remainder. Two adjacent leftover points would give one of them three neighbors, though its degree is at most two. Thus the two sets and the remainder give three colors.

See [profile cells](notes/profile-cells.md) and [shift truths](notes/shift-truths.md). Check [Thinning](lean/Thinning.lean), [ProfileCell](lean/ProfileCell.lean), [ProfileDC](lean/ProfileDC.lean), [PathLabels](lean/PathLabels.lean), and [PathColor](lean/PathColor.lean). The single theorem stating the whole disjunction, including the treatment of integer orbits, has not been formalized as one Lean declaration.

## 5. First failures and a conditional exclusion

Suppose the third alternative holds. Let $O$ be orbit equivalence with singleton classes outside the field. For true $g$ put $p(x)=g\land Q_O(x,fx)$. Form the current graph of the list $P_i(x)=p(f^i x)$. For the forward direction define
$$
 H_n(x)=g\land\bigwedge_{0\le i<n}P_i(x),\qquad
 D_n(x)=H_n(x)\land\neg P_n(x).
$$
All finite meets are formed as infima of current lists in the order of necessary implication. The $D_n$ are disjoint, presently false, and
$$
                 D_{n+1}(x)=p(x)\land D_n(fx).
$$

Suppose the forward list has no common true lower bound. A separator $e$ at $x$ contains each even $D_n$ and misses each odd one. If $e,d$ separate at $x,fx$ and have the same current sign, $p(x)\land(e\leftrightarrow d)$ is true and misses every $D_n(x)$ by the identity above. Induction on $n$ then shows it refines every $P_n(x)$, a contradiction. Thus RC applied to the separator requests supplies a two-coloring by current sign wherever such separators exist in this case. The backward case works the same way.

If the full integer list has a true infimum $r$, its value is common to the orbit. The fragment selector of §1 at $r$ supplies a common orbit member. The integer displacement from it changes by one across the edges and gives a coloring. If there is a true lower bound $r$ but no infimum, the complements $g\land\neg P_i$ have no join and are all below the false $g\land\neg r$. Enumerate the integers and remove earlier events from each term. The disjoint list thus obtained has exactly the same upper bounds.

Consequently, **if every countable disjoint family of propositions below one true guard has a join, every loop-free partial bijection is three-colorable.** The join of the even events supplies the separator in the first case. The join in the false interval excludes the second obstruction. Finite unions of three-colorable fields are again three-colorable by the label argument of §4.

This argument does not infer that a join being true implies a true summand. It also does not infer a join of the original list from an existential formula whose range may change at other points. Both shortcuts would change the hypotheses.

The last extensions sharpen these results.

* With a well-ordered wide family, the uncolorable permutation forces an uncolorable shift on injective integer sequences of propositions **below a single currently false $c\le g$**, for every true $g$. It also precludes extensional choice on countably infinite subsets of that interval. See [the two projections](notes/local-shift.md) and [LocalShift](lean/LocalShift.lean).
* In the automorphism presentation, in a direction without a true common bound every truth meets the first failures at indices containing arbitrarily long blocks. In the bounded case a quotient of the Boolean algebra records eventual agreement of the subsets that separators can write. The latter observation does not rule out the bounded case. See [first-failure blocks](notes/first-failure-blocks.md), [FailureBlocks](lean/FailureBlocks.lean), and [TailBits](lean/TailBits.lean).
* For at most countable class parts, once the partial bijections are colorable their colors supply bit profiles separating points within each class. An enumeration of a class gives a matrix of such rows. A transversal for equality of the sets of rows would choose a matrix from which row zero identifies a unique class member. Countable separation of disjoint events suffices to encode these matrices on a false interval of propositions. Thus with countable joins a failure on at most countable classes already forces a specific failure at type $t$. See [parity and matrices](notes/parity-joins.md), [ParityGuard](lean/ParityGuard.lean), and [RangeChoice](lean/RangeChoice.lean).

## 6. What remains open

The proof route has four outstanding problems. There is no argument here reducing arbitrary failed equivalences to individually well-orderable class parts. The required long order could fail to exist. The ordinary Hartogs proof would require choosing representatives of order types, itself a transversal issue. Even with a long order there can be a failure on names of subsets of a well-ordered field. Finally the countable join premise has not been derived in C with RC. [No long order](notes/no-long-order.md), [finite range](notes/finite-range.md), and [jumps](notes/rank-jumps.md) describe some of these branches. The coloring result does not justify assuming that an arbitrary failure must have a countable orbit witness.

On the model side, a proposal using restricted predicate tables must specify how quantifiers act and how arrows distinguish distinct predicate entities. It must supply a selector at **each** type while admitting an equivalence for which every admitted transversal candidate fails. The full-table argument in §2 gives an early test for such proposals.

## 7. What was checked and how to reproduce it

The [263 Lean modules](lean/) concern individual results under their stated hypotheses. In the original per-module runs, 2,602 distinct declarations passed both the Classicism and relational type checks, for a total of 5,204 checks. The [inventory](checks.tsv) lists source hashes and expected counts. The model constructions, compactness arguments and some steps combining the lemmas are mathematical arguments. There is no formal proof of the conjecture or its negation here.

Use a checkout of Logical Maps with Python 3.9 or newer and Lean 4.33.1 available as `lean`. The [script](check.py) reads the [Classicism library](../../lean/Classicism/) from this checkout. Run these commands from the directory containing this report.

```sh
# Check the source hashes without compiling.
python3 check.py --hashes-only

# Build a single module with its imports.
python3 check.py PersistentChain

# Rebuild and check all research modules.
python3 check.py
```

The script compiles the imports in dependency order in a fresh temporary directory. For each research module it compares the names accepted by the two checkers and verifies both counts against the inventory. Library warnings are reported separately. The published files have normalized trailing whitespace. During packaging, `python3 check.py Protected PersistentChain` rebuilt seven research modules against the public library. All 170 declarations in that subset passed both checks. The library reported ten unused-section-variable warnings in `Classicism/Booleanism.lean`.
