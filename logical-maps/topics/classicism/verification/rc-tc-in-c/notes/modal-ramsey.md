# Ramsey thinning that preserves modal progress

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

This is a mathematical argument in the action semantics of C. It uses the modal accessibility and height results. The point of doing this instead of thinning an external infinite sequence by the ordinary infinite Ramsey theorem is that the new sequence still has a **definable rule for continuing it**. A strict descent along every continuation can therefore be excluded by the internal induction rule, even in an externally ill-founded model.

## 1. A process

Fix a model of C, a point and its cone, a guard $g$, a type of tags and a strict order $<$ on a field $W$ there. At each active point (one satisfying $g$) assume the order is linear and that membership and strict comparisons persist to active points. A parameter for $W$ or $<$ is understood to be transported. The accessibility assumption on this order will only be used after the thinning theorem.

Use a tuple $s$ of a fixed finite list of types as the state. It includes a tag $b(s)$. The following data use formulas of C, possibly with parameters.

* Validity $D(s)$ implies $g$ and $b(s)\in W$.
* A step out of a valid state is an arrow $h$ and a valid state $t$ at its target with $R(hs,t)$ there. The test $R$ is a formula on **two current tuples**. No source truth test is implicit in this formula.
* From every valid state there is a step. A step implies $b(hs)<b(t)$ at its target. Two consecutive steps compose to a step, forgetting the intermediate state and using the composite arrow with the same last state.

These requirements must hold throughout the cone. Assume we have an initial valid state. Steps can visit different points. They may also be endomorphisms. For example, with an order without last element one may take just its members at active points and step to a strictly larger label, even at the identity arrow. The proof uses the step possibility
$$
 \langle s\rangle P=\Diamond\exists t\,(D(t)\land R(s,t)\land P(t)).
$$
Free variables not bound here are transported automatically. In particular all tests of possibilities used below are terms of the hierarchy. Composition is required only for actual steps out of valid states. A transported earlier state need not still be valid.

A refinement will again be such a process, possibly on a later cone, with its own valid seed and a projection to the old states preserving tags and sending each step to a step over the very same arrow. The seed projects to a state reachable from the old seed by zero or more steps. It suffices that the projection be given by retaining designated components. Refinements compose.

A binary coloring of increasing $k$-tuples of observations is a formula $C(s_1,\ldots,s_k)$ evaluated at the last observation, with all earlier tuples transported there. Here increasing means consecutive or nonconsecutive steps along a path. The seed is not counted as an observation. A homogeneous refinement has one fixed color on every such $k$-tuple of observations along every path starting at its seed, evaluated by projection. We will in fact obtain that color for the targets of steps out of any valid state of the refinement. This last property makes finite repetitions possible even after moving the seed.

Finite products of states, and predicates on lists of such tuples, used below are legitimate in C. Code a tuple by the relation on matching arguments saying that each coordinate equals the corresponding argument. This is a term and equality of codes implies coordinate equality by evaluation. For zero coordinates use a single fixed code. For a power of zero copies take the singleton of this code. Graphs and fields can thus be handled without a new product type.

## 2. Finite histories under transport

For predicates $H$ on one type use the following strong form of inductive finiteness:
$$
 \mathrm{Fin}(H)=
 \Box\forall P\big[
 (\Box P(0)\land\Box\forall H',x\,(P(H')\to P(H'+x)))\to P(H)\big],
 \qquad (H'+x)(y)=H'(y)\lor y=x.
$$
Here $0$ is the empty predicate. The argument of $P$ is a predicate **entity**. The formula persists, holds on $0$, and is preserved by adjoining one element. For the last assertion use the defining universal condition for $H$ at the point where the closure test on $P$ is given. If a formula about $H$ has the empty and adjoining steps necessarily, it holds for every such finite $H$ by taking its abstraction for $P$. This argument works for formulas with parameters, and additional universal quantifiers can be put inside the induction predicate.

A finite union of two such histories, the image of such a history under a term, and a finite Cartesian power of a history all have this property. For union fix the first finite argument and induct on the second. The equations $A\cup0=A$, $A\cup(B+x)=(A\cup B)+x$ are identities by necessary coextension. For the image use the same induction, adjoining the image point. For product with a fixed finite $A$ use $A\times(B+x)=(A\times B)\cup\{[a,x]:a\in A\}$ and the preceding two facts. The equations hold on every future domain by the coding and equality laws. Iteration gives the power assertion. No infinite tuple is stored and no assertion that all internally finite histories have externally finite extension is needed.

For a history $H$ of states require the following invariants for a valid state with last observation $s$:
$$
 \mathrm{Fin}(H),\quad \Box_g H(s),\quad
 \Box_g\forall a\in H\;(b(a)\in W\land b(a)\le b(s)),\quad
 \Box_g\forall a,a'\in H\;(b(a)=b(a')\to a=a').
 \tag{1}
$$
All members must be state codes at active points, also under $\Box_g$. Here $\Box_g\phi=\Box(g\to\phi)$. The singleton of $s$ is suitable. When stepping to $t$, the transported $H$ can be enlarged by $t$ and still satisfies these conditions with last observation $t$. Indeed all old tags are strictly smaller than the new one at the target and all further active points, by (1), transitivity, and persistence of the last comparison. Already at the current active point the tuples in $H^j$ are stable in the following sense:
$$
 \forall a,a'\in H^j\;(a\ne a'\to\Box_g(a\ne a')).
 \tag{2}
$$
Any difference has a coordinate with distinct tags, and their strict order persists. The same argument applies after a step to the transported earlier history. No general necessity of distinctness is used.


## 3. Restricting later observations

For a predicate $G$ on states write $\mathrm{Wide}(s,G)$ for the condition that $\langle s\rangle G$ holds and every step out of $s$ lands at a $t$ satisfying $\langle t\rangle G$ with the transported $G$. Use $\neg\langle s\rangle(\neg\langle -\rangle G)$ for the second conjunct. Wideness is inherited by the target of every step by composition. Say
$$
 \mathrm{Live}(s,G)=\langle s\rangle(\mathrm{Wide}(-,G)).
$$
The universal predicate is wide and live at every valid state. From a valid $s$ with $\mathrm{Live}(s,G)$ one can step to $t$ with $G(t)$ and $\mathrm{Wide}(t,G)$. First reach a state witnessing wideness and then take a further step to a $G$-state, composing the two steps.

For every predicate $U$, at valid $s$ one has
$$
 \mathrm{Live}(s,G)\to
 \mathrm{Live}(s,G\land U)\lor\mathrm{Live}(s,G\land\neg U).
 \tag{3}
$$
Take a step to a state where $G$ is wide. If $G\land U$ is wide there we are done. Otherwise there or after one more step there is no further step to $G\land U$. This remains so under all steps by composition. Since $G$ is still wide, $G\land\neg U$ is wide at this last state. Use composition again. This proof is entirely local to any given cone. Guards are predicates on full state tuples, so the possible restrictions include tests on both their values and the world.

A finite list of rows can be decided simultaneously, in the following form that will allow variable histories. Let $T$ be a finite predicate satisfying (2), with $T$ in place of $H^j$. Fix a formula $C(a,s,w)$ on a row index, the current state and a later observation. If $D(s)$ and $\mathrm{Live}(s,G)$, there is a predicate $B$ on the row indices such that
$$
\begin{split}
 &\forall a\in T\;\big[(B(a)\to\Box_g B(a))\land
                 (\neg B(a)\to\Box_g\neg B(a))\big],\\
 &\mathrm{Live}\big(s,\lambda w.\ G(w)\land
       \forall a\in T\;(C(a,s,w)\leftrightarrow B(a))\big).
\end{split}
\tag{4}
$$
The second line involves the **transported** predicates $T,B$ whenever the new guard is tested. For two facts about any finite $T$ we may use the induction of §2 directly:
$$
 \forall a\in T\;\Box T(a),\qquad
 \forall P\;\big[(\forall a\in T\;\Box P(a))\to
                         \Box\forall a\in T\;P(a)\big].
 \tag{5}
$$
For the first formula the adjoining step uses persistence on the smaller predicate and necessity of identity on the extra point. For the second formula the two parts of the conclusion follow from the induction hypothesis and the premise on the extra point respectively. Both statements are immediate for the empty predicate.

Now induct on $T$, proving the conjunction of (5) and the implication from (2), $D(s)$ and liveness to (4). The proof of (5) works independently of the other conjunct. The empty case of (4) takes $B=0$. In passing from $T$ to $T+x$, (2) restricts to $T$. If $T(x)$ currently, $T+x=T$ as entities by the first part of (5) on the smaller predicate. Thus $B$ can be left unchanged.

If $x$ is new, use (3) on the guard already obtained for $T$ and the additional test $C(x,s,-)$. In the positive case replace $B$ by $B+x$. In the negative case replace it by $B\setminus\{x\}$. This preserves the first line on the old indices by (2) and makes the desired answer stable on $x$. For the second line there is a further issue concerning indices at future points. Apply the second part of (5) on the smaller $T$ to $a\mapsto(g\to a\ne x)$, using (2) for $T+x$. Thus even at later active points the transported $x$ does not occur in the transported $T$. Consequently the new guard agrees with the corresponding refinement from (3) at all active points. This is enough for liveness since step targets are active. This proves (4) for the full definition of finite history, without using a choice principle.

## 4. Thinning theorem

**Theorem.** Every process as in §1 has a homogeneous refinement for any finite list of formula colorings of fixed positive finite arities.

For one unary coloring $C$, either $C$ is wide at the seed or there is a reachable state with no subsequent step of color $C$. At that state the complement is wide. Let $G$ be the chosen color predicate. Restrict to valid states where $G$ holds and is wide, keeping the old step test. This gives a process since wideness is inherited and supplies a next observation of that color. A valid seed can be reached by taking a further step. All observations have the chosen color.

For one $k$-ary coloring with $k\ge2$, use new states
$$
 (s,H,G,B)
$$
with old valid state $s$, history satisfying (1), live $G$ at $s$, and any predicate $B$ on $(k-2)$-tuples of old states. Keep the tag of $s$. The seed can use the singleton, the universal predicate and the empty table respectively. A step to $(t,J,L,F)$ must project to a step $s\to t$. At its target use the following extra tests with the earlier parameters transported:
$$
\begin{split}
 &G(t),\quad \Box_g(H\subseteq J),\quad \Box_g(L\subseteq G),\\
 &\forall a\in H^{k-2}\;\big[(F(a)\to\Box_g F(a))\land
                           (\neg F(a)\to\Box_g\neg F(a))\big],\\
 &\Box_g\forall w\;\big[L(w)\to
       \forall a\in H^{k-2}\;(C(a,t,w)\leftrightarrow F(a))\big].
\end{split}
\tag{7}
$$
In the last clause $C(a,t,w)$ unpacks the $(k-2)$-tuple. On ill-formed codes off the relevant history one may set this formula false.

There is always a step. Reach $t$ with $G(t)$ and $G$ wide there, hence live there. Take $J=H+t$ and use (4) for the transported $H^{k-2}$ with $t$ in the middle of $C$. The power is finite and (2) holds by §2. Take $F$ to be the table provided there and $L$ the refined guard in (4). These data satisfy (7) and give a valid target.

Steps compose. For two successive steps the last guard is necessarily contained in both earlier guards at active points. The last observation satisfies the intermediate guard, hence the first guard. The history inclusions compose. The table and color constraints at the last target for the intermediate history apply also to the transported first history by inclusion there and at all further active points. This is why a step only asks for inclusions instead of an exact history update. The old projections and tag condition already compose.

On observations of this new process give a $(k-1)$-tuple the color of the table at its last state on the projected preceding $(k-2)$-tuple. This is a formula evaluated there. In any $k$ successive observations, all of the first $k-2$ projected states occur in the history just before the penultimate observation by (1) and the history inclusions. For $k=2$ use the singleton empty tuple. By the second line of (7) the penultimate table gives the same answer on the transported tuple at the last observation. At the last observation the penultimate guard is satisfied, so by the third line of (7) this answer is the original $k$-color. Steps compose, so the same holds for skipped observations. Applying the induction hypothesis on arity to the new $(k-1)$-color gives the desired homogeneous refinement after projection.

Repeat for finitely many binary colorings, pulling each back by projection. Earlier colors remain homogeneous since the construction gives the property on targets from any valid state. Finite color ranges can be split into finitely many binary tests. This completes the proof.


## 5. Remembering an output before its arguments move

Suppose at the last observation of a $k$-tuple a formula determines one output of type $\tau$. Totalize on unrelated inputs with an internally specified default or assume a single-valued total definition on those inputs also. Do not assume the output is a term or that recomputing it later gives its transport. There is a refinement in which the transported original output can be read at any later active point from the transported states of the tuple, by a formula. This does not use choice when the given formula is single-valued.

Here is the finite table argument. Given $\mathrm{Fin}(T)$ and (2) for a set of keys, and a current total functional definition $Y(a,y)$, there is a finite predicate $F$ on key-value pairs with these properties:

1. On every current $a\in T$, the current output $y$ occurs in the table.
2. At all active points in the cone the table is functional and has entries only at keys of $T$.

Induct on $T$ as in §3. Include (5) in the conclusion. Put (2), activity and functionality with existence in the antecedent of the table assertion. In the empty case use the empty table. For a duplicate leave the table unchanged. Otherwise adjoin the pair of $x$ and its **current** $Y$-value. By (5) on the smaller $T$ and (2) on $T+x$, the new key cannot coincide with any old-table key at a later active point. Thus functionality holds there too. The table is finite by adjoining. Membership of a currently stored pair persists unconditionally by the first part of (5) for the table. Notice that this proof never infers the necessity of the current output formula on that pair.

For the refinement use a history $H$ of projected states as in (1), containing the current projected state $s$. Give the new state the table $F$ for $T=H^{k-1}$ with last argument $s$. Require these properties as validity conditions. Require in a step just the projected step and necessary active inclusion of the old history in the new one. Enlargement by the new observation followed by the table construction works at any projected step. These steps compose. An increasing tuple is in the relevant history at its last observation, so its output can now be read by the stored pair. The relevant keys continue to have exactly one value under active transport. The case $k=1$ uses the one empty key.

Apply this operation finitely many times, retaining earlier components. Thus earlier outputs on subtuples can enter the formula for a later output as arguments, including when the last argument of the subtuple is strictly earlier. At an arbitrary input a lookup without a unique value can use a fixed default. The projection of each observation to the level where the table was installed gives exactly the required lookup on paths. Formulas on tuples with repeated or permuted indices are treated by listing the distinct indices in increasing order and repeating and reordering the variables in the formula.

## 6. Nondecrease of outputs on disjoint successive blocks

Assume now the modal induction principle for $r(b,a)=g\land W(b)\land W(a)\land b<a$. Specifically every label is accessible in the sense
$$
 A_r(a)=\Box\forall P\big[
  \Box\forall x\,(\Box\forall y(r(y,x)\to P(y))\to P(x))\to P(a)\big].
$$
It suffices that this hold at every active point on $W$. In the application $W$ is the height order of [universal-height](universal-height.md). Consider a finite list of current outputs in $W$ as in §5, each on a tuple of some fixed arity $k\ge1$. Allow other finite colorings at the same time.

**Conclusion.** There is a refinement homogeneous for the other colorings on which, for every output on the list, the value on a block of $k$ observations, transported to the end of a strictly later disjoint block of $k$ observations, is at most the value on that later block. Blocks need not be contiguous.

First install the tables. Then for each output include a binary coloring of $2k$ observations asking whether the first transported answer strictly exceeds the second. By §5 this is a formula on the last point. Apply §4. The strict color is impossible for each output separately, for the following reason.

At any point let $B(a)$ say that from some valid state there is a path of $k$ steps at the end of which the recorded output on those $k$ targets is strictly below the transport of $a$ in $W$. This uses $k$ nested possibilities of §1 with the successive states as variables. It is a formula. If $B(a)$ holds, let $b$ be that output at the last target. By productivity take another $k$ steps. Homogeneity of the strict color implies $B(b)$ at the first block's end, using the end state there as seed for the next block. Consequently
$$
 \Box\forall a\;(B(a)\to\Diamond\exists b\,(r(b,a)\land B(b))).
$$
Here it matters that the homogeneous refinement has the color for paths from **any** of its valid states. Thus $\neg B$ is progressive. Taking any initial block of length $k$ again shows its own output satisfies $B$ at an active point, contradicting accessibility. Since the two values are in the linear order, the non-strict increasing comparison follows.

This last argument would not follow by applying external Ramsey to an arbitrary infinite path. A homogeneous external subsequence could have no continuation rule expressed by a formula in the model.


## 7. A sharper necessary form of a countermodel

Continue with the unboxed hypothesis that a model satisfies RC at every type and fails TC for one relation. The consequence here strengthens the homogeneous diagram of [homogeneous-diagram](homogeneous-diagram.md). We can arrange simultaneously the settlement and earlier-witness conclusions there, a true proposition killed by all positive shifts, and the following on the height order $W_v$:
$$
 \text{for every }d>0\text{ rational and every }a\in W_v,\qquad
 j_d(a)\le a,\qquad j_d(a)< b_0.
 \tag{8}
$$
The inequality on the left is the new assertion. The order embedding $j_d$ need not have initial image. It commutes with the typed term operations. It need not preserve the truth of a contingent formula. The order here is the full interpreted $W_v$ of the resulting fibre.

Here are details about the first-order diagram and the finite applications of the thinning result. They avoid a problem that would arise from Skolem functions allowed to inspect future indices.

### Local diagram syntax

Use the rational indices as an external list, with a copy of the many-sorted first-order BBK signature at each index. Include function symbols for transports between comparable indices. Name coherent sections $v,R,K_\tau$ as in the earlier diagram, and at each index name a label $b$ of the corresponding $W_v$ and a true proposition $q$. The latter two families are not required to be coherent. Demand $q$ transport to $\bot$ at every strictly later index. Include the BBK and C axioms in each fibre and the transport laws and conditional active hypotheses of the earlier diagram. All selector hypotheses, one for each type, are imposed under $v$. Include the selector and failure hypotheses for the height construction throughout. Require strict order transport on $W_v$ and preservation from necessary truth to truth at each later fibre.

Include local Skolem operations for the original first-order language of a fibre, with no other indices or transport symbols. They can be chosen by the appropriate membership selectors on the property defined by the requested formula, giving the universal predicate as fallback when necessary. Indeed each such first-order formula translates in a BBK model to an object formula with the indicated free parameters. Applications of these operations are current single-valued definitions. In particular defaults in the finite constructions can use the membership selector on the universal predicate at the required type. Restricting the Skolemization in this way suffices for elementarity of each fibre in its original language.

A ground expression at index $i$ uses the named elements there, local terms and local Skolem operations there, and transports from strictly earlier ground expressions. Its index support includes its evaluation index, even when the term could be written without it. All other indices in the expression are at most this one. Require order indiscernibility under increasing reindexing for the atomic diagrams of these expressions. This includes truth, equality of expressions and typed term operations. Also require, on all their instances:

* Every expression with value in $W_v$ transports strictly below the distinguished label at every strictly later index.
* Every proposition expression $p$ transported to a strictly later index satisfies $\Box_v\neg p\lor\Box_v\Diamond_v p$ there.
* For every fixed expression pattern of sort of the labels, whenever two copies have strictly separated successive index tuples and their respective values belong to $W_v$, the first value transported to the last index of the second tuple is at most the second value.

All demands are ordinary first-order sentences or schemes. In particular no predicate for the external set of earlier indices is needed.

### Finite satisfiability

For a finite list include every selector needed by its subexpressions, the finite earlier diagram requirements, the selector at the failed type, and any required defaults. At the original point take the actual witnesses and let $v$ be the conjunction of the finite demands on them, with the failed equivalence. These hypotheses hold necessarily conditional on $v$ by construction. Use $g=v$. The tower and height theorems supply $W_v$, the required law for $A_r$, and the persistent strict comparisons. The order is nonempty without last element at every active point. For example the empty stable order gives a position, and adjoining a last element to any stable proper segment gives a stable order and hence a strictly higher position by universality. No quantification across types is required here.

At every active point there is a true $q$ with a possible further active point satisfying $\Box\neg q$. Otherwise $v$ witnesses Vicinity there, contrary to the one-selector implication and the active failure of TC. At such a further point $q=\bot$ by Intensionality.

Start with the process whose states are a tag $b\in W_v$ and a proposition $q$ with the preceding property at an active point. A step requires the earlier $q$ to be bottom at the target and the new tag to be strictly greater than the earlier tag. Clearly steps compose. A next state exists by the preceding facts. In fact after reaching an active point where the old $q$ is bottom one can go on to **any** further active point, and choose any larger tag and any suitable new $q$ there.

Install the tables of §5 successively for all the finitely many ground expression patterns and their needed subexpressions. A transported subexpression with earlier evaluation index is read from its earlier table. Expressions at one index are evaluated with the local operations in the indicated dependency order. Coherent sections are parameters. Every transported input required for a calculation on a path is therefore available at the last point. Computations on irrelevant states or ill-formed table inputs can be totalized with the specified defaults. For a label expression additionally store its normalized output equal to its actual value if in $W_v$, to the last tag otherwise.

At this stage the only new transition conditions are the history inclusions of §5. Any base step out of the projection of a valid state still lifts, with the chosen target tag and $q$. The validity requirements on the new target can be met one level at a time, using the transported earlier histories with the new projected state adjoined. At an initial point use singleton histories and form the tables in order.

Impose two extra step tests before thinning. At the target of a step require settlement as above of every proposition value in the source tables, and a strict bound by the new tag on every normalized label value in the source tables. For this purpose in the validity of each normalized table require $\Box_v$ that all its entries have values in $W_v$. The finite table proof permits the extra condition by persistence of membership of each newly stored value in $W_v$. All tests on a transported table here quantify over its extension there.

To check persistence under composition, a newly appearing member of a transported table must also be accounted for. At the first target all entries have the required settled values or strict bound. Settlement and the strict comparison with the first target tag persist to active points. Apply (5) to the finite table at the first target with test conditional on $v$ to extend this to **all** entries at the next target. A still larger tag gives the desired bound there. Thus the modified steps compose.

For existence first move to an active point where the earlier $q$ has been killed. For any proposition $p$ there is a later active point with $\Box_v\neg p$ or $\Box_v\Diamond_v p$, since either the second disjunct holds already or one can reach the first. For a finite predicate of propositions one can attain simultaneous settlement at a later active point. Indeed induct on finiteness for this assertion, including (5). Reach simultaneous settlement for the smaller predicate and then decide the added proposition as just described. The smaller result survives on the whole transported predicate by (5). Use a finite union of the images of the stored proposition tables for this application. Next choose a tag bounding the earlier tag and all transported normalized entries strictly. These values form a finite predicate by the image and union properties and are in $W_v$. Existence of a strict bound follows by the same induction from linearity and absence of a last position. Choose the new $q$ and lift the base step as above. This verifies productivity of the modified process without any assumption that finite histories are externally finite.

Finally use §§4–6 for the normalized $W_v$ outputs and for the finite colorings requested by the atomic indiscernibility requirements. Each such coloring is an actual formula on a tuple at its last index. For an atomic test originally made strictly earlier, include its own truth flag as a stored output taking one of the necessarily distinct values $\top,\bot$ at that earlier index, read by entity equality later. Equivalently use indiscernibility only on the indices occurring in an atom. The result supplies arbitrarily many successive targets of a homogeneous process. Use these as the distinguished indices of the finite diagram, with transport by composition. The extra tests still hold between any two such observations by projection and composition. The three expression requirements follow by the table lookup, the two step tests and §6 respectively. This proves finite satisfiability.


### Taking the hull

Apply ordinary compactness to the diagram. In each fibre take just the values of its ground expressions. These sets are closed under all indicated transports by the definition of expressions. Each is elementary in the local original language by the local Skolem operations. Thus the requirements on all expression values give the desired requirements for **all** elements of these smaller fibres. The countable hull so obtained admits all the reindexing maps used in the earlier diagram. On the full rational index set an increasing permutation acts by applying it to all indices of each expression. Indiscernibility of equality makes this well-defined and the inverse permutation gives the inverse action. Truth and operations are respected by the diagram. In particular over the fibre at $0$ increasing permutations fixing $0$ act by ordinary automorphisms. Every represented element has a finite set of supporting indices, and the fibre at $0$ uses only nonpositive ones.

Let $M$ be this fibre and let $T_u$ be reindexing by translation through the rational $u$. With $h_{ij}$ the diagram transports, put $j_d=T_{-d}h_{0d}$ on $M$ for $d\ge0$. These are the endomorphisms of the original diagram, composing by addition. For $a\in W_v$ the uniform bound follows from the first expression requirement. To prove the other assertion of (8), choose a support tuple for the ground expression giving $a$. For any positive rational $d$, take a positive integer $n$ so large that translating that tuple by $-nd$ puts it entirely to the left of the original tuple. The separated-block comparison gives
$$
 j_d^n(a)=h_{-nd,0}(T_{-nd}a)\le a.
$$
If $a<j_d(a)$, the strictly increasing action on $W_v$ gives $a<j_d^n(a)$, impossible. This proves (8).

Settlement for the images follows from the second expression requirement. The earlier-witness argument of §7 of [homogeneous-diagram](homogeneous-diagram.md) still applies. An earlier predicate is the transport of a ground expression at a strictly negative index. The assertions of persistence and existence at $0$ transfer to an intermediate index by order indiscernibility and the elementary local language (or the truth tests on the corresponding formula terms). A witness there is given by a ground expression using only indices up to there, and its image at $0$ is an earlier element satisfying the predicate. The requirement on $q$ ensures $q_0$ is true with $j_d(q_0)=\bot$ for $d>0$.

## 8. Scope

The arguments of this note are mathematical proofs in the action semantics, using the existing height and accessibility results. The internal finite-history and induction arguments have been partially verified in Lean as detailed in §10. The full thinning and diagram arguments are mathematical proofs. In particular (8) concerns a **specially chosen** model obtainable under the separation hypothesis, not all action models satisfying it. No term in $M$ is provided for the graph of $j_d$ on $W_v$. If there were one, ordinary internal well-order induction would already contradict the strictly bounded embedding. An externally ill-founded order can have an increasing regressive embedding with bounded image. The new condition does not by itself settle the choice implication.


## 9. A stronger result for the trace orders

We can put the same monotonicity condition on every well-order in the interpretation of earlier elements, with parameters. This uses a stronger property of the process and the weaker induction principle of [dense-induction](dense-induction.md). We give the details because an arbitrary thinning to an infinite sequence would lose the property of the process that is used.

### Extensions through a later cone

Say a valid state $s$ has the following property. There is an arrow $h$ to an active point $u$ such that, for **every** arrow $f$ from $u$ to an active point, there is an arrow $l$ out of that point and a state $t$ making $lfh$ a step from $s$ to $t$. We say that the process has this property if every valid state does. There is no claim that a transported $s$ itself is valid at $u$ or at the intermediate point.

The process used in §7 before thinning has the property. Take $u$ after killing $q$ and settling the finite predicate of proposition values. At every further active point the earlier $q$ is still bottom, and the full table settlement persists by (5). There choose a tag beyond the earlier tag and the finite predicate of normalized outputs, choose another $q$ and lift the step by the history and table rules. All these rules are tests on the transported source state and the candidate target.

Each operation in §§4–5 preserves the property.

* For a unary restriction, from any valid refined state the original steps through a later cone can each be followed by another step landing in the chosen color with its wideness still holding. Compose these steps. The starting state satisfies wideness.
* For the step (7), from $s$ choose a preliminary projected step to a state where $G$ is wide using its liveness. Use the projected property from that state. After travelling through any required active intermediate point, take the projected step so obtained and then one more to $t$ satisfying $G$ with $G$ still wide. The composite from $s$ is a projected step. At $t$ the construction in §4 produces all the new state data for a step (7) from the original source. Use its original transported history, which is available at this target. The preliminary states need not be refined states.
* For the table refinement every projected step from the given projection lifts. Hence its property suffices.

This proves the assertion for the final process. The composite really does pass through the specified point because all extensions are along the indicated arrows. Transitivity of the step test alone would not suffice to give this result on an arbitrary process.

### A comparison that uses dense induction

Recall for a relation $r$ the predicate
$$
 D_r(a)=\Box_g\forall P\left[
 \Box_g\forall x\left(\Box_g\forall y(r(y,x)\to\Diamond_g P(y))\to P(x)\right)
 \to P(a)\right],
 \qquad \Diamond_g p=\Diamond(g\land p).
$$
The letter $D$ without subscript still denotes state validity. Suppose an output on a $k$-tuple is a pair $(r,a)$ of a relation and a label. It may also depend on an earlier, common prefix of $m$ observations, with $m\ge0$. Use the tables to remember the actual outputs on these tuples. Write $r^+$ for the condition $\Box_g\forall x,y(r(x,y)\to\Box_g r(x,y))$. Color an $(m+2k)$-tuple at its last point as follows. The first $m$ observations are kept as the common prefix. For the two successive blocks use outputs $(r,a)$ and $(r',b)$ with that prefix, transporting the earlier output. Test
$$
             r=r'\quad\land\quad r^+\quad\land\quad D_r(a)\quad\land\quad r(b,a).
 \tag{9}
$$
In any homogeneous refinement produced as above this test is false.

Suppose it were true. Choose the fixed prefix by taking actual steps in the refined process. If $m>0$ let $z$ be the last refined state of this prefix. Work in the cone of that point, retaining the transported prefix throughout. If $m=0$ use the seed's cone. At any later active point define $B_r(x)$ to mean the following:

> At a possibly later active point there is a valid state $t_0$ with a path of $k$ steps from it. For $m>0$ also require $R(z,t_0)$ at this point, using the transition formula of the final process. On the $k$ targets, with the given prefix, the output at the block end is $(r,y)$ for some $y$ satisfying $r(y,x)$ there.

This is a formula using one initial $\Diamond_g$ and $k$ nested step possibilities. When the prefix is nonempty the first requirement on $t_0$ makes it the target of a genuine step from the original $z$ over the composite arrow. This observation uses the precise choice of test for steps in §1. The values of all outputs are therefore governed by the tables and the homogeneous comparison, even though the prefix is now in the past.

At any active point where $r^+$ holds, we have
$$
 \Box_g\forall x\left(B_r(x)\to
                  \Diamond_g\exists y\,(r(y,x)\land\Box_g B_r(y))\right).
 \tag{10}
$$
To see this, take any witnessed output $(r,y)$ in the definition of $B_r(x)$. From that block end use the property of extensions through a later cone and go to the active point $u$ supplied there. The relation $r(y,x)$ persists to $u$. At **every** further active point, take the continuation through that point to a new valid state $t_0'$ and take $k$ further steps. The common prefix still reaches $t_0'$ by a step when required, by composition. Compare the original witnessing block and the last $k$ targets, skipping $t_0'$. Homogeneity of (9) gives output relation equal to the transported $r$ and value strictly below the transported $y$. This provides exactly $B_r(y)$ at that arbitrary further active point. Thus $\Box_g B_r(y)$ holds at $u$, proving (10).

By contraposition (10) says that $P=\neg B_r$ satisfies the progressivity premise in $D_r$. Now take any two blocks after the prefix with one preliminary valid target after the prefix if needed. At the end of the second block (9) gives $r^+$ and $D_r(a)$. Yet $B_r(a)$ holds there. For example take one more block from this last state and compare it directly to the first block, using step composition. The state at the end of the second block qualifies as $t_0$. This contradicts $D_r(a)$ applied to $P$. The comparison test (9) can therefore be included for any finite set of expression patterns in §7, with the requirement that it always fail on the indicated tuples. Its failure transfers to the resulting diagram by compactness.

### Fixing an entire earlier part of the diagram

For a rational $c<0$, use the increasing rational map $f$ on the nonpositive indices given by $f(q)=q$ for $q\le c$ and $f(q)=c+(q-c)/2$ for $c<q\le0$. Reindex expressions by $f$, then transport from $f(0)$ to $0$. This defines an endomorphism $j$ of the fibre $M$. One can extend $f$ above $0$ to an increasing bijection of the full rational order before applying reindexing. As before it preserves operation symbols for terms, takes necessary truth to truth, and respects order on $W_v$. Its image is contained in the earlier algebra $B$ and its $W_v$ image is bounded by $b_0$. All elements coming by transport from indices $\le c$ are fixed. Its $n$-th power acts by $f^n$ followed by transport. These facts follow by composition and naturality of reindexing. Every finite family of earlier parameters is fixed by such an endomorphism for a suitable $c$.

The restriction to $B$ is elementary in the trace language by settlement, using exactly the translation of [earlier-elements](earlier-elements.md). In detail it commutes with the translated term operations and fixes $v$. For every settled translated assertion on earlier parameters the true one of $\Box_v p,\Box_v\neg p$ gives its transported truth, so the assertion is preserved and reflected. Now suppose $r$ is a regular representative in $B$ of a trace strict well-order, with no edges off its field, fixed by $j$. By §2 of [dense-induction](dense-induction.md) we have $\Box_v\forall x\,D_r(x)$ in $M$, and $r^+$ by regularity. If for some earlier member $a$ we had $r(a,j(a))$, elementarity and transitivity would give $r(a,j^n(a))$ for every ordinary positive integer $n$.

Take a joint ground expression for $(r,a)$ with evaluation index $0$. Its finitely many indices at most $c$ are unchanged, forming the common prefix in (9). Its other indices include $0$. For sufficiently large $n$ their $f^n$ images are strictly before **all** the original indices above $c$, and still after $c$. At index $0$ the earlier output transported from the moved expression is $(r,j^n(a))$, the later one is $(r,a)$. These make (9) true, impossible. Thus
$$
                  j(a)\le_r a
$$
on every such well-order. For a well-order definable over earlier parameters fixed by $j$, its unique regular representative is fixed as well, by elementarity and trace uniqueness. The same proof works for a strict transitive well-founded relation to exclude $r(a,j(a))$ without needing linearity. For $W_v$ itself the comparison on the entire fibre also follows from (9) using the original persistent order parameter, since its stronger accessibility implies dense accessibility.

This argument does not assert that the graph of one of these maps is in the trace structure. That would be an additional conclusion with very different consequences.


## 10. Internal verification

The following new files pass both Logical Maps audits using Lean 4.33.1. The counts refer to theorem declarations, with one logic and one type-system check per theorem.

| File | Theorems | Part checked |
|---|---:|---|
| [FinHist.lean](../lean/FinHist.lean) | 28 | The induction rule for finite predicates, adjoining, both parts of (5), the duplicate and fresh-key tests, finite unions and finite products using pair codes |
| [DecideRows.lean](../lean/DecideRows.lean) | 9 | Simultaneous row decisions (4) from the partition property (3) and monotonicity of liveness under necessarily active inclusion |
| [StoreRows.lean](../lean/StoreRows.lean) | 9 | Existence of a finite table under an actual supply of suitable values for its keys, optional persistent output restriction, and necessary active correctness of later lookup on an initially stored pair |
| [NoDescent.lean](../lean/NoDescent.lean) | 15 | The contradictions from the two displayed descent conditions in §§6 and 9, persistence of simultaneous settlement, and its attainability for each finite predicate of propositions |

The abstract premise called `rich` in [DecideRows.lean](../lean/DecideRows.lean) applies to $\mathrm{Live}(s,-)$ for valid $s$. Partition is (3). Monotonicity holds since every target of a step is active, so the same steps witness wideness under a larger guard. In [StoreRows.lean](../lean/StoreRows.lean) take the output restriction to be the universal predicate for general tables. For normalized tables use $W_v$ and persistence of membership. The Lean statements do not implement the diagram, all arities of the thinning construction, or the passage from composition of arrows to (10). Those are external arguments above. No theorem named in the table asserts the choice implication or its failure.
