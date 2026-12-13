# Reordering dependent choice and an ordinal obstruction

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

The question is unboxed Relational Choice (RC) versus Transversal Choice (TC) in C with the relational type system. All unmarked conditions are at the point of evaluation. This note assumes no external correctness of a model's natural numbers, sets of relations or tests of well-foundedness. Only typed definable families or ones supplied by hypotheses are used. An order on a quotient is always expressed by a relation on the codes, never by adding a quotient type.

**Main results.**

1. RC gives dependent choice along **any internally well-founded strict partial order on an internally countable set** when the request respects actual agreement on predecessors. The order itself may change arbitrarily at further points. More generally the same conclusion holds when the set can be enumerated by any well-order supporting modal induction as specified below.
2. In any separation, every failed equivalence relation gives rise to an internal prewellordering of available lengths. It has no last position. Every proper initial segment has an admitted system of labels on the original type. The full prewellordering has no admitted cofinal sequence even indexed by any one of the modally accessible well-orders, including the internal natural numbers. A single cofinal family of **positions** with no prior choice of codes would suffice for a contradiction.

The first result and the block and prolongation lemmas used for the second have a Lean check in `Blocks.lean`, importing `FutureRec.lean`. The comparison and cofinality arguments in §5 are mathematical proofs. This does not settle RC versus TC.

## 1. Dependent choice respecting current values

Let $A$ have type $\alpha t$, $q$ have type $\alpha\alpha t$ and $\sigma$ be an output type. A history $H$ is a graph of type $\alpha\sigma t$. Define $\mathrm{DC}_\sigma(q,A)$ by quantifying over requests $U(x,H,v)$. The two hypotheses on the request are:

* For every $x\in A$ and every history $H$, at least one $v$ is allowed.
* Whenever $H,J$ agree **currently** on every pair $(y,w)$ with $y\in A$ and $q(y,x)$, they allow the same outputs at $x\in A$.

The conclusion is an admitted $G$ with a single output $v$ at each $x\in A$, satisfying $U(x,G,v)$. A request must be total even on histories which are not graphs of functions. An arbitrary default is legitimate when invalid histories will be ruled out separately. The second clause is an explicit constraint, since C also has requests which distinguish coextensive history entities.

### Starting point

For any relation $r$ write
$$
 [r]P(i)=\Box\forall j\,(r(j,i)\to P(j)),\quad
 A_r(i)=\Box\forall P\,(\Box\forall j\,([r]P(j)\to P(j))\to P(i)).
$$
By the modal recursion result, $\mathrm{DC}_\sigma(r,D)$ holds under the RC instance for selection of $\sigma$ and $D(i)\to A_r(i)$. To see this, use the relation $r(j,i)\land A_r(j)$ in the earlier recursion theorem. It supports boxed induction without any assumptions. In the request, allow everything off $D$. On $D$ all needed predecessor edges are preserved currently. The graph obtained by that theorem therefore meets the request by actual agreement, without identifying distinct histories. This is `fromAccessible`. Existence at the output type is a theorem of C.

## 2. Choosing whole blocks

Suppose the $B_i$ for $i\in D$ partition $A$, given as one relation. Empty blocks are allowed. Whenever $x\in B_i$, $y\in B_j$ and $q(y,x)$, require $i=j$ or $r(j,i)$. No order properties of $r,q$ are needed at this step. Then
$$
 \mathrm{DC}_{\alpha\sigma t}(r,D)
 \land \forall i\in D\,\mathrm{DC}_\sigma(q,B_i)
 \quad\Longrightarrow\quad \mathrm{DC}_\sigma(q,A).
$$
The higher output type on the left is important.

Given $U$ as in §1, the outer process selects one entire history entity $H_i$ per block. For any proposed outer history $L$ put
$$
 T_L(x,v):=\exists j\in D\,\big(B_j(x)\land\exists F\,(L(j,F)\land F(x,v))\big).
$$
For a trial block $H$ let $J$ agree with $H$ on $B_i$ and with $T_L$ elsewhere, using the exact conditional formula. Demand of $H$ that on $B_i$ it have one output at each $x$, satisfying $U(x,J,v)$. For fixed $L$ this demand is possible by the inner dependent choice, since changing $H$ off the within-block predecessors of $x$ does not affect the test at $x$. For the outer process the demand respects actual agreement on all preceding blocks. This is because the values used outside $B_i$ for a predecessor of $x$ come from a block with $r(j,i)$.

Use the outer principle and take $G=T_L$ for the resulting graph $L$. On each block it agrees in extension with the selected $H_i$ since the blocks partition $A$ and $L$ has a unique output there. At each $x$ the assembled $G$ agrees with the history tested by $U$ on all required pairs. This proves the claim. See `innerLocal`, `outerLocal`, `combine`, `byBlocks`.

The principle passes to restrictions of $A$: use a request ignoring the arguments outside the restriction and allowing arbitrary outputs there. It is also invariant under any currently represented isomorphism, even across label types. Translate histories by the graph of the isomorphism and back. Both translations preserve current agreement on the corresponding pairs, and the round trip agrees on the domain. No substitution of actual coextensions for identities is involved.

## 3. Reordering and well-founded partial orders

Let $r$ well-order $D$ and suppose $\mathrm{DC}_{\alpha\sigma t}(r,D)$. Let $q$ be irreflexive and transitive on $A$ and admit induction there for all admitted predicates. Suppose a represented partial function from $D$ has range containing $A$. **Then $\mathrm{DC}_\sigma(q,A)$.**

For $a\in A$ write $C_a$ for the cone of $a$ and its predecessors. First suppose $\mathrm{DC}_\sigma(q,C_a)$ for each $a\in A$. Place $x$ in block $i$ if $i$ is the first index whose assigned value $a$ belongs to $A$ and has $x\in C_a$. The blocks exist by the enumeration and the internal minimum test. Each is empty or contained in one cone, and if $q(y,x)$ then $y$ is placed no later than $x$, by transitivity. Thus §2 applies. This is the assembly lemma.

Now prove the hypothesis about cones by ordinary induction on $q$. For $a$ apply the assembly lemma to the strict predecessors of $a$. The required smaller cones have the principle by induction and restriction. The same partial enumeration still reaches every element of that predecessor set. Add $a$ as a final label by a single existential choice, keeping the previous outputs. This works because none of the earlier predecessors requires the output at $a$. After the induction, apply the assembly lemma once more to all of $A$.

These are `shrink`, `onTop`, `splitByFirst`, `assemble`, `reorder`, `reorderAccessible`. No uniform enumeration of *orders* and no relation between future versions of $q$ and $r$ were needed. In particular the argument does not establish $A_q(a)$, and does not require it.

## 4. The internal natural numbers and extension by unused classes

For a relational number type take $N,0,s,l$ for membership, zero, the successor term and strict order. At the evaluation point assume the induction principle for $N$ and that $l$ well-orders $N$. Let $p$ be true. Require necessarily that whenever $p$ holds the following hold:
$$
 N0,\qquad Na\to N(sa),\qquad Nb\to\neg l(b,0),\qquad
 Na\land Nb\land l(b,sa)\to(b=a\lor l(b,a)).
$$
Use $r(b,a):=p\land Nb\land Na\land l(b,a)$. **Every current number has $A_r$.** In fact prove $\Box(p\to Na)\land A_r(a)$ by ordinary induction. For zero use the guarded laws and modal progressivity of $A_r$. For the step, the first conjunct is preserved by the guarded successor law, and every predecessor of $sa$ at a further point is $a$ or a predecessor of $a$ there. Hence it has $A_r$ by persistence and heredity. The latter follows by applying $A_r$ to the progressive predicate $[r]A_r$. Apply progressivity again. The formal result is `numAccessible`.

The guard may be the conjunction of the four laws themselves. Thus one only needs actual laws on the number presentation, with $s$ a term of the indicated type. In the Frege presentation at an infinite type, use zero as the property of having no instances and $s(a)$ as the property of having an instance whose removal leaves a property counted by $a$. The numbers form the intersection of admitted inductive properties. Every number counts a subset of the infinite type, by adjoining fresh elements in the induction. On numbers, a common counted property gives equality by the Frege common-instance lemma, and removing one element establishes injectivity of successor. Zero is outside its range. These give the ordinary internal Peano order with the laws displayed above. The starting infinite type needed here is available when TC fails: an internally finite enumeration supplies a well-order and hence a transversal. For this background see the Frege iteration in the [Logical Maps write-up](https://github.com/zwlgzwlg/Logical-Maps/blob/main/logical-maps/topics/classicism/writeups/relational-choice-r-implies-transversal-choice-r.md). The formal check starts with the explicit numerical hypotheses.

### Application to a failed equivalence relation

Suppose $E$ is an equivalence on $\sigma$ without a transversal, $P$ a partial transversal, and $C_x$ an admitted family of covers, each meeting every class. If $q$ well-orders $A$ and $\mathrm{DC}_\sigma(q,A)$ holds, there is a single graph choosing for each $x\in A$ an element of $C_x$ in a class disjoint from $P$ and different from the classes chosen for other labels. Their union with $P$ still misses a class.

At $x$ call a value eligible if it meets the stated cover and avoids both $P$ and all classes represented in the supplied graph at predecessors. Request an eligible value if any exist, allowing any value otherwise. This respects current agreement and is everywhere serial. For a solution $H$, form $G$ by retaining just the entries eligible in $H$. The retained entries together with $P$ form a partial transversal by comparability of labels, so they miss a class. Every label has an eligible output relative to $G$, by using that class. Ordinary induction now proves that at every label the output in $H$ is eligible: if this holds at all predecessors, $G$ and $H$ already agree there. No default is used. See `successSep`, `noFailure`, `extendByDC`.

## 5. A canonical prewellordering from *any* failure

Assume C and unboxed RC. Fix a failed equivalence on $\sigma$ as in §4. Call a code good if it presents an internal well-order on some admitted subset of $\sigma$ and satisfies $\mathrm{DC}_\sigma$ there. A code can be a reflexive binary relation, taking the diagonal as field and deleting the diagonal for the strict order. These tests are formulas of C, including the single fixed output-type dependent choice test. Denote by $\Omega$ the comparison of good codes modulo *actual* order-isomorphism.

Here are details that justify ordinal notation in this Henkin setting.

1. Two admitted well-orders are comparable by admitted initial-segment isomorphisms. The union, expressed by an existential quantifier, of all isomorphisms between initial parts is one such isomorphism. Two witnesses agree on the overlap by induction on the domain, since the predecessor images determine a point of a linear order. The initial parts on each side are nested, and if both complements are nonempty their least elements extend the union. A well-order cannot admit a strict order embedding of itself into a proper initial part: induction shows an increasing self-map never moves a point down. Consequently any admitted strict order embedding suffices for the corresponding weak comparison.
2. For any presented order, the positions before it are exactly those of the restrictions strictly below its individual points. For a good code all those restrictions are good by §2. Every nonempty admitted family of good codes has a least position. Pick one code in the family and, if necessary, take the first point in its field whose preceding segment is isomorphic to a member of the family. These claims concern represented tests only.
3. There is an empty code. There is no last position. Indeed a good order admits an injection into a partial transversal on $\sigma$ by §4 with $P$ empty and all covers universal. The range omits an element. Transfer the order to that range and add an omitted element on top. The dependent choice test transfers by §2 and the one-step argument of §3.
4. Every proper segment through a specified position has a transversal on codes. For the strict segment use all the initial restrictions of one code, each specified by a point, and then include the code itself for the closed segment. If the target is an arbitrary cofinal presentation of the same positions, RC selects one appropriate representative for each point of the segment.

**No cofinal family indexed by a modally accessible well-order.** Suppose $r$ well-orders $D$ at a type $\iota$, every $i\in D$ satisfies $A_r(i)$, and a single admitted relation assigns to each $i$ a nonempty family of good codes all at the same position. Assume its positions cofinal in $\Omega$. A family assigning a single code is the special case of singleton fibres.

Apply RC at the evaluation point to take one code $R_i$ per $i$, allowing arbitrary outputs outside $D$. Take the ordinary lexicographic sum $L$ of the $R_i$ over $D$ on labels $(i,x)$ with $x$ in the field of the selected code. Use haecceity codes for the pairs, of type $\lambda=\iota\sigma t$. All tests can use existential quantification over the chosen code. The construction only relies on the actual single-valuedness of the graph. To see well-ordering, take the first occupied index and then the first label there. Each block is isomorphic to its good code, so satisfies $\mathrm{DC}_\sigma$. The outer $\mathrm{DC}_{\lambda\sigma t}(r,D)$ holds by §1 at that particular higher output type. Therefore $L$ satisfies $\mathrm{DC}_\sigma$ by §2.

Use §4 to inject $L$ into $\sigma$ and transfer its order. The resulting good code bounds all the $R_i$ since every block embeds into the sum. Its successor in $\Omega$ is larger than all of them, contradicting cofinality. This proof uses neither an externally well-founded quotient nor an assumption that the failed equivalence classes were ordered.

The very same proof rules out cofinal families indexed by any well-order $D$ supporting the indicated outer dependent choice. By §3 this includes any well-order on a set enumerated by modally accessible well-ordered labels, even when the given order on $D$ has no modal accessibility proof. In particular no internal countable cofinal sequence exists.

### Exact remaining issue

This produces an ordered quotient from a completely arbitrary failed instance. It does **not** imply that $\Omega$ itself is unselectable. A transversal on $\Omega$ would give a true internal well-order on the selected codes. It would have to fail the higher dependent choice instance just used. The argument does not convert actual well-foundedness of that order into modal accessibility. Nor does it rule out that $\Omega$ has no transversal. The latter case is exactly where treating a quotient of codes as a new sort would introduce an unjustified choice assumption.

### Checks

The file `Blocks.lean` passes both repository audits on 23 theorems, using Lean 4.33.1 and the same Classicism modules as the modal recursion note. The order-comparison, coding, isomorphism transfer and Frege background steps of the mathematical argument are given separately. No claim of a Lean check of the full cofinality statement is made.
