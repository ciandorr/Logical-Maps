# A fixed type for all modally accessible lengths

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

This concerns the unboxed schemas in the relational types of C. Assume RC and the failure of TC for one equivalence relation $E$ on $\sigma$. The earlier regular cut used dependent choice with a fixed output type. Here modal accessibility itself is used, so the resulting cut is independent of all output types and gives dependent choice at every output type.

## 1. Definitions

For a relation $r$ on labels of type $\iota$, put
$$
 [r]P(a)=\Box\forall b(r(b,a)\to P(b)),\quad
 \mathrm{Prog}_r(P)=\Box\forall a([r]P(a)\to P(a)),\quad
 A_r(a)=\Box\forall P(\mathrm{Prog}_r(P)\to P(a)).
$$
A presentation $(D,r)$ is admissible here if $r$ strictly well-orders $D$ at the current point and every $a\in D$ satisfies $A_r(a)$. There are no further assumptions on $r$ at other points or outside $D$. In particular labels may enter and leave $D$. We compare lengths by admitted actual order-isomorphisms. The property of a **particular presentation** being admissible is allowed to change when that presentation is replaced by an actually isomorphic one.

The modal recursion note showed that the relation $r^*(b,a):=r(b,a)\land A_r(b)$ supports modal induction necessarily. Its edges inside $D$ agree with $r$ here. This gives dependent choice respecting current agreement on predecessors for every output type along an admissible order. The conclusion about choice passes to all currently isomorphic copies by substitution of graphs. Our first step is to show that every admitted length at any type has an admissible presentation on $\sigma t$ itself.

## 2. Masked change of labels

Suppose there is an admitted graph $G(a,x)$ with $x:\sigma$, each row for a current $a\in D$ nonempty, and distinct such rows different in current extension. Let $H$ say these two conditions. Define
$$
 f(a)=\lambda x.\,Da\land G(a,x),\quad
 s(y,z)=H\land\exists b,a(Db\land Da\land r(b,a)\land f(b)=y\land f(a)=z).
$$
For current $a\in D$, $f(a)=f(c)$ implies $c=a$ **even for arbitrary $c$**. Indeed one current instance of the row gives $Dc$ by evaluation of the identical property and the conjunct in the definition of $f$. Then use the actual separation of rows. Thus $f$ is an order-isomorphism from $D$ to its image with relation $s$.

Crucially, the following statement holds necessarily for **all** $a,y$:
$$
 s(y,f(a))\to\exists b(r(b,a)\land f(b)=y).
$$
At any point an edge supplies $H$ there, and the preceding argument applies to its named upper endpoint, proving that endpoint is $a$. It follows that $A_r(a)$ implies $A_s(f(a))$. Indeed at any later point with $\mathrm{Prog}_s(P)$, the test $b\mapsto P(f(b))$ is $r$-progressive by the displayed fact. Apply the definition of $A_r$. The actual graph $G$ need never become a necessary injection.

Under the assumptions at the start, the simultaneous selection result of the modal recursion note with empty initial partial transversal gives such a graph into $\sigma$ on every admissible presentation. In fact each row picks a point and distinct rows pick points in distinct $E$-classes. This proves the reduction. More generally, even without any failed equivalence, it gives the reduction whenever there is an admitted injection into $\sigma$.

## 3. Sums of variable orders

The lexicographic sum of admissible presentations over an admissible order has an admissible presentation. A relation may assign the blocks, provided it is currently single-valued and the block orders have a common label type $\tau$. No operation selecting the blocks as terms is required.

Let $r$ be the outer order, and write $s$ for a block relation. Use the injective triple code $[i,s,a]=\lambda jtb.(j=i\land t=s\land b=a)$. On **all** these labels use the relation
$$
 [j,t,b]\mathrel{L}[i,s,a]\ \longleftrightarrow\
 r^*(j,i)\ \lor\ (j=i\land t=s\land s^*(b,a)).
$$
The right hand side gives a definition by existential quantification over the six coordinates, with no edges to or from noncodes. Each triple is accessible for $L$.

For detail, use outer modal induction for $r^*$ on the property $O(i)$ saying that for every $s,a$ the corresponding triple is accessible. At a step we know $[r^*]O(i)$. For a fixed $s$, apply modal induction for $s^*$ on $a\mapsto A_L([i,s,a])$. The inner progressive step works at every further point. All outer predecessor triples there and thereafter are accessible by $[r^*]O(i)$ and 4. Inner predecessors have the very same first and second coordinates, so the inner induction hypothesis covers them. Progressivity of $A_L$ proves the step. Both inductions are valid since trimming gives the modal induction theorem without any assumption on the initial relations.

Select as the actual field those triples with $i$ in the index set and $a$ a member of its assigned order $s$. The relation on this field is the desired sum since all relevant labels are accessible. Well-ordering follows by taking the least occupied index and the least element of that block. Carrying $s$ in the triple is important. An edge test that recalculated the assigned relation from the graph at every later point would not justify the inner induction.

## 4. A new cut

Set $\delta=\sigma t$ and let $\Lambda$ be the prewellordering of all admissible presentations on $\delta$ by length. Code the pair $D,r$ by its haecceity at a fixed higher type. Keep both original coordinates, since modifications of an intension outside its current field can affect accessibility. This is a single formula with no quantification over types. Section 2 proves it detects all lengths with an admissible presentation at any type. In particular the cut agrees for any two choices of a type with failed TC.

Every shorter segment of a presented length is presented by retaining exactly the same relation and restricting the field. Hence each strict segment of $\Lambda$ has an admissible presentation on $\delta$: take the order for the bounding code. This assertion means each of its labels represents the position of the segment lying strictly before it. Every shorter code is matched by actual order comparison. The segments themselves supply a transversal through that initial part of the codes. As in §5 of the reordering note, any admitted nonempty family has a least position by restricting below or at one member. These arguments use comparison of actual internal well-orders by admitted partial initial isomorphisms, and make no claim of external well-foundedness.

There is no last position by §3 applied to the two-block sum of any presentation and a singleton, followed by §2. The two-element order can be formed from two necessarily distinct labels, using truth and falsity and the single edge from the first label to the second. Every nonempty sum of presented lengths indexed by a presented length is again presented, provided the assignment of positions is admitted. For an assignment functional only up to actual isomorphism, use RC on the labels to choose a code of each assigned length on $\delta$. Then use §3 and §2.

**Regularity.** No admitted assignment indexed by any presented length is cofinal in $\Lambda$. Otherwise the sum just obtained is itself in $\Lambda$, dominates all summands, and its successor contradicts cofinality. This argument is entirely internal, even when the index type and the block types originally differ. In particular it applies to every strict segment of $\Lambda$ and to every height $W_g$ of the universal-height note. Every proper initial length supports dependent choice at every output type by §1, including choice of sets at the fixed type of the regular-cut note. By the extension argument there, these lengths also have copies on $\sigma$ satisfying that fixed choice principle. Thus $\Lambda$ is an initial part of $\Theta$, possibly all of it.

## 5. Limits and verification

If there is a transversal of the positions of $\Lambda$, its well-order has no admissible presentation at **any** type. There is no surjection onto it from any proper initial length. If the positions have no transversal, there is already a failed equivalence with well-ordered quotient and a specified system of admissible presentations for all its proper segments. Neither case contradicts RC by itself. In particular the change-of-labels argument works in the forward direction from an accessible order. It does not lift accessibility backwards along an arbitrary graph of a current injection.

`Compression.lean` checks the modal transport condition, the masking construction and the application to the failed equivalence. `ModalSum.lean` checks modal accessibility of every tagged triple and its exact comparison. The 8 and 6 theorems passed both repository audits. The remaining arguments about the quotient and comparison of lengths are mathematical consequences.
