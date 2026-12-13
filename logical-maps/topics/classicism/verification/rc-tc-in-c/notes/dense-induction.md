# Which induction is valid on the earlier elements?

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

This compares the two notions of induction in the homogeneous diagram. In particular it gives an ordinary well-order in the structure of earlier elements, with elementary self-embeddings of bounded image. A model in §5 tests the converse to a step in the comparison. It has both choice principles.

## 1. Two predicate operations

Use a true guard $v$, abbreviating $\Box(v\to p)$ to $\Box_v p$, and write $d p=\Box_v\Diamond_v p$. For a relation $r$ on one sort put
$$
 N(P,a)=\Box_v\forall b(r(b,a)\to\Diamond_v P(b)),\quad
 L(P)=\Box_v\forall a(N(P,a)\to P(a)),\quad
 D(a)=\Box_v\forall P(L(P)\to P(a)).
$$
The earlier recursion result uses $A_s$ for $s(b,a)=v\land r(b,a)$. In that operation a predecessor must already satisfy the induction hypothesis at the point where its edge is tested. In $N$ it need only be possible at a further active point. Consequently fewer predicates qualify for the intersection defining $D$.

The following are consequences of C alone.

1. At active points $D(a)\leftrightarrow N(D,a)$.
2. $A_s(a)\to D(a)$.
3. If $\Box_v\forall b,a(r(b,a)\to\Box_v r(b,a))$, then $dN(P,a)\to N(P,a)$ and $dD(a)\to D(a)$. In particular $v\land N(P,-)$ and $v\land D$ are regular predicates in the sense of the earlier-elements note.

For 1, $N$ is monotone under necessary active implications. Suppose $N(D,a)$. At any later active point it still holds. For any $P$ satisfying $L$, every $D$-member satisfies $P$ there and at every later active point. Hence $N(P,a)$ and $P(a)$. This proves $D(a)$. Conversely whenever $L(P)$ we also have $L(N(P,-))$ by monotonicity. Apply this to $D$, which satisfies $L$ by the first half. Thus $D(a)$ implies $N(D,a)$ at active points.

For 2, if $L(P)$ then the predicate $x\mapsto(v\to P(x))$ is progressive for $s$ in the original recursion sense. At any active step the original predecessor condition supplies $P$ at each required later active edge, hence $\Diamond_v P$ there, so $L(P)$ applies. Inactive steps are automatic. Apply $A_s(a)$ at all active occurrences.

For 3, a failure of $N(P,a)$ is witnessed by a later active $b$ with $r(b,a)$ and $\Box_v\neg P(b)$. From there both clauses persist at active points, so $N(P,a)$ is then permanently false. This is incompatible with $dN(P,a)$. Use 1 to transfer the result to $D$. The other directions of regularity follow from persistence of $N,D$ and the restriction to $v$.

## 2. Exact comparison

Now use $M,B,v$ of the homogeneous diagram and the earlier-elements note. In particular old propositions satisfy recurrence, and any persistent predicate with old parameters having an instance in $M$ has an old instance. Take any old $r$ satisfying the hypothesis of 3. Its trace is the relation on $B$ given by testing $r$ on old parameters in $M$. It has a regular representative since the tests are settled on old elements.

**The trace of $D$ is exactly the ordinary accessible part of the trace of $r$**, calculated with all the sets of the earlier-elements interpretation. Here ordinary accessibility is the intersection of all predicates closed under the ordinary predecessor rule, without modal operators.

Indeed for any old regular $P$ and old $a$,
$$
 M\models N(P,a)
 \quad\Longleftrightarrow\quad
 \text{every old } b \text{ with }r(b,a)\text{ satisfies }P(b)\text{ in }M.
$$
For the forward direction use the identity arrow and settlement of $P(b)$ on old inputs. For the reverse, failure gives a possible active witness to $\exists b(r(b,a)\land\Box_v\neg P(b))$. This is an old proposition persistent at active points, so by recurrence of its negation it is already true. The matrix is persistent on each input, giving an old witness. This contradicts the right hand side.

The trace of $D$ is therefore closed under the ordinary predecessor rule, by 1 and regularity. Conversely if the trace of an old regular $P$ is so closed, the trace of $v\land N(P,-)$ is contained in that of $P$. Both are regular. The inclusion theorem in the earlier-elements note yields **necessary** inclusion in $M$, precisely $L(P)$. Thus $D$ implies $P$ currently, as required. No quantifier over new predicates in the definition of $D$ has been dropped.

In particular the trace has ordinary well-founded induction on the entire sort if and only if $M\models\Box_v\forall a\,D(a)$. For the nontrivial direction the trace of $v\land D$ is then universal. Apply the inclusion theorem to the regular predicate $\lambda a.v$ and $v\land D$. This obtains the result even on new labels.

## 3. The bounded self-embeddings act on a well-order of the trace structure

In the homogeneous diagram construction one may take the growing order to be the canonical $W_v$ of the universal-height note. For each finite selector fragment include the selector at the failed type. Use the guaranteed strictly bounded jumps for $W_v$ instead of those for the simultaneous tower. Extra movements for recurrence preserve comparisons and bounds. The later compactness and Skolem hull arguments are unchanged. In this variant the selector, relation and guard defining the order are fixed by every $j_d$.

Let $r(b,a)$ say that both belong to $W_v$ and $b<a$. Its active edges persist. The universal-height proof gives $A_s$ everywhere for the masked relation. By §§1–2 the trace of this order in $B$ has ordinary induction. The field and comparisons are settled on old inputs, and the linear order laws on the field hold by restriction. Thus this really is an internal well-order for the regular sets of $B$. Restricting a well-order to an external substructure alone would not prove this.

Every positive $j_d$ restricted to $B$ is elementary in the trace language with the fixed parameters, as shown in the earlier-elements note. The image of its order lies below an **old** label. For detail, if $b_0$ is the common bound in $M$ from the diagram, use $j_{d/2}(b_0)$, which is old. Factor $j_d=j_{d/2}j_{d/2}$ and use the strict comparison at the intermediate stage. It follows that the trace order contains externally descending chains. The graph of this embedding on the order cannot be represented in the trace structure, since induction rules out a represented increasing map into a proper initial segment.

## 4. What the implication back to $A$ would require

If $N(D,a)$ holds, a new predecessor which is currently missing $D$ is harmless provided it has $D$ somewhere later. If $D$ is universal, this implies in particular the ordinary induction rule of §2 in the trace. The original recursion instead needs every actual and future predecessor of a reached node to be reached at its point of occurrence. The next example shows that even the application to one old parameter cannot in general be justified by narrowing the guard.

## 5. A model with universal $D$ but a fixed label beyond every guarded $A$

In external ZFC take objects $n=0,1,\ldots$ and at $n$ the individual order
$$
 I_n=B_0+B_1+\cdots+B_n+\{\infty\},
$$
where $B_i=\{i\}\times\omega$ in its natural order. For $n\le m$ the arrows are the maps $I_n\to I_m$ fixing $\infty$ and all $B_i$ for $i<n$, and acting on $B_n$ by **any strictly increasing self-map** of that block. This includes the inclusions. With ordinary composition these form a category. Arrows out of $m>n$ leave the image of every finite-index block from $n$ fixed.

Admit at each type all profiles whose extensions may depend on the target object and the images of finitely many individuals in the source. This is the ideally full construction with finite pins. For an explicit closure check, arrows with the same target agreeing on the pins transport the parameter identically by postcomposition. Thus each term profile depends only on the target and the union of the finitely many pins of its parameters. Transport takes pins to their images. Application uses the higher profile evaluated on the transported argument, and the logical constants test the laws or range over the full admitted sorts of the target. These constructions have the stipulated dependence. The ordinal order at each target gives one coherent relation $r$ fixed across all transports, and $\infty$ is a coherent section. Every strict comparison persists.

Every subset of each actual type is an extension, by prescribing a profile depending only on the target object. Hence TC and RC hold at every object. One can take one selector at each type preserved under transport, by choosing its extension at each target once using external choice. Use $v=\top$.

Every label of block $B_i$ at $n>i$ has $A_r$. Prove this by external induction over the earlier blocks and their members, simultaneously at all such objects. All later predecessors are unchanged earlier labels, so the progressivity of $A_r$ applies. Every label in any block has $D$ at every object where it occurs. In fact, each predecessor at any further point has $A_r$ after going to the next object, hence $D$ there by §1. Apply $N(D,-)\to D$ to the given label. This proof works for $\infty$ too.

On the other hand, at $n$ take any true proposition $p$ pinned by finite $S$. Choose $y\in B_n$ above its pins in that block. There is an endomorphism $f$ shifting the tail from $y$ up one step, fixing $S$. Use the predicate $P$ on individuals whose extension at an arrow $h$ from $n$ is universal except when the target is $n$ and $h$ fixes $S$ pointwise. In that case omit exactly $y$. This profile is admitted. If the conclusion of progressivity fails at an arrow, it fails at $y$ at such an $h$. Then $fh$ still fixes $S$, the transported $p$ is true there, and $y$ is a predecessor of $f(y)$ excluded by the transported $P$. Thus the boxed predecessor premise is false at $y$ after $h$. This proves modal progressivity for $p\land r$ at every arrow. But $P(y)$ is false now, so $y$ lacks $A_{p\land r}$. By heredity $\infty$ lacks $A_{p\land r}$ as well.

This shows at every starting object
$$
 \forall a\,D(a)\quad\land\quad
 \forall p\,(p\to\neg A_{p\land r}(\infty)).
$$
The comparison is on the specified labels. There is no obstruction to finding a different presentation in the example.

### Retaining the example after passing to earlier elements

One can impose the recurrence and witness conditions of the homogeneous diagram here too. Use a countable elementary subdiagram of the action model with the coherent sections above and take the path as in §6 of that note. After each round of finitely many decisions pass to a strictly higher object. The requirement that this happens can be expressed by the index order of the original objects, or just the consequences below can be recorded in the path language. For decision on an earlier proposition, go where it is permanently false if possible, and otherwise it already satisfies $d$. The subsequent increase of object preserves the decision. The Ramsey argument on Skolem terms and the restriction to the nonpositive hull therefore give the same recurrence and old-witness facts. The statements of the last display and the laws of the order, RC and TC hold throughout the path and transfer to the new fibre. No bounded jumps for the full order with last element and no failed TC are required here.

Moreover every arrow in the original path between distinct sampled indices sends **every** non-top individual to an $A_r$-label, as it is then in an earlier block. This is a first-order diagram assertion and transfers. Thus in the resulting $M$ every old individual except the old top satisfies $A_r$. Nevertheless the old top still fails $A_{p\land r}$ for every truth, while its entire trace order is well-ordered by §§1–2. In particular the failure is not remedied by requiring that every old predecessor already pass the stronger test.

## Verification

The 23 theorems in `DenseAcc.lean` pass both Lean repository audits. They cover §1, the permanent witness test, and the internal regularity and lifting steps in §2. The trace interpretation, homogeneous diagrams and explicit model are mathematical arguments. These results distinguish the induction rules but do not settle RC versus TC.
