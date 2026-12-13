# Finite covers of the earlier elements

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

Continue with the hypothesis of a separation in C under the unboxed RC schema. The model and the order-indiscernibles used below are refinements of [modal-ramsey](modal-ramsey.md). The results concern a necessary form of a countermodel. All uses of comprehension below are on finite lists of types or formulas. The argument with an arbitrary family of types at once is an external first-order compactness argument.

## 1. The new conditions

Write $M_i$ for the fibre at rational time $i$, $M=M_0$, $h_{it}$ for transport between indices of the diagram, and
$$
 B^{<s}_\tau=\bigcup_{i<s}h_{i0}[M_i^\tau]\quad (s\le0),
 \qquad B=B^{<0}.
$$
The earlier-elements interpretation with regular predicates is on $B$. In particular $B$ is generally only a subalgebra when the symbols of the original typed language are used. For a predicate $H$, $|H|$ will mean its current extension in $M$.

In the model constructed here we can require the following. The word *finite* in these assertions about intensions means $\mathrm{Fin}$ from §2 of [modal-ramsey](modal-ramsey.md). It has an internal inductive definition and **allows sets with infinitely many elements externally**.

* At time $t$ for each type $\tau$ there is a finite set $H_t^\tau$ of $\tau$-objects, with a finite graph $E_t^\tau$ assigning distinct tags in $W_v$ to its members. Its entries all have tags at most $b_t$. These properties persist throughout the active cone. At every strictly later index its transported entries form an initial part of the later graph, with all additional entries above its bound. Every element from a strictly earlier index is in the cover at $t$ after transport.
* For $t<0$ every member in $M$ of the transport of any finite predicate from $M_t$ belongs to $B^{<s}$ for every $s$ with $t<s\le0$. In particular
$$
 B^{<s}_\tau=\bigcup_{i<s}|H_i^\tau|
 \tag{1}
$$
where entries dated before $0$ are now viewed after transport to $0$.
* If an arbitrary admitted predicate $Y$ in $M$, with unrestricted parameters, has $|Y|\subseteq B^{<s}_\tau$, then $|Y|\subseteq |H_i^\tau|$ for some $i<s$. It has a finite coextension whose **intension belongs to $B^{<s}$**. This assertion applies also to the restriction of any predicate of $M$ to any one finite predicate in $B^{<s}$.
* In $M$ there is a membership selector at each type that simultaneously respects all these earlier parts. Whenever an argument has an instance in $B^{<s}$, its selected value is in $B^{<s}$. The same operation gives an actual partial transversal for *any* actual equivalence relation, meeting every class that meets $B^{<s}$, with the chosen point in $B^{<s}$ for those classes. The latter property holds simultaneously for every $s\le0$.

The selector assertion is about a new relation in the final fibre. The coherent membership selectors in the original diagram are still used for its Skolem operations and the failed relation. Asserting the new property of those original coherent sections would require a different proof.

## 2. Finite calculations

Recall from the modal Ramsey proof that every finite $H$ satisfies persistence of membership and weak inextensibility for arbitrary tests,
$$
 H(x)\to\Box H(x),\qquad
 (\forall x\,(H(x)\to\Box P(x)))\to\Box\forall x\,(H(x)\to P(x)).
 \tag{2}
$$
In particular the second assertion also holds with both boxes restricted to $v$ by testing $v\to P(x)$. Products, images under terms and finite unions are finite. We describe a few more consequences of the same induction. All assertions with a current condition are proved **conditionally** in the induction predicate. No current hypothesis is necessitated.

1. Every subset in current extension of a finite set has a finite coextension. More precisely, given a finite $H$ and any $Y$, there exists a finite $Z$ such that $Z(x)\leftrightarrow H(x)\land Y(x)$ currently. In the induction from $H$ to $H+a$ decide $Y(a)$ now and either adjoin $a$ to the previously constructed set or leave it unchanged. This works even if $a$ was already present. Two finite predicates with the same extension are identical by (2), applied in each direction to the other predicate, followed by Intensionality. One can always conjoin $\mathrm{Fin}(H)$ to the induction conclusion to have this hypothesis at the adjoining step.
2. There is a **finite predicate of all finite subsets**, as entities, of a given finite $H$. Use the predicate
$$
 \mathcal P_f(H)(Z)=\mathrm{Fin}(Z)\land \Box\forall x(Z(x)\to H(x)).
$$
For finite $Z,H$ its membership condition is equivalent to current inclusion together with $\mathrm{Fin}(Z)$ by (2). At the empty set it is the singleton of the empty predicate. At $H+a$ it is the union of $\mathcal P_f(H)$ and its image under $Z\mapsto Z+a$. For the reverse inclusion in this description restrict a proposed finite subset to $H$ using part 1 and, when it has $a$, adjoin $a$ back. The result equals the original subset by uniqueness. These equivalences hold necessarily for a finite $H$ since its finiteness persists and the reasoning is uniform, so they give the required identities of predicates. This proves the finite power assertion by induction.
3. Any inhabited part of a finite linear order has both a least and a greatest member. Indeed one can induct for the assertion about an arbitrary test $Y$ on the finite field. At the adjoining step compare the new member with the previous extremum if both are relevant. More generally every finite set of tags in $W_v$ has a strict upper bound in $W_v$ at an active point, by nonemptiness and absence of a last label.
4. For any finite $A$ at an active point there is a later active point where
$$
 \forall x,y\in A\;(x\ne y\to\Box_v(x\ne y)).
 \tag{3}
$$
Use the finite set of pair codes from $A\times A$. For a pair $[x,y]$ require $x=y$ or $\Box_v(x\ne y)$. Either one already has the second alternative or one can move to an active point where the first holds. Both alternatives persist at later active points by NI and 4. Thus a finite family of such tests can be met jointly at a later active point by induction on the family. At the adjoining step satisfy the previous tests first and then the additional one, using (2) to preserve the whole previous result. In this proof one may use on arbitrary codes $z$ the formula that any two coordinates making up $z$ satisfy the requirement. For a non-pair code the implication could become nonvacuous at a later point. To avoid this issue include as premise that every member is a pair code. This premise passes to subfamilies in the induction step and being a pair code persists under transport. The product identity for the finite predicates ensures that the resulting tests hold on the entire product at the target. The same induction or one further application of (2) gives (3) there and throughout its active cone.

5. Suppose a finite $T$ of points satisfies (3). Given a starting bound $b\in W_v$, one can give its members distinct tags strictly above $b$, with a finite graph, in such a way that the graph remains a bijection between the transported field and its image at every active point. Indeed induct on $T$ with (3) and the bound condition in the antecedent. The empty graph works for the empty set. A duplicate adjoining has no effect by (2). For a new key choose a tag strictly above $b$ and all earlier tags by part 3, and adjoin the key-tag pair. At later active points this key is still outside the smaller field by (2) and (3). The new tag still exceeds all tags of its earlier graph by persistence of comparisons and (2) applied to that graph. The domain, functionality and injectivity assertions follow throughout the cone. Totality uses the exact equation defining adjoining, not a rule about the absence of new points in general.

A corresponding fact without (3) is useful. Any finite predicate $F$ is the image, at all active points including the present one, of a finite set of different tags under an admitted finite graph. At the adjoining step choose a strictly higher tag and give it the adjoined point as output. If two outputs later become equal, functionality from tags to points still holds. One may use a fresh tag even for a duplicate. The same induction gives the result.

## 3. Adding the finite covers to the diagram

We specify the exact change to §7 of [modal-ramsey](modal-ramsey.md). Add constants at each rational index for $H^\tau$ and $E^\tau$ at each type. They need not be coherent sections. Require their finite and necessary active graph conditions of §1, the inclusions described below between any two indices $i<t$, and
$$
                  H_t^\tau(h_{it}a)
 \tag{4}
$$
for each ground expression $a$ evaluated at $i$ of the indicated type. Ground expressions can now also mention these new constants and their tables. Keep all the indiscernibility, bounds, recurrence, and nondecrease requirements of the modal Ramsey construction, including the common-prefix comparison (9) there.

Work with a finite fragment, hence with finitely many types of covers and finitely many expression patterns. An observation will contain a tag $b$, the proposition $q$ that can be killed, and, for the designated types, the finite sets $H^\tau$ and graphs $E^\tau$ as part of its **base** state. For each such type require at all active points in its cone a graph consisting of pair codes that is total and one-to-one on precisely $H^\tau$, with tags in $W_v$ at most $b$. Use the two associated unary predicates and graph notation $E(x,k)$ to mean $E([x,k])$. This is a finite list of object-language tests. A seed can take all these sets empty. On a step add to the original tests, at the target with the source variables transported,
$$
 \Box_v\forall x,k\;
       \big(E_{\mathrm{old}}(x,k)
        \leftrightarrow (E_{\mathrm{new}}(x,k)\land k\le b_{\mathrm{old}})\big).
 \tag{5}
$$
Also use $\Box_v(H_{\mathrm{old}}\subseteq H_{\mathrm{new}})$, which already follows from the graph condition. These comparisons compose since the tags increase and the two cut equations can be substituted one into the other. An ordinary base step needs no fresh entries.

Install all the finite history and table refinements for the required patterns, exactly as before, retaining this base state at every level. Then add the step requirements that each stored output of the relevant type at the source occurs in the corresponding target $H^\tau$. The requirement can be imposed with a leading $\Box_v$ on all entries of the transported source table. Current inclusion on the entries suffices for this stronger condition by (2) for the finite table and persistence of membership of a finite $H^\tau$. It follows immediately that the new requirements compose. Keep the earlier step requirements on settlement of proposition values, bounds on normalized outputs, killing the old $q$, and strict increase of the observation tag.

We verify productivity and the property of extensions through a later cone from §9 of the modal Ramsey argument. From any valid state first go to an active point killing $q$ and settling its proposition tables, as in the earlier proof. For each cover, the union of the earlier $H^\tau$ and all finite predicates of values from the relevant source tables is finite. The predicates of values are projections of finite sets of pair codes. For clarity the projection of such a predicate $T$ has entries $y$ with $\exists x\,T([x,y])$. Its finiteness follows by induction with the hypothesis that the entries of $T$ are pair codes, using injectivity of the codes. Projecting a newly adjoined pair simply adjoins its second coordinate. Apply §2 part 4 to these unions successively to move to an active point where all satisfy (3), also at all further active points. Earlier decisions persist by (2). Use this point as the start of the later cone.

At **any** further active point take the union just described for the new $H^\tau$. For each type take the finite coextension from §2 part 1 of the part outside the earlier $H^\tau$. It is disjoint from the old part at every later active point by (3) on the union and (2) on the two parts. More explicitly, apply (2) on their finite product to the inequality of the two coordinates conditional on $v$. The union of these two finite parts is identical to the new field by uniqueness in §2. To the additional part assign distinct fresh tags above the earlier observation bound by part 5. Unite the resulting graph with the earlier graph. This satisfies (5), since every old tag is at most the earlier bound and every new tag strictly exceeds it permanently at active points.

Now choose the new observation tag above the earlier tag, all the newly assigned tags and all transported normalized outputs, using §2 part 3. Each graph remains bounded by this tag at later active points by (2). Choose the next $q$, and lift this base step to the higher records by enlarging the transported histories and computing the new tables in order. The cover only has to include the **preceding** tables. Thus an expression at this new observation can use the new cover in its evaluation without any circular test. This verifies the extension property and productivity.

All subsequent thinning operations preserve the extension property and project steps to steps. The compactness and local Skolem construction of [modal-ramsey](modal-ramsey.md) therefore go through with these extra conditions. In particular (4) holds on the entire ground-expression hull. The same applies to the regressiveness result with common prefixes, even for expressions using the new constants. We have imposed no principle of global finiteness inside any fibre.

## 4. Absolute finite predicates

We need a consequence of the comparison theorem that does not follow merely from finite cardinal arithmetic inside an earlier fibre. Fix $i<s\le0$ and a finite predicate $F$ in $M_i$. We claim
$$
                 |h_{i0}F|\ \subseteq\ B^{<s}.
 \tag{6}
$$
At $i$ take a finite set of tags $D\subseteq W_v$ and a finite graph $P$ onto $F$ as in the last paragraph of §2. The domain, graph and image assertions hold at every active point. They can be required with a leading $\Box_v$. Use these objects after transport to $0$.

On $D$ use the reverse tag order
$$
 r(x,y)=v\land D(x)\land D(y)\land y<x.
$$
The edges persist between active points. This relation satisfies the dense induction test on the entire label sort used in (9) of [modal-ramsey](modal-ramsey.md). Here is one verification. At every active point the field is finite and a reverse linear well-order, by §2 part 3. For $a\in D$ its strict predecessor predicate has persistence between active points and weak inextensibility relative to $v$. To see the latter, suppose all current predecessors satisfy $\Box_v Q$. Apply (2) on $D$ with test $x\mapsto(v\to(r(x,a)\to Q(x)))$. For a current non-predecessor equality or the opposite strict comparison persists, preventing a new comparison in the reverse direction. The same reasoning works at each active point. The stable-order induction argument of §5 of [universal-height](universal-height.md) gives modal accessibility on $D$, hence on the whole sort since only members of $D$ are lower endpoints. Alternatively induct on the finite order now, applying the weak inextensibility of each cut to accessibility of its members, then use modal progressivity. The implication to dense accessibility is Theorem 2 of §1 of [dense-induction](dense-induction.md).

Use the endomorphism $j$ obtained by keeping indices at most $i$ fixed and moving $q>i$ to $i+(q-i)/2$, followed by transport to $0$. This fixes $D,P,r$ and $F$ after transport. For $a\in |D|$, the ordinary tag order gives $j(a)\le a$ by the common-prefix result on the entire fibre. Strict inequality would imply $j^n(a)<a$ for every ordinary $n>0$ since $j$ is strictly increasing on $W_v$. This means $r(a,j^n(a))$, contrary to (9) there when $n$ is large enough to separate the moved indices of an expression for $a$ from the original indices above $i$. More explicitly, use the joint expression for $(r,a)$ at index $0$, keeping its indices through $i$ as the common prefix. The earlier output at the last point is $(r,j^n(a))$, and the later output is $(r,a)$. The persistence and dense-induction clauses needed in that comparison have just been verified. Hence $j(a)=a$.

For $x\in|h_{i0}F|$ take any $a\in |D|$ with $P(a,x)$. Since membership in the finite graph persists unconditionally, $P(j(a),j(x))$ at $0$ follows by reindexing and transport. We are not assuming that $j$ preserves the truth of arbitrary applications. Functionality gives $j(x)=x$. For sufficiently large $n$, the image $j^n[M]$ is included in the elements transported from some index strictly below $s$, namely the $n$-fold image of $0$ under the contracting index function. This proves (6).

Equation (1) now follows in both directions. For an element transported from $i<s$ choose $t$ strictly between $i$ and $s$. Use (4) and persistence of membership in the finite cover to get membership in $|H_t|$. Conversely apply (6) to each $H_i$ with $i<s$.

There is also a useful extension of (6) to arbitrary $F\in B^{<s}$ with $M\models\mathrm{Fin}(F)$. It need not already have satisfied the finite test at its chosen index of origin. But at an intermediate index $t<s$ strictly after that origin its transport satisfies the test by indiscernibility, since the assertion about the transported expression at the later evaluation index holds at $0$. Thus (6) applies with $t$ in place of $i$. This observation applies to finite powers as well.

## 5. Bounding a set with all members earlier

Suppose $|Y|\subseteq B^{<s}_\tau$. If it is empty take any $i<s$. Otherwise by (1) and (5) its members all belong to $|H_0^\tau|$. The image of $|Y|$ under the finite graph $E_0^\tau$ therefore has a greatest tag. For instance apply §2 parts 1 and 3 to the finite tag field and the test for having a preimage satisfying $Y$. Take an $x\in|Y|$ at this greatest tag. By (1), $x\in |H_i^\tau|$ for some $i<s$. The tag of $x$ is at most the transported $b_i$, and (5) for the pair $i,0$ puts **all** the members of $|Y|$ into this same $|H_i^\tau|$.

Now take the finite coextension $Z$ at $0$ of the restriction of $Y$ to $H_i^\tau$. In view of the bound this is a coextension of $Y$. It belongs to $\mathcal P_f(H_i^\tau)$ by §2. The latter finite predicate is a transported object from $i$ by the term laws. Hence (6) first applied at its predicate type gives $Z\in B^{<s}$. This proves the third assertion of §1. For $Y$ itself finite the uniqueness result of §2 gives $Z=Y$.

In particular for an admitted predicate $Y$ we have the following equivalence:
$$
 |Y|\subseteq B^{<s}_\tau
 \quad\Longleftrightarrow\quad
 \exists Z\in B^{<s}_{\tau t}\;\big(M\models\mathrm{Fin}(Z)
                  \ \land\ |Y|=|Z|\big).
 \tag{7}
$$
The reverse implication uses the last paragraph of §4. Every external earlier part is thus closed under forming finite sets from its own members in this precise two-way sense. If $Y$ has some members in the earlier part and others outside, (7) need not apply to the external intersection.

## 6. Choice and earlier truth

For any type $\tau$, use the following membership selector in $M$. Choose the point of lowest tag in $|X|\cap|H_0^\tau|$ if this intersection is nonempty, otherwise use the given selector at $\tau$. This is defined by one formula and yields an admitted graph. Existence of the least tag in the first case follows from the finite order argument, and distinctness of tags gives uniqueness. Whenever $X$ has an instance in $B^{<s}$, some such instance belongs to $|H_i^\tau|$ with $i<s$. By (5) the least eligible tag then has its point in this same $|H_i^\tau|$, hence in $B^{<s}$. This is simultaneous for all $s$.

For an arbitrary actual equivalence $Q$ on $\tau$ take the predicate of $x\in H_0^\tau$ for which there is no $Q$-related point in that field with a lower tag. It is partial, and meets each class intersecting $B^{<s}$ inside $B^{<s}$, for all $s$ at once. In particular this applies to the failed equivalence $R$. It shows that the obstruction to completing this particular partial transversal lies entirely in classes disjoint from $B$. Such classes must remain by the failure of TC.

As a further application, any finite family of truth tests in $B^{<s}$ which is itself coded by a finite predicate there has its current truth subset coded by a finite predicate there. Apply (7) to the family restricted by $p\mapsto p$. More generally a predicate of $M$ with arbitrary parameters has such a restriction on every earlier finite set. This property gives no single earlier predicate for the truth function on the entire earlier algebra considered as an extensional structure.

The argument is conditional. Although $H_0$ is internal in $M$ and covers $B$, there is no claim that $B$ itself is an admitted extension there. In fact the members of $B$ at the label type include the images of the tags $b_i$ for all $i<0$, which are strictly increasing. If $B$ at that type were an admitted extension, §5 would bound it by one $H_i$. In making this last contradiction precise, the tags used to enumerate a sort need not agree with its elements when that sort is the label sort. Instead take the test for membership in $W_v$ on the purported finite coextension supplied by (7). The resulting field would have a greatest label $x$. Since $x$ came from an earlier index and is now in $W_v$, indiscernibility gives its membership in $W_v$ at some intermediate index. The tag-bound requirement of the diagram at a still later negative index supplies a greater label in $B$, impossible. This proves nonrepresentability without equating the two uses of labels.

## 7. Formal checks and limitations

[FinPower.lean](../lean/FinPower.lean) checks 21 theorems about finite restrictions, uniqueness, the formula for the finite power predicate, and its finiteness. [FinSettle.lean](../lean/FinSettle.lean) checks 11 theorems including attainment of (3) throughout a later active cone. Its proof uses the finite family of **inequality** tests instead of equality tests. If an inequality remains possible at every later active point, then its two arguments stay distinct by necessity of identity. The other alternative of the settlement lemma makes the inequality impossible at active points. Theorem `lock` implements that argument. [FinOrder.lean](../lean/FinOrder.lean) checks 9 theorems on minimum, ordinary induction, and the passage to modal and dense accessibility on a finite field. For the last two results it assumes that whenever a pair of members currently fails the comparison, it continues to fail at later active points. This follows for the reversed tag order by trichotomy, NI and persistence of strict comparisons. Each file has passed the logic and type-system audits. The tagging, extended process, compactness, use of indiscernibles, and external assertions (1), (6) and (7) are mathematical proofs.

No new axiom allowing actual finite extensions to be transported unchanged has been used. In particular (6) is a property of the constructed model and time choices. The cover at time $0$ is finite **in the model** and can include more elements than the entire earlier part. No global transversal can be obtained just by taking the initial part of this list, since its own extension already misses some classes of the failed relation.
