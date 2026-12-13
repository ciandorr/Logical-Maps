# Protection of equivalent pairs, and a basis of truths

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

This note uses the unboxed formulations in Logical Maps. Most of the results are at a single type. The distinguished proposition type is $t$. Unless a modality is displayed all statements are made at the original point. No Barcan principle or use of necessitation on choice is intended.

## 1. Exact criterion under a basis hypothesis

Write $s\le r$ for $\Box(s\to r)$. A **basis** is an admitted family $B$ of true propositions such that every true $p$ has some $b\in B$ with $b\le p$. Say BWO if some such family has an admitted actual well-order. We may allow false members and ignore them by restriction. No requirement is placed on its order or on its coinitiality at other points. Having an actual well-order of the whole proposition sort suffices. The basis hypothesis does not follow simply from local RC by any argument here.

For an actual equivalence $R$ on $\sigma$, set
$$
        Q(x,y)=\forall z\,(R(x,z)\leftrightarrow R(y,z)).
$$
$Q$ is necessarily an equivalence and agrees with $R$ here. Take an admitted relation $G(x,p)$ giving each $x$ at least one true proposition $p$. Only its true outputs matter. Say that $G$ protects $R$ if, whenever $R(x,y)$, every such pair of outputs $p,q$ for $x,y$ respectively satisfies
$$
                  \Box(p\land q\to Q(x,y)).
 \tag{1}
$$
Outputs are taken before entering the box.

**Criterion.** If the membership choice relation at $\sigma$ exists and BWO holds, then $R$ has a transversal iff it has a protecting relation. In the forward direction no choice or basis is needed. In the reverse direction BWO can be restricted to refining at least one output on one member of each class.

For the forward direction, for each $x$ let $a$ be the unique representative of its class and assign the proposition $Q(x,a)$. This is a graph obtained by comprehension. The necessary equivalence laws give (1).

For the reverse direction, fix a true $r$ and write
$$
     E_r(x,z)=\Box(r\to Q(x,z)).
$$
This is an equivalence refining $R$. Moreover $E_r(x,y)$ implies that the two rows $E_r(x,-)$ and $E_r(y,-)$ are **identical**. Indeed $E_r(x,y)$ persists by 4 and the rows agree in extension wherever it holds, so use Intensionality. Call $x$ eligible at $r$ if there exists a true $p$ with $G(x,p)$ and $r\le p$. Two eligible members of the same class are $E_r$-equivalent by (1).

In each class take the least true $r\in B$ at which **some** member is eligible. The set searched is independent in current extension of the starting representative. For any eligible member $x$ there, apply the selector to $E_r(x,-)$. The output belongs to the original class, since $r$ holds. The row identity just proved makes the output independent of $x$ as an entity. Existentially quantifying all the inputs subject to these tests gives the transversal. This uses leastness in an ordinary calculation. There is no modal assertion about an operation choosing $r$.

In fact the only use of BWO is to supply an admitted assignment of **one common** eligible index $r$ per class. More precisely, it suffices to assign $r$ for which the class contains an eligible member, regardless of which member is used to request the index.

## 2. Equivalence with selection on downward-closed families

A downset here is an inhabited family of true propositions closed under passage to stronger **true** propositions. Write DSC for an admitted choice graph on downsets, selecting one of their members and giving the **same proposition** on any two coextensive downsets. This last requirement is essential. RC at $t$ alone gives a choice graph without that guarantee.

**In C, BWO and DSC are equivalent.** For a given well-ordered basis, take the first basis member in the downset. The downset is inhabited, so it contains some basis member.

Conversely let $F$ witness DSC. For a family $A$ of true propositions put
$$
 M_A(q)=q\land\forall p\,(A(p)\to\neg\Box(p\to q)).
$$
If inhabited, it is a downset by transitivity of necessary implication. An attempt is an admitted strict well-order on a family of truths $A$ such that at each $a\in A$, with $I$ the part of the attempt strictly before $a$, we have $M_I(a)$ and $F(M_I,a)$. These are local statements. In particular the argument of $F$ is a predicate term abstracting the formula for $M_I$.

Any two attempts are comparable by initial inclusion. Say a point matches if it belongs to both and its two predecessor sets agree. Otherwise, if neither attempt is initial, take the first nonmatching point in each. The points before either gap occur before the other gap, since they match and a gap strictly before any of them would have to match as well. Formally if the other gap is below such a point then it belongs to the first predecessor set by agreement there, hence is earlier than the first gap and matches. Thus both gaps have exactly the same predecessor sets. Their missed downsets are coextensive. DSC gives equality of the two points, contradicting their failure to match.

Take the union by existential quantification over attempts. Its strict order is coherent and under each point all predecessors are exactly those of any attempt containing that point. Any inhabited subfamily has a least point by looking in an attempt containing one member. Thus the union is an attempt. In checking the step condition one uses extensionality of the output of $F$ on coextensive downsets again. If the missed downset of the union were inhabited, append its chosen point. This fresh point cannot have belonged to the union since $\Box(q\to q)$. The resulting attempt contradicts the definition of the union. Hence the union gives a well-ordered basis.

For a relation $G$ of §1 the following downset is associated with each class:
$$
 D_x(r)=r\land\exists y,p\;(R(x,y)\land G(y,p)\land p\land\Box(r\to p)).
$$
The downsets for any two equivalent inputs agree in actual extension. Thus DSC provides precisely the common index used in §1.

**A fixed type in the absence of BWO.** With RC at $t$, if BWO fails then no admitted partial transversal of coextension at type $tt$ meets all downsets. For otherwise take the representative of a given downset under that partial transversal, then apply membership choice at $t$ to the representative. This gives DSC by uniqueness of the representative, even if all that is known of the representative is its coextension. This contradicts the equivalence. The field of downsets is given by one formula with no parameters. This isolates a specific failed restriction in the no-basis case even if the original $R$ concerned individuals at another type.


## 3. Failed restrictions and uniform splitting

For a field $D\subseteq\sigma$ say $D$ is good if it has a transversal contained in $D$ meeting all classes that meet $D$. In this section assume RC at $\sigma$, BWO and that $D$ is not good. Keep an arbitrary admitted $G$ total in the sense above. It need not protect anything.

For each true $v$ there are $x,y\in D$ with $R(x,y)$ and true $G$-outputs $p,q$ respectively satisfying
$$
    \Diamond(v\land p\land q\land D(x)\land D(y)\land\neg R(x,y)).
 \tag{2}
$$
Indeed restrict $R$ to $D$, giving all outside points singleton classes. Its transversal would give goodness for $D$. Strengthen each guard on a member by conjoining $v$, equivalence of $R$ and membership of that argument in $D$. Use the constant true guard elsewhere. The criterion forces a pair with a possible disagreement of the restricted rows. Identical inputs cannot give such a disagreement. Thus both are in $D$, and at the point of disagreement both are still in $D$ and $R$ is an equivalence. This gives (2).

There is a stronger, asymmetric version. Call $x$ blocked in $D$ if $D(x)$ and there is some true $r$ such that
$$
  \forall y,q\,\big((D(y)\land R(x,y)\land G(y,q)\land q)
                        \to\neg\Diamond(r\land q\land\neg R(x,y))\big).
 \tag{3}
$$
The field of blocked $x$ is good. On this field replace the assigned guard by the conjunction of an $r$ witnessing (3) and an arbitrary true $G$-output of the same input. Use a relation allowing all these combinations and the constant true output on other inputs. If this field were not good, (2) for the strengthened relation contradicts (3) for the first member of the pair.

Let $T$ be its partial transversal, and let $A$ consist of the elements of $D$ in classes missed by $T$. Then $A$ is still not good, by adjoining transversals, and
$$
 \forall x\in A\ \forall r\,\Big(r\to\exists y\in A\ \exists q\,
    \big(R(x,y)\land G(y,q)\land q\land
                   \Diamond(r\land q\land\neg R(x,y))\big)\Big).
 \tag{4}
$$
The witness given by failure of (3) is automatically in $A$ since $x$ is. In particular one can fix a single $x$ and prescribe **any** original truth before asking for a partner. The partner can depend on the truth. One may incorporate $D(y)$ into the initial guard relation when it is important for that membership to be retained too.

## 4. Arbitrary finite lists and open classes

Fix $x\in A$ in (4). Given any internally strongly finite list $P$ of records $[z,p]$ with $R(x,z)$ and $p$ true, and a true proposition $v$, take
$$
 r=v\land\mathrm{Equiv}(R)\land
     \forall z,p\,(P([z,p])\to R(x,z)\land p).
$$
Apply (4). At the single arrow witnessing it, all originally listed records persist as members of $P$ by strong finiteness. Thus at that arrow $v$, the new guard $q$ and **every** old $p$ hold, and the new $y$ is inequivalent to every old $z$. In fact all the old $z$ are still equivalent to $x$ there. Necessity of identity shows that the new $y$ is distinct now from each of the old $z$. In this application $[z,p]$ is the binary equality code of its coordinates. This calculation works for any admitted list for which the individual memberships persist. The truth $r$ is a single formula, even for an internally finite list that is externally infinite.

Starting with the empty list, append $[y,q]$ at each step for the same $x$. Thus we can grow a clique in this one class. Given any internal finite index set one can also run finite induction, adding a new entry when its index is fresh, maintaining a finite predicate for the records, an index graph and the condition in (4) as a local hypothesis. Each two distinct entries $z,y$ have a possible separation with $v$ and both assigned guard outputs still true. The proof even gives a common arrow for separating a newly added entry from all its predecessors, with those predecessors remaining together. It does **not** assert simultaneous pairwise separation of the entire list under those guards.

Another formulation, verified separately, is that in $D$ the field of anchors $a$ admitting such a clique in their class for a given internally finite request is itself not good. In this formulation the outputs at an index may form a nonempty family, with the separation tests required across all choices at distinct indices. The records include a common truth $s$ with $\Box(s\to R(a,z)\land p)$ for each current entry $[z,p]$. The induction preserves this by conjoining the old truth with $R(a,y)$ and $q$. At a step one applies (2) to the failed field of previous anchors, using as guard a common truth for a previous list conjoined with one output at the anchor. The list of the first anchor can then be extended by the second anchor. If the earlier anchor field were good, deleting the classes of its transversal and applying the induction hypothesis to the remainder would give a new anchor missing that transversal, a contradiction.


## 5. Splitting over an elementary submodel

Suppose a separation exists **with BWO**. Work in an action diagram with countable base fibre $N$ satisfying C, all RC instances, the failed equivalence $R$, and BWO. Countability can be arranged by taking a countable elementary subdiagram. Use a language with a symbol for each typed term with its free variables, and the truth predicate on propositions. For each type choose and fix a membership selector in $N$. Ordinary first-order formulas with parameters in a fibre translate to typed formulas there. Use $N(a)$ for the elementary Skolem hull in the current fibre built using the fixed selectors and the input $a$. Its elements are exactly the current uniquely definable outputs over $N,a$. This follows by applying membership choice to the predicate abstraction of each witness query. This is a statement about graphs of Skolem functions at the current point.

There is a countable elementary extension of the action diagram, with base fibre $M\succ N$, containing an admitted $A$ which is not good, and a relation $G$ as in (4), satisfying all of the following.

* No class meeting $A$ meets a partial transversal from $N$.
* All members of $A$ have one complete one-variable type over $N$.
* For each $a\in A$, each true $G$-output $q$ of $a$ forces every true proposition in $N(a)$. Precisely, if $u\in N(a)$ is true here, $\Box(q\to u)$ holds here. In particular any arrow at which $q$ is true is elementary on $N(a)$.

This can be shown directly, without the special earlier model of [elementary-guards](elementary-guards.md). Name $N$ and impose the elementary diagram of the starting action structure. The first two requirements are schemes over the original constants. For the third take each formula $\psi(a,u)$ with parameters from $N$ and $u$ of propositional type, and require
$$
 A(a)\land G(a,q)\land q\land
 \psi(a,u)\land\forall w\,(\psi(a,w)\to w=u)\land u
 \quad\longrightarrow\quad\Box(q\to u)
$$
universally on its free variables. This formulation concerns the actual earlier output. It never presumes stability of the singleton row.

Consider a finite fragment. First combine the finitely many requested earlier partial transversals by priority and remove their saturation. The remainder is not good. Partition it by the finitely many unary tests and choose a cell $D$ that is not good, using finite union of good fields. For $a$ take the conjunction of all originally true singleton outputs in the finitely many requested rows, defaulting to $\top$ for an inapplicable row. This assignment has an admitted graph by finite case distinction, taking all outputs as variables **before** forming the conjunction. It gives a relation $G$ total on all arguments. Apply (4) to this $D,G$ to get $A$. All the requirements of the finite fragment hold. Compactness and downward Löwenheim–Skolem give the extension. In the third condition the earlier formula term or its negation is itself an element of the hull for any tuple of its parameters. This proves the claim about elementary transport. The same conclusion can alternatively be drawn in the diagram of [elementary-guards](elementary-guards.md) from the failed signed cell and the stronger guard of §4 there.

## 6. Endomorphisms fixing earlier elements

Fix $x\in A$ in $M$. There is a countable elementary extension $M'$ of $M$ and a term-algebra endomorphism $h$ of $M'$ with the following properties.

1. $h$ fixes every element of $M$ pointwise. It takes every necessary truth in $M'$ to a truth there.
2. There is $y\in A$ in $M'$ with $R(x,y)$ and $\neg R(x,h(y))$.
3. The restriction of $h$ to $N(y)$ is elementary into $M'$. In particular $x,y,h(y)$ have the same unary type over $N$.

Keep the whole expanded action diagram, including any previously named endomorphisms of its base as additional structure. Pass to an elementary extension in which there are $y\in A$ with $R(x,y)$, a true $G$-output $q$ of $y$ and an arrow $k$ from the base to a fibre $V$ such that $q\land\neg R(x,y)$ holds along $k$ and **every true proposition of the old base $M$** holds along $k$. Any finite list of the latter requirements is met by (4) with their conjunction as $r$. This uses compactness for an action diagram, where quantification over arrows, interpretation of terms, transport, and the box clause are first-order. The extra structure on the source is retained by elementary extension. Denote the enlarged base by $U$.

The map $k$ restricts to an elementary embedding on $M$. For each formula on those old parameters use its truth term or its negation. Also $k$ is elementary on $N(y)$ by the schemes of §5. The inclusion of $M$ into $U$ and its image under $k$ in $V$ therefore specify a countable partial elementary identification from $V$ to $U$ sending $k(a)$ to $a$ for each $a\in M$. Only the typed first-order languages of the fibres are used in this identification.

After further elementary extension of the **whole** diagram the identification extends to a fibre isomorphism $j:V\to U$. For completeness, maintain a countable partial elementary map. To include a new argument, require its complete type over the current domain in the other fibre using the existing correspondence. Every finite part is realized there by elementarity of the partial map. Compactness with the whole current elementary diagram and countable reduction gives a further diagram and extends the partial map by that pair. Do this also in the reverse direction. By alternating countably many rounds including all elements from the two fibres present at the start of each round, the union covers both fibres in an elementary chain. No agreement on choices of extra symbols unconnected with the term language is required of $j$. One may name $j$ as additional structure after the construction. Setting $M'=U$ and $h=jk$ now proves all three assertions. The transport and its identification need not preserve all truths on the combined tuple $x,y$.

Repeat this argument with the base just constructed, retaining the added maps and $x,A,G$ in the expanded diagram and keeping $N$ fixed. We get an elementary chain of countable bases $M=M_0\prec M_1\prec\cdots$ with $y_i\in M_{i+1}$ and endomorphisms $h_i$ in the eventual union which fix $M_i$ pointwise. Each $y_i$ lies in the class of $x$, has its elementary hull over $N$ transported elementarily, and moves out of the class under $h_i$. To check the latter assertions after taking the union, the arrow, its target isomorphism, the true guard and the new witness may all be named at the adjoining step. The elementary extensions preserve the statements about them and all the schemes in §5. The $y_i$ are pairwise distinct.

Two consequences delimit the strength of these maps.

* For any true $s$ of $M_i$ and any true $t$ of $N(y_i)$ the proposition $\Box(s\land t\to Q(x,y_i))$ fails. Both truths hold after applying $h_i$, whereas the rows disagree. In particular **no true basis member from either submodel** refines the truth $Q(x,y_i)$. BWO in the large model still gives a refining truth, necessarily outside both submodels.
* The intersection $M_i\cap N(y_i)$ contains no member $z$ of this class. Otherwise $R(z,y_i)$ would be preserved by elementarity on the second hull while both $x,z$ would be fixed, contradicting the split. In particular $y_i$ is outside $M_i$.

These are necessary consequences in the BWO case. They do not by themselves contradict elementarity. The maps are term endomorphisms witnessing particular changes of truth, with no claim that they supply the entire family needed to interpret the modal operator.

## 7. Verification and remaining issue

[Protected.lean](../lean/Protected.lean) checks 12 theorems on fragments, common indices, protection and the basis criterion. [TruthBasis.lean](../lean/TruthBasis.lean) checks 21 theorems including the internal attempt argument and the equivalence with downset selection. [DownSets.lean](../lean/DownSets.lean) adds three for the failure at the fixed type. [FieldSplit.lean](../lean/FieldSplit.lean) checks seven for restriction and application to stronger guards. [GuardClique.lean](../lean/GuardClique.lean) checks eleven for finite cliques, and [OpenClass.lean](../lean/OpenClass.lean) checks seven for (3)–(4) and the list argument. Both repository audits were used. The compactness and back-and-forth arguments in §§5–6 are mathematical arguments.

A proof from C and RC must still handle failure of BWO, or show it impossible, and also exclude the protected-output splitting pattern when BWO holds. The criterion is an equivalence under an extra assumption. No construction here supplies an unconditional protecting relation, a basis in every such model, or a countermodel.
