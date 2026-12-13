# One binary relation sees the bounded loop

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

This strengthens the loop consequences of [simultaneous-histories](simultaneous-histories.md) §6. Assume the unboxed hypotheses for a failed equivalence on $\sigma$ and choice from predicates on that type. Use the simultaneous tower, with a true guard $g$. At the source choose a working pair $R,K$ consisting of a failed equivalence and a graph choosing outside the classes already hit, with a default when there are none left. One can use their working condition itself as $g$ or any true strengthening. It suffices that
$$
            \Box_g(\mathrm{Equiv}(R)\land\neg\mathrm{TCFor}(R)
                                       \land\mathrm{Chooses}(R,K)).
$$
There is no assumption that such a pair is fixed by transport.

## 1. A table recording a strict cut

Write $M_g$ for the persistent simultaneous tower, with $<$ strict necessary inclusion on the stages. It depends on $g$ and the type, and is independent of the working pair. For $a\in M_g$ let $L_{R,K}(a,x)$ say $x$ is the element newly added at that stage in the $(R,K)$ slice. The label test includes $a\in M_g$. The previous StageLabels lemmas say there is a unique label at each stage when the pair works. Moreover **for any pair**, each stage has at most one label, and each label occurs at most once. The uniqueness clause of the addition test and the rule that the new entry at an earlier stage belongs to the slice of a later stage prove these facts without assuming totality.

Use the following term of type $\sigma\sigma t$:
$$
 T(g,R,K,d)(x,y)=
  \exists a,b\in M_g\,
       (a<d\land b<d\land L_{R,K}(a,x)\land L_{R,K}(b,y)\land a\le b).
$$
This is the reflexive order on the labels before $d$, with the domain on the diagonal. In particular when the pair works it codes the entire current strict cut before $d$. These are statements of current extensions. The term itself transports with all four parameters.

Suppose $c,d\in M_g$ with $c<d$ and that $R,K$ works. For **any** other pair $S,J$ there is no admitted increasing embedding
$$
                   T(g,R,K,d)\longrightarrow T(g,S,J,c).           \tag{1}
$$
Even a relation total on the first diagonal with outputs in the second diagonal and preserving strict comparisons suffices for the contradiction. Indeed pull the relation back by labels. It assigns to each stage below $d$ at least one stage below $c$ and preserves strict comparisons between all corresponding values. At $c$ itself there is a lower value. Take the first stage $a$ with a lower value $b$. A value at $b$ must then be below $b$, contradicting minimality. All the sets used for this proof are admitted by abstraction. In particular the two tables cannot have the same extension. [CutTable.lean](../lean/CutTable.lean) verifies the comparison, including the one-sided hypotheses of (1).

## 2. The loop theorem

In an action model consider the objects $(w,g_w)$ obtained by transporting $g$ from the source to a point at which it holds, retaining the transported proposition as part of the object. Only use arrows taking the indicated proposition to the next one. All these objects have working pairs transported from the source. Each has the order $M_{g_w}$ there. The maps on these orders are increasing injections. By [simultaneous](simultaneous.md) §3, from each such object there is an arrow into this category with the whole order image strictly below a current stage at the target. This is the result with parameter $g$, not a claim that the original pair is fixed. The ordinary successor grows at every active occurrence by the available pair, and failure of necessary leastness of the simultaneous union gives the required arrow.

Suppose these objects have only finitely many isomorphism classes. For example take a one-object action in which the chosen $g$ has finite orbit on propositions, or just finitely many true values among its transports. Compose bounded jumps until two objects repeat up to isomorphism. A bound continues to be a bound after applying an increasing map. Closing the path by the isomorphism gives a loop $h$ at some active point carrying the guard there exactly to itself, and a stage $d$ such that $h[M_g]$ lies strictly below $d$. Here and below the notation is local to that point. The loop need not fix any of the selectors.

Choose a transported working pair at this point. Then the single binary predicate $T=T(g,R,K,d)$ has the following property:
$$
 \begin{gathered}
     h^nT\text{ is an actual well-order code on a subfield of }\sigma
                       \qquad(n=0,1,\ldots),\\
     i<j\quad\Longrightarrow\quad
       \text{there is no admitted increasing embedding of }h^iT
                                               \text{ into }h^jT.
 \end{gathered}                                                   \tag{2}
$$
In fact $d>hd>h^2d>\cdots$, while $h^nT=T(g,h^nR,h^nK,h^nd)$ by the term law. Apply (1) to the two powers. There is an increasing embedding in the other direction by matching the common stages. The comparisons are internal to the fibre and the sequence of powers is external. This gives pairwise distinct current extensions, with strict decrease even up to admitted order isomorphism.

Consequently **finite orbits on the current extensions of binary predicates on the failed type alone** suffice to rule out a one-object separation. More precisely it suffices that for each loop and each such predicate two distinct powers have the same current extension, provided the chosen guard has only finitely many true transports. If every binary predicate has only finitely many current extensions across the whole monoid, this alone does not imply finite orbit of $g$ as an entity. It does follow if their entity orbits are finite, by taking the predicate constantly $g$ and using nonemptiness of the type.

## 3. Detecting a change of propositional truth

For a loop $h$ let $f$ be the transport on $\sigma$. Denote by $\chi_i(p)$ the truth of $h^ip$ at this point, for an original proposition $p$. Suppose $f$ is onto. Suppose also the map $f^{j-i}$ has an admitted graph for $i<j$ (for example it is the identity). If $\chi_i,\chi_j$ agree on all entries $T(x,y)$ then
$$
 h^iT(u,v)\ \longleftrightarrow\
                 h^jT(f^{j-i}u,f^{j-i}v)
$$
in actual extension. Take preimages under $f^i$ and use commutation with application. This is enough for the forbidden embedding. So even agreement on this one set of entries is impossible. Neither a graph for the map on propositions nor an admitted truth test for the loop is required.

If $f$ is the identity, the restrictions of $\chi_i,\chi_j$ must actually differ already on entries of $T$ evaluated on the square of the diagonal field of $h^iT$. This field is well-orderable. Indeed agreement there gives the identity embedding. In the surjective case with an admitted map as above one can likewise choose a well-orderable set of preimages of this diagonal if RC is available there for the preimage relation. This last observation about sets of preimages is optional and is not required in (2).

## 4. Application to the finite-table example

Suppose a one-object C action has the proposition algebra of [profiles](profiles.md) and **each arrow on propositions** is of the form $u_i\mapsto u_i$ or $u_i\mapsto\bot$, with the choice possibly varying with the arrow and $i$. These are actual finite tables, with no uniform finite support across all propositions. Each proposition has finite orbit and the action of every arrow on propositions is idempotent. Allow an arbitrary monoid of arrows and arbitrary motion at all the other types.

Then unboxed RC on predicates of a sort $\sigma$ implies TC there if transport on that sort is always onto with admitted graph at the fibre. Indeed $\chi_1=\chi_2$ on all propositions for the bounded loop of §2, contradicting §3. It suffices also that each loop on that sort has some positive power equal to the identity. In particular this applies at the individual sort with constant individuals. The old exclusion based on idempotence of the whole monoid is unnecessary. It would not apply to arbitrary extra motion on the higher types allowed here.

For the proposed H application, retaining the non-well-orderable individual sort and the stated unboxed choice cannot work with constant individuals in this class of one-object actions. TC at that sort and RC would give a well-order by the usual Zermelo argument. The hypothesis on deletion of generators does not follow from just specifying the initial algebra. Neither a cycle on active guards nor the restriction on the transport of $\sigma$ has been shown in general.

## 5. Checks

[CutTable.lean](../lean/CutTable.lean) has seven declarations, all passing the logic and type audits. The term comparisons and use of internal minimum are in that file. The action-model and coding consequences are mathematical arguments. A countable external sequence decreasing in the internal comparison is compatible with absence of a descending sequence represented by an admitted graph. No external well-foundedness assumption is hidden in §2.


## 6. Forcing a height increase with a different type

Here is a consequence for a one-object model with the deletion action on propositions, even if the failed type is a higher type on which no transport condition is imposed. More generally assume the following at the given object.

* There is a basis of truths $p$ with the property that $hp$ true implies $hp=p$ for each loop $h$. Finite conjunctions of generators have this property for the deletion action and form a basis.
* At a type $\tau$, each loop has some positive power transporting $\tau$ identically, and along the powers of any such loop two different powers give the same evaluation on every proposition. More precisely for every loop acting identically on $\tau$ there are $i<j$ with $\chi_i=\chi_j$. These conditions suffice since one may apply them to a power. Constant individuals and deletion at propositions are one case.

Use the stable order $W_g$ of [universal-height](universal-height.md) at a fixed basis truth $g$ ensuring the working hypotheses throughout. The universal forest version with all the endpoint laws works too. This order and its comparison are given by terms with just $g$ as parameter for the forest. Hence each loop retaining $g$ maps the order into itself, preserving its strict comparisons. Throughout $g$ its proper segments have weak inextensibility. Write $h(g)$ for its current order type.

Suppose the current $W_g$ admits a graph injection into $\tau$. There is a basis truth $p\le g$ with **$h(p)>h(g)$**. To see this, choose such a $p$ retaining the assertion that the indicated graph injects the entire $W_g$ into $\tau$. This is a single true assertion at the start. For any loop retaining $p$ both $g$ and $p$ are fixed. All powers of the loop thus retain the assertion for the corresponding transports of the graph.

No such loop has bounded image on $W_g$. If one did, take a positive power acting identically on $\tau$, still bounded, and let $d$ bound its image. Use the binary table on $\tau$ as in §1, with this graph in place of $L_{R,K}$ and $W_g$ in place of $M_g$. The proof of (1) needs only an order with internal minima and injective labels. Thus its iterates cannot repeat in extension. Identity transport of $\tau$ and the assumed repeated evaluation on all propositions give a repetition by application to every entry. This is impossible.

It follows that $W_g$ has weak inextensibility relative to $p$ at the object. Indeed let $P$ be necessarily true under $p$ of each current member. At a loop retaining $p$, an arbitrary target member lies strictly below some image member, by the absence of a strict bound and the lack of a last member. Apply weak inextensibility of the original strict predecessor field of that latter member, narrowed to $p$. This gives $P$ on the target member. Since the guards are fixed and the object is the same, weak inextensibility holds throughout $p$. The proper segments inherit the narrowed properties as well. Thus $W_g$ restricted by $p$ is a stable presentation for $p$, of current length $h(g)$. Universality at $p$ gives the strict inequality.

If a field of the required injections is supplied separately at every basis truth, there can be no maximizing height among these truths. No persistent assignment of the injections was assumed. The result does not ensure that any given smaller type can index each stable order.
