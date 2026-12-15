# The first cut failing dense inextensibility

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

Conditional on a separation of the unboxed schemas. This is a mathematical argument in the old algebra and trace of [earlier-elements](earlier-elements.md) and [generic-ranks](generic-ranks.md). [RegularSup.lean](../lean/RegularSup.lean) verifies the internal modal calculation in §2, and [DenseLevels.lean](../lean/DenseLevels.lean) handles the height comparison in §6. No external well-foundedness is assumed. All the cardinals, power sets, maps, ultrafilters and sequence lengths in the conclusions are **internal to the trace**.

## 1. Result

Fix any nonzero old proposition $p$ below the active guard $v$. Write $A$ for the old Boolean algebra below $v$, and $I_p$ for the trace order of old $G_p$ nodes. Recall $\kappa=\kappa_p=\operatorname{otp}(I_p)$, and the regular cardinal $\mu=\mu_p\le\kappa$ from [shared-cardinal](shared-cardinal.md), with the change of guard of [generic-ranks](generic-ranks.md) §2. At a node $y$ write $C_y$ for its strict predecessor predicate in the forest for $p$. For a field $D$ define
$$
 \mathrm{DWI}_p(D)=\forall P
 \left[(\forall i\in D\,\Box_p P(i))\to
           \Box_p\forall i\in D\, d_p P(i)\right],
 \quad \Box_p b=\Box(p\to b),\quad d_p b=\Box_p\Diamond_p b .
$$
Let $\delta$ be the first position in $I_p$ whose old label $y$ fails $\Box_p\mathrm{DWI}_p(C_y)$, or $\kappa$ if there is no such position. This definition uses the box in the original $M$, so is a trace definition. One has $\mu\le\delta\le\kappa$, by the WI assertion on the cuts of the common part.

* In all cases $\delta$ is an infinite regular initial ordinal. There is a nontrivial Boolean algebra in the trace and a unital homomorphism from the trace power set of $\delta$ into it, killing every bounded subset and preserving joins of every trace sequence of length below $\delta$. No atom or directedness is required. The algebra uses names for regular events in the evaluations, with equality tested on one old subcondition of $p$.
* Suppose **directedness** holds throughout $p$, meaning $\Box_p\forall b(\Diamond_p\Box_p b\to d_p b)$. Then there is a homomorphism with the same properties **into $A\!\upharpoonright r$ itself**, for some $0<r\le p$. In this case no Barcan hypothesis is needed.
* Thus if $p$ is an old atom with directedness there is a uniform $\delta$-complete ultrafilter on $\delta$ in the trace, and $2^\gamma<\delta$ for every trace ordinal $\gamma<\delta$, with each such power set well-orderable. In the uncountable case this is a measurable cardinal in the sense of admitting the indicated measure in the trace. The argument permits $\delta=\omega$. No normality is asserted.

There is no deduction here of directedness or of an atom in the original separation. A large-cardinal conclusion in the trace need not give a large cardinal of the metatheory.

## 2. The algebra of regular events

For a model $N$ where $p$ is true, put $\rho b=p\land d_p b$. Use $\mathcal R_p(N)$ for the events $a$ satisfying $a=\rho a$ as entities, ordered by necessary implication. The operations are
$$
      a\wedge b,\qquad p\land\Box_p\neg a,\qquad
                         \rho(a\lor b)
$$
for meet, complement, join, respectively. These give a Boolean algebra. Indeed regular events persist at active points and $d_p d_p b\leftrightarrow d_p b$ by S4. For a persistent event $b\le p$, $\rho b$ is its least regular majorant, by persistence and monotonicity. The conjunction of two regular events is regular by persistence and the two projections. Impossibility of $a$ on the active cone is persistent and regular, since $a$ itself persists, and excludes $a$. Their disjunction is dense, by considering possibility of $a$ at each active point. For distributivity use that a persisting $c$ together with $d_p(a\lor b)$ implies $d_p((c\land a)\lor(c\land b))$ at active points. The algebra might lack infinite suprema.

Here is a characterization of DWI. Suppose $D$ has persistent membership throughout $p$. For an arbitrary term predicate $P$, with any parameters in $N$, the equation
$$
  \rho\big(\exists i\in D\,d_p P(i)\big)
             =\bigvee_{i\in D(N)}\rho P(i)                         \tag{1}
$$
in $\mathcal R_p(N)$, for all $P$, is equivalent to $\mathrm{DWI}_p(D)$ in $N$. In particular the supremum is taken over **present** members.

For the upper bound use persistence on each present $i$. Given a regular upper bound $w$, apply DWI to $d_p P(i)\to d_p w$. At a later active point, if $i\in D$ and $d_p P(i)$ holds, that antecedent persists, so the dense truth of the implication gives $d_p d_p w$, which implies $w$. This proves leastness after regularization. Conversely if no current $i$ has $\Diamond_p d_p P(i)$ then the right side is zero. A later active witness to the existential on the left would persist and contradict the equation. Hence possible witnesses of this form can be pulled back to current inputs, retaining possibility. To deduce DWI for $Q$ use $P(i)=\Box_p\neg Q(i)$. A failure of $d_p Q$ at one active input would give a reachable such witness by persistence of field membership. No current input can give it under the pointwise boxed premise.

[RegularSup.lean](../lean/RegularSup.lean) checks the two directions, including the intermediate reflection criterion. Comparison of propositions in that module uses $\Box_p(d_p a\to d_p b)$, exactly the order between their regularizations.

## 3. Trace maps from evaluations at any point

In the trace, give every trace subset $T$ of a ground sort its unique old representative $T^*$ regular on $p$. Thus $T^*(z)=p\land d_p T^*(z)$ as a predicate identity, and on old arguments its values are settled. We use the old representative theorem for $p$ from [generic-ranks](generic-ranks.md) §2. This is available also for relations. Sectioning the representative of a relation at an old index gives precisely the regular representative of the trace section, by regularity and uniqueness. Boolean operations in the trace give exactly the corresponding regular operations on representatives, by checking the old inputs and applying uniqueness. In particular for a singleton
$$
                          \{b\}^*(z)=\rho(z=b).
$$

Take a trace generic $U$ containing $p$ and $N=M_U$. For any fixed $a$ in $N$ put
$$
                            h_a(T)=T^*(a).                         \tag{2}
$$
The value is an **event entity** in $\mathcal R_p(N)$, even if it is false at the source. This is a Boolean homomorphism by the identities just established, preserved by the embedding of old terms. On trace subsets of a field $D$ use the interval below $D^*(a)$ for the target.

**Short joins.** Let $T_i$ be a trace sequence of length $\gamma<\delta$. Index it by the old segment at the label $z\in I_p$ in position $\gamma$. Its predicate $C_z$ in $N$ has exactly those old members, since $L_p(C_z)$ holds and $U$ is generic. It passes DWI in $N$ by definition of $\delta$, and membership persists. For the regular representative $R$ of the joint trace relation one has the old identity
$$
   \left(\bigcup_i T_i\right)^*(w)
                =\rho\big(\exists i\in C_z\, R(i,w)\big).           \tag{3}
$$
For old $w$ in the union an old index witnesses this throughout $p$. If $w$ is outside, each old index excludes it throughout $p$. The old singleton join property for $C_z$ transfers the exclusion to **all** inputs in $C_z$ throughout $p$, using $i\mapsto\neg R(i,w)$ as upper bound. This verifies the trace on old arguments, and both sides are regular after the outer operation. In $N$ evaluate (3) at $a$ and apply (1) to $R(-,a)$. Its entries are already regular, so $h_a$ preserves the specified supremum. The entire argument holds for every $a$ at any such evaluation. No simultaneous enumeration of input predicates in $N$ is assumed.

## 4. One algebra in the trace

For nonzero old $r\le p$ take the old names $Z$ for propositions such that $r\le[Z=\rho Z]$. Here brackets mean the Boolean value of the indicated assertion **on the current outputs** of the names as in [truth-tests](truth-tests.md). Equate two names if $r\le[Z=Z']$. Write $\mathcal B_{p,r}$ for this algebra, using the operations of §2 on named outputs. All definitions are in the trace, using the term constructions of the Boolean values and terms on names. To have actual unique codes use regular representatives for the trace equivalence classes of names. Quotient operations are expressed by existentially quantifying the representatives. The top is given by the constant name of $p$.

The operations, identities and order can be verified in the generic evaluations through $r$. Indeed they hold there on the specified inputs, and any nonzero part under $r$ refuting one of the assertions belongs to some trace generic, using the countable diagram externally. This argument tests each assertion on its original parameters and does not pass an arbitrary infinitary assertion through the quotient.

Fix an old name $X$ for an argument. The rule sending $T$ to the name of $T^*(X)$ gives one trace map. It is a Boolean homomorphism into $\mathcal B_{p,r}$ on all subsets of the sort and hence into the relative interval on subsets of $D$. It preserves the short joins of §3. For leastness take a name for an upper bound of all the individual values in this algebra. In every generic evaluation containing $r$, its output bounds the individual values there, so it bounds the specified union by §3. This last comparison on the two names therefore holds in the algebra. The upper bound assertion is pointwise as well.

Under directedness the map
$$
                   Z\longmapsto r\land [Z\text{ is true}]           \tag{4}
$$
identifies $\mathcal B_{p,r}$ with $A\!\upharpoonright r$. For any regular event $b$ at $N$, $\Diamond_p b$ implies $\Diamond_p\Box_p b$ by persistence, hence $d_p b$ by directedness, hence $b$ itself. So either $\Box_p b$ or $\Box_p\neg b$. With support, $b$ equals $p$ or bottom as an event. This verifies the operations and reflection of identity in (4) by generic evaluation. For surjectivity use the name of the proposition with value the **entity** $p$ when the given old condition holds, and the entity bottom otherwise. Its graph restricted to $v$ is given by a conditional on that condition and the two equality tests. This is legitimate for a name. In particular this argument does not identify a contingent old condition itself with a regular proposition.

There is also a projection without directedness,
$$
               \pi(Z)=r\land[\Diamond_p Z].
$$
It is left adjoint in the order to the central embedding $i:A\!\upharpoonright r\to\mathcal B_{p,r}$ given by the same two-valued names used for surjectivity. In fact $\pi(Z)\le b$ says in each generic through $r$ omitting $b$ the regular output is bottom, which is exactly $Z\le i(b)$. This proves preservation of all existing suprema by the projection. In particular it reflects zero. It need not preserve intersections.

## 5. A cut where DWI first fails

Suppose $\delta<\kappa$. Use $D$ for the trace segment at the old label $y$ of position $\delta$. Its old representative is $D^*=\rho C_y$ pointwise by the old traces. Strengthen to some old $0<r\le p$ requiring failure of $\mathrm{DWI}_p(C_y)$ at the current point. This is possible by the definition of $\delta$, simply using $p\land\neg\mathrm{DWI}_p(C_y)$. Every generic $N$ containing $r$ has $C_y(N)=D$. Each current predecessor $z$ therefore has $\mathrm{DWI}_p(C_z)$ by the boxed tests on the shorter segments.

By [forced-order](forced-order.md) §1 there is a node $a$ in $N$ with precisely the current predecessors of $y$ and
$$
                               \Diamond_p(a<y).
$$
In applying the theorem with $c=g=p$, failure of DWI yields such a witness at $y$ or one of its predecessors. The latter is precluded by the DWI just established there. Choose one old name $X$ by the maximum argument of [truth-tests](truth-tests.md) §3, for this request including all its quantifiers. It realizes the request at every generic through $r$. The graph is selected at active points. Nothing requires transport of its current output to be its next output.

Use (2)–(3) on $a=X^U$. The value $D^*(a)$ is nonzero, since $a<y$ is possible and persists once true. Every original $b\in D$ satisfies $b<a$ now, and this strict comparison persists, so $\rho(a=b)=0$. Thus the homomorphism of §4 takes the power set of $D$ into the interval under a nonzero element and kills all singletons. Even restricting to any smaller nonzero old part of $r$ preserves these facts. Formula (3) therefore kills each bounded subset, by intersecting it with a proper initial segment containing it or using the singleton union there. For precision about limit length, the same argument already excludes a last element of $D$, since the union of the proper strict segment there with its singleton would give a zero value for $D$. If any shorter ordinal maps onto $D$, the singleton union again gives zero. If a shorter ordinal maps cofinally into $D$, take the union of the bounded segments through its values. Again the top would have value zero. This proves initiality and regularity. No choice on trace subsets was needed.

The projection of §4 gives a trace rule from subsets of $D$ to $A\!\upharpoonright r$ preserving joins indexed by all shorter ordinals, vanishing on bounded sets and having value $r$ on $D$. Under directedness use (4) for a Boolean homomorphism with all these properties.

## 6. The case with no failing proper segment

Suppose $\delta=\kappa$. We need a witness for the entire order, where there need not be a last cut. The following internal observation prevents a new code from being split among old labels on different branches.

At an active point, take nodes $x,y$ in $G_p$ where both current strict cuts pass DWI. Then
$$
  \Diamond_p(x=y)\quad\Longrightarrow\quad d_p(x=y)
           \quad\Longrightarrow\quad e_p(x)=e_p(y),
  \qquad e_p(x)(z)=\rho(z=x).                                    \tag{5}
$$
Indeed, possibility of equality implies equality of the current heights by [forced-order](forced-order.md) §1 in both directions, using the DWI of the target in each direction. If $x<y$ were possible then the same simulation lemma with DWI at $y$ would give strict inequality of the heights now. Likewise $y<x$ is impossible. By [dense-uniformity](dense-uniformity.md) §3 there is densely a comparison, leaving only equality. Dense equality gives identity of the regular codes by Decode.same applied to the predicates of identity with each node. Conversely if the codes agree, evaluation at $x$ gives $d_p(x=y)$. In particular if equality of the codes is even **possible** the original nodes can be equal at a further active point and the codes already agree now. [DenseLevels.lean](../lean/DenseLevels.lean) checks the modal calculations, using Lean's height comparison by simulations.

Let $D$ be the trace set of regular singleton codes of the old members of $I_p$, with the order transported to those codes. Its order type is $\kappa$. Use the following old field,
$$
 J(a)=\exists x\,[G_p(x)\land\Box_p\mathrm{DWI}_p(C_x)
                                        \land a=e_p(x)] .
$$
This field persists on $p$ and is supported there. Its old trace is exactly $D$. Every old $x\in I_p$ qualifies by the case hypothesis. For an old $a$ a witness to the display has a persistent matrix, so if there is one there is an old one. Also
$$
                 \Box_p\forall a(J(a)\to D^*(a)).
$$
Otherwise, regularity of $D^*$ and persistence of $J$ would give a possible instance of $J(a)\land\Box_p\neg D^*(a)$, hence an old instance by persistence, contrary to the trace. This implication transfers to the generic evaluations on the old parameters.

The field $J$ cannot pass $L_p$. Otherwise it would be an old singleton join for $D$ by [dense-uniformity](dense-uniformity.md) §5, contradicting [trace-cardinal](trace-cardinal.md) and [generic-ranks](generic-ranks.md) §2. Thus there is an old test $T$ with a possible instance on $J$ but no possible old instance on $J$, by the same characterization.

Take $r=p\land\exists a(Ja\land Ta)$ and an old name $X$ attaining the existential. At any generic phase through $r$, its output $a$ is in $J$ and different from each old $b\in D$. By (5) equality with any one of these $b$ is impossible on $p$, so the singleton value $\rho(a=b)$ is the zero **event**, including in the absence of directedness. Meanwhile $D^*(a)$ holds and persists. Consequently the homomorphism of §4 on the trace subsets of $D$ is unital into $\mathcal B_{p,r}$ and kills every singleton. The short-join argument of §5 proves initiality and regularity also in this case. Under directedness apply (4) as before.

## 7. The atomic consequences

Suppose $p$ is an old atom. Then for each $\gamma<\delta$ the trace power set of $\gamma$ is trace well-orderable of cardinality strictly below $\kappa$. Use the old cut $C_z$ at length $\gamma$, which has $L_p$, DWI at the principal phase and persistent membership. Apply the power bound of [dense-powers](dense-powers.md) §3. This works independently of directedness.

Now assume directedness as well. In §§5–6 one has $r=p$ and the algebra $A\!\upharpoonright p$ has just two elements. Taking the inverse image of $p$ under the homomorphism gives the claimed trace ultrafilter, closed under intersections of trace sequences of length $<\delta$ by complements. It is uniform because bounded sets are excluded and $\delta$ is regular. For $\gamma<\delta$, an injection of $\delta$ into the trace subsets of $\gamma$ is impossible. For each bit take the unique side on which it is constant that belongs to the ultrafilter. Intersect this trace sequence of measure-one sets. Its intersection has at most one point by injectivity, a contradiction. Together with the well-orderability just proved, this gives $2^\gamma<\delta$.

In particular $\delta$ is a regular strong limit even if $\mu<\delta<\kappa$. If $\delta=\kappa$ in this directed atomic setting we have obtained regularity as well as the power bound at $\kappa$ without the earlier hypothesis that $\mu=\kappa$.

## 8. Uniform choices of Boolean values

There is a consequence at **all** fixed ground sorts, requiring no well-orderability hypothesis on the input field. Given any nonempty trace set $D$, use the selector on $D^*$ and a default as in §4 to obtain an old name. It always outputs a member of $D^*$ at $p$-points because even a single old member gives an instance throughout $p$. Take $r=p$. The maps of §§3–4 now give a **single trace assignment**, uniform in $D$, of a unital homomorphism
$$
                h_D:\mathcal P_{\rm tr}(D)\longrightarrow\mathcal B_{p,p}
$$
preserving all joins indexed by shorter ordinals than $\delta$. The assignment is a trace graph because taking $D^*$, forming this name by the fixed selector, applying the test on the output and taking the code of its equivalence class are trace functions. At a directed atom this gives a simultaneous selection of a $\delta$-complete trace ultrafilter on every nonempty trace set. On any trace set of cardinality below $\delta$ the ultrafilter is necessarily principal, by the singleton union. On larger trace sets an ultrafilter does not supply an element in general. In particular this argument for a uniform selection of ultrafilters has not proved a uniform selection of points in the trace, or produced a transversal in the original language.
