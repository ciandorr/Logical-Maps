# An eventual model interpreted at the source

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

This note uses **extra hypotheses**. It describes the structure of one conditional case of a separation. There is no deduction of the extra hypotheses from the rules of C.

## 1. Passing to eventual truth

Let $N$ be a model with $g$ true. At every reachable $g$-point assume the chosen selectors work, one at each type, and the given equivalence has no transversal. This uses the same objects throughout. In the diagram construction the assumptions are obtained by taking $g$ to be $v$ or a true restriction of $v$. At every such point also impose
$$
   \forall b\,(\Diamond_g\Box_g b\to\Box_g\Diamond_g b),\qquad
   \forall b\,\Diamond_g(\Box_g b\lor\Box_g\neg b).
$$
These are directedness and the McKinsey condition of [deciding-fields](deciding-fields.md), respectively. Write $\ell b=\Diamond_g\Box_g b$. The second condition holds at an old atom in the usual generic construction. Directedness is an independent premise here.

Exactly one of $\ell b$ and $\ell\neg b$ holds. Indeed one decision can be reached, while two opposite decisions are incompatible by directedness. A possible decision persists in possibility by directedness applied to $\Box_g b$ and 4. Thus $\ell b$ implies $\Box_g\ell b$ and likewise for the other sign. At an active point $\ell b$, $d_g b$ and $F_g b$ are equivalent. For example $d_g b$ rules out reaching a contrary decision. Finitely many positive decisions can be reached simultaneously by taking active steps one after another. These facts prove that $\ell$ gives an ultrafilter on the algebra of all propositions of $N$ below $g$.

Use [truth-tests](truth-tests.md) §3 with **all** $g$-names of $N$. These predicates are empty off $g$ and necessarily have exactly one output at $g$-points. Quotient by eventual coincidence of the outputs. Denote the resulting model by $N^+$. Given any typed formula on names, compute its truth in $N^+$ by applying $\ell$ to the assertion about their current outputs. All term interpretations and the existential witnesses are obtained by the calculations of that note. In particular $N^+$ is a BBK model of C and the unboxed selector schema with the indicated TC failure. There is a term algebra homomorphism $\tau:N\to N^+$ by constant names. It can merge objects and alter present truth.

The quotient has actual unique codes in $N$. For a $g$-name $X$ of elements of sort $\alpha$ take
$$
       e(X)(Z)=g\land \ell (X=Z)
$$
on the predicate sort $\alpha t$. For two names, eventual equality of the predicates is equivalent to eventual coincidence of the outputs. A permanent coincidence from a $g$-point gives necessary coextension there by the supports, and the converse uses identity. If $\ell(X=Y)$, this remains true throughout $g$ so the two predicates defining their codes are necessarily coextensive even on new test arguments. Conversely compare the codes at $X$. The field of codes is admitted by existential quantification over names. Tests of relations are given by the above $\ell$ clause on any representatives. They are invariant under changing them. This interprets $N^+$ in $N$, including the graph of $\tau$. It does not give a definable inverse to $\tau$.

Names remain names under active transport, and the code terms commute with it. The maps on this interpreted model along active transports are elementary for the first-order language of typed terms with current truth. This follows from persistence of both signs of the $\ell$ tests on the names for each formula. Distinct codes remain distinct. If the Barcan law holds in $N$ at sort $\alpha t$ relative to $g$, the code field has $\mathrm{WI}_g$ in $N$. To see this, let $T$ be any candidate predicate of that type. Put
$$
 T'(x)=g\land\big((\mathrm{Row}(T)\land T(x))\lor
                 (\neg\mathrm{Row}(T)\land K_\alpha(\top,x))\big),
$$
where $\mathrm{Row}$ says exactly one output now. This is always a name. At every $g$-point where $T$ is a name it equals $T'$ as an entity, by support and the permanent row property there. Given a test $P$ necessary throughout $g$ on every current code, use $P(e(T'))$ to get $\Box_g(\mathrm{Name}(T)\to P(e(T)))$ for each raw $T$. The indicated Barcan law yields the assertion on all codes throughout $g$.

## 2. The constant images

Assume here the relative Barcan law at all sorts in $N$. Call $B^+=\tau[N]$ the constant images. This is an earlier subalgebra in $N^+$ in the sense needed for [earlier-elements](earlier-elements.md). First, truth of an expression on constant images is settled throughout $g$ in $N^+$. Indeed $\ell b$ is equivalent to $\ell\Box_g b$ and the same is true for negations. Second, for a persistent predicate on constant parameters with an instance in $N^+$, its existential with matrix $\Box_g P(x)$ holds there. Thus in $N$ a $g$-point is possible with a witness to $\Box_g P(x)$. Relative Barcan in $N$ gives some $x$ of $N$ with $\Diamond_g\Box_g P(x)$. Its constant image is a witness.

Hence the regular trace interpretation of that note applies, with the identity of a constant image represented in $N$ by the predicate $g\land\ell(x=-)$. The trace of $B^+$ is itself interpretable in $N$. The domain restriction to the constant images inside the coded $N^+$ is by the admitted map $\tau$ in $N$. This domain restriction need not be admitted by $N^+$.

Every member of $N^+$ is the current output of a **constant-image name** in $N^+$. Indeed for the member $[X]$ use $\tau(X)$. By evaluation on current outputs $\tau(X)([X])$ holds. Thus at this old algebra consisting of constant images the evaluation is already the full model. The old Boolean algebra below $g$ has just two elements, since on a constant-image truth the true sign holds throughout $g$. As at any such atom, each member has a unique name from the old algebra supported on $g$. Two such names with the same output in $N^+$ agree throughout $g$ by settlement on old parameters. This yields equality by support.

## 3. An exact test in the source

For any predicate $D$ of $N$, without assuming that its members persist, there is an equivalence
$$
   N\models L_g(D)\quad\Longleftrightarrow\quad
                  (\tau D)(N^+)\subseteq B^+ .                       \tag{1}
$$
Here the right side says every member of the indicated extension is a constant image. This can also be tested in $N$ via the codes of §1.

For the forward direction use the simultaneous settlement characterization of $L_g$ under the McKinsey condition. For a name $X$ with $[X]\in(\tau D)(N^+)$ we have $\ell\exists x(D(x)\land X(x))$. Also
$$
                 F_g\big(\forall x\in D\,
                        (\Box_g X(x)\lor\Box_g\neg X(x))\big).
$$
Reach a joint occurrence. There a witness to $D(x)\land X(x)$ satisfies $\Box_g X(x)$. As in §2 Barcan gives an original $x$ with $\ell X(x)$, so $[X]=\tau(x)$.

Conversely a failure of $L_g(D)$ gives a possible persistent escape as in [dense-uniformity](dense-uniformity.md) §1. By directedness, existence of such an escape is eventually permanent. Thus in $N^+$ there is a $P$ such that
$$
 \Box_g\forall x\in\tau D\,F_g P(x),\qquad
                       d_g\exists x\in\tau D\,\neg P(x).
$$
The matrix in $P$ is persistent so $P$ may be taken from $B^+$ by §2. By settlement with constant parameters, the second assertion implies that the existential holds now in $N^+$. If its witness is in $B^+$, then $\neg P(x)$ is permanent there, contradicting the first assertion and reflexivity. This gives (1).

There is a commutative comparison when the source $N$ is itself the principal evaluation at an earlier atom $g$ with old algebra $B$ in the previous construction. Map an element $a$ of $N$ to the class of its unique old $g$-name from $B$. This map $j:N\to N^+$ is elementary. For each formula the statement on the outputs of the old names is on old parameters, so truth at the source agrees with eventual truth by the atom calculation. The map agrees with $\tau$ on $B$, and maps $B$ into $B^+$. In particular on the trace structures $B\to B^+$ it is elementary by the translation of [earlier-elements](earlier-elements.md), including for quantification over regular predicates. The two maps on $N$ cannot agree everywhere if some true proposition is eventually false. Then $\tau$ loses this truth whereas $j$ preserves it. The comparison is external and does not give an admitted predicate for $B$ in $N$.

## 4. Where selecting a representative fails

Every admitted subset in $N^+$ at any argument type has exactly one representative among the **constant-image predicates supported on $g$**. For a name $Y$ of a predicate use
$$
              P(x)=g\land\exists Z\,(Y(Z)\land Z(x)).
$$
Its constant image has the right extension by the formula rule. Uniqueness is by settlement and support. Therefore in $N$, using its interpretation of $N^+$ and the definable subdomain of constant images, one can give an extensional choice graph for the subsets of a coded sort admitted by $N^+$. On each represented nonempty subset use the selector of $N^+$ at its unique representative. This is an actual graph in $N$ on codes in $N$.

If the indicated field of constant-image supported predicates at the failed sort were admitted **in $N^+$**, the same prescription there on the rows of the equivalence would give a transversal, a contradiction. Quantifying over original names in $N^+$ would allow arbitrary names of that model, which need not be constant images. For example a current $g$-name in $N$ can have an output that is never eventually equal to any fixed argument. The current application of a selector to a changing presentation therefore cannot be identified with its application to the unique supported constant-image one. Thus the internal interpretation, even with the Barcan assumptions and (1), has not turned the choice graph on codes into a solution to the original problem.
