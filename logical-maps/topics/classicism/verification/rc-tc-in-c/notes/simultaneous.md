# A single tower for a whole type

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

This sharpens the frame obstruction of the persistent-chain and universal-height notes. It uses no assumptions on supports, pins, the individuals or the number of parameters defining a predicate. It is a restriction on possible countermodels.

## 1. A closed event

Fix the type $\sigma$. For any relation $R$ on it set $Q_R(x,y):=\forall z(Rxz\leftrightarrow Ryz)$. Say $K(B,x)$ chooses for $R$ if for every $B:\sigma t$ there is a unique output and that output is outside the $Q_R$-saturation of $B$ whenever anything is. Put
$$
 e_\sigma:=\exists R,K\,(\mathrm{Equiv}(R)\land K\text{ chooses for }R\land\neg \mathrm{TCFor}(R)).
$$
Here $\mathrm{TCFor}$ asserts that a given equivalence has a transversal. This is a closed sentence. Failure of TC at $\sigma$ together with the single unboxed RC instance from $\sigma t$ to $\sigma$ implies it, by applying RC to the displayed request. A failed equivalence guarantees nonemptiness. The sentence alone suffices for the argument that follows. In a one-object action model its truth is fixed along every arrow.

## 2. A simultaneous successor

Write $S=\sigma\sigma t$ and $L=(\sigma t)\sigma t$. Use the admitted code type $D=S L\sigma t$, and set
$$
 [R,K,x]=\lambda R'K'x'.(R'=R\land K'=K\land x'=x).
$$
This injection needs only evaluation at the original triple and substitution. For a stage $B:D t$ put $B_{R,K}(x)=B([R,K,x])$.

Use any true $g$ with $\Box(g\to e_\sigma)$, in particular $g=e_\sigma$. Take $X(B)$ to assert necessarily that every $B_{R,K}$ is a partial transversal for $Q_R$ and $B(z)\to g$ for all $z$. Order by necessary inclusion. The term $f(B)$ contains $B$ and adds $[R,K,x]$ just when
$$
 g\land K(B_{R,K},x)\land\forall y(K(B_{R,K},y)\to y=x)
 \land\neg\exists y(B_{R,K}(y)\land Q_R(y,x)).
$$
This is simultaneous existential quantification over triples. It makes sense whether or not any particular $K$ still chooses. At every point each slice undergoes exactly the single-pair update by injectivity. Thus $f$ takes $X$ to itself and is inflationary. At any active point ($g$ true), pick a working pair there. Its slice is a partial transversal for the actual equivalence and must miss a class. This slice strictly grows **in current extension**, so $f(B)\not\le B$. There is no inference from a current choice to a necessary one, or from necessary existence to a fixed witness.

## 3. A growing order with no parameters

Use the ordinary tower $T$ of the persistent-chain note with $X,f$ as above. Namely, intersect the admitted properties closed under $f$ and local existing least upper bounds of admitted subfamilies, with necessary inclusion as the order on $X$. The pivot and well-order proofs in `PersistentChain.lean` show that $T$ is internally well-ordered and $a<b$ in $T$ implies $f(a)\le b$. Put
$$
 M(a)=\Box T(a),\qquad J(z)=\exists a(Ma\land a(z)).
$$
Then $M$ is persistent, closed under $f$, and internally well-ordered. Members stay strictly ordered along every arrow between active points. Indeed $f(a)\le b$ persists, and $a<f(a)$ again at the target. Every member is below or equal to $J$ by persistence, and $J\in X$ since at every point the union in each slice is taken over a chain of partial transversals. If $J$ were necessarily the local least upper bound of $M$, then $J\in M$ by the closure defining $T$ at every point. This gives $f(J)\le J$, impossible at any active source.

Thus at a reachable point $u$ some $U\in X$ bounds $M$ but $J\not\le U$. Along some further arrow to $v$ a member $b$ of $M_v$ holds at an argument at which the transported $U$ fails. In particular $v$ is active. Every transported member from $u$ is below or equal to that transported $U$, so by linearity lies strictly below $b$. This also bounds all images from the source. We obtain the following statement taking $g=e_\sigma$.

**Frame restriction.** On the full subcategory of reachable objects satisfying $e_\sigma$, there is a single parameter-free assignment of nonempty linear orders and increasing injections respecting identities and composition. From each object there is an outgoing arrow within this subcategory whose image is strictly bounded by a member of the target order. The orders are internally well-ordered, with no assumption of external well-foundedness. Nonemptiness follows also from the empty stage, necessarily the least upper bound of the empty family.

The more refined construction in the universal-height note also works with this $X,f$ and $M_g=\Box_g T$. The only domain-specific facts it needs are strict active progress, progression everywhere and validity of the guarded union of a chain of successor stages. Validity holds slice by slice. Thus the comparison results apply even for guards as broad as $e_\sigma$, and for all their true refinements.

## 4. Some exclusions

A one-object monoid must consequently admit an action on a linear order by strictly increasing injections with a strictly bounded element. In the following list composition is read from right to left. All groups of permutations and fibres used in this list are external, with ordinary set-theoretic choice.

* An idempotent acts identically by injectivity. So does any element satisfying $a^i=a^j$ with $i<j$, by cancellation and linearity. This excludes all finite modifications of the identity. A left zero already excludes the monoid by cancellation, covering all self-maps.
* More generally it suffices that for every $a$ there exist $d$ and a product $p$ of periodic elements with $da=dp$. All permutations of a set act identically if the full symmetric group is present, since each is a product of two involutions by reflecting its orbits.
* For the monoid of all surjections of an infinite set take $d$ with each fibre equipotent to the whole set. Each fibre of $da$ has the same size. Hence $da=d\pi$ for a permutation $\pi$, and cancellation applies.
* For all injections of an infinite set take $d$ injective with complement equipotent to the whole set. The complements of the images of $ad$ and $d$ both have that size. Thus $ad=\pi d$ for some permutation $\pi$. This alone gives equality on the image of $d$. Stronger, $d^2=\rho d$ for some permutation $\rho$, so by injectivity $d$ acts identically. Hence $a$ acts identically too.

If there are only finitely many isomorphism classes of active objects reachable, repeatedly take the bounded arrows from §3. Some composite between isomorphic objects has bounded image, and closing by an isomorphism gives a bounded loop. Thus the same exclusions apply if every active loop monoid has the obstruction. If orders happen to be externally well-founded, each bounded arrow strictly increases ordinal length, giving a further restriction even without any monoid condition.

## 5. Check

`Simultaneous.lean` has 12 theorems passing both Logical Maps audits, including the initial RC instance, growth, validity of the union, failure of necessary leastness and strict order transport. The prior file checks the order lemmas used here. The action-model deductions and the transfer to the more refined construction are mathematical arguments. They do not rule out an arbitrary sequence of objects with growing orders, or a bounded self-embedding of a nonstandard internal well-order.
