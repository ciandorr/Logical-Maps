# A missing corner rules out relative Barcan at propositions

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

This is an obstruction to extending the propositional algebra of [profiles](profiles.md) to a model of C. It does not use choice or the size comparisons between $A$ and $B$. The algebra in this note uses genuine finite tables in the ambient mathematics. One may also carry out the argument internally for an action system in the same ambient interpretation as the finite-table construction, with valuations and arrows there. An external arrow out of a model with nonstandardly finite tables need not evaluate their Boolean combinations by the internal finite recursion. No application to such arrows is assumed.

## 1. Statement

Let $A,B$ be linear orders, both with a least element $0$ and immediate successors everywhere. Use $D=A\times B$ with the strict product order and $L$ the finite Boolean algebra of events in the sense of [profiles](profiles.md), i.e. the algebra of all events having some finite support. The algebra itself is infinite. Suppose a point of an action model of C has exactly this algebra of proposition entities, with the indicated Boolean operations, modal operation and truth at $D$. No particular other point of the diagram is prescribed.

For **every true guard $g$ at that point** the following instance fails:
$$
  \mathrm{BF}_t(g)\quad
     \forall P^{tt}\left((\forall x^t\,\Box(g\to P(x)))\to
                    \Box(g\to\forall x^t P(x))\right).
$$
In particular there must be arrows retaining each specified true guard that are not onto on propositions. Indeed a test $P$ witnessing the failure misses a proposition outside the transported image. It is not enough to take all pointed restrictions of the algebra as the later proposition domains. The conclusion permits, and requires, additional propositions at some arrows. It does not itself exclude all C interpretations.

## 2. What is forced at an arbitrary arrow

Call propositions transported from the source old at the target. At any arrow $k$ let
$$
                     S=\{i:k(u_i)\text{ is true}\}.
$$
Here $u_i$ is the original generator. This $S$ is upward closed, since the necessary implications from the strict product persist. Every old truth evaluation is the finite Boolean evaluation at $S$, by commutation with term operations. For old $p$,
$$
 k(p)\ne\bot
       \quad\Longleftrightarrow\quad
 k(\Diamond p)\text{ is true}
       \quad\Longleftrightarrow\quad
 \exists S'\subseteq S\text{ upward closed with }p(S').
                                                               \tag{1}
$$
The first equivalence is the C test of possibility by inequality with bottom as a proposition. The second uses the given modal operation and the evaluation at $S$. Applying (1) to the symmetric difference computes equality of old entities. Thus the subalgebra of old propositions is exactly the algebra of finite tables restricted to the upward subsets of $S$, with all the generators in $S$. It is closed under Boolean operations and $\Diamond$. The test works without postulating that every particular subset of $S$ is reached by an arrow. The finite patterns must agree.

Every occurrence with a specified pattern on finitely many original generators is expressed by a Boolean conjunction of literals. If the pattern extends to some upward $S$, that conjunction is possible by the source modal law. Thus it is realized by an arrow. An old algebraic equation about particular finite tables, including $\Diamond$ operations, depends only on which members of their finite supports survive in $S$.

## 3. Recognizing the generators

Use the lattice of propositions $x$ satisfying $\Diamond x=x$, ordered by necessary implication. These are the upward events on subsets in the table description, since taking possibility is upward closure. Call an element a generator if it belongs to this lattice, is neither bottom nor top, and is both binary meet-irreducible and binary join-irreducible there. For example join-irreducibility says that if it equals $y\lor z$ with $y,z$ in this lattice, then it equals $y$ or $z$. This whole definition, including the two quantifiers over possible factors, is an object-language formula. It uses identities of propositions.

In the original algebra and in every old algebra of §2, the generators by this test are precisely the $u_i$ for surviving $i$. An upward event has a finite disjunction of conjunctions of positive generators, by its minimal accepting patterns. Join-irreducibility reduces this to one conjunction. Meet-irreducibility then leaves just one generator since top and bottom are excluded. Conversely the event $u_i$ has a least accepting point, the principal upset of $i$. It also has a greatest rejecting point, the complement within $S$ of the principal downset of $i$. The first proves join-irreducibility, the second meet-irreducibility. This is at first a calculation **inside the old algebra**.

Assume for contradiction $\mathrm{BF}_t(g)$. It passes to every $c\le g$, even a false event, by applying it to $x\mapsto(c\to P(x))$. It works on a pair of proposition arguments by applying it twice. In particular if every pair of original arguments necessarily meets a test under $c$, every pair at any such occurrence meets the test.

For each original table $p$, at every $g$ arrow the full generator test on $k(p)$ agrees with the test in the old algebra. Failure in the old algebra gives failure in the full one by the same old witnesses or nonquantified failure. For the other direction, fix a pattern on the support of $p$ making it a generator in the old algebra. This decision really depends only on that finite pattern. The reduced disjunction of conjunctions uses the surviving members of that support, with the same induced order. In particular if the reduced event is a generator it agrees with a specified one of these members. Conjoin the pattern with $g$ as $c$. At every $c$ arrow the irreducibility tests hold on every old pair. The preceding paragraph gives both tests on all pairs at every such arrow. The nonquantified clauses hold there as well. This proves the assertion. It also shows that every old table which passes the full test at an active target is equal there to one of the surviving generators from the source.

## 4. Reading the two orders

On generators use the relation $x<y$ meaning $y$ strictly implies $x$ in the algebra. On old generators it is exactly strict product comparison. Define the weak comparison
$$
 x\preceq y\quad\Longleftrightarrow\quad
     x,y\text{ are generators and }
               \forall z\,(y<z\to x<z)
$$
with $<$ restricted to generators. On generators of the old algebra this is coordinatewise weak comparison, even on an arbitrary upward $S$. Indeed coordinatewise comparison implies the inclusion of strict upper cones. For the converse take the pair of immediate successors of the coordinates of $y$. It survives whenever $y$ survives and witnesses a failure of inclusion if some coordinate of $x$ is greater than the corresponding one of $y$.

The same calculation applies to old generators using **full** quantification at all $g$ arrows. A failure is witnessed by the same old generator. For a positive comparison of given original indices $i,j$, work under $c=g\land u_i\land u_j$. Every old input $z$ satisfies the implication throughout $c$ by §3. Apply $\mathrm{BF}_t(c)$ to obtain it for every argument. For an old element identified at one such target with a surviving generator use ordinary substitution there.

Let $r$ be the strict part of $\preceq$. Write $x\lessdot z$ when $r(x,z)$ with no intermediate $r$-point. At the source $r$ is the strict part of the coordinatewise weak order on $D$. The following sentence $K$ holds there:
$$
 \forall x y z\ \big(x\ne y\land x\lessdot z\land y\lessdot z
         \ \longrightarrow\ \exists w\,(w\lessdot x\land w\lessdot y)\big).
                                                               \tag{2}
$$
A cover in a full product of two linear orders changes exactly one coordinate by a cover. Two different lower covers of the same point therefore change different coordinates. Making both changes supplies $w$.

## 5. Losing the fourth corner

The proposition $g\land K$ is true at the source and belongs to $L$. Let $F$ be any finite support for it. Choose $d\in A$ above all first coordinates in $F$, let $a$ be its immediate successor and $a^+$ the successor of $a$. Let $1$ be the successor of zero in $B$. Use the five indices
$$
 m=(a,0),\qquad x=(a^+,0),\qquad y=(a,1),\qquad
 z=(a^+,1),\qquad v=(d,1).
$$
The conjunction $c$ requiring $g\land K$, the presence of $x,y,z,v$ and the absence of $m$ is possible. Indeed $D\setminus\{m\}$ is an upward subset in the **strict product** order since $m$ has no strict predecessors. It has exactly the original pattern on $F$.

Use these same letters for the associated generators. At every $c$ arrow, $x,y$ are distinct and $r(x,z),r(y,z)$ hold. There is no old $r$-point strictly between either pair by §§3–4. Therefore by $\mathrm{BF}_t(c)$ applied to the gap tests, $x,y$ are actual lower covers of $z$ at every such arrow.

At every such arrow $r(v,y)$ holds and $r(v,x)$ fails. An old $w$ strictly below both $x$ and $y$ must be a generator of second coordinate $0$ and first coordinate at most $a$. The point $(a,0)$ is missing, so its first coordinate is at most $d$. Hence $r(w,v)$ and it is not a lower cover of $y$. Use $\mathrm{BF}_t(c)$ one last time to exclude every common lower cover. This contradicts (2) there. Possibility of $c$ gives the result.

## 6. Verification boundary

[MissingCorner.lean](../lean/MissingCorner.lean) checks restriction of the relative Barcan assumption, iteration on two arguments, the gap step and the final contradiction from the old-input hypotheses. Its five declarations passed both checks. The semantic arguments identifying the old algebra, the generator test and the coordinates are mathematical proofs. They are essential premises of that application. In particular a C point can have propositions with more information than their Boolean evaluations on any proposed set of points. The argument specifies the **entire root algebra and its modal operation** and does not apply merely to a family of generators inside a larger root algebra.


## 7. A shorter test, without endpoints or discrete orders

The same obstruction works for **any two nonempty linear orders without greatest elements**, including dense orders. The original §5 used immediate successors. Keep §§2–3. The weak comparison in §4 is still coordinatewise. If $x$ has first coordinate strictly greater than that of $y$, use $z$ of first coordinate exactly that of $x$ and second coordinate strictly above that of $y$. Then $y<z$ and $x\not<z$, and $z$ survives if $y$ does. Use the other coordinate in the other case.

The following replaces (2):
$$
 \begin{split}
 \forall x,y\text{ generators}\quad
 (x\not\preceq y\land y\not\preceq x)\to{}&
 \exists w\,\big(w\preceq x\land w\preceq y\\
   &\qquad\land\neg(w<x\lor w<y)\big).
 \end{split}                                                     \tag{3}
$$
Here $<$ is **strict in both coordinates**, the reverse of strict necessary implication between generators. The last conjunct is important. At the source, incomparable $x,y$ have a coordinatewise minimum which gives the required $w$.

Take a finite support $F$ for the conjunction of $g$ and (3). Choose $a$ strictly above all first coordinates in $F$ and $b$ weakly below all second coordinates in $F$. This uses only a finite minimum when $F$ is nonempty, and arbitrary coordinates when it is empty. Choose $a'>a$ and $b'>b$. Put
$$
               m=(a,b),\qquad x=(a',b),\qquad y=(a,b').
$$
Remove the strict-product downset of $m$ including $m$ itself. Its complement is upward closed, contains $F,x,y$ and omits $m$. Thus it is possible to retain $g$ and (3) with $x,y$ surviving and $m$ missing. Use this conjunction as $c$.

Assume $\mathrm{BF}_t(g)$. Throughout $c$, §3 gives the full generator property for $x,y$ and every other surviving generator. The fixed old generator $(a',b'')$ for $b''>b'$ is strictly above $y$ and not strictly above $x$. The fixed $(a'',b')$ for $a''>a'$ serves in the other direction. Hence the incomparability in (3) holds throughout $c$.

At a $c$ occurrence suppose an old $w$ were a witness in (3). By §3 it is one of the surviving generators. Comparing to just the old arguments in the definition of $\preceq$ already implies $w_1\le a$ and $w_2\le b$. The strict product negative clauses then force $w_1=a$ and $w_2=b$, a contradiction. Apply $\mathrm{BF}_t(c)$ to this single test of not being a witness, which therefore excludes all possible witnesses in (3). [AxisTest.lean](../lean/AxisTest.lean) checks this form of the final inference, including the two fixed tests of incomparability. Its four declarations passed both audits. The proof needs neither the calculation of covers nor the inference that all the weak comparisons that hold among the old inputs are preserved.

## 8. New possibility values are required

In fact the argument of §7 only needs the following restricted condition, with $O(x)$ meaning $\Diamond x=x$:
$$
 \forall P^{tt}
 \left((\forall x\in O\,\Box_g P(x))\to\Box_g\forall x\in O\,P(x)\right).
$$
An original $O$ member stays in $O$ by necessity of identity and preservation of $\Diamond$. The restricted condition passes to smaller guards and iterates on pairs exactly as before. It suffices for the irreducibility tests since both factors considered in §3 are required to belong to $O$. Failure of the generator test on an old proposition in the old algebra is still witnessed by old factors in the target or by a nonquantified test. In (3) every witness has to be in $O$. Thus the last application also needs only the restricted condition.

Consequently at each true guard a predicate test holds throughout the guard on all original $O$ members yet fails on an $O$ member at some occurrence. This member is outside the image of **all** original propositions. If it were $k(p)$, one would have $k(\Diamond p)=\Diamond k(p)=k(p)$ and $\Diamond p$ was an original $O$ member by S4. This conclusion rules out keeping just the possibility lattice surjective, even while enlarging other parts of the target algebra.
