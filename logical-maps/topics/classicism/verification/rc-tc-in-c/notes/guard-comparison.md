# Comparing guard heights

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

The notation $W_g,M_g,C^g_a$ and the stability conditions are from the universal-height note. Let $h(g)$ be the internal order type of $W_g$. Subscripts suppress the domain and successor. All guards considered here are currently true, and at each of them a tower with strictly progressive successor is available. The simultaneous construction supplies this on every true refinement of a single closed event. Results about order types use only comparisons by admitted maps.

## Narrowing

Write $p\preceq g$ for $\Box(p\to g)$. Persistence and weak inextensibility relative to $g$ imply the corresponding properties relative to $p$. For the second assertion use the test $x\mapsto(p\to P(x))$ in the original condition. Consequently the proper segments of $W_g$ continue to satisfy all the stability conditions relative to $p$.

Apply the recursion from §5 of the universal-height note to the labels of $W_g$ with edges guarded by $p$ and the target tower for $p$. The construction and its matching lemma require only the conditions on the individual segments. Weak inextensibility of the entire source was first used to bound the image of the full map. We thus have a term $F$ which at every later $p$-point gives a strict embedding $W_g\to W_p$ with initial image. Each $a\in W_g$ maps to a position whose predecessors are exactly the images of its predecessors. In particular $h(g)\le h(p)$.

If $F$ misses a position now, let $c$ be the first missed position. The image is currently exactly $C_c^p$. Set
$$
 Z(x)=W_g(x)\land C_c^p(F(x)).
$$
At the starting point $Z$ agrees with $W_g$ in extension. At every later $p$-point it is an initial subset of $M_g$, persistent and weakly inextensible relative to $p$.

Indeed, initiality and persistence follow directly from the embedding and the segment properties. Every member of $C_c^p$ at every later $p$-point is still hit by $F$. Apply weak inextensibility of this segment at the start to the assertion of having a preimage in $W_g$. Each current witness survives. To show weak inextensibility of $Z$ at any such point, suppose $\Box_p P(x)$ for every current $Z$-member. Test weak inextensibility of $C_c^p$ with
$$
 y\longmapsto \forall x((W_g(x)\land F(x)=y)\to P(x)).
$$
A current $y$ in this segment has a preimage in $Z$, and that preimage persists and stays unique at later $p$-points. The test thus holds necessarily at $p$ for each such $y$, giving the desired conclusion.

## Unions

Suppose $p,q\preceq g$ and $\Box_g(p\lor q)$. Suppose also
$$
 \Box_g(\neg p\to\Box_g\neg p),\qquad \Box_g(\neg q\to\Box_g\neg q).
$$
Then $h(g)=\min(h(p),h(q))$.

Otherwise obtain $X,Y$ as in the preceding construction for the two refinements. They agree now. At every later point where both guards hold, they still agree. For one inclusion use weak inextensibility of $X$ relative to $p$, at the start, with test $x\mapsto(q\to Y(x))$. This test holds necessarily for current $X$-members by persistence of $Y$ relative to $q$. Reverse the roles for the other inclusion.

Now form $Z(x)=(p\land X(x))\lor(q\land Y(x))$. At any $g$-point this is initial in $M_g$. At a point satisfying both guards it is persistent and weakly inextensible relative to $g$, since its current extension agrees with each piece, and their two guards cover all later $g$-points. Where only one guard holds only that guard can occur at later $g$-points, yielding the same result. The endpoint lemma of the universal-height note now supplies a member of $W_g$ outside $Z$. But $Z$ covers $W_g$ at the starting point, a contradiction.

The argument extends to finite nonempty unions by iteration when towers exist for the intermediate unions. For instance use the simultaneous construction and any finite cover by refinements $g\land\Diamond r_i$ true now. S4 guarantees that once $\Diamond r_i$ fails it cannot return. No closure under arbitrary unions, or under changes from one exclusive guard to the other, has been proved.

## Verification

`GuardCompare.lean` checks the narrowing lemmas, the uniform embedding and the initial segment obtained when length strictly increases. `Glue.lean` checks the union argument through theorem `minimum`. The files contain 18 and 8 theorems respectively, passing both repository audits. They use the original single-pair tower with different types permitted for the source and each target. The transfer to simultaneous towers uses the same general properties as the universal-height argument.
