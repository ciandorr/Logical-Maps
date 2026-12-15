# A C action restoring the missing generators

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

The obstruction in [missing-corner](missing-corner.md) concerns relative Barcan. Here is a full model of C realizing the propositional algebra in that note with a direct failure of relative Barcan under each true guard. The construction works over any poset, using ambient sets in ZF. In the presence of ambient choice it has both RC and TC. It cannot give the desired separation.

## 1. The action and the domains

For a strict partial order $D$ take the monoid $M$ of all upward closed subsets of $D$ under intersection, with identity $D$. Use this as the arrows of a single-object action model. A proposition is a function $M\to 2$ depending on only the pattern $S\cap F$ for some finite $F\subseteq D$. Read truth at $D$ and put
$$
                      (k_S p)(T)=p(S\cap T).
$$
Thus the generator $u_i$, whose table tests $i\in T$, is carried to itself if $i\in S$ and to bottom otherwise. The target has the full original algebra regardless of $S$.

Take any nonempty set for individuals with trivial transport. More generally a monoid action on individuals is allowed provided for each individual $x$ the function $S\mapsto k_Sx$ depends on a finite pattern as above. For a relational type $(\tau_1,\ldots,\tau_n)t$ use all functions
$$
        P:M\times\prod_i X_{\tau_i}\ \longrightarrow\ 2
$$
such that there is one finite $F\subseteq D$ working for **all** tuples of arguments, i.e. $P(S,\vec y)=P(T,\vec y)$ when $S\cap F=T\cap F$. This is induction on types, with propositions the zero-argument case. Use
$$
 (k_S P)(T,\vec y)=P(S\cap T,\vec y).
$$
These are actions, preserving the indicated support requirement. Every entity has a finite support for the *transported entity* as a function of $S$, since agreement on $F$ entails agreement on every further intersection on $F$.

## 2. Checking the term rules

Application in the first argument has table
$$
              (P x)(S,\vec y)=P(S,k_S x,\vec y).
$$
Take the union of the two supports for membership in the target sort. This operation commutes with transports by associativity of intersection and the action rule on $x$. A tuple of supplied arguments works the same way. The table records all later applications, including on arguments unrelated to the starting parameters.

For abstraction $\lambda x.M(x,\vec z)$ at parameters $\vec a$ use the table
$$
        (S,x,\vec y)\longmapsto
             \big[\,M(x,k_S\vec a)(D,\vec y)\,\big],
$$
where the body has relational result and the bracket denotes its full current head evaluation at the remaining arguments. Only the finite union of the parameter supports is needed. The operation commutes with transports by construction. Applying this table at $x$ gives exactly the body entity at $x,\vec a$, since the subterm operations commute with transport. Conversely abstracting the application of a parameter to a variable recovers the parameter's table on every $S$ and every tuple, giving eta.

Boolean operations use the ordinary two-valued operations on current arguments. Equality at any type has current value actual identity. Universal quantification over $\tau$ on a predicate argument has current value the ordinary universal test on $X_\tau$. Each such constant of relational type has that same head table at every arrow and thus is admitted with empty support. The resulting applied terms at $S$ compute the same operations on transported parameters. All full profiles on every arrow and target tuple determine their entities by literal table equality. For a relation with positive arity, equality of the outputs at every further arrow on every argument implies equality of the tables, and the converse follows by substitution. For a proposition the equation with top holds exactly when it is true at every arrow. Thus $\Box$, defined by this equation, is S4 with the prescribed action semantics. In particular the Boolean and Classicist identities hold by the action-model clauses. These verifications use no fullness at unbounded support and no inverse to transport.

At the source, the available evaluations of $k_Sp$ at further arrows are exactly those of $p$ at upward subsets of $S$, because $S\cap T$ runs through that family. Finite pattern functions are precisely finite Boolean combinations of generators, by a disjunction of the accepting patterns. This gives exactly the algebra and modal operation of [profiles](profiles.md).

## 3. A direct failure of relative Barcan

For a true $g$ choose a finite support $F$ and a point $m\notin\uparrow F$, with $\uparrow F$ including $F$. For the strict product in [missing-corner](missing-corner.md) §7 take the same missing point $m$ as there. Let $S=\uparrow F$ so $g(S)$ is true. No proposition has image $u_m$ under $k_S$. Indeed $k_S$ is idempotent, and $k_S u_m=\bot\ne u_m$.

Define the following predicate on propositions:
$$
                P(T,x)=1\quad\Longleftrightarrow\quad
                               m\in T\ \lor\ x\ne u_m .
$$
It has support $\{m\}$. At every arrow $T$ and every original $x$ it holds of $k_Tx$, since if $m\notin T$ then $u_m$ is outside the image as above. But at $S$ it fails on $u_m$ itself, which satisfies $\Diamond u_m=u_m$. This witnesses the restricted failure in [missing-corner](missing-corner.md) §8. In particular having all the same domains at every point does not entail surjectivity of a single transport.

The explanation of the missing corner is explicit. In the subalgebra of old elements at $S$ the generator $m$ has disappeared. In the full algebra of the target there is again a generator at $m$. For the two old incomparable generators in §7 of that note it supplies the required weak lower bound, invisible in the image. The quantifiers at the target range over this full algebra.

## 4. Choice and limitations

Every current table exists as the profile constant in its first coordinate. Hence with ordinary ambient choice, all membership selectors and all transversals exist in current extension. More generally, in an ambient universe without choice, for any sort $X$ an actual membership selector would choose from every nonempty ambient subset $Y\subseteq X$ by evaluating the selector on the canonical constant profile of $Y$. This is an ambient function on the nonempty subsets, so the ordinary Zermelo argument in ZF would well-order $X$. It then gives the required transversals in this model. No simultaneous ambient choice of well-orders at every type is needed.

There is also an obstruction independent of the current fullness in this construction. For any one-object action on this same monoid, a failed TC instance with RC at the point gives a nonempty linearly ordered field with a strictly increasing action and an arrow with strictly bounded image, by [simultaneous](simultaneous.md). Every arrow here is idempotent. An injective idempotent on an order is the identity, a contradiction. Consequently merely restricting the admitted tables while retaining a C action on this monoid cannot solve the problem. More generally a bounded arrow on the closed order of [simultaneous](simultaneous.md) iterates the bound into a strictly descending sequence, so finite orbits for every entity would also be fatal.

The construction in this note is an ambient set-theoretic action. Substituting an H model with only its given intensional predicates for the surrounding ZF universe would require separate coding of extensional tables and higher domains. No reduction to such a universe, and no inheritance of the H selectors, is asserted.
