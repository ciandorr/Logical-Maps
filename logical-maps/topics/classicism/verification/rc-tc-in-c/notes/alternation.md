# No Vicinity forces arbitrary internal finite alternation

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

The main lemma is a theorem of C with no choice hypothesis. Its application to a possible separation uses the Logical Maps theorem with Vicinity. It gives an external standardness condition on proposed models, including the algebra of [profiles](profiles.md), without using an explicit description of generators.

## 1. The iterates

At a point assume
$$
  \neg\exists v\big(v\land\forall q(q\to\Box(v\to\Diamond q))\big).
$$
This is failure of Vicinity. Write $a\le b$ for $\Box(a\to b)$. Fix any current truth $g$. Starting at an entity $F_0:t\to t$, use the term operation
$$
            F_0(x)=\top,\qquad
            F_{n+1}(x)=\Diamond(g\land x\land F_n(\neg x)).
                                                               \tag{1}
$$
The equations mean that $F_0$ is the constant top term and the successor entity is the lambda abstraction with this body, even on inputs not currently considered. One can first consider the least inductively generated family of entities containing the start and closed under this exact operation.

**Lemma.** For every generated $F$, some $x$ has $F(x)$ true. In fact there are a truth $v\le g$ and a proposition $y$ such that
$$
             \forall x\,[\,\Box(\neg v\to(x\leftrightarrow y))
                                  \to v\le F(x)\,].                \tag{2}
$$
A change of the proposed input inside the entire remaining region $v$ is harmless.

For any true $v$ there is a true $w$ with
$$
                       w\le v,\qquad w\le\Diamond(v\land\neg w).
$$
Use failure of Vicinity to get true $q$ with $\Diamond(v\land\neg\Diamond q)$. Take
$$
                  w=v\land q\land\Diamond(v\land\neg\Diamond q).
$$
The required implication follows since $v\land\neg\Diamond q\le v\land\neg w$ and possibility respects necessary implication.

For the starting entity use $v=g$ and any $y$. Given (2) use the new $w$ and $y'=v\lor\neg y$. If $x$ agrees with $y'$ off $w$, then $\neg x$ agrees with $y$ off $v$. Thus $v\le F(\neg x)$. Also $v\land\neg w\le x$ by the assumed agreement there. Hence
$$
 w\le\Diamond(v\land\neg w)\le\Diamond(g\land x\land F(\neg x)).
$$
This proves (2) by induction, and $x=y$ recovers the assertion. No unboxed choice occurs even at the induction step.

The operation in (1) preserves the order $F\sqsubseteq H$ defined by $\forall x\, (F(x)\le H(x))$. This follows by monotonicity of possibility on each given input $\neg x$ and persistence of its necessary implication. Thus at every generated $F$ its successor is below $F$ by induction from the top function. [Alternate.lean](../lean/Alternate.lean) checks these statements in eleven declarations.

## 2. A standardness test at one point

Use any internal Peano system, for example the finite initial portion of the simultaneous tower in a putative separation. The internal recursion $n\mapsto F_n$ exists. To spell out the use of recursion, an initial computation is a functional graph on the initial segment through $n$ starting at the specified entity and satisfying the successor equation **as equality of entities**. It exists by ordinary induction, appending a single pair each time. Two computations agree on overlaps by the same induction, since this operation on entities is a term. Thus the graph given by existence of a computation works. The generated-family property and descent just established hold at every internal $n$. These facts use ordinary current induction, independent of any assertion that the chosen number labels persist under arrows.

For each standard positive integer $m$, the truth of $F_m(x)$ is precisely the possibility of a chain of $m$ successive $g$ occurrences, on which the transported value of the same $x$ alternates true, false, true, and so on. This follows by unrolling the finitely many term equations, using commutation with transport. Arrows may pass through inactive intermediate points. No unrolling of a nonstandard expression is needed.

Suppose an internal number $n$ is outside the ordinary numerals. It exceeds every ordinary numeral. Take the **single** $x$ given by §1 for $F_n$. By descent and induction between indices, $F_m(x)$ holds for all standard $m$. Thus this same proposition admits arbitrarily long finite alternating paths of active occurrences. The paths need not be compatible with one another.

Consequently if every proposition has some ordinary finite bound on the length of such paths, with possibly different bounds for different propositions, the natural numbers are externally standard at this point. It suffices to have such bounds relative to one true guard. In a separation, failure of Vicinity at the point is automatic by the recorded theorem with RC. In the absence of a separation, the no-Vicinity hypothesis is still required.

## 3. An application without assumptions on the later domains

Take the full root algebra of finite tables of [profiles](profiles.md), with its specified valuation and modal operator. The finite alternation bound holds even if future domains are enlarged. For a table $x$ supported by a finite set $F$, test the initial root values of the generators after each composite arrow of the path. Their surviving sets decrease along a path since $u_i=\Diamond u_i$ as entities. A false generator cannot become true again after transport. Boolean evaluation on $F$ computes the transported truth of $x$. Hence a change of truth consumes at least one of the finitely many indices in $F$. This bounds the length in §2 by $|F|+1$. The argument also works whenever every proposition at the source is a finite Boolean combination of propositions $u$ with $\Diamond u=u$.

In particular a C model with the genuine finite-table algebra of [profiles](profiles.md) has externally standard naturals there, by the direct failure of Vicinity in that note. This assertion is independent of whether its arrow action on generators has the deletion form of [restored-generators](restored-generators.md). It does not directly apply to tables which are only internally finite in some nonstandard ambient model.

## 4. Further consequences and scope

In a one-object candidate with no Vicinity satisfying the finite alternation bound at $g=\top$, an admitted internal Peano system has just the ordinary numerals. The natural positions in a persistent closed tower are then preserved without extra positions along loops, by the defining zero and successor terms. In a separation the closed simultaneous order from [simultaneous](simultaneous.md) is internally well-ordered, with a bounded self-embedding along some loop. Hence it has an externally ill-founded part, even though the number system is standard. One cannot infer that an internal well-order is externally well-founded just from this standardness. In particular the decreasing tables in [cut-tables](cut-tables.md) need not be enumerated by a predicate on the internal number field.

The standardness test uses **unbounded finite alternation of one proposition** in its contrapositive. Mere convergence along every fixed infinite path would not exclude lengths with no common bound as the path varies. No general application to arbitrary C models is claimed.
