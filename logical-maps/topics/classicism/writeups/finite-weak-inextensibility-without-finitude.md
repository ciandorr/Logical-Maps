# Does Finite Weak Inextensibility imply Finitude?

Cian Dorr introduced Finite Weak Inextensibility on 7 December 2026 and Finitude
on 9 December, asked whether they are equivalent, and conjectures that they are
not. Finitude implies Finite Weak Inextensibility
([[finitude-implies-necessary-finite-weak-inextensibility]]). No model on the
map satisfies Finite Weak Inextensibility without Finitude. This write-up
records a search for one on 10 December 2026, which found no model and no proof
of the implication. The analysis is by Claude Fable 5.2 (Anthropic), prompted by
Cian Dorr. It starts from a note of 9 December 2026 by Claude Opus 5.5
(Anthropic), prompted by Cian Dorr, which supplied the first necessary condition
below and the analysis of the reduced-power retraction. Nothing here has been
independently checked.

Call $X$ a *tester* for a relation $F^{\bar\sigma t}$ when
$\forall\bar x\, .\,F\bar x\to\Box X\bar x$. Then $F$ is weakly inextensible
when $F\le X$ for every tester $X$, and Finite Weak Inextensibility says that
every relation that is not finite has a tester $X$ with
$\Diamond\exists\bar x\, .\,F\bar x\land\neg X\bar x$. Finitude says that
$\lambda\bar x^{\bar\sigma}\, .\,\top$ is finite for every tuple of types. Both
are evaluated at one point; nothing below assumes their necessitations.

## The question is whether it implies Actuality

Finitude implies Actuality, through Rigid Comprehension
([[finitude-implies-necessary-rigid-comprehension]],
[[rigid-comprehension-r-implies-actuality]]). Actuality implies Weakly
Inextensible Comprehension
([[actuality-implies-weakly-inextensible-comprehension-r]]), which with Finite
Weak Inextensibility implies Finitude
([[weakly-inextensible-comprehension-and-finite-weak-inextensibility-imply-finitude]]).
So given Finite Weak Inextensibility, Finitude and Actuality are equivalent, and
a countermodel is exactly a model of Finite Weak Inextensibility with no
actual-world proposition. In such a model type $t$ is infinite, and the map
refutes, among others, the Barcan Formula, Boolean Completeness, Plenitude,
Persistent Comprehension and Self-Atomicity at $t$.

For the weaker Finite Inextensibility
([[finite-weak-inextensibility-implies-finite-inextensibility]]) the
corresponding question has a negative answer. It holds without Actuality at the
root of [[reduced-power-retraction-with-cantor-loops]]; see item 3 of the
constructions below.

## Barcan fails inside every truth

Let $F$ be a relation that is not finite and $r$ a truth. Then
$\lambda\bar x\, .\,(F\bar x\land r)$ is coextensive with $F$, so it is not
finite and has a tester:

$$\exists X\, .\,(\forall\bar x\, .\,F\bar x\to\Box X\bar x)\land
\Diamond(r\land\exists\bar x\, .\,F\bar x\land\neg X\bar x).$$

With $F=\lambda\bar x\, .\,\top$ at an infinite tuple of types this says that
the Barcan Formula fails inside every truth. With $r$ an actual-world
proposition it is impossible, which is the proof that Actuality implies Weakly
Inextensible Comprehension read backwards.

## The evaluation point is a limit of its other arrows

**Lemma.** Suppose Actuality fails at the evaluation point of an action model,
with base object $W_0$. Then there is an ultrafilter $\mathcal W$ on the arrows
out of $W_0$ other than the identity such that every formula, under every
assignment at $W_0$, holds at $W_0$ if and only if the set of arrows at which it
is true belongs to $\mathcal W$.

*Proof.* A proposition at $W_0$ is a set of arrows out of $W_0$, true when it
contains the identity. Suppose finitely many true propositions had no common
member besides the identity. Their conjunction would be the proposition
$\{1_{W_0}\}$. It is true, and it entails every truth $q$, since the
conditional from it to $q$ contains every arrow. That is Actuality. So the sets
$p\setminus\{1_{W_0}\}$, for $p$ true, have the finite intersection property;
let $\mathcal W$ be an ultrafilter containing them. A false formula has a true
negation, so its set of arrows is not in $\mathcal W$. $\square$

A closed formula is true at an arrow just when it holds at the arrow's target.
So every sentence true at the evaluation point holds at the targets of
$\mathcal W$-most arrows, and in particular at some arrow other than the
identity inside each truth. Three consequences for a countermodel:

1. Finite Weak Inextensibility and the failure of Actuality hold again at
   arrows inside every truth, and at those arrows again, and so on. The
   self-similarity is forced.
2. A base object with no loops, all of whose other reachable objects satisfy
   Actuality, satisfies Actuality. So no root added in front of models of
   Actuality can serve, whatever its domains are.
3. The lemma applies with parameters. The witnesses that the Barcan Formula
   fails inside a truth lie outside a set in $\mathcal W$, since
   $\forall\bar x\, .\,X\bar x$ is true at the point for any tester $X$ of
   $\lambda\bar x\, .\,\top$. The worlds that matter for different testers are
   different exceptional sets.

## New numbers inside every truth

Let $\sigma$ be a type at which $\lambda x^\sigma\, .\,\top$ is not finite, for
instance $t$. Then $\mathbb N_\sigma$ is not finite either: every number counted
at $\sigma$ holds of some property, zero is not a successor and successor is
injective, as in the equivalence recorded for the necessitated form of Finitude
([[potential-infinity-forms]], [[finite-subrelations-and-minimal-instances]]).
So for every truth $r$ the property $\lambda n\, .\,(\mathbb N_\sigma n\land r)$
has a tester $X$ that fails of some number at some world where $r$ holds. Every
actual number is necessarily $X$, in particular zero. At that world, then, $X$
is not closed under successor, by the induction the numbers provide: some number
is $X$ and its successor is not. This is the step of
[[weakly-inextensible-numbers]] in reverse, and it shows that Countable Boolean
Completeness fails at the types concerned.

Suppose that at every world inside some truth $r$ the standard numerals at
$\sigma$ are the extension of a property. Then every number there is a standard
numeral. Numerals are denoted by closed terms, so each is the transport of the
actual numeral and is $X$. So $\lambda n\, .\,(\mathbb N_\sigma n\land r)$ is
weakly inextensible. A countermodel therefore has, inside every truth, worlds
whose numbers at $\sigma$ are nonstandard, with the tester ceasing to be closed
under successor at a nonstandard number. In a model with one object the numbers
at that object are themselves nonstandard, and inside every truth some arrow
fails to map them onto themselves.

## Where the infinite weakly inextensible relation is

In every model examined some relation with infinite extension is weakly
inextensible, and it has the same form each time: $\lambda\bar x\, .\,s$, or
$\lambda n\, .\,(\mathbb N_\sigma n\land s)$, for a truth $s$ inside which
nothing new appears. What $s$ is varies.

- **Ideally full, symmetric and supported models.** $s$ is $\top$. The standard
  numerals are a property at every object, so $\mathbb N_\sigma$ is rigid. The
  general arguments `finite-rigidity-codomain-constants-individuals`,
  `finite-rigidity-codomain-constants-propositions` and
  `finite-rigidity-pinned-size-classes` give other rigid infinite relations, of
  entities fixed by every arrow.
- **The reduced-power retraction** ([[reduced-power-retraction]]). $s$ is
  $k=(1,[\varnothing])$, true at the root and after each return and false after
  each entrance; in that model it is the sentence "there is at most one
  individual". A root relation $(R,[U_i])$ is weakly inextensible exactly when
  there is a finite $R^*\subseteq R$ with $U_i\subseteq h_i[R^*]$ for all but
  finitely many $i$. If $U_i\not\subseteq h_i[R]$ for infinitely many $i$,
  exclude one such tuple at each of those indices. If
  $U_i=h_i[R_i]$ with the $R_i$ contained in no finite set from some index on,
  choose distinct $x_k\in R_{i_k}$ along an infinite set of indices and exclude
  $h_{i_k}x_k$ at $i_k$; each member of $R$ is excluded at most once, and the
  sequence of excluded tuples is a member of the relation after a suitable
  entrance. Conversely a tester contains $h_i[R^*]$ for almost every $i$.
  So the infinite weakly inextensible relations are those of the form
  $\lambda\bar x\, .\,(R\bar x\land k)$ together with finitely many members kept
  at the entrances.
- **Cantor loops with reduced returns**
  ([[cantor-loops-with-reduced-returns-and-maximalist-exits]]), where Actuality
  fails. $s$ is $w$, with full loop table and the other two coordinates bottom.
  It is true at the loops and after returns and false after an entrance or an
  exit. A tester for $\lambda p\, .\,w$ is full at every loop, since loops are
  bijections, and so full at every later stage of kind $r$ by Łoś. So
  $\lambda p\, .\,w$ is weakly inextensible and Finite Weak Inextensibility
  fails there (the shared argument `loops-only-guard` of the group
  [[reduced-power-retractions]]). It
  is not inextensible. After an entrance it is empty and will have instances
  again after the return, so $\lambda p\, .\,\bot$ is a tester there that it
  does not entail.
- **Symmetric Cohen classes with new numbers**
  ([[symmetric-cohen-classes-with-new-numbers]]), where Actuality fails and
  $\mathbb N_t$ is infinite and not weakly inextensible. $s$ is the source
  proposition with actual value $1$ and germ $0$. It is what the closed sentence
  $\neg\operatorname{WeaklyInextensible}(\mathbb N_t)$ denotes: that sentence is
  true at the source's loops and false at the sink, whose arrows are a group.
  Inside it there are only the source's permutation loops. So the closed term
  $\lambda n\, .\,(\mathbb N_t n\land\neg\operatorname{WeaklyInextensible}(\mathbb N_t))$
  is weakly inextensible with infinite extension, and Finite Weak
  Inextensibility fails. Nothing returns from the sink, where the relation is
  necessarily empty, so it is inextensible as well, and Finite Inextensibility
  fails (recorded in that model as the argument `source-loops-guard`).

No single closed term is the obstacle. For each of
$\lambda p\, .\,\top$ and $\mathbb N_t$ there is a model without Actuality in
which it is infinite and not weakly inextensible (item 2 of the next section;
the Cohen model). What cannot be arranged so far is that
$\lambda n\, .\,(\mathbb N_t n\land r)$ fail weak inextensibility for every
truth $r$ at once.

## Constructions that do not work

1. **A root in front of models of Actuality.** Excluded by the lemma. This
   covers coalesced sums and the entrance constructions, and the ultralimit root
   proposed in the note of 9 December: a root whose actual extensions are the
   limit, along a fixed free ultrafilter $V_0$, of its entrance extensions.
2. **Full domains over a category of arrows.** Ideally full, symmetric and
   supported models have the standard numerals as a property at every object.
   So does the Boolean-valued auxiliary model of
   [[symmetric-cohen-classes-with-new-numbers]], read at a generic ultrafilter.
   One partial success: in the finitely pinned model on the
   monoid of subsets of $\mathbb N$ under intersection, with the coordinates as
   points and one individual, Actuality fails and every infinite set of
   propositions fails weak inextensibility. Given $F$ pinned by $S$, take a
   member $p$ depending on a coordinate $j\notin S$; the tester whose extension
   at $b$ is the set of transports $b'q$ of actual members $q$ along arrows
   $b'$ agreeing with $b$ on $S\cup\{j\}$ omits $p$ at the arrow
   $\mathbb N\setminus\{j\}$, since no transport along an arrow omitting $j$
   depends on $j$. Finite Weak Inextensibility fails there at the type of
   properties of propositions, by the constant properties.
3. **Loops in front of ultrapower entrances.** As in the Cantor-loops and Cohen
   models above: the loops kill Actuality and the entrances supply new numbers,
   but the two are independent coordinates of a root entity, so "still among the
   loops" is a proposition, and inside it nothing is new. With returns from the
   entrances the construction does give the weaker Finite Inextensibility
   without Actuality. Inextensibility requires weak inextensibility after each
   entrance as well, and there "still among the loops" is false and possible
   again. At the root of the Cantor-loops model every inextensible relation is
   finite (the shared argument `finite-inextensible-relations` of the group
   [[reduced-power-retractions]], by Claude Fable 5.2, prompted by Cian Dorr,
   who asked the question on 10 December 2026). The old model that the
   Cantor-loops model also enters does no work here, and
   [[reduced-power-retraction-with-cantor-loops]] is the same construction
   without it; its write-up has the proof. So Finite Inextensibility does not
   imply Actuality, and neither do Finite Rigidity and Finite Weak Rigidity,
   which the map derives at that root.
   Without returns, as in the Cohen model, the relation stays inextensible.
4. **Coupling the coordinates.** Let the truth of a root proposition at a loop
   be the $V_0$-limit of its entrance values, so that the loop coordinate
   disappears. The proposition a formula denotes must then have, at the root,
   the limit of its truth values at the entrance stages. Actuality is true at
   every entrance stage of a reduced-power retraction, because a stage element
   $(S,x)$ has a current coordinate $S$ independent of its return coordinate
   $x$, and false at the root. The independence cannot be removed: root entities
   are identified modulo finite sets of indices, so every family $(S_i,x_i)$
   agrees with a family of the form $h_i x_i$ for suitable representatives. The
   diagonal testers that make the finite principles true at the retraction's
   root exclude one stage element per index, and need that independence.
5. **Infinitely many kinds.** Give the stage entities germs of their own, to be
   read at a further entrance, so that no kind has a free current coordinate: a
   root entity becomes a tree of extensions, each node the $V_0$-limit of its
   children, with returns from each depth to the one before. The root is then
   not an elementary substructure of its $V_0$-entrance: a family of stage
   elements with different return coordinates can witness an existential
   formula there with no witness at the root.
6. **The same trees without returns.** Take the profiles of
   [[iterated-ultrafilter-fronts]] and require each extension to be the
   $V_0$-limit of the extensions at its branches. If other ultrafilters are
   allowed at a branching node, $\Box p$ does not satisfy the requirement when
   $p$ does. If only $V_0$ is allowed, the branching arrows are elementary and
   "no deterministic letter has been traversed" is an actual-world proposition.
7. **Folding the stage kind into the root kind.** Let a stage entity be
   $(x_i)$ with current extension read from the germ of $x_i$. Two root entities
   then have the same profile when each argument belongs to all but finitely
   many of the extensions of one just when it does for the other. The domains
   collapse to all functions into $\mathcal P(\mathbb N)/\mathrm{Fin}$, a model
   with constant domains in which the Barcan Formula holds.
8. **Worlds $(A,V)$ with $A$ an infinite set of indices and $V$ an ultrafilter
   containing it,** seeing $(B,V')$ for $B\subseteq^*A$. The propositions
   generated by "$p\in V$" and "$A\subseteq^*q$" are closed under $\Box$ and
   have no atoms. With domains of sequences modulo finite sets the transports
   are restrictions, which are surjective, so the Barcan Formula holds.
9. **Restricting the arrows of an ultrapower.** Take an ultrapower of a model
   without Actuality and keep the arrows infinitely close to the identity, or
   take the initial self-embeddings of a recursively saturated model of
   arithmetic. Necessity becomes "for some standard $n$" and is not denoted by
   an internal entity.
10. **Compactness and nonstandard ground models.** An ultraproduct of models of
    the first $n$ instances of Finite Weak Inextensibility needs each of them to
    have $t$ infinite, hence new numbers at the type of the numbers at $t$ as
    soon as that type is among the instances. Letting the infinite type recede
    with $n$ makes every type finite in the ultraproduct. Carrying out a
    construction inside an ill-founded model of set theory returns that model's
    own verdict.
11. **Topological semantics.** Read entities as germs at a point of a space,
    with $\Box$ as interior. On $\mathbb N\cup\{x_0\}$, where the neighbourhoods
    of each point are the cofinite sets containing it and $x_0$, the germs of
    sets are the root and stage propositions of the reduced-power retraction.
    Soundness of C for this semantics was not checked. A model with all subsets
    as propositions has $\{x\}$ as an actual-world proposition at each point $x$.
    In a Hausdorff space sections glue along a sequence of distinct points
    converging to a point with a countable neighbourhood base, so the Barcan
    Formula holds there.

## What a model has to be like

- Actuality fails, so the evaluation point is a limit of its other arrows, and
  everything true at the point is true again at arrows inside every truth.
- For every relation that is not finite and every truth, a tester fails inside
  the truth. For the numbers at an infinite type the tester stops being closed
  under successor there.
- No truth confines one to worlds where the standard numerals are a property,
  or where the arrows met are bijections or elementary embeddings. So the
  domains are thin, in the way of an ultrapower, at worlds inside every truth.
- The known thin domains, the stages of the reduced-power retractions, have a
  free current coordinate, hence Actuality. Such worlds may occur inside every
  truth, but they are outside a set in $\mathcal W$, and "not at such a world"
  must not be a proposition true at the point. Every attempt to tie the two
  kinds of world together failed at term closure.

## What would settle the question

A model. Or a proof that Finite Weak Inextensibility implies Actuality: from the
absence of an actual-world proposition one would construct a relation that is
weakly inextensible and not finite. No definable candidate was found;
$\lambda p\, .\,\top$ and $\mathbb N_t$ are both refuted as candidates by
models without Actuality. The recurring failure has one shape, that thin domains
need closure under limits and closure under limits produces an atom, and it was
not turned into an argument.

A sharper test case: is it consistent that $t$ is infinite and, for every truth
$r$, the property $\lambda n\, .\,(\mathbb N_t n\land r)$ is not weakly
inextensible? This is one type and one propositional parameter, it follows from
Finite Weak Inextensibility without Finitude, and it already excludes every
model on the map.
