# A1 report: Analytic Necessitism, instance by instance

Claude Fable 5.2 (Anthropic), prompted by Cian Dorr, 12 December 2026. Branch
`cloud/a1-analytic-necessitism-instances`. No Lean, no build, no ratings touched.

## Outcome for the 202 models

| | models |
| --- | --- |
| regained "holds" (both principles, every instance proved) | 181 |
| now fail (Analytic Necessitism, hence its second-order form) | 10 |
| still open | 11 |

Beyond the 202: 19 generated variants with one individual newly hold (of the
two-object finite-support models, `symmetric-permutations-infinite-classes`,
`symmetric-two-object-all-maps` and `symmetric-collapse-pair-and-point`); the two
one-individual variants of `full-free-loop-with-exit` newly fail. Against the
commit before my changes the engine shows no conflict, no lost verdict, and no
changed verdict in any model other than: Analytic Necessitism and its
second-order form (200 newly hold, 12 newly fail), and, derived from them in five
variants of `symmetric-two-object-all-maps` and `symmetric-collapse-pair-and-point`,
Necessity of Analysis, Necessity of Second-Order Analysis and Non-contingency of
CH. `validate` is OK.

Open questions under `--background none` (two premises): 50969 before,
50249 after (1059251 of 1109500 settled): 720 questions settled. The two off-limits conjectures are
untouched and still open.

## The mathematics (write-up: `writeups/analytic-necessitism-instance-by-instance.md`)

1. **Carried structures (Lemma 1).** A family $(d_A)_{A\subseteq\omega}$ of
   entities of type σ at the evaluation object that every arrow keeps pairwise
   distinct, with the relations $\hat T$ (extension at $h$: the $h$-transports of
   a set of tuples) and their powers in the domain, gives RigidStr ∧ □Real and
   represented powers of every arity. Inextensibility is used in the right
   direction (the extension at $i\circ h$ is the image of that at $h$). This one
   lemma covers constant intensions, codomain-only intensions, transported
   propositions and fixed individuals.
2. **What an instance needs (Lemma 3).** In an extensionally full model a real
   number structure at σ at an object exists iff $\mathcal P(\omega)$ injects into
   its σ-entities; a rigid one needs a continuum kept distinct by every arrow. In
   a full model that is exact.
3. **Relational types with arguments.** Your hunch is right wherever the argument
   tuples are infinite at (cofinally many) reachable objects: the codomain-only
   construction works verbatim at every such type, powers included, in all eight
   settings. It is **not** vacuous in general when the tuples are finite: with
   one individual and infinitely many arrows, $e^kt$ is a copy of $t$, so those
   types go with type $t$. Also lifting (Lemma 2): a carried continuum at $t$
   gives one at every relational type, by $\lambda\bar x\,.\,d_A$.
4. **Type e.** Vacuous when no reachable world has a continuum of individuals and
   the model is extensionally full: a *countable* infinity of individuals (ℕ) does
   not make the antecedent true. Holds with fixed individuals whatever the set
   (carried by constant relations if $\mathcal P(\omega)$ injects, vacuous if
   not). Fails when every infinite set of individuals contains two that some
   arrow identifies while a real number structure of individuals is possible: the
   general condition behind the graded-maps failure (write-up §2; not recorded as
   an engine argument, since no model among the 202 needs it).
5. **Type t.** A *recurrent colouring*: $c$ from the arrows out of the evaluation
   object to ℕ with arrows of every colour after every arrow. Then
   $d_A=c^{-1}[A]$ differ after every arrow; in a full model, or in an ideally
   full one when $c$ depends on the arrow's values on a fixed finite set, they are
   carried. Examples: $c(k)=k(0)$ (all maps, monotone maps, collapses, block maps);
   last-applied free generator (free monoids and free products); the 2-adic
   valuation on the ω-chain; $\pi(k(x_0))$ for surjections. So retractions are
   not needed, and an unretracted arrow is no obstacle. The correct failure
   argument at $t$ replacing `analytic-necessitism-unretracted-arrow`: an arrow
   $h$ whose transport takes finitely many values on propositions (finitely many
   arrows after $h$, a dead end, or a target with finitely many propositions)
   while a real number structure of propositions is possible; only the
   persistence of distinctness is used.
6. **Non-full models.** In the ideally full one-object models on ℕ the
   propositions are countable iff every point has a finite orbit; then $t$ is
   vacuous. In the symmetric models with finite pins, type $t$ (and $e$, $e^mt$)
   is vacuous although the propositions are infinitely many and $tt$ carries a
   continuum: only finitely many propositions are fixed by the symmetries fixing
   a finite set, so no successor relation on infinitely many of them is finitely
   supported (Lemma 6). The informative failure: `symmetric-two-object-unpinned`,
   where the unpinned second object has a real number structure of propositions
   and the pinned root, by Lemma 6, has none.

## What is recorded

New general arguments (`arguments/`), all `choice: free`:

| Argument | Requires | Verdict | Models (variants) |
| --- | --- | --- | --- |
| `analytic-necessitism-recurrent-colouring` | `recurrent-arrow-colouring`, `individuals-settled-for-analysis` | holds | full-omega-chain-new-individuals, full-surjection-monoid, full-monoid-ac-equals-bc, the four glued free-monoid models, finite-support monotone-maps, identity-or-collapse, pair-injections-or-collapses, two-object-all-maps (both roots), paired-individuals (three), permutations-and-doubled-points, symmetric-qualitative-contrast |
| `analytic-necessitism-countable-propositions-one-individual` | `codomain-intensions`, `countably-many-propositions-everywhere`, `one-individual` | holds | one-individual variants of finite-support dyadic-roundings, truncated-shifts, truncations, monotone-surjections, identity-or-collapse-surjections |
| `analytic-necessitism-countable-propositions-and-individuals` | `codomain-intensions`, `countably-many-propositions-everywhere`, `countably-many-individuals-everywhere` | holds | the same five with individuals ℕ; sections-and-projection, single-flip-sections |
| `analytic-necessitism-finitely-many-arrows-fixed-individuals` | `full-action-model`, `finitely-many-arrows-everywhere`, `fixed-infinite-individuals` (all existing) | holds | the fixed-infinite variants of full-diamond, folded-involution, idempotent-monoid, involution-with-exit, three-object-fork, two-object-chain, double-retraction, retract, retract-at-w1 (36, socks variants included) |
| `analytic-necessitism-symmetric-few-fixed-entities` | `one-object-action-model`, `symmetric-domains`, `invariant-codomain-intensions`, `few-fixed-entities`, `orbit-sequence-of-propositions` | holds | symmetric all-surjections, infinite-classes, class-reflecting-surjections, collapse-pair, range-gap, range-gap-without-actuality, permutations-infinite-classes |
| `analytic-necessitism-invariant-codomain-intensions` | `invariant-codomain-intensions`, `no-real-number-structures-at-small-types`, `orbit-sequences-of-propositions-within-reach` | holds | symmetric-two-object-all-maps, symmetric-collapse-pair-and-point |
| `analytic-necessitism-propositions-collapsed-after-an-arrow` | `finitely-many-propositions-after-an-arrow`, `real-number-structure-of-propositions-possible` | fails | full-free-loop-with-exit (6) |
| `analytic-necessitism-no-real-number-structure-of-propositions` | `real-number-structure-of-propositions-possible`, `no-real-number-structure-of-propositions` | fails | symmetric-two-object-unpinned (6) |

Eleven new conditions appended to `conditions.yaml`; `meets` entries inserted at
the end of the `meets:` block of 35 model records, each with the reason (the
colouring, the enumeration, or how amalgamation goes in that model). The eight
withdrawn files are unchanged apart from an appended `notes:` pointer.

The ZF care: the argument for full models with finitely many arrows uses
Kuratowski's theorem and finitely many chosen maps, and works for any set of
individuals, so the socks variants are covered. The surjection monoid's colouring
needs a map of the underlying set onto ℕ, which is explicit for ℕ and for a
countable union of pairs.

## Still open (11), with the reason

- `symmetric-qualitative-links` (3): one object; I expect
  `analytic-necessitism-symmetric-few-fixed-entities` to apply, but amalgamation
  over the link structure needs checking (two arrows agreeing on a finite set
  must be joined by a relation-preserving arrow).
- `symmetric-finite-compression-entrance` (2), `symmetric-recurrent-colours` (2),
  `symmetric-boolean-prefix-recurrent-colours` (2): several objects with
  different symmetry groups. `analytic-necessitism-invariant-codomain-intensions`
  should apply if Lemma 6 holds at each object; the amalgamation step for
  colour-preserving surjections and for Boolean homomorphisms with dense kernel is
  not done.
- `symmetric-old-new-individuals` (1): finitely many propositions everywhere, so
  the types built from $t$ are finite, but mixed types such as $(e,t)t$ have
  finitely many orbits of argument tuples and need Lemma 6 at more types than
  $e^mt$.
- `coalesced-pinned-substitutions-truncations-root` (1): the root's domains are
  pinned by finitely many constants and its loops are substitutions; I did not
  analyse the root's propositions.

## Found (not fixed)

1. **`full-two-object-chain-free-loop` is wrong on Analytic Necessitism** (6
   variants). Its own argument `analytic-necessitism-codomain-chain` (Claude Opus
   5.5, 29 October 2026) is another single-type argument, at $tt$, and was not
   among the eight withdrawn. The instance at $t$ is false there: $W_1$ has the
   arrows $s^n$, so the full domains at $W_1$ carry a real number structure of
   propositions and the antecedent holds at $W_0$; but $W_0$ has two arrows and
   four propositions, so nothing at $W_0$ is a real number structure at $t$. Both
   principles fail. The model meets the conditions of both new failure arguments
   (`real-number-structure-of-propositions-possible` at $W_1$, with
   `no-real-number-structure-of-propositions` or
   `finitely-many-propositions-after-an-arrow`); I did not add the `meets`, which
   would conflict with the standing argument. Withdraw that argument and add them.
2. **`kappa-analytic-necessitism-fixed-orbits`** (group `symmetric-ideally-full`,
   18 models of the surjection-product frame) is also a single-type argument, at
   $tt$. I did not check the other instances there. Where the monoid $K$ is one
   of free words, colouring an arrow by the last-applied letter of its
   $K$-coordinate is a recurrent colouring invariant under the symmetries, so I
   expect the verdict to survive; for the other $K$ it needs checking.
3. Many models' own arguments still conclude that Analytic Necessitism holds
   (about forty, listed by the engine query in this session: e.g. the
   paired-stages, principal-entrances, stitched-collapse, profinite and
   partial-embedding families). I did not audit them; any that builds its
   structure at one type has the same gap. The two base types are where to look.
4. The withdrawn arguments' text says a set with infinitely many members has
   continuum many subsets, marked `choice: free`. Without choice an infinite set
   need not map onto ω. The new arguments ask for an enumeration or a map onto ω.
5. The group `finite-support-one-object` justifies `infinitely-many-propositions`
   for the frame `monoid-on-naturals` by the propositions "n is fixed by the
   arrow" being pairwise distinct "in each member". In
   `finite-support-truncated-shifts` and
   `finite-support-identity-or-collapse-surjections` they are not (only the
   identity fixes a positive number); the propositions "the arrow sends m to 0"
   do the job. The condition is still met.

## What I would try next

- Finish the eleven: prove the amalgamation lemma in a form that covers
  structured bases (links, colours, Boolean algebras), then they fall under the
  two symmetric arguments or fail at $t$ as the unpinned model does.
- Audit the remaining own-argument "holds" verdicts at types $e$ and $t$ (item 3).
- Record the type-$e$ failure criterion as a general argument and point the
  graded-maps models at it.
- An exact criterion at $t$ for ideally full models: is a common finite pin for
  the reals necessary? (Sufficient: a recurrent colouring pinned by a finite set.)
