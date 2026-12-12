# M6 report: □Atomlessness with □Finite (Weak) Rigidity

Agent M6, Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 12 December 2026.
Branch `cloud/m6-atomless-fwr`.

## Summary

| Question | Answer |
| --- | --- |
| □Atomlessness ∧ □Finite Weak Rigidity ⇒ ⊥ | **Unresolved.** No proved model on the map is a counterexample: every model with □Atomlessness now fails □FWR. Recorded as a conjectured model, `necessary-atomlessness-with-necessary-finite-weak-rigidity`. |
| □Atomlessness ∧ □Finite Rigidity ⇒ ⊥ | **Unresolved.** Two proved □Atomless models remain undecided for □FR (`graded-maps-with-a-preserved-pair` and its Σ-top variant), and they are blocked by a records problem (below). |
| (□)FR, (□)FWR in the candidate models | **Refuted in all but those two.** FR fails in 19 of the 23 □Atomless models where FR was unknown, and □FR fails in 2 more. |
| (□)FI, (□)FWI | These fail wherever FR or FWR fails (by the existing results). I recorded no direct verdict on FWI, and nothing here bears on FWI ⇒ Finitude. |

Cian's hunch is that some current models are counterexamples. That turns out to be false for every
candidate, and the reason is one mechanism, which I recorded as a general argument. Some entities are
fixed by every transport. In an action model, these are the entities whose value at an arrow depends
only on the arrow's codomain and, at that codomain, is closed under the symmetries. Collect all of them
at one type into a single relation: that relation is rigid, and it is infinite as soon as there are
infinitely many propositions. Neither escape route in the brief helps:

- **A single individual doesn't help**, because the argument runs on propositions, not individuals.
- **A symmetry requirement doesn't help.** Symmetries preserve the size of a finite extension. So the
  finite disjunctions of haecceities of propositions fall into infinitely many orbits, one size class
  each, and the sets of those classes give infinitely many distinct invariant entities.

## What I recorded

1. **New topic condition `invariant-codomain-intensions`** (`conditions.yaml`, appended). The domains
   admit every codomain-constant intension whose values are closed under the codomain's symmetries,
   and identity is literal at the evaluation point.
2. **New general argument `arguments/finite-rigidity-invariant-proposition-classes.yaml`**
   (requires `invariant-codomain-intensions` and `infinitely-many-propositions`; fails `finite-rigidity-r`;
   `choice: free`).
   - *The rigid relation:* $C$ of type $((tt)t)t$, whose value at each arrow is the set of all
     codomain-constant invariant entities of type $(tt)t$ at its codomain.
   - *Its infinitely many members:* the $Y_A$. $Y_A$ is the constant property of type $(tt)t$ whose
     value at an arrow into $V$ is the set of the disjunctions of $n$ haecceities of propositions with
     $n\in A$ (and $\varnothing$ at arrows into other objects).
   - *Not finite:* as in `finite-rigidity-pinned-size-classes`, via the invariant property of
     cardinalities that count only finite extensions.
3. **Meets for the new condition:**
   - `groups/symmetric-ideally-full.yaml`, group-level `meets`: every member meets it, because every
     pinning ideal contains ∅ and haecceities are admitted.
   - `models/partial-embeddings-of-infinite-classes.yaml`: new `meets` block, with
     `infinitely-many-propositions` from the site-liveness propositions $p_x$.
   - `models/injective-stages-with-surjections.yaml`: new `meets` block, with
     `infinitely-many-propositions` from the word-initial-letter propositions.
4. **`infinitely-many-propositions` reasons for two members' one-individual variants:**
   - `symmetric-range-gap-without-actuality`: the propositions $\{k: k(1)=k(n)\}$, separated by the exact
     collapses.
   - `symmetric-finite-compression-entrance`: the propositions $\{k: k(a)=k(b)\}$ at the root.
5. **New argument `sink-finite-rigidity` in `models/symmetric-cohen-classes-with-new-numbers.yaml`**
   (fails `necessary-finite-rigidity-r`, `choice: uses`).
   - The auxiliary permutation model $E$ fails FR, by the same invariant-entity relation, with crisp
     values.
   - Łoś carries the failure to the sink ultrapower, which is accessible from the source, so □FR fails
     at the source.
   - The argument also notes that FR *at the source* is plausibly true and still open. The analogue of
     $C$ there is not inextensible: an internal tester can omit $Y_{A_n}$ at the $n$th coordinate. This
     is the reduced-power mechanism.
6. **New conjectured model `models/necessary-atomlessness-with-necessary-finite-weak-rigidity.yaml`**
   (holds □Atomlessness, □FWR; `standing: conjectured`; no construction). Its notes say what a
   counterexample needs and propose a Boolean-valued reduced-power stack (see below). The idea that the
   implications fail is credited to Cian Dorr.

`validate` is OK, and the engine shows no model conflicts. The only verdict changes are new failures
of FR/FWR/FI/FWI and their boxed forms in the models listed below; no other model's verdicts changed.
I did not edit any finite-support-* record or the finite-support group. Their □Atomless members
(including the one-individual variants named in the brief) already failed FR on this branch, through
`finite-rigidity-codomain-constants-propositions`.

## Models settled

FR, FWR, □FR and □FWR now fail in:

- `symmetric-range-gap-without-actuality-individuals-singleton`, in both of its Σ variants
- `symmetric-finite-compression-entrance-individuals-singleton`, in both of its Σ variants
- `symmetric-surjections-free-words-glued-monoid-words-idempotent`, all 6 variants
- `symmetric-infinite-classes-glued-constants-individuals-singleton`, all 3 variants
- `partial-embeddings-of-infinite-classes`, all 10 variants; the untagged ones are □Atomless

FR and □FR (FWR was already refuted) now fail in:

- `injective-stages-with-surjections`

□FR and □FWR now fail in:

- `symmetric-cohen-classes-with-new-numbers` and its labels variant

Counting proved models where □Atomlessness holds:

| Proved models with □Atomlessness where… | before | after |
| --- | --- | --- |
| □FWR is not refuted | 17 | **0** |
| □FR is not refuted | 20 | 2 |
| FR is not refuted | 20 | 4 |

The 4 left for FR are the two graded-maps models and the two Cohen-classes models (FR at their source
is open).

Open questions under `--background none` (`pmap.py lynchpins`): **57,833 before and 57,833 after**
(1,056,899 of 1,114,732 settled both times). The new failures settle no question of up to two premises,
because each of them already had other witnesses. What the work does change: no proved model is left as
a candidate counterexample to □A ∧ □FWR ⇒ ⊥, and only the two graded-maps models are left for
□A ∧ □FR ⇒ ⊥. The question □Atomlessness ∧ □Finite Weak Rigidity ⊬ ⊥ now carries the conjecture's
bronze star, ranked #138 (544 / 198).

## Records problem found (not fixed)

`graded-maps-with-a-preserved-pair` (group `pinned-coefficients-with-free-words`) clearly meets
`codomain-intensions`. The group admits a profile with "the same extension at arrows with the same word
and observations whose coefficients agree on a pin", the empty pin included, so every constant profile
is admitted. It also meets `infinitely-many-propositions`: the profiles "the word begins with letter
$a$" are pairwise distinct.

Adding those two meets would refute FR there, through `finite-rigidity-codomain-constants-propositions`.
But it also makes the general argument `arguments/analytic-necessitism-codomain-fixed` (and
`-codomain-fixed-individuals`) apply, which conflicts with the model's own failure of Analytic
Necessitism and Second-Order Analytic Necessitism (argument `infinite-domains`). The same conflict hits
`partitioned-graded-maps-with-free-words` (`countability-and-orders`). Adding the meets also gives the
other members of that group (`finite-multisets-free-words` and others) many new choice verdicts.

My diagnosis is that `analytic-necessitism-codomain-fixed` overreaches. It builds a rigid real number
structure only at type $tt$, then concludes that "both principles hold". But Analytic Necessitism is
one sentence for each type σ, and in the graded-maps models the failure is at type $e$, where the
individuals move and a positive constant map collapses them. The $tt$ argument says nothing about type
$e$. So the argument proves only the type-$tt$ instance, unless there is a reading of the principle
under which a single type suffices. I left both records alone, and I did not add the group meets. Once
the general argument is restricted, the two meets can be added to the group and FR will fail in the
graded-maps models too, which settles the last proved candidates for □A ∧ □FR. Note that
`finite-multisets-free-words` and the other members would then gain the choice verdicts that the
analytic-necessitism-free arguments give; check those too.

## What a counterexample needs, and what I would try next

- **Where FR can fail at a world $w$.** Any world at which the entities fixed by every later transport,
  at some type, form an infinite family collectible by an admitted intension fails FR. So, at every
  world, either the domains must refuse such collecting intensions, or later worlds must add new
  members to every such family, as ultrapowers do.
- **The only known mechanism for □FWR is the second.** It is `reduced-power-stack` (M1's file), where
  every world has ultrapower entrances. There, every infinite weakly persistent relation is defeated by
  a forecast tester that omits $h_n e_{k(n)}$. But there the layers' truth values make the propositions
  atomic.
- **Proposal: a Boolean-valued reduced-power stack.** Give each layer's truth value and forecast values
  in an atomless (e.g. forcing) algebra, as the source of the Cohen-classes model does, and keep
  entrances at every world. No Pure Contingency with Atomlessness gives □Atomlessness, and with FWR it
  gives □FWR. So it is enough that the evaluation world has Atomlessness and FWR, with every closed
  sentence top or bottom, as in the stack.
- **What must be checked for the proposal.** First, that it models C (intensionality, and comprehension
  for the Boolean-valued layers). Second, that the stack's FWR argument survives Boolean values: it
  uses only forecasts and the injectivity of entrances.
- **The off-limits question.** Atomlessness refutes Actuality, so such a model would also refute FWI ⇒
  Actuality (an off-limits conjecture) if it satisfied FWI. The stack satisfies FI. Whoever builds it
  should stop before recording FWI there.
- **The Cohen-classes source.** Decide FR at its source; I expect it holds there. That alone would not
  settle a core question, since □FR fails, but it would be a further atomless model of FR alongside M1's
  `reduced-power-retraction-with-cantor-loops`.
