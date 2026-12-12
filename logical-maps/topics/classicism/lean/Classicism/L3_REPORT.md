# L3: Lean models for the small full action models

Branch `cloud/l3-small-full-models`, 11–12 December 2026. Claude Opus 5.5 (Anthropic), prompted by
Cian Dorr.

## What was done

Thirteen of the fourteen members of `full-action-models` on the list now have Lean models. Each
record has a `lean:` block (`model`, `is_model`, `meets`). The nine members whose individuals are
the group's `singleton` also have `lean.variants.individuals-fixed-infinite`, a model with the
individuals `ℕ` fixed by every arrow. That gives Lean models to the generated
`…-individuals-fixed-infinite` variants and their Σ variants. No earlier member has such a block
yet.

No model has verdicts of its own. Every verdict comes from an existing topic or group argument
through `MapDerived.lean`. Each model proves only that it meets conditions that already have Lean
predicates and that its record, the group or the parameter value says it meets. Model-specific
arguments (`grz-…`, `cluster-…`, `word-length-mckinsey`, …) are left alone: they concern principles
or conditions that the current arguments do not reach in Lean.

### Files (all new, except the one-line import)

| file | contents |
| --- | --- |
| `Classicism/Models/SmallFull/Base.lean` | General facts about `fullModel De W₀ ne`, the full model of the pure language on any category with any individuals. They cover: the isolated actual world from "an arrow returns to the identity only if it is the identity" (`isolated`); non-identity and unretracted arrows; finitely or infinitely many propositions from the arrows leaving an object; `fewer_after` (the chain's argument generalised: three propositions before, a single world after). For partial orders: `order_isolated`, `order_unique_retractions`, `order_unretracted`, `order_nonidentity`, `order_subsingleton_of_maximal`. Also `inclDe` (individuals growing along a preorder as subsets of a fixed set) and `natDe`/`natModel` (the `fixed-infinite` individuals, with `natModel_infinitely_many_individuals`). |
| `Classicism/Models/SmallFull/Table.lean` | Finite categories as composition tables (`Table`, `Table.Valid`, `VTable`, a `SmallCategory` on `VTable.Ob`). The arrow conditions are decidable on a table (`Nonidentity`, `Unretracted`, `Nonepic`, `Returning`, `Retractions`, `NoReturn`, `UniqueRetractions`). Each has a transfer lemma to the full model with any individuals (`VTable.nonidentity`, …). A new finite member costs a table, one `decide` for the laws and one per condition. |
| `Classicism/Models/SmallFull/Finite.lean` | Fork, diamond, folded involution, involution with exit, retract at `W₁` (tables); chain with a new individual (`Fin 2`, `inclDe`). |
| `Classicism/Models/SmallFull/Infinite.lean` | Chain with free loop, free loop with exit, infinite S5 (`S5`, one arrow between any two of `ℕ`), `⟨a,b,c ∣ ac=bc⟩` (Mathlib's `PresentedMonoid`, with word length and a map to `Function.End Bool` separating `a` from `b`), ω-chain with new individuals, countable terminal fan (`Fan`), countably many sections (`Sections`, individuals one at `r`, two at `s`). |
| `Classicism/Models/SmallFull.lean` | Imports the four. |
| `topic.yaml` | One line appended to `lean.verdict.imports` (`Classicism.Models.SmallFull`, under a `cloud/l3-small-full-models` comment). |

The arrow-condition theorems of the one-individual members are stated for every action `D`
(implicit `{D} {nD}`). One theorem therefore serves both the record's model (`unitModel`) and its
`individuals-fixed-infinite` variant (`natModel`). The exception is `s5_epic`/`s5Nat_epic`, since
being onto the individuals depends on them.

### Conditions proved, per model

All members prove `full-model`, `full-action-model`, `extensionally-full` and `identity-singletons`.
The one-individual members also prove `one-individual`. Beyond those:

| model | conditions |
| --- | --- |
| `full-three-object-fork` | nonidentity, unretracted, nonepic, actual-world-isolated, unique-retractions-everywhere, finitely-many-propositions(-everywhere) |
| `full-diamond` | nonidentity, unretracted, actual-world-isolated, finitely-many-propositions(-everywhere) |
| `full-folded-involution` | nonidentity, unretracted, nonepic, actual-world-isolated, unique-retractions-everywhere, finitely-many-propositions(-everywhere) |
| `full-involution-with-exit` | nonidentity, unretracted, returning, unique-retractions-everywhere, finitely-many-propositions(-everywhere) |
| `full-two-object-retract-at-w1` | nonidentity, unretracted, nonepic, actual-world-isolated, unique-retractions-everywhere, finitely-many-propositions(-everywhere) |
| `full-two-object-chain-new-individual` | nonidentity, unretracted, actual-world-isolated, fewer-propositions-after, finitely-many-propositions(-everywhere) |
| `full-two-object-chain-free-loop` | nonidentity, unretracted, nonepic, actual-world-isolated, finitely-many-propositions |
| `full-free-loop-with-exit` | nonidentity, unretracted, actual-world-isolated, infinitely-many-propositions, unique-retractions-everywhere |
| `full-infinite-s5` | invertible, epic, retractions, unique-retractions-everywhere, returning, coherent-retractions, nonidentity, infinitely-many-propositions |
| `full-monoid-ac-equals-bc` | one-object, nonidentity, unretracted, nonepic, actual-world-isolated, unique-retractions-everywhere, infinitely-many-propositions |
| `full-omega-chain-new-individuals` | nonidentity, unretracted, actual-world-isolated, unique-retractions-everywhere, infinitely-many-propositions |
| `countable-terminal-fan-new-individual` | infinitely-many-propositions |
| `countably-many-sections` | nonidentity, retractions, coherent-retractions, unique-retractions-everywhere, infinitely-many-propositions, returning, nonepic |

The models' Lean-predicated conditions in `meets` (record, group and parameter value) are now all
proved. The one exception is `sigma-top`, which the topic's relative model for `sigma: top`
supplies.

## Counts

From `map/index.json`:

- **Base (`63d93d0f`):** 880 certified model verdicts in 101 models, with 800 theorems in
  `MapDerived.lean`.
- **Now:** 1617 certified model verdicts in 149 models, with 1537 theorems in `MapDerived.lean`.
  That is **737 new certified verdicts**: 203 on the 13 records and 534 on their generated
  variants.

The variants are `-sigma-true-atom` and `-sigma-independent-pair`, and `-sigma-top` for
`countably-many-sections`. There are also the nine `-individuals-fixed-infinite` variants and their
Σ variants.

| model | own | variants |
| --- | --- | --- |
| full-three-object-fork | 18 | 50 |
| full-diamond | 15 | 41 |
| full-folded-involution | 18 | 50 |
| full-involution-with-exit | 17 | 47 |
| full-two-object-retract-at-w1 | 18 | 50 |
| full-two-object-chain-new-individual | 13 | 12 |
| full-two-object-chain-free-loop | 15 | 41 |
| full-free-loop-with-exit | 16 | 44 |
| countably-many-sections | 14 | 43 |
| full-monoid-ac-equals-bc | 19 | 84 |
| full-infinite-s5 | 19 | 53 |
| full-omega-chain-new-individuals | 13 | 12 |
| countable-terminal-fan-new-individual | 8 | 7 |

Every certificate rests on `propext`, `Classical.choice` and `Quot.sound` only. There is no `sorry`,
no new axiom and no `native_decide`: the table checks use the kernel's `decide`.

### lean-check summary lines

    principle definitions: 170/177
    generated statements: 922/1411
    verified proofs: 633/1411
    variants: 71/103 stated, 66 verified
    model verdicts: 1620 stated, 1620 verified, in 150 models; 1537 of them from arguments
    argument verdicts: 61 stated, 61 verified, in 50 arguments
    classicism: FAILED

**lean-check does not report OK**, and the cause predates this branch. All 119 `ERROR` lines read
`<model>: claims stated but has no generated statement`. They concern whole-model statements
(`certificate.lean: stated`) of records whose verdicts now mention principles without a `lean_def`.
Many of those principles were added in the base commit `467041fe` (.2, .3, McKinsey, Grz, …), which
also added `lean: stated` records such as `ultralimit-fork` and `full-three-object-fork`.

This branch does not cause them. It changes no `certificate.lean` status and no principle, and
`Statements.lean` is byte-identical to the base. Seven of my members are in the list because their
records already had `certificate.lean: stated` at the base. The fix is to clear those claims with
`--update`, or to give the new principles `lean_def`s. The first is a status change that I am not
permitted to make by hand, and `--update` leaves it.

All verdict certificates verify: 1620 stated, 1620 verified.

### Other checks

- `pmap validate classicism`: OK.
- `pmap selftest`: OK.
- Statement coverage: all 972 `/-- \`id\`` statement headers of the base `Statements.lean` are
  still generated (972 before and after, none missing).

## Skipped

**`full-retraction-independent-constants` has no Lean model.** Its construction is built from an
arbitrary set-sized signature Σ. The category is the retract times `⨁_{c∈Σ} C₂`. The individuals
include a pair of partners for each individual name, and the record's Σ-interpretation is its own,
not one of the group's `sigma` values. A Lean model would need:

- a parametrised construction over a Lean `Signature`, with the product category and the
  partner-pair individuals;
- the interpretation of that Σ as a model of an admitted signature, which `relative_models` cannot
  supply, since the record has no `sigma` value it knows;
- a pure reduct to carry the arrow conditions.

Its Lean-predicated conditions (nonidentity, retractions, nonepic) would be easy on such a model;
the construction is what is missing.

**Not proved: conditions without a Lean predicate.** These include `independent-pair`,
`infinitely-many-propositions-everywhere`, `noninvertible-retracted-arrow`, `actuality-contingent`
and `relationally-epic-arrows`, plus the frame conditions below. Also not proved: the members' own
model-specific arguments, such as Grz, McKinsey, Irrecoverability, `different-barcan-sorts` and
`choice-without-barcan`. They have no general argument with Lean conditions to fire.

**Choiceless variants** (`metatheory-*`) get nothing, by the map's rule.

## Frame conditions to wire after the merge with `cloud/l2-frame-arguments`

These are the record `meets` that have no Lean predicate on this branch, leaving out `sigma-apart`
and `individuals-apart`. The arrow facts behind them are easy on the tables: add a decidable
`Table.X` and a transfer lemma in `SmallFull/Table.lean`, next to `Table.Nonepic` and the others.

| model | conditions the record says it meets |
| --- | --- |
| `full-three-object-fork` | comparable-arrows, incomparable-arrows-somewhere, dead-end-arrow, dead-end-arrows-everywhere, directed-arrows, undirected-arrows-somewhere, boundedly-many-propositions, finitely-many-arrows-everywhere, irreversible-arrow, retracted-arrows-invertible-everywhere, trivial-left-stabilisers-everywhere, comparable-free-arrows, free-nonepic-composite |
| `full-diamond` | irreversible-arrow, directed-arrows, directed-arrows-everywhere, dead-end-arrow, dead-end-arrows-everywhere, incomparable-arrows, incomparable-arrows-somewhere, finitely-many-arrows-everywhere, boundedly-many-propositions, trivial-left-stabilisers-everywhere, retracted-arrows-invertible-everywhere |
| `full-folded-involution` | comparable-arrows, comparable-arrows-everywhere, dead-end-arrow, directed-arrows, directed-arrows-everywhere, fixed-arrow, irreversible-arrow, boundedly-many-propositions, finitely-many-arrows-everywhere, retracted-arrows-invertible-everywhere, comparable-free-arrows, comparable-free-arrows-everywhere, uniquely-factored-free-arrows-everywhere |
| `full-involution-with-exit` | comparable-arrows, comparable-arrows-everywhere, nonidentity-isomorphism, irreversible-arrow, boundedly-many-propositions, finitely-many-arrows-everywhere, retracted-arrows-invertible-everywhere, comparable-free-arrows, comparable-free-arrows-everywhere, uniquely-factored-free-arrows-everywhere, dead-end-arrow, dead-end-arrows-everywhere, directed-arrows, directed-arrows-everywhere |
| `full-two-object-retract-at-w1` | comparable-arrows, comparable-arrows-everywhere, fixed-arrow, irreversible-arrow, boundedly-many-propositions, finitely-many-arrows-everywhere, trivial-isomorphisms-everywhere, comparable-free-arrows, comparable-free-arrows-everywhere, uniquely-factored-free-arrows-everywhere, directed-arrows, directed-arrows-everywhere |
| `full-two-object-chain-new-individual` | comparable-arrows, comparable-arrows-everywhere, dead-end-arrow, dead-end-arrows-everywhere, directed-arrows, directed-arrows-everywhere, irreversible-arrow, boundedly-many-individuals, comparable-free-arrows-everywhere, uniquely-factored-free-arrows-everywhere, finitely-many-arrows-everywhere, finitely-many-individuals-everywhere, actuality-contingent, relationally-epic-arrows, trivial-isomorphisms-everywhere, retracted-arrows-invertible-everywhere |
| `full-two-object-chain-free-loop` | comparable-arrows, comparable-arrows-everywhere, maximal-partial-order, dead-end-arrow, directed-arrows, directed-arrows-everywhere, infinitely-many-propositions-eventually-everywhere, fixed-arrow, comparable-free-arrows-everywhere, uniquely-factored-free-arrows-everywhere, trivial-isomorphisms-everywhere, retracted-arrows-invertible-everywhere |
| `full-free-loop-with-exit` | comparable-arrows, comparable-arrows-everywhere, irreversible-arrow, countably-many-arrows, finitely-many-propositions-somewhere, trivial-isomorphisms-everywhere, trivial-left-stabilisers-everywhere, retracted-arrows-invertible-everywhere, comparable-free-arrows, comparable-free-arrows-everywhere, uniquely-factored-free-arrows-everywhere, dead-end-arrow, dead-end-arrows-everywhere, directed-arrows, directed-arrows-everywhere |
| `countably-many-sections` | comparable-arrows, comparable-arrows-everywhere, directed-arrows, directed-arrows-everywhere, independent-pair, boundedly-many-individuals, finitely-many-individuals-everywhere, noninvertible-retracted-arrow, trivial-isomorphisms-everywhere |
| `full-monoid-ac-equals-bc` | undirected-arrows, independent-pair, infinitely-many-propositions-everywhere, irreversible-arrow, retracted-arrows-invertible-everywhere, trivial-left-stabilisers-everywhere, incomparable-free-arrows, free-nonepic-composite |
| `full-infinite-s5` | arbitrary-infinite-set, numbered-returning-arrows, infinitely-many-propositions-everywhere |
| `full-omega-chain-new-individuals` | comparable-arrows, comparable-arrows-everywhere, directed-arrows, directed-arrows-everywhere, irreversible-arrow, actuality-contingent, relationally-epic-arrows, trivial-isomorphisms-everywhere, retracted-arrows-invertible-everywhere, trivial-left-stabilisers-everywhere, comparable-free-arrows-everywhere, uniquely-factored-free-arrows-everywhere, countably-many-arrows, infinitely-many-propositions-everywhere, finitely-many-individuals-everywhere, finitely-many-individuals-somewhere |
| `countable-terminal-fan-new-individual` | maximal-partial-order, maximal-partial-order-everywhere, dead-end-arrow, dead-end-arrows-everywhere, undirected-arrows, irreversible-arrow, relationally-epic-arrows, trivial-isomorphisms-everywhere, boundedly-many-individuals, finitely-many-individuals-everywhere |
| `full-retraction-independent-constants` (no model) | comparable-arrows, comparable-arrows-everywhere, directed-arrows, directed-arrows-everywhere, noninvertible-retracted-arrow |

## Build

The full library build ran with Mathlib from `lake exe cache get` and the base library not yet
built: `lake build Classicism`, 2454 jobs, default parallelism on about 4 CPUs.

- Time: **1998 s (33 min)**.
- Peak memory: the sum of RSS over all processes, sampled every 5 s, was **18.1 GB**. That
  overstates the real peak, since shared pages are counted once per process. Nothing was killed,
  and the machine has 15 GiB and no swap.

The new modules build in about 3 s each. The incremental rebuild inside `lean-check` after the
variant refactor took 72 s.

## Merge notes

- New Lean lives only in `Classicism/Models/SmallFull/` and `Classicism/Models/SmallFull.lean`.
- The one shared hand-written file touched is `topic.yaml`: one import line at the end of
  `lean.verdict.imports`.
- Records: `lean:` blocks appended at the end of the 13 model files.
- Regenerated: `ModelStatements.lean`, `MapDerived.lean`, `map/index.json`. After merging, rerun
  `pmap lean classicism` and `lean-check --update` rather than resolving conflicts in these by
  hand.
