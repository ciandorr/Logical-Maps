# R3 report: Σ interpreted by inner values, and the dual forms

Branch `cloud/r3-sigma-interpretations`, 12 December 2026. Claude Opus 5.5 (Anthropic),
prompted by Cian Dorr. Base `46d09129` (`lean-base-2026-12-12`).

## Summary

1. **The reinterpretation lemma L6 asked for already existed.** `Coalesced/Parameters.lean` proves
   that a premodel whose pure reduct is a model is a model *whatever the inner values of its
   constants* (`Premodel.isModel_of_reductAt`: put variables for the constants of a term, which
   then denote by the assignment). So the reinterpretation `B.interp Sig I` of a model `B` of the
   pure language by any inner values is a model (`R3.interp_isModel`, three lines), and its
   verdicts on principles at every signature are `B`'s (`Premodel.holdsAx_interp_ofPure`, as for
   `sigma: top`).
2. **Two new relative-model constructions** in `topic.yaml`'s `lean.verdict.relative_models`:
   `true-atom` (`R3.withTrueAtom`) and `independent-pair` (`R3.withPair`), each with its
   `is_model`, `relative` (the signature admitted) and `meets` (`sigma-true-atom`,
   `sigma-independent-pair`), using only `{model}` and `{is_model}` (no change to `pmap.py`).
3. **Four topic arguments certified**: `sigma-true-atom` (Independence (Σ) fails),
   `sigma-true-atom-modal-freedom` (Modal Freedom (Σ) fails), `sigma-true-atom-b` (B (Σ) fails),
   `independent-pair` (Independence (Σ) holds; Modal Freedom (Σ) fails). Only the verdicts the
   engine does not derive from these and Lean-certified results are proved (see below).
4. **Conditions defined** (`conditions.yaml` `lean:`): `sigma-true-atom`, `actuality-contingent`,
   `irreversible-arrow`, `independent-pair`, `sigma-independent-pair`.
5. **Models meeting them**: `lean.meets` added for 43 Lean models of the pure language (and their
   `individuals-fixed-infinite` variants' models): see the lists below.
6. **Part 2**: eleven variants got a `lean:` block and a certificate: nine `dual` forms of the
   sentence schemas, and the `glb` forms of (necessary) Countable Boolean Completeness.

New certified model verdicts (generated in `MapDerived.lean`, through the arguments):
**156** (model verdicts 2728 → 2884, from arguments 2645 → 2801):

| argument | verdict | variants |
|---|---|---|
| `sigma-true-atom` | Independence (Σ) fails | 41 of the 42 `sigma-true-atom` variants with a Lean model |
| `sigma-true-atom-modal-freedom` | Modal Freedom (Σ) fails | 41 |
| `sigma-true-atom-b` | B (Σ) fails | 24 (those meeting `irreversible-arrow`) |
| `independent-pair` | Independence (Σ) holds, Modal Freedom (Σ) fails | 25 of the 30 `sigma-independent-pair` variants with a Lean model (50 verdicts) |

The engine then settles from these, through Lean-certified results, the failures of Separated
Structure, Witnessed Possibility, Distinctness (Σ) (from Independence (Σ) failing:
`distinctness ⟹ separated structure ⟹ independence`, `witnessed possibility ⟹ independence`)
and of No Contingency (Σ) (from Modal Freedom (Σ) failing: `no contingency ⟹ modal freedom`), so
those verdicts were deliberately not proved separately (Cian's rule).

## Where

| file | what |
|---|---|
| `Models/R3Sigma.lean` | `interp_isModel`; casts along type equations; `IsActualProp`, `ActualityContingent`, `IrreversibleArrow`, `SigmaTrueAtom`; `trueAtomSig`, `withTrueAtom` and its `meets`; the three true-atom arguments' semantic proofs; full models: `actualityContingent_of_full`, `irreversibleArrow_of_full` |
| `Models/R3Pair.lean` | `sem_congr_consts` (two arrows with a common target transporting a term's constants alike give it one value); `IsIndependentPair`, `IndependentPair`, `SigmaIndependentPair`; `pairSig`, `withPair` and its `meets`; Independence (Σ) holds, Modal Freedom (Σ) fails |
| `Models/R3Meets.lean` | finite-support (one-object ideally full) models: `actualityContingent_monoid`, `independentPair_monoid`, a general one-object lemma `independentPair_singleObj`; instances for six of Appendix D's monoids, the full and the ideally full permutation models, the full surjection monoid |
| `Models/R3MeetsSmallFull.lean` | `⟨a, b, c ∣ ac = bc⟩` (both models), countably many sections (`independentPair_of_full`), the terminal fan |
| `Models/R3MeetsSym.lean` | symmetric ideally full models: one-object bases (`symIdeal_independentPair`, `symIdeal_actualityContingent`, `symIdeal_irreversibleArrow`), any base (`symBase_independentPair`, `symBase_actualityContingent`), the symmetry-constrained full models |
| `MapR3Arguments.lean` | the argument certificates (`Classicism.Map.Arguments.<argument>.<principle>`); imported at the end of `MapArguments.lean`'s imports |
| `Syntax/R3Duals.lean` | the dual schemas (`AxiomSet.R3.*Dual`), imported by `Statements.lean` (`topic.yaml` `lean.imports`) |
| `Results/SentenceSchemas/R3Duals.lean` | their equivalences with the official forms: 13 propositional steps by `#classicism_derive`, two more block De Morgan derivations |
| `Principles/R3.lean` | the GLB forms of Countable Boolean Completeness and their equivalences (`ctbl_neg`, `CountableBooleanCompleteness.to_glb`/`of_glb`, boxed) |
| `Certified/R3Schema.lean`, `Certified/R3.lean` | their schemas (`#classicism_schema`, here rather than in the shared `Certified/Schemas.lean`, so that nothing above it is rebuilt; imported by `Statements.lean` through `topic.yaml`), and the gate, type and entailment audits |
| `MapR3.lean` | the eleven variant certificates; imported at the end of `Classicism.lean` |

## The conditions as encoded (read this before unifying with R2)

- **`actuality-contingent`** (`R3.ActualityContingent`): some `a` in the domain is true and below
  every true proposition there (`IsActualProp`); every world `h` sees one outside `a`
  (`∃ k, h ≫ k ∉ a`); and "some arrow does not fix it" is read as the records' proofs read it:
  some `k` with `k·a` not true at `k`'s target (`1 ∉ k·a`). See "Found in the records" below.
- **`sigma-true-atom`** (`R3.SigmaTrueAtom`): distinct constants `c`, `d` of one relational type
  `ρ` (any `ρ = σ̄t`) with, **for the actual-world proposition `a` whenever the model has one**,
  `c ↦ λx̄. a`, `d ↦ λx̄. ¬a` (as intensions); at least one other constant; every other constant
  relational with value `⊤`. The arguments also require `actuality-contingent`, which gives the
  `a`, so the conjunction is the condition's text. The proviso is needed because the relative-model
  template gives the construction only `{model}` and `{is_model}`: `withTrueAtom` chooses `a` when
  it exists (it is unique, `IsActualProp.unique`), and its `meets` proof cannot assume it does.
- **`independent-pair`** (`R3.IndependentPair`, named on this branch; R2 may define the same
  condition, to be unified): propositions `p`, `q` at the evaluation object, nonempty, disjoint,
  with `k, k'` (common target) `k·p = k'·p`, `k·q ≠ k'·q`, and `l, l'` the other way round
  (transport as `Intension.map`).
- **`sigma-independent-pair`** (`R3.SigmaIndependentPair`): `Σ` is exactly two distinct
  propositional constants, denoting an independent pair **whenever the model has one** (same
  reason; the argument also requires `independent-pair`). `withPair` picks some independent pair
  by choice; the certified verdicts hold for every such pair, so they are those of the record's
  pair too, though the Lean model need not be built from the record's `p`, `q`.
- **`irreversible-arrow`** (`R3.IrreversibleArrow`): for the actual-world proposition `a`, some
  world `h` with `h ≫ k ∉ a` for every `k`.

The models' proofs of `actuality-contingent` and `irreversible-arrow` are stated of the model of
the pure language and used, by definitional unfolding, of its reinterpretation (the conditions
mention only `W₀`, `inner`, `incl`). This is the first use of member condition proofs in the
relative phase of `MapDerived`. Member proofs contain `_` placeholders (`unitModel_full _`) that
the reinterpreted model's type cannot fill, so the full-model lemmas take the model of the pure
language as an explicit argument, and the records name it: `actualityContingent_of_full
(A := <model>) …`. The monoid lemmas use `@[elab_without_expected_type]` instead.

## Models now meeting the conditions in Lean

`actuality-contingent` (and `irreversible-arrow` where the record meets it, marked ⁱ):
the full action models with a non-identity arrow (Full ∧ NonidentityArrow; ⁱ with an unretracted
arrow): `full-idempotent-monoid`ⁱ, `full-involution-group`, `full-permutation-group-infinite-set`,
`full-surjection-monoid`ⁱ, `full-two-object-chain`, `full-two-object-retract`, `full-infinite-s5`,
`full-two-object-chain-free-loop`, `full-two-object-double-retraction`, `full-three-object-fork`ⁱ,
`full-monoid-ac-equals-bc`ⁱ, `full-two-object-chain-new-individual`ⁱ,
`full-omega-chain-new-individuals`ⁱ, `countably-many-sections`, `full-diamond`ⁱ,
`full-folded-involution`ⁱ, `full-free-loop-with-exit`ⁱ, `full-involution-with-exit`ⁱ,
`full-two-object-retract-at-w1`ⁱ, `countable-terminal-fan-new-individual`ⁱ (with their
`individuals-fixed-infinite` models where they have one); the finite-support
`identity-or-collapse`, `identity-or-collapse-surjections`, `dyadic-roundings`,
`truncated-shifts`; the symmetric `collapse-pair`ⁱ, `range-gap`ⁱ, `two-object-unpinned`,
`collapse-pair-and-point`, `qualitative-contrast`, `qualitative-links`ⁱ;
`symmetry-constrained-full-collapse`ⁱ, `-all-maps`ⁱ.

`independent-pair`: finite-support `monotone-maps`, `monotone-surjections`,
`identity-or-collapse`, `identity-or-collapse-surjections`, `truncations`, `dyadic-roundings`,
`pair-injections-or-collapses`, `permutations`; full `permutation-group-infinite-set`,
`surjection-monoid`, `monoid-ac-equals-bc` (and its fixed-infinite variant), `countably-many-sections`;
symmetric `all-surjections`, `infinite-classes`, `collapse-pair`, `range-gap`,
`range-gap-without-actuality`, `two-object-unpinned`, `two-object-all-maps`, `recurrent-colours`,
`collapse-pair-and-point`, `qualitative-contrast`, `qualitative-contrast-at-w1`;
`symmetry-constrained-full-all-maps`. Each uses the record's pair where
it could (sometimes with other pinning predicates for the same atoms, e.g. dyadic roundings).

## Part 2: variants

Eleven variants now have `lean: {ref, equivalence_ref}` and a certificate in `MapR3.lean`.

`countable-boolean-completeness-r#glb` and `necessary-countable-boolean-completeness-r#glb`: the
greatest-lower-bound form, equivalent as for Boolean Completeness: `glb_neg_iff_lub` exchanges the
least upper bound of `λw. X(¬w)` and the greatest lower bound of `X`, and `λw. X(¬w)` is countable
relative to `σ` when `X` is (`ctbl_neg`: count `w` as `X` counts `¬w`; `¬` is injective, by
`neg_neg_rel`). The boxed form by `K` and necessitation.

Nine `dual` variants now have `lean: {ref, equivalence_ref}` and a certificate in `MapR3.lean`:
`no-contingency-signature-r`, `no-pure-contingency-r`, `signature-b-r`, `pure-b-r`,
`witnessed-possibility-r`, `converse-witnessed-possibility-r`,
`possibly-witnessed-possibility-r`, `logical-necessity-r`, `modal-freedom-signature-r`. Each is
the official form at `¬P` contraposed, one propositional step (`#classicism_derive`) plus, where a
block quantifier is negated, a block De Morgan law of `C` (two new ones:
`Derivable.r3_existsBlock_neg_forallBlock`, `Derivable.r3_forallBlock_neg_of_not_existsBlock`).

## Skipped, and why

- **True-atom variant without `actuality-contingent` in Lean** (1):
  `symmetric-entrance-qualitative-links` (`FixedPointEntrance.Qualitative.model`, an entrance
  construction; its actual-world proposition is "true at `A` only", and the proof that every
  world sees one outside it needs that model's arrows). Not attempted for time.
- **Independent-pair variants without `independent-pair` in Lean** (5):
  `finite-support-two-object-all-maps` (`ContingentBarcan.model`, a two-object construction outside
  `MonoidModel`; the record's pair is that of the full surjection monoid, among the arrows
  `W₀ → W₀`, and would go through as `surjFull_independentPair` does once its tuples are
  described); `symmetric-qualitative-links` (the record's `k`, `k'`, `l'` are collapsers given by
  the draft's extension step; Lean has only the one explicit collapse `collapseFn`, which merges
  `0, 1` and sends `2` to `1`, so `l'` with `l' 0 = l' 1 = 0`, `l' m = m` is missing);
  `symmetric-permutations-infinite-classes` and `symmetric-class-reflecting-surjections` (patterns
  up to the class relation `cls`, needing class-respecting bijections/surjections built through
  `Nat.unpair`; `symIdeal_independentPair` would serve if generalized from `=` to an equivalence
  relation the symmetries preserve); `symmetric-finite-compression-entrance` (its base is
  `FiniteCompression.base`, not one-object).
- **Other Σ arguments**: none further is reachable with these constructions. The group arguments on
  Σ principles (coalesced sums, expansions of pure reducts, Henkin's `independent`, glued
  interpretations…) are about other `sigma` values (`construction`, `glued`, `operator-name`,
  `independent`, …) that have no relative-model construction; `sigma-top`'s remaining verdicts
  (Witnessed Possibility, Separated Structure, Distinctness) are derived by the engine from its
  certified Independence failure.
- **Variants not attempted** (14): `possibility-plus-r#dual`, `possibility-plus-signature-r#dual`
  (consistency side conditions `C + ¬P consistent` that the dual's instances must match to the
  official form's under negation: needs a lemma on `Consistent` under double negation, and the
  `possibilityPlusSig` individual-constant clauses); `intensional-choice-r#polyadic`, `necessary-intensional-choice-r#polyadic`,
  `modalized-relational-choice-r#{entailing, polyadic, polyadic-entailing}` (need list-schema
  versions of the principles, `Results/Lists.lean`, not yet written for these);
  `vicinity`/`necessary-vicinity` `#{nd-necessity, two-hat-necessity, five-necessity}` (need
  Proposition D14 of *The Bounds of Possibility* (`□≠` is J), `□≠ ≤ ^^□ ≤ □₅` in the shallow layer,
  and Sun's argument with Theorem D9 for the 5-necessity form); `strong-actuality#strong-actual-profile`
  (the polyadic list machinery of Actual Profile, `Results/Lists.lean`, for Strong Actuality).

## Found in the records

- **`actuality-contingent`, "some arrow does not fix it"**: read literally (`k·a = a`) it needs a
  non-identity arrow from the evaluation object to itself, which for instance the two-object
  chain `W₀ → W₁` lacks, though its record (by the group) claims the condition. Their
  justifications (and the group's: "a non-identity arrow `k` does not fix it, since `1 ∈ k·a` would
  need `1 ∘ k = 1`") actually show that `k·a` is not true at `k`'s target, which follows from "necessary
  at no world" (at the evaluation point). I encoded that reading; no argument uses the clause
  (the arguments use "necessary at no world" and the existence of `a`). Suggest rewording the
  clause, or dropping it.
- **`sigma-true-atom`'s closing remark** ("closed pure terms denote entities fixed by every arrow
  … so no closed pure term denotes `λx̄. a`") is false in some models meeting the conditions, e.g.
  the full two-object chain `W₀ → W₁`: `∃p(◇p ∧ ◇¬p)` is a closed pure sentence denoting `{1}`,
  the actual-world proposition (true at `W₀`, false at `W₁`, which sees only itself). The verdicts
  do not depend on it (Independence and Distinctness (Σ) fail through the top constants), so
  nothing on the map changes; the remark is a side comment.
- Background (`models.md`, "interpreting the signature") describes the true atom as `{1_{W₀}}`;
  `conditions.yaml` and the symmetric records use "the strongest truth in the domain" (the
  symmetry group there). The Lean encoding follows the condition.

## Build and check

- Full build of `Classicism` from the base (no cached oleans): 2965 s, peak memory in use about
  13.4 GB (`free -m`, sampled every 15 s; the box has no `/usr/bin/time`). Incremental builds of the
  final state: 213 s after the `meets` changes, 191 s after the GLB schemas (2498 jobs, success).
  The R3 modules are new leaves: `Certified/R3Schema.lean` keeps the shared `Certified/Schemas.lean`
  untouched, so only `Statements`, the map modules and `MapDerived` are rebuilt.
- `python3 scripts/pmap.py lean-check classicism --update`:
  ```
  principle definitions: 177/177
  generated statements: 1411/1411
  verified proofs: 687/1411
  variants: 89/103 stated, 83 verified
  model verdicts: 2884 stated, 2884 verified, in 150 models; 2801 of them from arguments
  argument verdicts: 110 stated, 110 verified, in 95 arguments
  classicism: OK (pending proofs remain)
  ```
  (base: `verified proofs: 687/1411`, `model verdicts: 2728 …, 2645 of them from arguments`,
  `argument verdicts: 105 … in 91 arguments`.) The 11 new variants are all verified; the four new
  arguments' five verdicts (110 − 105) are all verified.
- `python3 scripts/pmap.py validate classicism`: `177 principles, 728 results, 683 models — OK`.
- `python3 scripts/pmap.py selftest`: OK.
- Statement coverage: all 1468 `/-- \`id\`` headers of the base `Statements.lean` are still
  generated (1479 now).
- No `sorry`, no new axioms; no `native_decide`.
