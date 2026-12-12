# L6: Lean certificates for high-reach topic arguments

Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 12 December 2026, on branch
`cloud/l6-topic-arguments` (base `63d93d0f`, `lean-base-2026-12-11`). The L1 definitions commit
`9c80c80b` is merged, as allowed (a fast-forward).

## What was done, and where

All new Lean is in new files. Each shared file gained one marked block.

| file | contents |
| --- | --- |
| `Classicism/Models/L6Conditions.lean` (new) | The condition predicates, plus the general lemmas relating them: `ExtFull.finiteExtensionPropertiesEverywhere`, `InfinitelyMany….everywhere` (one object), `CodomainIntensions.extFullAt` (extensional fullness at every reachable object), `Full.codomainIntensions`, `Premodel.ideal_codomainIntensions` (pinned down by `∅`). |
| `Classicism/Semantics/RigidityGeneric.lean` (new) | The semantic readings of the quoted `Rigid` and Rigid Power for **any** intensional action model of the pure language (`GenRigid.WeakData`, `RigidData`, `holds_formulaRigid`, `prof_rigidPowerEntity`, `holds_rigidPower_iff`). This is the finite-compression model's readings (`Models/FiniteCompressionLogic.lean`, `FiniteCompressionFormula.lean`) with the model abstracted. The proofs are theirs. It is reusable for any rigidity argument. |
| `Classicism/Models/L6Facts.lean` (new) | The semantic halves of the arguments: `potInf_two` (a shallow theorem, `#classicism_derive`d), `not_holds_potentialInfinityE`, `holds_tc_at`, `leastT`/`holds_ic_of_wo`, `holdsAx_b_of_definitions`, `finCardsT`/`exists_finCards`, the `hInt` lemmas, `holds_rigidPower_of_hInt`, `Full.rigidHaecceityDisjunctions`. |
| `Classicism/Models/L6Meets.lean` (new) | The models' `meets` proofs. The monoid ones are `MonoidModel.infinitelyManyIndividuals(Everywhere)`, `infinitelyManyPropositions_of_infinite` (an infinite monoid acting faithfully on `ℕ` gives infinitely many propositions) and `infinite_of_free` (a free arrow makes a faithful monoid infinite); the `Infinite` instances of the finite-support members' monoids; Henkin and the free-monoid glued members; `SymBase.finiteExtensionPropertiesEverywhere` (being finite is symmetric and pinned down by `∅`). |
| `Classicism/MapL6Arguments.lean` (new) | The argument certificates, `Classicism.Map.Arguments.<argument>.<principle>`. |
| `Classicism/MapArguments.lean` | One import line (`Classicism.MapL6Arguments`), marked `-- cloud/l6-topic-arguments (12 December 2026)`. |
| `topic.yaml` | `Classicism.Models.L6Conditions` appended to `lean.verdict.imports` under the same marker. |
| `conditions.yaml` | `lean:` fields for the six conditions below. |
| `arguments/*.yaml` | `lean:` blocks for the seven arguments below. |
| `models/*.yaml`, `groups/glued-free-monoid.yaml`, `groups/henkin.yaml` | `lean.meets` entries, each block under the marker comment. |
| `Statements.lean`, `ModelStatements.lean`, `MapDerived.lean`, `map/index.json` | Regenerated (`pmap lean`, `lean-check --update`). |

Helper theorems are in `Classicism.Meta.Intensional…` (`Premodel`, `GenRigid`, `MonoidModel`,
`Monoids`, `Henkin`, `FreeMonoidMembers`, `SymBase`) or `Classicism` (`potInf_two`). None is in
`Classicism.Map.Arguments`.

## Conditions given Lean predicates

All are in `Models/L6Conditions.lean`, namespace `Classicism.Meta.Intensional.Premodel`. A
reachable object is the target of an arrow out of `W₀`.

| condition | predicate | reading |
| --- | --- | --- |
| `codomain-intensions` | `CodomainIntensions` | At every reachable `W`, an intension whose value at `k : W ⟶ U` is the same for all arrows into `U` is in the domain. |
| `infinitely-many-individuals-everywhere` | `InfinitelyManyIndividualsEverywhere` | As stated. |
| `infinitely-many-propositions-everywhere` | `InfinitelyManyPropositionsEverywhere` | As stated. |
| `finite-extension-properties-everywhere` | `FiniteExtensionPropertiesEverywhere` | At every reachable `V`, for `σ = e, t`, some `Φ : (σt)t` in the domain at `V` holds at the identity exactly of the properties with finite extension there. The prose's first clause, that identity is literal at the identity arrow, holds in every intensional premodel (`eqRead` is equality), so it is not repeated. |
| `rigid-haecceity-disjunctions` | `RigidHaecceityDisjunctions` | At every reachable `W` and every relational type, every `hInt E` (`k ↦ k · E`) is in the domain, and every element rigid in the semantic sense (`GenRigid.RigidData`, the reading of the quoted `Rigid`) is some `hInt E`. Each `hInt E` in the domain is rigid (`rigidData_of_hInt`), so these are exactly the rigid relations, as the prose says. Where the `hInt E` are all present, the second clause follows (`eq_hInt_of_rigid`). |

## Argument certificates

| argument | verdicts | proof |
| --- | --- | --- |
| `potential-infinity-one-individual` | Potential Infinity (`e`) fails | `C ⊢ PotInf_σ → ◇∃x y. x ≠ y` (`potInf_two`, derived by `#classicism_derive`), sound in every model. With one individual at every world the consequent fails. |
| `necessary-axiom-of-infinity-individuals` | □Axiom of Infinity (`e`) holds | At each world, `λZ. ∀P. Z P → Φ P` is definable from the finite-extension property `Φ` (`exists_finCards`), so `holds_axInf_of_finiteCards` applies there. |
| `necessary-axiom-of-infinity-propositions` | □Axiom of Infinity (`t`) holds | The same at `t`. |
| `necessary-relational-choice-codomain-intensions` | □Relational Choice, □Transversal Choice hold | `codomain-intensions` gives extensional fullness at every reachable object (`CodomainIntensions.extFullAt`): `holds_rc_at`, and `holds_tc_at` (the proof of `holds_tc` with fullness asked only at the object). |
| `intensional-choice-well-ordering` | □Intensional Choice holds | In the truncation at each world: the well-ordering intension `k ↦ WellOrderingRel` on the codomain's domain is in the domain. The least instance `λx. Fx ∧ ∀y. Fy → ¬Wyx` is definable (`leastT`) and witnesses Intensional Choice (`holds_ic_of_wo`, through `holds_ic_iff`). |
| `sigma-top-pure-b` | B (signature Σ) holds | Under `sigma-top` each constant is defined by `⊤`, and a Σ-sentence holds iff its pure substitution does (`holdsAx_b_of_definitions`, the B analogue of `holdsAx_nc_of_definitions`). |
| `rigid-power-tight` | Rigid Power, □Rigid Power hold | `holds_rigidPower_of_hInt`, the argument's prose: persistence of the power property because transport preserves inclusion; inextensibility because a rigid `X' = hInt T'` below `(j ≫ l) · F = hInt (l · S)` is the transport along `l` of `hInt T` for `T = {s ∈ S | l · s ∈ T'}`, which is rigid and below `j · F`. |

`lean-check --update` wrote their statuses (all `verified`).

## Model wiring

| models | conditions now proved in Lean |
| --- | --- |
| the seven full action models with Lean models (`full-idempotent-monoid`, `-involution-group`, `-permutation-group-infinite-set`, `-surjection-monoid`, `-two-object-chain`, `-two-object-retract`, `-two-object-double-retraction`) | `codomain-intensions`, `rigid-haecceity-disjunctions` (from `Full`) |
| `glued-free-monoid` (group `meets`) | `codomain-intensions`, `finite-extension-properties-everywhere` |
| `full-double-retraction-glued-constants`, `full-free-product-glued-constants` | `rigid-haecceity-disjunctions` |
| `full-free-monoid-glued-constants` | `infinitely-many-individuals-everywhere`, `infinitely-many-propositions-everywhere` |
| `full-free-monoid-glued-constants-singleton` | `infinitely-many-propositions-everywhere` |
| `full-permutation-group-infinite-set`, `full-surjection-monoid` | `finite-extension-properties-everywhere`, `infinitely-many-propositions-everywhere` (`MSet.infinitelyManyPropositionsEverywhere`: an infinite monoid's full M-set model has infinitely many propositions) |
| `henkin` (group `meets`), `full-henkin-infinite-base` | `finite-extension-properties-everywhere`; `infinitely-many-individuals-everywhere` |
| the nine finite-support members on `ℕ` (`permutations`, `monotone-surjections`, `monotone-maps`, `identity-or-collapse`, `identity-or-collapse-surjections`, `truncations`, `dyadic-roundings`, `truncated-shifts`, `pair-injections-or-collapses`) | `codomain-intensions`, `finite-extension-properties-everywhere`, `infinitely-many-individuals(-everywhere)`, `infinitely-many-propositions(-everywhere)`. The two existing conditions `infinitely-many-individuals`/`-propositions` came free with the same lemmas, so the existing arguments `infinitely-many-individuals` and `infinitely-many-propositions` now reach these members too. |
| the eight one-object symmetric members with Lean models (`symmetric-all-surjections`, `-collapse-pair`, `-range-gap`, `-range-gap-without-actuality`, `-qualitative-links`, `-infinite-classes`, `-permutations-infinite-classes`, `-class-reflecting-surjections`) | `finite-extension-properties-everywhere`, `infinitely-many-individuals-everywhere` |

These went on member records rather than the finite-support group, because the group's other
members (two objects, supported products) do not all meet the conditions, which `validate`
checks.

### New certified model verdicts

Totals, from `lean-check`:

- **Model verdicts certified:** 880 → **1212**. From arguments (`MapDerived.lean`): 800 → 1129, so
  **329 new certificates derived from arguments**.
- **Argument verdicts:** 61 in 50 arguments → **70 in 57 arguments**.

The new arguments' share, from `pmap.lean_derived_verdicts`, is listed below. "Records" counts
model records and "variants" their generated variants.

| argument | verdict | records | variants |
| --- | --- | --- | --- |
| `necessary-relational-choice-codomain-intensions` | □Relational Choice holds | 20 | 23 |
| `necessary-relational-choice-codomain-intensions` | □Transversal Choice holds | 20 | 23 |
| `intensional-choice-well-ordering` | □Intensional Choice holds | 20 | 23 |
| `necessary-axiom-of-infinity-individuals` | □Axiom of Infinity (`e`) holds | 19 | 25 |
| `necessary-axiom-of-infinity-propositions` | □Axiom of Infinity (`t`) holds | 13 | 17 |
| `potential-infinity-one-individual` | Potential Infinity (`e`) fails | 11 | 10 |
| `rigid-power-tight` | Rigid Power holds | 9 | 10 |
| `rigid-power-tight` | □Rigid Power holds | 9 | 10 |
| `sigma-top-pure-b` | B (Σ) holds | 0 | 0 |
| total | | 121 | 141 |

`sigma-top-pure-b` reaches no Lean model yet. Its only model with a Lean model is
`symmetric-recurrent-colours`, which has no Lean certificate of Pure B, the argument's `given`.

The existing arguments `infinitely-many-individuals` (Axiom of Infinity and Infinity schema at `e`)
and `infinitely-many-propositions` (at `t`) gained 44 certificates each, from the new meets on the
finite-support members. The two counts do not add up exactly to the 329: some verdicts that the
new arguments give were already certified by other routes, and the engine keeps the first.

## Skipped, and why

- **The extensionally-full family** (`arithmetic-necessitism-`, `necessity-of-arithmetic-`,
  `second-order-analysis-extensionally-full`). These have the largest reach, 54 Lean models
  each that already meet `extensionally-full`. No machinery exists for the semantic value, in a
  model, of the quoted arithmetic vocabulary. `Arith.N.term σ`, `Sum.term`, `Prod.term` are fully
  inlined λ-terms (`ZeroCard`/`SucCard` expanded inside each), not the `zeroT`/`sucT` of
  `Semantics/Numerals.lean`. Missing:
  1. at an extensionally full object, the elements satisfying `ℕ_σ` are exactly the numerals
     `numeral M h σ n` (the "is a numeral" property is present by fullness and inductive);
  2. `Sum_σ`/`Prod_σ` hold of numerals exactly on the graphs of `+`/`·` (least relations, the
     graphs present by fullness);
  3. an evaluation lemma for `AForm.toTerm σ` against standard truth, by induction on `AForm`
     with the bounded quantifier;
  4. for Necessity of Arithmetic, that `I_σ` fails where the numerals coincide. That needs
     `◇I*_σ → I*_σ` (a theorem of `C`: `potentialInfinity_of_dia` with the forms) in a quoted form
     matching `arithI σ` syntactically or by conversion;
  5. for Arithmetic Necessitism, rigidity of `ℕ_σ` (now expressible with
     `GenRigid.RigidData`);
  6. for the analysis argument, the same for real-number structures (`Certified/Analysis.lean`).

  Items 1–3 are reusable by all three arguments and by `necessity-of-arithmetic`'s other
  arguments. `transversal-choice-extensionally-full` already had its certificate.
- **The `analytic-necessitism-codomain-*` arguments, `second-order-analysis-full-continuum`,
  `second-order-analytic-necessitism-full-continuum-codomain`.** These need the analysis half of
  the above, and predicates for `fixed-infinite-individuals` and `full-continuum-everywhere`. Not
  attempted. `codomain-intensions` now has its predicate.
- **`intensional-choice-collapse`: unprovable as encoded; stopped.** The argument's last sentence
  ("Each model's witness takes `F` with `p` outside its extension at `h`, a contradiction") uses a
  hypothesis that the condition `collapse-onto-point` does not state. As recorded, the condition
  gives `a`, a necessarily instantiated `F`, and for each finite `N` an arrow `h` sending
  `N ∪ {a}` to `p` with the symmetry clause. It does not say `p ∉ F_h`. Without it the argument
  shows only that `G_h = {p}`, which is consistent with `p ∈ F_h`, so the verdict does not follow
  from the three conditions as written. Adding "and `p` is not in `F`'s extension at `h`" to
  `collapse-onto-point` would fix it; the Lean proof for one model (`SymIdeal.allSurj_not_ic`)
  uses exactly that (`F := λx. x ≠ 0`, `p = 0`). I did not change the record. Two further notes
  for the Lean encoding:
  - `construction-individuals` has no content for an abstract intensional premodel, whose
    individuals and their action are its own data.
  - "the symmetry group" in `collapse-onto-point` must be the group of `symmetric-domains`. A
    predicate-per-condition encoding can share it only by reading it as "a symmetry of every
    domain" (`Premodel.Sym` for all relational domains).
- **`sigma-true-atom`, `sigma-true-atom-modal-freedom`.** Their models are the `sigma: true-atom`
  variants. `topic.yaml`'s `relative_models` has a construction only for `sigma: top`. Missing:
  - a general reinterpretation lemma: a model of the pure language with arbitrary *inner*
    values for new constants is a model, by abstracting constants to variables. Today only
    `isModel_interp` exists, which needs pure definitions, and the true atom `λx̄. a` has none;
  - a `true-atom` entry in `relative_models` whose model term can name `a`.

  The model template sees only `{model}` and `{is_model}`, so `a` would need a canonical choice
  from the model, e.g. `Classical.choose` of an `actuality-contingent` predicate. That needs a
  change to `pmap.py`'s template, outside this task.
- **`tame-rigidity-factorizable`, `rigid-power-surjections`.** These need predicates for
  `finitely-pinned-domains`, `factorizable-arrows` and `all-surjection-arrows`, and the
  `B_N(E)` hull argument of the prose. `GenRigid.WeakData`/`RigidData` now give the semantic
  side for any model. The hull machinery exists only for the finite-compression model
  (`FiniteCompressionLogic.lean`: `hull`, `weak_below_hull`) and would have to be abstracted the
  same way. Not attempted for lack of time.
- **Models meeting a wired condition but not wired:**
  - `finite-support-two-object-all-maps` (`codomain-intensions`): it is in the finite-support
    group, but its record's Lean model is not `MonoidModel.model`. Its ideal model meets it by
    `Premodel.ideal_codomainIntensions`, but wiring it needs the record's construction checked.
  - `symmetry-constrained-full-*` (`rigid-haecceity-disjunctions`): these are symmetric models
    (`Models/SymmetricFull.lean`), not full. Their meets proof needs the `hInt E` they contain,
    which are presumably the symmetric ones. I have not checked how the condition's "every such
    intension" is meant for them, so they are not wired.
  - multi-object symmetric members and `full-double-retraction`/`free-product` glued models
    (`infinitely-many-…-everywhere`): need per-object counting.
- **Choiceless variants** (`metatheory-*`) get nothing, by the map's rule.

## Build and check

- Toolchain `leanprover/lean4:v4.33.1`, Mathlib from `lake exe cache get`.
- **Full library build and audit** (`python3 scripts/pmap.py lean-check classicism --update`, after
  the base library and `MapDerived` had been built once while iterating): **34 min** (2018 s).
  Peak memory on the machine, sampled every 10 s: **10.6 GB**. A final incremental
  `lean-check --update`, after the last `meets`, took 46 s.
- Iterating: `lake build Classicism.MapDerived` after a change to the L6 files takes about 30 s;
  the base library from a fresh checkout up to `MapArguments` took about 12 min.
- lean-check summary (final run):

```
  principle definitions: 177/177
  generated statements: 1411/1411
  verified proofs: 633/1411
  variants: 78/103 stated, 66 verified
  model verdicts: 1212 stated, 1212 verified, in 102 models; 1129 of them from arguments
  argument verdicts: 70 stated, 70 verified, in 57 arguments
classicism: OK (pending proofs remain)
```

- `--update` also wrote `certificate.lean` statuses on records that the L1 merge made statable
  (models such as `full-diamond`, and L1's new results and principles). These are the same
  writes the L2 report notes; the merge may regenerate them.

- No `sorry`, no new axioms. Every certificate rests on `propext`, `Classical.choice`,
  `Quot.sound` at most. `potInf_two` is a gated shallow theorem translated by
  `#classicism_derive`.
- `pmap.py validate`: all topics OK. `pmap.py selftest`: OK.
- Statement coverage: all 972 distinct ``/-- `id` `` headers of the base commit's
  `Statements.lean` are generated again (1468 now, with L1's).
