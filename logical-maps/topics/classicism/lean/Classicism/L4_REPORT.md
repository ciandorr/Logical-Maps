# L4: proofs of stated results on rigidity, choice and Finitude

Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 11–12 December 2026, on branch
`cloud/l4-older-results` (base `63d93d0f`, with the L1 definitions commit `9c80c80b` merged as
permitted).

## Outcome

21 of the 27 target records are now `lean: verified` (set by `lean-check --update`). The other 6
are conjectures, not proved results: 3 are refuted by recorded countermodels and 3 are open.
None of them can be proved as stated with what the map now knows.

## Where things are

All new Lean is in new files. Shared hand-written files have one appended line each:

| file | content |
| --- | --- |
| `Background/FiniteRelations.lean` (new) | parts 1–3 of the Background's `finite-subrelations-and-minimal-instances`: `finiteRel_subset`, `finiteCardinality_image` and `dedekind_finite` (for a map `τ → τ`), `finiteCardinality_relImage` and `dedekind_finite_rel` (for a functional injective relation, at any type), `finite_minimal_instance`, `finiteRel_of_image` (a property whose injective image is finite is finite). Also the first part of `internally-finite-rigid-power`: `rigid_bot`, `rigid_union_singleton`, `finite_rigid_rep` (every finite property has a rigid representative), and `rigid_of_weaklyRigid_finite`. |
| `Background/FinitePower.lean` (new) | **`internally-finite-rigid-power`**, the Background's induction: `finite_rigid_power` (a weakly rigid finite `F` gives `□Finite(F)` and `Rigid(λX. Rigid X ∧ X ≤ F)`) and `finite_weakly_rigid_power` (the weakly rigid power is then the rigid power). The successor step is `power_step`, a theorem of C necessitated: `P(G ∨ H_a)` is the union of `P(G)` and its direct image under `Y ↦ Y ∨ H_a`. It uses `rigid_union` and `RigidityClosure.direct_image_rigid`. |
| `Results/Records/L4.lean` (new) | the shallow record theorems and their helpers |
| `Certified/L4.lean` (new) | `#classicism_audit` and `#classicism_types_audit` of the three modules above; `#classicism_entails_audit` of the records; `#classicism_derive` of the 2- and 3-premise incompatibilities |
| `MapL4.lean` (new) | the certificates (`Classicism.Map.*`) and their meta-level glue: `not_consistent_of_imp_imp_neg` (3-premise incompatibilities) and `Theorem.of_nf`. `Theorem.of_nf` moves a derivation to a sentence with the same β-normal form, by `Conv.of_nf`. It is needed because the translator's derivations of instances at a fixed type, e.g. Finite Rigidity at `t`, are β-reduced where `P.X.quoted σ` is not, so plain unification fails. The file also proves that Finite Rigidity fails at `e` in the full Henkin model on `ℕ`. |
| `MapL4Analysis.lean` (new) | `finitude-implies-second-order-analytic-necessitism`, bridged to `secondOrderAnalyticNecessitismAt` by `Theorem.of_nf` |
| `Classicism.lean` | two `import` lines appended under `-- cloud/l4-older-results (11 December 2026)` |
| `results/*.yaml` | `certificate.lean_ref` added to the 21 records; statuses set by `lean-check --update` |

The other YAML changes are status updates that `lean-check --update` made after the L1 merge, on
`finitude-r`, `mckinsey`, `modal-dot-two`, `modal-dot-three`, three older boxed principles and four
`full-*` models. L1's own run produces the same lines.
`Statements.lean`, `ModelStatements.lean` and `MapDerived.lean` were not edited:
`pmap.py lean classicism` regenerated `Statements.lean` with no diff after the merge.

## Records and their Lean status

### Older results (statements existed)

| record | status | proof |
| --- | --- | --- |
| `rigid-rigidity-implies-rigid-power` | stated (conjecture, **refuted**) | not provable: `coalesced-two-extensional-arithmetics-root` and the supported-product models satisfy Rigid Rigidity and fail Rigid Power (record notes) |
| `tame-rigidity-and-rigid-power-imply-weakly-rigid-power` | stated (conjecture, **refuted**) | not provable: `symmetric-finite-compression-entrance` is a countermodel (record notes) |
| `relational-choice-r-implies-transversal-choice-r` | stated (open conjecture) | no proof exists; the notes expect it to fail |
| `relational-choice-and-boolean-completeness-imply-transversal-choice` | stated (open conjecture) | no proof supplied |
| `necessary-atomicity-completeness-bf-imply-rigid-comprehension` | stated (conjecture, **refuted**) | not provable: `ultralimit-fork` is a countermodel (record notes) |
| `necessary-strong-atomicity-and-rigid-comprehension-imply-necessary-bf-relational` | stated (open conjecture) | the book's proof has a gap at step (i) (record notes) |
| `strong-atomicity-t-rigid-comprehension-and-barcan-relational-imply-necessary-rigid-comprehension` | **verified** | the record's three parts. (1)–(2) at a relational argument type `ρ`: `strong_atomicity_t_rigid_comprehension_barcan_relational_box`. (3) the haecceity codes `λy. y = x`: `rigid_comprehension_of_codes`. Combined at `σt`, vectorized, every relational type by `schema_subset_args` |
| `self-atomicity-zorn-and-weak-rigid-comprehension-imply-intensional-choice` | **verified** | the write-up's maximal antichain of self-atoms: preorder `SAR`, chain bound `SAUnion`, maximality `sar_max_absurd`. Zorn at `(σt)t` |
| `necessary-self-atomicity-necessary-transversal-choice-and-necessary-weak-rigid-comprehension-imply-necessary-intensional-choice` | **verified** | the last result with `transversal_choice_r_implies_zorn_r` (Transversal Choice at `(σt)tt` and `((σt)tt)(σt)tt`), necessitated, then K |

### December, finite rigidity (statements existed)

| record | status | proof |
| --- | --- | --- |
| `finite-rigidity-implies-rigid-power` | **verified** | `finite_rigid_power` |
| `finite-weak-rigidity-implies-tame-rigidity` | **verified** | `rigid_of_weaklyRigid_finite` |
| `finite-weak-rigidity-implies-weakly-rigid-power` | **verified** | `finite_weakly_rigid_power` |
| `barcan-and-axiom-of-infinity-t-incompatible-with-finite-weak-rigidity` | **verified** | BF at `t` makes `λp. ⊤` weakly rigid (`P.Barcan.to_universalWeaklyRigid`); through the `[t]` instance of the list schema |
| `necessary-barcan-and-axiom-of-infinity-t-incompatible-with-finite-rigidity` | **verified** | the same with `P.NecBarcan.to_universalRigid` |
| `maximalist-distinctness-incompatible-with-necessary-finite-rigidity-r` | **verified** | C⁻ derives `FA → AxInf_e → ¬FiniteRigidity(e)` (under FA, □BF holds, so `λx. ⊤` is rigid). The full Henkin model on `ℕ` satisfies FA and `AxInf_e`, so `¬FiniteRigidity(e)` is consistent; then `max_box_inconsistent` |

The proof uses the full Henkin model on ℕ, not the record's `full-henkin-infinite-base`; the
argument is the same.

### December, Finitude (statements generated after merging `9c80c80b`)

The central lemma is `finitude_not_istar`. Finitude at the type `(σt)t` of the numbers counted at `σ`
makes those numbers a finite property. `Suc` maps it injectively into itself and misses `𝟎`, which
contradicts `dedekind_finite`, so `I*_σ` fails. Hence `finitude_box` (Cian Dorr's argument for the necessitated form): Finitude at
`(σt)t` gives `□Finitude(σ)`, since possible infinity at `σ` would give Potential Infinity there.

| record | status | proof |
| --- | --- | --- |
| `finitude-and-potential-infinity-e-incompatible` | **verified** | `finitude_not_istar` with `iStar_of_potentialInfinity` |
| `finitude-and-potential-infinity-t-incompatible` | **verified** | the same |
| `finitude-implies-necessary-atomicity` | **verified** | a `≤`-minimal non-bottom part is an atom (`finite_minimal_instance`), then `finitude_box` |
| `finitude-implies-necessary-finite-weak-inextensibility` | **verified** | every property is finite (`finiteRel_subset`), then `finitude_box` |
| `finitude-implies-necessary-rigid-comprehension` | **verified** | `finite_rigid_rep`, then `finitude_box` |
| `finitude-implies-necessary-well-ordering` | **verified** | a finite total order put together by induction (`finite_total_order_aux`) with minimal instances, then `finitude_box` |
| `finitude-implies-second-order-analytic-necessitism` | **verified** | the numbers of a real number structure are not finite (`dedekind_finite_rel`), so `finitude_no_possible_real`; it refutes the antecedent of each instance |
| `inextensible-comprehension-and-finite-inextensibility-imply-finitude` | **verified** | a finite count transfers to the coextensive `λx. ⊤` |
| `necessary-barcan-and-finite-rigidity-imply-finitude` | **verified** | □BF over the list (`P.NecBarcan.schema_entails_listSchema`) makes `λx̄. ⊤` rigid |
| `weak-rigid-comprehension-and-finite-weak-rigidity-imply-finitude` | **verified** | as for Inextensible Comprehension |
| `weakly-inextensible-comprehension-and-finite-weak-inextensibility-imply-finitude` | **verified** | as for Inextensible Comprehension |
| `vanishing-actuality-and-finite-rigidity-imply-finitude` | **verified** | the write-up: `Y := λZ. □(¬n → ∀x. ¬Zx)` is rigid (`vanishY_rigid`), and `x ↦ λy. y = x ∧ n` maps the type injectively into it (`finiteRel_of_image`); Finite Rigidity at the single type `σ̄t` |

A Finitude premise used at a single type such as `(σ̄t)t` or `σ̄t` is reached through
`P.X.listSchema_entails_schema`.

## Skipped, and why

Only the six conjectures listed above were skipped. Each statement is a conjecture whose recorded status leaves it unprovable or open. Nothing about the
statements was changed. Three are refuted, so no proof exists:

- `rigid-rigidity-implies-rigid-power`
- `tame-rigidity-and-rigid-power-imply-weakly-rigid-power`
- `necessary-atomicity-completeness-bf-imply-rigid-comprehension`

Three are open, and their notes describe what would settle them:

- `relational-choice-r-implies-transversal-choice-r`
- `relational-choice-and-boolean-completeness-imply-transversal-choice`
- `necessary-strong-atomicity-and-rigid-comprehension-imply-necessary-bf-relational`

None of the prose proofs I formalized turned out to be wrong. I left alone L1's boxed companions (`necessary-finite-*-implies-necessary-*`) and the
other twelve Finite-Rigidity records outside this list. `Background/FinitePower.lean` gives what
the `necessary-finite-*` companions need: necessitate `finite_rigidity_implies_rigid_power` etc., then apply K.

Reusable machinery added: finite subrelations, images, Dedekind finiteness (map and relation),
minimal instances, finite total orders, finite rigid representatives, the internally finite rigid
power, `not_consistent_of_imp_imp_neg`, and `Theorem.of_nf`, the β-normal-form bridge from a
derivation to quoted sentences.

## Checks

- `#classicism_audit`: `Background.FiniteRelations` 18/18, `Background.FinitePower` 11/11,
  `Records.L4` 59/59 theorems pass, all in C⁻. `#classicism_types_audit`: all inside R.
  Entailment audit: "23 of 23 record theorems certified as entailments; 20 of 20 record
  theorems with a Ty-parameter certified in list form".
- `#print axioms` of the 21 `Classicism.Map` certificates: `[propext, Quot.sound]`. The one
  exception is `maximalist_distinctness_incompatible_with_necessary_finite_rigidity_r`, which
  uses `[propext, Classical.choice, Quot.sound]` (the meta-level `by_cases` in the Henkin model). No `sorry`, no new axioms.
- Build: after the L1 merge, `lake build Classicism` was a near-full rebuild (2454 jobs, since
  `Principles/Rigidity.lean` changed). It took 29 min 27 s (02:13:38–02:43:05 UTC) on 4 CPUs.
  Peak memory in use was 12 835 MiB (`free -m`, sampled every 10 s), and no module was killed. The run stopped
  only at `Certified.L4`, built from a stale snapshot of the records file. Rebuilding the L4 chain
  incrementally took about 4 min (`Certified.L4` 214 s), and `MapL4` took about 80 s. The final
  `lean-check` build was up to date.
- `python3 scripts/pmap.py lean-check classicism --update`:

```
  principle definitions: 177/177
  generated statements: 1411/1411
  verified proofs: 654/1411
  variants: 78/103 stated, 66 verified
  model verdicts: 883 stated, 883 verified, in 102 models; 800 of them from arguments
  argument verdicts: 61 stated, 61 verified, in 50 arguments
  updated Lean certificates after successful audit
classicism: OK (pending proofs remain)
```

- `pmap.py validate`: all topics OK (`classicism: 177 principles, 728 results, 683 models — OK`).
  `pmap.py selftest`: `selftest OK`.
- Statement coverage: all 972 `/-- \`id\`` headers of the base commit's `Statements.lean` are
  still generated; there are 1468 now.
