# L1: McKinsey, .2, .3 and Finitude in Lean

Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 12 December 2026, on branch
`cloud/l1-principles` (base `63d93d0f`, `lean-base-2026-12-11`). Conventions as in
`NEW_PRINCIPLES_REPORT.md` and `GRZ_REPORT.md`.

## Commits

- `9c80c80b` **L1 definitions:** the seven `lean_def`s, the variant `ref`s, the schemas, and the
  regenerated `Statements.lean` (variant `equivalence_ref`s held back until their certificates
  were built).
- `b2f8ae0d`: the shallow proofs, the Maximalism results, the certificates, the
  `certificate.lean_ref`s and `equivalence_ref`s.
- The final commit: statuses written by `lean-check --update`, `map/index.json`, this report.

## Definitions

| record | `lean_def` | shallow definition |
| --- | --- | --- |
| `mckinsey` | `Classicism.P.McKinsey.schemaIn` | `Principles/AdvancedModal.lean` (new): `∀p. □◇p → ◇□p` |
| `necessary-mckinsey` | `Classicism.P.NecMcKinsey.schemaIn` | `□ McKinsey` |
| `modal-dot-two` | `Classicism.P.DotTwo.schemaIn` | `∀p. ◇□p → □◇p` |
| `necessary-modal-dot-two` | `Classicism.P.NecDotTwo.schemaIn` | `□ DotTwo` |
| `modal-dot-three` | `Classicism.P.DotThree.schemaIn` | `∀p q. □(□p → q) ∨ □(□q → p)` |
| `necessary-modal-dot-three` | `Classicism.P.NecDotThree.schemaIn` | `□ DotThree` |
| `finitude-r` | `Classicism.P.Finitude.listSchemaIn` | `Principles/Rigidity.lean` (appended): `FiniteRel (fun _ : σ => True)`, list form as for Finite Rigidity |

`Principles/AdvancedModal.lean` is added to `Principles.lean` and to the principle audit lines
of `Certified/{Quoted,Derivations,Entailed}.lean`, `Strict/Transformed.lean` and
`Tools/Audit.lean` (one word added to each line). The new principles and forms are quoted by a
second `#classicism_schema` block in `Certified/Schemas.lean`, before
`#classicism_schema_closed`, which therefore also gives their `schema_closedTypes`.

## Variants

| variant | `lean.ref` | `lean.equivalence_ref` | status |
| --- | --- | --- | --- |
| `mckinsey#settled` | `Classicism.P.McKinseySettled.schemaIn` | `Classicism.Map.mckinsey.settled` | verified |
| `modal-dot-two#convergence` | `Classicism.P.DotTwoConvergence.schemaIn` | `Classicism.Map.modal_dot_two.convergence` | verified |
| `modal-dot-three#no-branching` | `Classicism.P.DotThreeNoBranching.schemaIn` | `Classicism.Map.modal_dot_three.no_branching` | verified |
| `finitude-r#necessitated` | `Classicism.P.FinitudeNecessitated.listSchemaIn` | — | stated |
| `necessary-atomicity-t#dual` | `Classicism.P.NecAtomicityTDual.schemaIn` | `Classicism.Map.necessary_atomicity_t.dual` | verified |
| `necessary-boolean-completeness-t#lub` | `Classicism.P.NecBooleanCompletenessTLUB.schemaIn` | `Classicism.Map.necessary_boolean_completeness_t.lub` | verified |
| `necessary-truths-are-nd-necessary#dual` | `Classicism.P.NecTruthsAreNDNecessaryDual.schemaIn` | `Classicism.Map.necessary_truths_are_nd_necessary.dual` | verified |

The three older boxed forms are defined at the end of `Principles/AdvancedModal.lean` (by `K`
from the unboxed equivalences). `finitude-r#necessitated` is stated only: the direction to
Finitude is `T` (`Finitude.of_necessitated`), but the converse is Cian Dorr's Dedekind-finiteness
argument at the type of the numbers (part 3 of `potential-infinity-forms`, carried to tuples),
which has no Lean counterpart.

Variants still without a `lean:` block are the `dual` forms of the signature-level sentence
schemas (`witnessed-possibility-r`, `no-pure-contingency-r`, `pure-b-r`, …: object-language
`AxiomSet`s, not shallow principles), the `glb` forms of Countable Boolean Completeness, the
`polyadic`/`entailing` forms of Intensional and Modalized Relational Choice, the Vicinity forms,
and `strong-actuality#strong-actual-profile`. Not attempted.

## The 30 results

Shallow proofs in `Results/Records/AdvancedModal.lean` (gate, type-system and entails audits in
the new `Certified/AdvancedModal.lean`, kept apart like `Certified/Atoms.lean`); the
Maximalism results in `Results/Other/AdvancedModalWitnesses.lean`; certificates in the new
`MapAdvancedModal.lean`, imported at the end of `Classicism.lean`. `Map.lean` is untouched.

Verified (21):

- T: `necessary-mckinsey-implies-mckinsey`, `necessary-modal-dot-two-implies-modal-dot-two`,
  `necessary-modal-dot-three-implies-modal-dot-three`
- K with a necessitated record: `necessary-grz-implies-necessary-mckinsey`,
  `necessary-modal-dot-three-implies-necessary-modal-dot-two`,
  `necessary-modal-b-implies-necessary-irrecoverability`
- No Pure Contingency (`npc_union_entails_box_pure`):
  `no-pure-contingency-and-{mckinsey,modal-dot-two,modal-dot-three}-imply-necessary-…`
- Modal logic: `modal-dot-three-implies-modal-dot-two`, `modal-five-implies-modal-dot-three`,
  `grz-implies-mckinsey`, `mckinsey-and-five-imply-fregean-axiom` (directly by 5's dual form; B
  is not needed), `modal-b-implies-irrecoverability`, `fregean-axiom-implies-grz`
- BF (type `t`) after necessity *de re*:
  `barcan-t-and-modal-dot-two-imply-necessary-modal-dot-two`,
  `barcan-t-and-modal-dot-three-imply-necessary-modal-dot-three` (BF twice),
  `barcan-t-mckinsey-and-modal-dot-two-imply-necessary-mckinsey`
- Maximalism (pure):
  - `maximalist-distinctness-implies-mckinsey`: through Possibility, with the Fregean Axiom
    (consistent, `Prop`) as the possible sentence in place of the record's `∀q. q → □q`; the
    shallow lemma `dia_fregean_mckinsey : ◇FA → McKinsey`.
  - `maximalist-distinctness-incompatible-with-necessary-mckinsey`:
    `maximalist_box_inconsistent_of_model` with McKinsey refuted in `full-involution-group`
    through certified records: 5 holds there (`□`ND ⇒ `□`5 ⇒ 5) and the Fregean Axiom fails, so
    `mckinsey-and-five-imply-fregean-axiom` refutes McKinsey (`not_holds_left`).
  - `maximalist-distinctness-incompatible-with-modal-dot-two`: `□FA` is consistent (`Prop`) and
    so is `□¬FA` (the same one-object model, where the pure truth `¬FA` is necessary,
    `holdsSentence_box_of_npc`); Possibility makes both possible, against the convergence form.
    The record uses `∀x y. x = y`; the Fregean Axiom serves the same role with consistency
    facts already in Lean.

Stated, proof pending (9), with what is missing:

- `no-pure-contingency-and-finite-{rigidity,weak-rigidity,inextensibility,weak-inextensibility}-imply-necessary-…`
  (4): `npc_union_entails_box_pure` needs `ClosedTypes` of the **list** schema, and there is no
  lemma `P.X.listSchema_closedTypes`. Evaluation by `simp` stalls on `Term.vec1` of the quoted
  principle at a symbolic type list (the variables of type `var 0` become blocks, applications
  `appBlock`, quantifiers `forallBlock σs`). What is needed is a general lemma: for `θ` assigning
  lists of closed types and `t` whose types are closed but for the assigned variables,
  `(t.vec1 θ hc).closedTypes = true` (by induction through `Term.vecData`, or through
  `Term.vec_conv_vecG` and a lemma for `vecG`), with `closedTypes` lemmas for
  `forallBlock`/`existsBlock`/`lamBlock`/`appBlock`/`eqBlock`.
- `necessary-finite-rigidity-implies-necessary-rigid-power`,
  `necessary-finite-weak-rigidity-implies-necessary-tame-rigidity`,
  `necessary-finite-weak-rigidity-implies-necessary-weakly-rigid-power` (3): the unboxed shallow
  proofs (L4's) need the Background lemma `internally-finite-rigid-power` (a weakly rigid finite
  relation equals its rigid representative); neither it nor the unboxed records were available on
  this branch. Once `Proofs.finite_rigidity_implies_rigid_power` etc. exist, each boxed record is
  `modal_K _ _ (nec% …)` plus its list-form certificate.
- `finitude-and-atoms-are-self-atoms-t-imply-irrecoverability`: needs, in the shallow layer,
  Finitude ⇒ Atomicity (t) and Boolean Completeness (t) (via `finitude-implies-necessary-atomicity`,
  itself not in Lean), a maximal element of a finite property under a preorder
  (`finite-subrelations-and-minimal-instances`, part 3), and `◇` distributing over a finite
  join. Not attempted.
- `maximalist-distinctness-incompatible-with-necessary-irrecoverability`: as `GRZ_REPORT.md`
  says, a Lean model of C refuting Irrecoverability is needed. The models with Lean verdicts that
  refute McKinsey (hence Grz) satisfy 5, hence B, hence Irrecoverability
  (`modal-b-implies-irrecoverability`); a model of `□`Truths are ND-necessary refuting McKinsey
  would do (EEIND + Irrecoverability ⇒ Grz ⇒ McKinsey), and none is in Lean.

## Statement count

`pmap.py lean` generates 1468 distinct `/-- \`id\`` headers (base: 972). Every header of the
base's `Statements.lean` is generated again. The new ones are the records and variants above and
about 490 model and conjecture statements unlocked by the new `lean_def`s (Finitude, McKinsey,
.2 and .3 appear in many model records); lean-check wrote `stated` on those certificates, and no
model verdict is claimed.

## Build and check

- Toolchain `leanprover/lean4:v4.33.1`, Mathlib from `lake exe cache get`.
- Incremental builds: `Certified.Schemas` + `Statements` (most of the library, from scratch)
  8m23s, then 8m03s after a fix; `Certified.AdvancedModal` (rebuilding the quoting and
  derivation audits) 12m10s; `Results.Other.AdvancedModalWitnesses` + `MapAdvancedModal`
  (through `Map`) 34m11s; `pmap.py lean-check classicism --update`, building the rest of the
  library and auditing, 13m05s. Peak memory used on the machine, sampled every 10 s: 9.5 GB.
- No `sorry`, no new axioms.
- `python3 scripts/pmap.py lean-check classicism --update`:

```
  principle definitions: 177/177
  generated statements: 1411/1411
  verified proofs: 654/1411
  variants: 78/103 stated, 72 verified
  model verdicts: 883 stated, 883 verified, in 102 models; 800 of them from arguments
  argument verdicts: 61 stated, 61 verified, in 50 arguments
  updated Lean certificates after successful audit
classicism: OK (pending proofs remain)
```

- `pmap.py validate`: all topics OK; `pmap.py selftest`: OK.
