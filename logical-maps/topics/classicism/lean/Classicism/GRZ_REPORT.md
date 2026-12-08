# Grz, Irrecoverability and Everything Entails Its ND-Necessity in Lean

Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 8 December 2026, on branch
`cloud/grz-lean` (parent `c0ae66df`, which added the records; conventions as in
`NEW_PRINCIPLES_REPORT.md`).

## Definitions

| record | `lean_def` | shallow definition |
| --- | --- | --- |
| `grz` | `Classicism.P.Grz.schemaIn` | `Principles/Coarse.lean`: `∀p. p → ◇(p ∧ □(¬p → □¬p))` |
| `necessary-grz` | `Classicism.P.NecGrz.schemaIn` | `Principles/Coarse.lean`: `□ Grz` |
| `irrecoverability` | `Classicism.P.Irrecoverability.schemaIn` | `Principles/Coarse.lean`: `∀p. p → ◇(p ∧ ∀q. q → □(¬p → □(p → ◇q)))` |
| `necessary-irrecoverability` | `Classicism.P.NecIrrecoverability.schemaIn` | `Principles/Coarse.lean`: `□ Irrecoverability` |
| `everything-entails-its-nd-necessity` | `Classicism.P.EverythingEntailsItsNDNecessity.schemaIn` | `Principles/Schematic.lean`: `∀p. □(p → BoxNe p)`, with `BoxNe` the `□_≠` of `TruthsAreNDNecessary` |

The forms, beside the official definitions, with `to_`/`of_` theorems and `Map` certificates
(`map_form`), as for `modal-b` and `truths-are-nd-necessary`:

| variant | `lean.ref` | `lean.equivalence_ref` | status |
| --- | --- | --- | --- |
| `grz#standard` | `Classicism.P.GrzStandard.schemaIn` | `Classicism.Map.grz.standard` | verified |
| `grz#self-recurrence` | `Classicism.P.GrzSelfRecurrence.schemaIn` | `Classicism.Map.grz.self_recurrence` | verified |
| `irrecoverability#neighbourhood` | `Classicism.P.IrrecoverabilityNeighbourhood.schemaIn` | `Classicism.Map.irrecoverability.neighbourhood` | verified |

The equivalences use only `T` and `4`, as the records' prose says. The self-recurrence
direction back to Grz is proved in the stronger form
`GrzSelfRecurrence.box_instance : □(p → ◇(p ∧ □(¬p → □¬p)))`, the necessity *de re* the
`grz` notes mention; it also serves `barcan-t-and-grz-imply-necessary-grz`.

All eight shallow principles are quoted by `#classicism_schema` (`Certified/Schemas.lean`);
no new files, so the audit lists are unchanged.

## Statement count

`pmap.py lean` now generates 1408 distinct `/-- \`id\`` headers. Every one of the parent's 1385
(`d0c25fd9`) is generated again, and 23 are new: the 15 results, 2 for the three variant
equivalences (`grz`, variants `standard` and `self-recurrence`; `irrecoverability`, variant
`neighbourhood`), and 6 for `full-folded-involution` and its generated variants, which `pmap.py lean` had skipped while Grz had no `lean_def`.
lean-check: 1358/1358 generated result statements (parent 1337).

## Lean status of the records

Verified (14), shallow proofs in `Results/Records/Necessity.lean` (section *Grz,
Irrecoverability and Everything Entails Its ND-Necessity*), `Map` wrappers at the end of
`Map.lean`:

- `everything-entails-its-nd-necessity-implies-truths-are-nd-necessary` (T)
- `necessary-truths-are-nd-necessary-implies-everything-entails-its-nd-necessity` (necessitated instance and K)
- `barcan-t-and-everything-entails-its-nd-necessity-imply-necessary-truths-are-nd-necessary` (BF at `λp. p → □_≠p`)
- `grz-implies-irrecoverability`
- `necessary-grz-implies-grz`, `necessary-irrecoverability-implies-irrecoverability` (T)
- `necessary-grz-implies-necessary-irrecoverability`
- `grz-implies-everything-entails-its-nd-necessity` (self-recurrence form at `p ∧ ¬□_≠p`)
- `everything-entails-its-nd-necessity-and-irrecoverability-imply-grz`
- `barcan-t-and-grz-imply-necessary-grz` (BF with `box_instance`)
- `necessary-grz-implies-necessary-truths-are-nd-necessary`
- `necessary-truths-are-nd-necessary-and-necessary-irrecoverability-imply-necessary-grz` (4, then the unboxed records necessitated)
- `no-pure-contingency-and-grz-imply-necessary-grz`, `no-pure-contingency-and-irrecoverability-imply-necessary-irrecoverability` (`npc_union_entails_box_pure`)

Stated, proof pending (1):

- `maximalist-distinctness-incompatible-with-necessary-irrecoverability`. The pattern
  (`maximalist_box_inconsistent_of_model`, `Results/Other/Witnesses.lean`) needs a Lean model
  of C in which Irrecoverability fails. The record's model, `full-omega-chain-new-individuals`,
  has no Lean block; no existing Lean model is known to refute Irrecoverability through
  certified results (one would need a model of □Truths are ND-necessary refuting Grz).

## Model verdicts

No new model verdicts are certified. `full-folded-involution` now has generated statements
(certificate `lean: stated`, written by lean-check) but no `lean:` block. The Grz and
Irrecoverability verdicts of the new arguments (in `finite-support-truncated-shifts`,
`full-omega-chain-new-individuals`, `full-two-object-chain`,
`full-two-object-chain-new-individual`, `full-idempotent-monoid`, `full-three-object-fork`,
`full-folded-involution`) need semantic proofs, as for `Monoids.Truncs.dpc`: unfolding
`P.Grz.quoted` by `holds_forall`, `holds_imp`, `holds_dia`, `holds_box` and the variable clauses,
and a case split on the propositions of the model. For `full-idempotent-monoid`, the closest
case, that is a new lemma of perhaps 100 lines about `MSet.model Idem`. For
`full-folded-involution` the model must first be built: a two-object category
(`W₀ → W₁`, with an involution at `W₁` fixing the arrow), its full model and `IsModel`
proof, and proofs of the conditions under `meets`, before Grz (holds) and
□Truths are ND-necessary (fails) can be proved. Neither was a wrapper over existing
machinery, so both are left for later.

## Build and check

- Toolchain `leanprover/lean4:v4.33.1`, Mathlib from `lake exe cache get`.
- `lake build Classicism.Map` from a fresh checkout (Mathlib cached, nothing of `Classicism`
  built): 1790 s (about 30 min; `Certified.Derivations` 297 s, `Certified.Entailed` 249 s).
  `pmap.py lean-check classicism --update` then built the rest of the library and audited:
  594 s. Peak memory used on the machine, sampled every 10 s: 12.7 GB.
- No `sorry`, no new axioms; lean-check admits only `propext`, `Classical.choice`,
  `Quot.sound`.
- `python3 scripts/pmap.py lean-check classicism --update`:

```
  principle definitions: 170/170
  generated statements: 1358/1358
  verified proofs: 633/1358
  variants: 71/99 stated, 66 verified
  model verdicts: 883 stated, 883 verified, in 102 models; 800 of them from arguments
  argument verdicts: 61 stated, 61 verified, in 50 arguments
  updated Lean certificates after successful audit
classicism: OK (pending proofs remain)
```

- `pmap.py validate`: all topics OK; `pmap.py selftest`: OK; `scripts/check_public.py`: PASS.
