# The twelve principles of 7 December 2026 in Lean

Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 7–8 December 2026, on branch
`cloud/cbc-t-lean`.

## Definitions

| record | `lean_def` | shallow definition |
| --- | --- | --- |
| `countable-boolean-completeness-t` | `Classicism.P.CountableBooleanCompletenessT.schemaIn` | `Principles/Instances.lean`: `CountableBooleanCompleteness σ Prop`, schematic in the counting type `σ` |
| `necessary-countable-boolean-completeness-t` | `Classicism.P.NecCountableBooleanCompletenessT.schemaIn` | `Principles/Instances.lean`: the instance boxed |
| `vanishing-actuality` | `Classicism.P.VanishingActuality.schemaIn` | `Principles/Lattice.lean`: `∃p. p ∧ (∀q. q → p ≤ q) ∧ □(◇p → p)` |
| `necessary-vanishing-actuality` | `Classicism.P.NecVanishingActuality.schemaIn` | `Principles/Lattice.lean`: boxed |
| `finite-rigidity-r` | `Classicism.P.FiniteRigidity.listSchemaIn` | `Principles/Rigidity.lean` (new): `∀F. Rigid F → FiniteRel F` |
| `finite-weak-rigidity-r` | `Classicism.P.FiniteWeakRigidity.listSchemaIn` | likewise, `WeaklyRigid` |
| `finite-inextensibility-r` | `Classicism.P.FiniteInextensibility.listSchemaIn` | likewise, `Inextensible` |
| `finite-weak-inextensibility-r` | `Classicism.P.FiniteWeakInextensibility.listSchemaIn` | likewise, `WeaklyInextensible` |
| `necessary-finite-*-r` (four) | `Classicism.P.NecFinite….listSchemaIn` | each instance boxed |

`FiniteRel X := ∃Z. FiniteCardinality Z ∧ Z X` is added to `Background/Arithmetic.lean`
(the Background's `finite-relations`). All twelve are quoted by `#classicism_schema`
(`Certified/Schemas.lean`), and `Principles/Rigidity.lean` is added to the audit lists
(`Certified/{Quoted,Derivations,Entailed}.lean`, `Strict/Transformed.lean`, `Tools/Audit.lean`)
and to `Principles.lean`.

## Tuple encoding for Finite

The finiteness principles are stated for properties `F : σ → t`, with `σ` a Ty-parameter,
and the map's `lean_def` is the **list form** of that statement (`listSchemaIn`), the
existing vectorization of `Tools/Schema.lean` along `σ ↦ σ̄`, one instance per finite list of
closed types, the empty list included. Vectorization turns `F : σ → t` into `F : σ̄ t`, each
quantifier over `σ` (in `𝟎`, `Suc`) into a block of quantifiers, and identity at `σ` into the
conjunction of identities, so `ū ≠ ȳ` is `¬⋀ᵢ uᵢ = yᵢ`, and `𝟎`, `Suc`, `FiniteCardinality`
come out at the tuple of types: a curried-relation generalisation of the cardinality
predicates, exactly the Background's opening display. It is defined, not written by hand,
so it cannot be mis-stated; at a one-element list it is the single-type statement. The
empty tuple gives the propositional instance (`𝟎_()`, `Suc_()` with `ū ≠ ȳ` read as `¬⊤`).
The tuple-code reading `Fin` of `internally-finite-rigid-power` was not used.

## Statement count

`pmap.py lean` regenerates 1385 `/-- \`id\`` headers (lean-check: 1337/1337 generated result
statements). Every header of the parent branch's `Statements.lean`
(`cloud/integrate-2026-12-07`, 1333) is generated again, except
`pure-maximalism-and-boolean-completeness-t-incompatible`, which commit 20ed979e renamed to
`pure-maximalism-and-countable-boolean-completeness-t-incompatible` (premise now CBC(t)); it
is generated under its new id. 53 headers are new.

## Model verdicts

`countable-boolean-completeness-t` replaces `countable-boolean-completeness-r` in `fails` of
`sequence-cover-of-periodic-integer-entrance` (`witnesses-and-even-coordinates`) and
`stone-terminal-roots` (`cantor-neighbourhood`), and is added to `fails` of
`iterated-ultrafilter-fronts-top` (`pure-reduct`), as instructed. The failure of
`countable-boolean-completeness-r` follows by the engine (CBC ⇒ CBC(t)).

## Lean status of the 54 records mentioning the new principles

Verified (30): the pre-existing `maximalist-distinctness-incompatible-with-necessary-boolean-completeness-t`,
and 29 new certificates in `Map.lean` (section *Countable Boolean Completeness at `t`,
Vanishing Actuality and Finite Rigidity*), with shallow records in
`Results/Records/{Infinity,Lattice,Comprehension}.lean`:

- `actuality-and-truths-are-nd-necessary-imply-vanishing-actuality`
- `boolean-completeness-t-implies-countable-boolean-completeness-t`
- `countable-boolean-completeness-implies-countable-boolean-completeness-t`
- `finite-inextensibility-implies-finite-rigidity`
- `finite-weak-inextensibility-implies-finite-inextensibility`
- `finite-weak-inextensibility-implies-finite-weak-rigidity`
- `finite-weak-rigidity-implies-finite-rigidity`
- `maximalist-distinctness-incompatible-with-necessary-boolean-completeness-t`
- `maximalist-distinctness-incompatible-with-necessary-vanishing-actuality`
- `necessary-actuality-and-necessary-truths-are-nd-necessary-imply-necessary-vanishing-actuality`
- `necessary-boolean-completeness-t-implies-necessary-countable-boolean-completeness-t`
- `necessary-countable-boolean-completeness-implies-necessary-countable-boolean-completeness-t`
- `necessary-countable-boolean-completeness-t-implies-countable-boolean-completeness-t`
- `necessary-finite-inextensibility-implies-necessary-finite-rigidity`
- `necessary-finite-inextensibility-r-implies-finite-inextensibility-r`
- `necessary-finite-rigidity-r-implies-finite-rigidity-r`
- `necessary-finite-weak-inextensibility-implies-necessary-finite-inextensibility`
- `necessary-finite-weak-inextensibility-implies-necessary-finite-weak-rigidity`
- `necessary-finite-weak-inextensibility-r-implies-finite-weak-inextensibility-r`
- `necessary-finite-weak-rigidity-implies-necessary-finite-rigidity`
- `necessary-finite-weak-rigidity-r-implies-finite-weak-rigidity-r`
- `necessary-tame-rigidity-and-necessary-finite-rigidity-imply-necessary-finite-weak-rigidity`
- `necessary-vanishing-actuality-implies-necessary-actuality`
- `necessary-vanishing-actuality-implies-necessary-truths-are-nd-necessary`
- `necessary-vanishing-actuality-implies-vanishing-actuality`
- `no-pure-contingency-and-countable-boolean-completeness-t-imply-necessary-countable-boolean-completeness-t`
- `no-pure-contingency-and-vanishing-actuality-imply-necessary-vanishing-actuality`
- `tame-rigidity-and-finite-rigidity-imply-finite-weak-rigidity`
- `vanishing-actuality-implies-actuality`
- `vanishing-actuality-implies-truths-are-nd-necessary`

The finiteness records are certified by their list entailments (`Proofs.foo.listEntails`,
generated by the audit); `tame-rigidity-and-finite-rigidity-imply-finite-weak-rigidity` comes
out as `TameRigidity.schema ∪ FiniteRigidity.listSchema ⟹ FiniteWeakRigidity.listSchema`.
The No Pure Contingency results for CBC(t) and Vanishing Actuality use
`npc_union_entails_box_pure`; the Maximalism result composes
`maximalist-distinctness-incompatible-with-necessary-actuality` with □VA ⇒ □Actuality.

Stated, proof pending (24):

- `barcan-and-axiom-of-infinity-e-incompatible-with-finite-weak-rigidity`
- `barcan-and-axiom-of-infinity-t-incompatible-with-finite-weak-rigidity`
- `finite-rigidity-implies-rigid-power`
- `finite-weak-rigidity-implies-tame-rigidity`
- `finite-weak-rigidity-implies-weakly-rigid-power`
- `inextensible-comprehension-and-axiom-of-infinity-e-incompatible-with-finite-inextensibility`
- `inextensible-comprehension-and-axiom-of-infinity-t-incompatible-with-finite-inextensibility`
- `maximalist-distinctness-incompatible-with-necessary-finite-rigidity-r`
- `necessary-barcan-and-axiom-of-infinity-e-incompatible-with-finite-rigidity`
- `necessary-barcan-and-axiom-of-infinity-t-incompatible-with-finite-rigidity`
- `necessary-finite-rigidity-implies-necessary-rigid-power`
- `necessary-finite-weak-rigidity-implies-necessary-tame-rigidity`
- `necessary-finite-weak-rigidity-implies-necessary-weakly-rigid-power`
- `no-pure-contingency-and-finite-inextensibility-imply-necessary-finite-inextensibility`
- `no-pure-contingency-and-finite-rigidity-imply-necessary-finite-rigidity`
- `no-pure-contingency-and-finite-weak-inextensibility-imply-necessary-finite-weak-inextensibility`
- `no-pure-contingency-and-finite-weak-rigidity-imply-necessary-finite-weak-rigidity`
- `pure-maximalism-and-countable-boolean-completeness-t-incompatible`
- `rigid-comprehension-and-axiom-of-infinity-e-incompatible-with-finite-rigidity`
- `rigid-comprehension-and-axiom-of-infinity-t-incompatible-with-finite-rigidity`
- `weak-rigid-comprehension-and-axiom-of-infinity-e-incompatible-with-finite-weak-rigidity`
- `weak-rigid-comprehension-and-axiom-of-infinity-t-incompatible-with-finite-weak-rigidity`
- `weakly-inextensible-comprehension-and-axiom-of-infinity-e-incompatible-with-finite-weak-inextensibility`
- `weakly-inextensible-comprehension-and-axiom-of-infinity-t-incompatible-with-finite-weak-inextensibility`

Why skipped:

- **No Pure Contingency for the four finiteness principles**: `npc_union_entails_box_pure`
  needs `ClosedTypes` of the schema, and there is no lemma yet that vectorization preserves
  closed types (`P.X.listSchema_closedTypes`); proving it is an induction over `Term.vec`,
  infrastructure rather than a wrapper.
- **The twelve incompatibilities with the Axioms of Infinity**: no 3-premise incompatibility
  is certified anywhere in the map; it needs glue from a fixed-type instance (at `e` or `t`)
  to the list schema, and those with BF/□BF also need the argument that the universal
  property is (weakly) rigid there.
- **Finite (Weak) Rigidity ⇒ Tame Rigidity / (Weakly) Rigid Power** and their necessitations:
  need the Background lemma `internally-finite-rigid-power` (a weakly rigid finite relation
  equals its rigid representative), substantial new mathematics in Lean.
- **Maximalism against □Finite Rigidity** and **pure Maximalism against CBC(t)**: need the
  permutation-model arguments of the write-ups (the parent's BC(t) version was also only
  stated).

## Build and check

- Toolchain `leanprover/lean4:v4.33.1`, Mathlib from `lake exe cache get`.
- Builds were incremental: quoting layer 2m08s; `Classicism.Statements` 4m29s; records
  through the audits 8m48s; `Classicism.Map` 28m47s; the rest of the library 8m49s
  (`lake build`: "Build completed successfully (2448 jobs)"). Peak memory observed during the
  final full build: 6.4 GB used (sampled every 10 s).
- No `sorry`, no new axioms; lean-check admits only `propext`, `Classical.choice`,
  `Quot.sound`.
- `python3 scripts/pmap.py lean-check classicism --update`:

```
  principle definitions: 165/165
  generated statements: 1337/1337
  verified proofs: 619/1337
  variants: 68/96 stated, 63 verified
  model verdicts: 883 stated, 883 verified, in 102 models; 800 of them from arguments
  argument verdicts: 61 stated, 61 verified, in 50 arguments
  updated Lean certificates after successful audit
classicism: OK (pending proofs remain)
```

- `pmap.py validate`: all topics OK; `pmap.py selftest`: OK.
