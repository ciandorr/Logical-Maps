# Strong Possibility through the parameter-free term: Lean report

Formalization by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 4 December 2026, of
`writeups/parameter-free-separation.md` and of the consistency half of
`writeups/strong-possibility-signature-r-inconsistent.md`. The two Map exports
`Classicism.Map.strong_possibility_signature_r_inconsistent` and
`Classicism.Map.strong_possibility_r_inconsistent` now go through this development, with
the same statements, and use exactly `propext`, `Classical.choice`, `Quot.sound`.

## Files added

All in `Classicism/StrongPossibility/`.

| File | Contents |
| --- | --- |
| `ParameterFree.lean` | Shallow (object-level) part, for an arbitrary `Q : (t → t) → t`: `russell`, `diagonal`, `guarded` (`Ψ_J`), `russell_witness` (RM), `reflect_guarded`, `guarded_excludes`, `excludes_guard` (the Guard Lemma), the guard `permanent` (`K`) with `reflect_permanent`, and `permanent_returns`; all quoted and derived in C⁻ by `#classicism_derive`. |
| `ParameterFreeTerm.lean` | The deep pure term: `aw`, `noReturn`, `source`, `atSource`, `single`, `paired`, `recorder` (`Rec`), `flag`, `code`, `body`, and `op` (= `Q`), each polymorphic in the context; `op_ofPure`. |
| `ParameterFreeReading.lean` | Semantic reading of every formula in an arbitrary intensional action model (`SAW`, `SNR`, `SSource`, `SAtSource`, `SSingle`, `SPaired`, `SRec`, `SFlag`, `SCode`, `SBody`) with `holds_*`/`at_*` lemmas, `at_op` and `holds_app_op` (`QG` holds iff `SBody` of the value of `G`). |
| `ParameterFreeLayer.lean` | Old propositions obtained from formulas (`negAt`, `diaAt`, `botAt`, `topAt`); (N2) `aw_decides`; the Source Lemma at the level of lower parts (`oSrc_iff`); propositions in a two-layer model (`layer`, `mkUp`, `rows`, `lowerPart`, `at_up`, `at_cross`, `at_down`); lower transfer (`mem_lower`, `holds_lower`, `snr_lower`); the Source Lemma at an upper world (`source_iff`, `source_exists`, `atSource_iff`); no-return of an isolated upper world (`snr_upper`). |
| `ParameterFreeRecorders.lean` | The model `O⟨q⟩`: recorders `RecW`, the upper preorder `Up`, the projection `proj`, `recorded`; the Kinds, Code, No Fake Flags and Reading Lemmas. |
| `ParameterFreeSeparation.lean` | The world put beneath (`beneath`, `beneath_snr`), `predecessors` (a countermodel to `G(QR_Q)` gives one to `QG = QR_Q`), and `canonical_separation` (the necessitated separation property on the canonical family). |
| `ParameterFreeLicences.lean` | The Descriptive Sum Lemma (`guard_of_descriptors`), the licences for `K` (`permanent_licence`) and `Ψ_K` (`guarded_permanent_licence`, via `copies_fail_permanent`), the reduction to finite signatures (`pure_licence_of_finite`), and the final theorems `inconsistent_in_closed_signature`, `inconsistent_in_admitted_signature`, `pure_inconsistent`. |

Changed: `Classicism/Results/Research/StrongPossibilityMap.lean` (imports the new
development and calls `ParamFreeSP.*` instead of `UnarySP.*`), `Classicism.lean` (now imports
`Classicism.StrongPossibility.UnaryInconsistent` directly, so that the unary files are still
built as part of the library although the exports no longer use them) and
`scripts/StrongPossibility.lean` (the dependency trace). No YAML record, `Statements.lean`,
write-up or `build/` file was changed.

The new development imports nothing from the unary files (`Unary*.lean`, `Permanent*.lean`,
`DoubleCover.lean`). The pieces of them that do not depend on the term (the guard `K`, its
reflection, `reflect_identity_implication`, the descriptor-root argument, `representatives_*`,
the two `K` licences, `pure_licence_of_finite`) are restated in the new files, retyped for a
tester of type `t → t` where needed; the trace script checks that neither export reaches a
declaration in a unary module. It does use `Layers.lean`, `LayerValidity.lean`,
`LowerTransfer.lean` and `FiniteMaxSupport.lean` unchanged.

## How the write-up maps to Lean

Namespaces: `SP` = `Classicism.Meta.StrongPossibility.ParamFree`, `M` = `Classicism.Meta.ParamFreeSP`,
`P` = `Classicism.Proofs.ParamFreeSP`.

| Write-up | Lean |
| --- | --- |
| `Q`, `NoReturn`, `AW`, `Source`, `AtSource`, `Single`, `Paired`, `Rec`, `Flag`, `Code` | `SP.op`, `SP.noReturn`, `SP.aw`, `SP.source`, `SP.atSource`, `SP.single`, `SP.paired`, `SP.recorder`, `SP.flag`, `SP.code` |
| their truth conditions | `SP.SNR`, `SP.SAW`, `SP.SSource`, … with `SP.holds_noReturn`, `SP.holds_source`, … , `SP.holds_app_op` |
| (N1), (N3) | the two conjuncts of `SP.NRWit` |
| (N2) | `SP.aw_decides` |
| $\mathfrak O\langle\mathbf q\rangle$ is a model of Classicism | `SP.isModel_layer` (an instance of `Layers.isModel`); the variable-existence axioms by `Layers.holdsAx_varExistence` |
| the root and the world beneath are no-return worlds | `SP.snr_upper` (used for both), `SP.beneath_snr` |
| Source Lemma | `SP.oSrc_iff`, `SP.source_iff`, `SP.atSource_iff`, `SP.atSource_rec` |
| Kinds Lemma | `SP.kinds_single`, `SP.kinds_paired` (recorders), `SP.root_not_rec`, `SP.flag_genuine` (root) |
| Code Lemma | `SP.code_genuine` |
| No Fake Flags Lemma | `SP.fake_flag_old` (no new world is an `a`-world), `SP.fake_flag_code` (`p` agrees with `q` at every `a`-world), `SP.fake_flag_transport` |
| Reading Lemma | `SP.reading` |
| proof of (S) | `SP.predecessors`; in the form used later, `SP.canonical_separation` and `M.separation` |
| (RM) | `SP.self` (semantic), `P.russell_witness` (object level) |
| Guard Lemma | `P.excludes_guard`; for `K`, `P.permanent_returns` and `M.inconsistent_of_permanent_licences` |
| Descriptive Sum Lemma | `M.guard_of_descriptors` |
| `K` true with one copy of each name | `M.permanent_licence` |
| `K` false with two copies of a name | `M.copies_fail_permanent`, `M.guarded_permanent_licence` |
| reduction to finite signatures | `M.pure_licence_of_finite` |
| Strong Possibility (signature Σ) ⇒ ⊥; pure case | `M.inconsistent_in_admitted_signature`, `M.pure_inconsistent` |

## Points where the formalization differs from the paper proof

No gap or error was found in the paper proof. Every lemma was formalized as stated, with the
following differences of formulation.

1. **Action models instead of preorder models.** The completeness step
   (`Canonical.box_of_countermodels`) hands the construction an arbitrary intensional action
   model, a category rather than a preorder. The construction is carried out over the arrows
   out of the base: an "old world possible from `w`" is an arrow `s : w ⟶ z`, and a recorder
   (`RecW`) is indexed by such an arrow whose target is a no-return world. The recorder
   category `Up` and the one-object category put beneath are preorders, so all new worlds are
   thin; only the old layer may have parallel arrows. No step of the paper needed more than
   this. Being a no-return world is a property of an object (`SNR O z`), since `NoReturn` is
   a closed pure sentence.
2. **Recorders as a dependent family.** "One recorder if `q` is true at `z`, two if false" is
   `RecW` with a Boolean `partner` and the side condition `partner = true → ¬ q`. The arrow
   between partners projects to an identity via `eqToHom`.
3. **Propositions used implicitly by the paper.** The proof of (N2) uses the negation of an
   old proposition, and the "if" half of the Source Lemma uses `◇y`. Both are propositions
   because the old model is a model (`negAt`, `diaAt`, by the model condition applied to
   `¬v` and `◇v` at an arrow from the base). The genuine flag's lower part is `⊤` and the
   singleton of a new world has lower part `⊥` (`topAt`, `botAt`), obtained the same way.
4. **Propositions at new worlds.** A proposition at an upper world is a pair: an arbitrary set
   of upper rows and an old proposition at the projection (its lower part). The write-up's
   "set of new worlds" and "proposition false at `t` and true elsewhere" are `mkUp S m` for
   the obvious `S`, with `m = ⊥` or `⊤`. The singleton witness for `NoReturn` at an isolated
   upper world `v` is taken to be the set of upper rows whose target sees `v` (equal to
   `{v}` there), which avoids equality of dependent pairs.
5. **The Source Lemma is stated for any "old-at" proposition** (`OldAt`: false at every
   upper arrow, true at every lower arrow out of the recorder), not only for the transport of
   the genuine flag. This is the form the No Fake Flags Lemma needs ("for everything said at
   `ρ`, the flag might as well be the genuine one"), and `oldAt_of_flag` shows that the
   transport of any old, persistent flag to a recorder above an `a`-world is old-at.
6. **Separation in canonical form.** The Strong Possibility argument uses (S) in the form "if
   `QG = QR_Q` holds at every point of the canonical family then so does `□G(QR_Q)`"
   (`canonical_separation`), obtained from `predecessors` by the existing
   `Canonical.box_of_countermodels`. This is (S□) for Classicism in every countable signature
   at once; the descriptive coalesced sums are built over the canonical family, as before.
7. **The Guard Lemma** is proved as in the unary development (each instance of `Ψ_J` is an
   implication between identities and reflects from a `◇≠`-visit), not with the explicit
   guard `J ∧ ¬F(QR_Q)` of the write-up. Both are short; the formal one is derived in C⁻.
8. **`Ψ_J` quantifies over testers only**, `∀F. QF = QR_Q → □(J → F(QR_Q))`, as in the
   write-up; the descriptor root therefore has one parameter (the tester) where the unary one
   had two.

## Build

Machine: 4 CPUs, 15 GiB RAM, no swap. Lean 4.33.1, Mathlib `v4.33.1` from the cache.

- Full library: `lake build Classicism` succeeded (2441 jobs) in 36 min 30 s wall clock
  (73 min user), after the 1040 modules imported by the unary files had already been built
  in this session (2 min 45 s), so almost all of the library was compiled in this run.
  Lake's default parallelism (4 jobs) was used. Peak system memory in use, sampled every
  5 s, was 13.8 GiB of 15.7 GiB (the sampler missed the first few minutes); there was no
  out-of-memory failure. The build log has no warnings from the new files.
- Single files (`lake env lean`, dependencies built): `ParameterFreeReading` 3 s,
  `ParameterFreeLayer`, `ParameterFreeRecorders` and `ParameterFreeSeparation` a few seconds
  each, `ParameterFreeLicences` 12 s (most of it the kernel checking conversions that unfold
  the quoted guard law with `Q` substituted).
- `lake env lean scripts/StrongPossibility.lean` (13.8 s) reports for both exports:
  "uses the parameter-free separation property and both pure permanence licences, and
  nothing from the unary proof", and
  `depends on axioms: [propext, Classical.choice, Quot.sound]`.

## `pmap.py lean-check classicism`

`python3 scripts/pmap.py lean-check classicism` exited 0 with the verdict
`classicism: OK (pending proofs remain)`:

- principle definitions 148/153; generated statements 774/1152; verified proofs 607/1152;
  variants 67/95 stated, 62 verified; model verdicts 727 stated, 727 verified; argument
  verdicts 61 stated, 61 verified.
- `strong-possibility-r-inconsistent` and `strong-possibility-signature-r-inconsistent`:
  **verified**.
- The remaining lines are 378 `definition missing` and 167 `stated / proof pending`
  entries for other records (models and results not yet formalized). They were not caused by
  this change: no statement or record was touched. lean-check found no failure, `sorry`, or
  disallowed axiom.
- lean-check regenerated `lean/map/index.json`. The only change is the line ranges of the two
  proofs in `StrongPossibilityMap.lean`, which moved because of the longer module docstring.
  That file is committed with this work.
