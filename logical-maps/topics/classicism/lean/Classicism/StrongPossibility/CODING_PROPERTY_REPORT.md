# Strong Possibility through the coding property: Lean report

Formalization by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 6 December 2026, of the
redesigned `writeups/parameter-free-separation.md` (the closed pure term `C : t → t → t` with
the coding property) and of the argument on `background/russell-myhill.md` that the coding
property of `C` gives the separation property of `Q := λF. ∃pq. C(p,q) ∧ ◇(q ∧ ¬Fp)`. The two
Map exports `Classicism.Map.strong_possibility_signature_r_inconsistent` and
`Classicism.Map.strong_possibility_r_inconsistent` now go through this development, with the
same statements, and use exactly `propext`, `Classical.choice`, `Quot.sound`.

## Files added

All in `Classicism/StrongPossibility/`.

| File | Contents |
| --- | --- |
| `CodingTerm.lean` | The deep pure formulas `anchor`, `seen`, `old`, `recorder`, `whenNext`, `fits`, `code` (the body of `C`), the closed terms `codeTerm` (`C`) and `op` (`Q`), `someCode` (`∃pq. C(p,q)`), `phi` (`Φ`) and `psi` (`Ψ`). `AW` and `NoReturn` are reused from `ParameterFreeTerm.lean`. |
| `CodingReading.lean` | Their semantic readings in an arbitrary intensional action model (`SAnchor`, `SSeen`, `SOld`, `SRecorder`, `SWhenNext`, `SFits`, `SCode`, `SBody`) with `holds_*`/`at_*` lemmas, `holds_app_op`, `holds_phi`, `holds_psi`. |
| `CodingModel.lean` | The model `O⟨A⟩` (`RecW`, `Up`, `proj`, `coded`) and its lemmas: Kinds, WhenNext, Old Worlds, Code, and `(Φ)`, `(Ψ)` at the root (`phi_root`, `psi_root`). |
| `CodingProperty.lean` | The Theorem at the level of models (`coding_model`) and as the coding property (`coding_property`); the Background argument from coding to separation (`separation_of_coding`), `predecessors` and `canonical_separation`. |
| `CodingLicences.lean` | `ParameterFreeLicences.lean` with the earlier term replaced by `Coding.op` and its separation property: Descriptive Sum Lemma, the two licences, the reduction to finite signatures, and `inconsistent_in_closed_signature`, `inconsistent_in_admitted_signature`, `pure_inconsistent` (namespace `Classicism.Meta.CodingSP`). |

Changed: `Classicism/Results/Research/StrongPossibilityMap.lean` (imports `CodingLicences`
and calls `CodingSP.*` instead of `ParamFreeSP.*`; module docstring), `Classicism.lean` (now
imports `Classicism.StrongPossibility.ParameterFreeLicences` directly, so the earlier
parameter-free files are still built as part of the library although the exports no longer
use them; the unary files were already imported this way), and `scripts/StrongPossibility.lean`
(the dependency trace). No YAML record, `Statements.lean`, write-up or `build/` file was
changed. The earlier parameter-free files and the unary files are unchanged and still build.

Reused unchanged: `Layers.lean`, `LayerValidity.lean`, `LowerTransfer.lean`,
`FiniteMaxSupport.lean`; from the earlier parameter-free development, `ParameterFree.lean` (the
shallow guard lemma, which does not mention any particular `Q`), `ParameterFreeTerm.lean`
(only `aw`, `noReturn` and the type abbreviations), `ParameterFreeReading.lean` (`At`, `pr`,
`mp`, `SAW`, `SNR` and the connective lemmas) and `ParameterFreeLayer.lean` (old
propositions, (N2), `layer`, `mkUp`/`lowerPart`, lower transfer, `OldAt`, `dia_cross`,
`snr_upper`). The exports reach nothing from `ParameterFreeRecorders.lean`,
`ParameterFreeSeparation.lean` or `ParameterFreeLicences.lean`, nor the old term's
declarations (`ParamFree.op`, `body`, `flag`, `code`, `source`, `recorder`, `SBody`,
`holds_app_op`, `canonical_separation`); the trace script checks this.

## How the write-up maps to Lean

Namespaces: `Co` = `Classicism.Meta.StrongPossibility.Coding`, `PF` =
`Classicism.Meta.StrongPossibility.ParamFree`, `L` = `Classicism.Meta.StrongPossibility.Layers`,
`CS` = `Classicism.Meta.CodingSP`, `Pr` = `Classicism.Proofs.ParamFreeSP`.

| Write-up | Lean |
| --- | --- |
| `AW`, `NoReturn` | `PF.aw`, `PF.noReturn`; readings `PF.SAW`, `PF.SNR` |
| `Anchor(q)` | `Co.anchor`; reading `Co.SAnchor`, `Co.holds_anchor` |
| `Seen(q)` | `Co.seen`; `Co.SSeen`, `Co.holds_seen` |
| `Old(q)` | `Co.old`; `Co.SOld`, `Co.holds_old` |
| `Recorder(q)` | `Co.recorder`; `Co.SRecorder`, `Co.holds_recorder` |
| `WhenNext(q,p)` | `Co.whenNext`; `Co.SWhenNext`, `Co.holds_whenNext` |
| `Fits(p,q)` | `Co.fits`; `Co.SFits`, `Co.holds_fits` |
| `C` | `Co.codeTerm` (closed term), `Co.code` (its body with arguments substituted); `Co.SCode`, `Co.holds_code`; `∃pq.C(p,q)` is `Co.someCode` |
| `Q` (Background page) | `Co.op`, `Co.body`; `Co.SBody`, `Co.holds_app_op`; `R_Q`, `QR_Q` are `Co.rho`, `Co.diag` |
| `(Φ)`, `(Ψ)` | `Co.phi`, `Co.psi`; `Co.holds_phi`, `Co.holds_psi` |
| lower extension, (L1)–(L4) | `L.Site`, `L.model` (instantiated as `PF.layer`): lower sites keep exactly the old continuations, an arrow from a new world `v` to an old `x` is an old arrow from `proj v` to `x`, and a new world's entities are those of its source |
| Lower Extension Lemma | model: `L.isModel` (via `PF.isModel_layer`), with `L.holdsAx_varExistence`; (a): `L.old_sem`, `PF.mem_lower`, `PF.holds_lower`, `Co.lowerA`, `Co.semA_cross`; (b): built into the domains (`L.relation`: a proposition at a new world is a set of new rows paired with an old proposition, `PF.mkUp`, `PF.lowerPart`, `PF.map_up_lowerPart`) |
| (P1)–(P3) | `PF.mkUp S m` for any set `S` of new rows; `Co.onlyAt` (singletons of new worlds); `Co.genuine` (`o`) |
| (N1), (N3) | the two conjuncts of `PF.NRWit` |
| (N2) | `PF.aw_decides` |
| `O⟨A⟩` | `Co.RecW` (recorders), `Co.Up` (root, `anc b` for the anchors, `recd r`), `Co.proj` (sources), `Co.coded`; the root is a no-return world: `Co.snr_root` |
| Kinds Lemma | `Co.kinds_recorder`, `Co.kinds_anchor`, `Co.root_not_recorder`, `Co.root_not_anchor`, `Co.old_not_recorder`; from the root, `Recorder(o)` holds only at recorders: `Co.recorder_cases` |
| WhenNext Lemma | `Co.whenNext_iff` (at a recorder, for any proposition there), `Co.whenNext_rec` (for the transport of a proposition at the root), `Co.boxRec_iff` |
| Old Worlds Lemma | `Co.seen_genuine`, `Co.seen_no_new` (with `Co.anchor_sees_no_new`), `Co.old_genuine`, `Co.old_eq_genuine` |
| Code Lemma | `Co.fits_iff`; with the Old Worlds Lemma, `Co.code_iff` |
| Theorem | at the root: `Co.phi_root`, `Co.psi_root`; for models: `Co.coding_model`; the coding property: `Co.coding_property` (with `Co.noReturn_of_someCode`) |
| coding ⇒ separation | `Co.separation_of_coding` (with `Co.self` for (RM)), `Co.predecessors`; in the form used later, `Co.canonical_separation` and `CS.separation` |
| Strong Possibility | `CS.guard_of_descriptors`, `CS.permanent_licence`, `CS.guarded_permanent_licence`, `CS.pure_licence_of_finite`, `CS.inconsistent_in_admitted_signature`, `CS.pure_inconsistent`; the Guard Lemma `Pr.excludes_guard`, `Pr.permanent_returns` |

## Points where the formalization differs from the paper proof

No gap or error was found in the paper proof. Every lemma was formalized as stated, with the
following differences of formulation.

1. **Action models instead of modal models.** The completeness theorem available in the
   library (`Canonical.box_of_countermodels`, `canonicalFamily_complete`) hands the
   construction an arbitrary intensional action model, a category rather than a preorder.
   As in the previous formalization, the construction is carried out over the arrows out of
   the base: an "old world above `w`" is an arrow `s : w ⟶ z`, `[[A]]` is the set of arrows at
   which the value `q` of `A` at `w` is true, and there is one recorder per such arrow
   (`RecW`). The new worlds form a preorder (`Up`), so they are thin; only the old layer may
   have parallel arrows. Being a no-return world is a property of an object (`SNR O z`). No
   step of the paper needed more than this.
2. **The anchors are `anc true` and `anc false`.** The constructor could not be called
   `anchor`, which names the formula.
3. **`C` substituted.** In `Q`, `(Φ)` and `(Ψ)`, `C(p,q)` is written as the body `code p q`
   with the arguments substituted (the β-reduct of `codeTerm` applied to `p` and `q`). The
   closed term itself is `codeTerm := λp q. code p q`.
4. **Propositions at new worlds.** A proposition at a new world is a pair of a set of new
   rows and an old proposition at its source. "The proposition true everywhere except at
   `x`" (Old Worlds Lemma) is `mkUp {t | t.1 ≠ x} ⊤`; the singleton `{v}` of a new world is
   `onlyAt v` (`mkUp {t | t.1 = v} ⊥`); the proposition with old part `n_z` used in the
   WhenNext Lemma is `mkUp ∅ N`. The `⊤`, `⊥` and negations of old propositions are obtained
   from the model condition of the old model (`PF.topAt`, `PF.botAt`, `PF.negAt`).
5. **The Old Worlds Lemma** is proved through a slightly more general fact,
   `anchor_sees_no_new`: at any new world `V` above the root, if `Anchor(a)` holds (for the
   transport of an arbitrary proposition `a` at the root), then `V` sees no new `a`-world.
   The case analysis is the paper's (the root is never an anchor; a recorder sees only
   itself; of the two anchors, if the other one is an `a`-world then `AW(¬a)` holds), done
   once for all `a`-worlds rather than for one `x` at a time. Two general facts used in it
   and in the Kinds Lemma are isolated: `anchor_back` (from the third conjunct of `Anchor`
   applied to `{v}`: every old world in sight is an `a`-world and every non-`a` new world in
   sight sees `v`) and `aw_of_back` (a non-`a` world whose only non-`a` world in sight is
   itself satisfies `AW(¬a)`).
6. **The Code Lemma's witness.** For the converse direction the paper applies the second
   clause of `Fits` to `p' := 𝐀`, the value of `A` at the root. The Lean uses `qhat q`
   (`mkUp ∅ q`: `q` on the old worlds, false at the new ones), which has the same old part;
   only the old part matters.
7. **The coding property's hypotheses.** `coding_property` is stated for countable
   signatures whose constants have closed types (`Sig.Closed`) and for `B` without type
   variables (`B.closedTypes`), because that is the form of the completeness theorem in the
   library (`canonicalFamily_complete`). The paper reduces to countable signatures in the
   same way. `⊢` is derivability in Classicism (`Meta.C.Theorem`). The Strong Possibility
   argument does not go through `coding_property`: it uses the model form `coding_model`
   inside `Canonical.box_of_countermodels` (this is (S□) for every countable signature at
   once, as before), and `pure_licence_of_finite` reduces arbitrary closed-type signatures
   to finite ones.
8. **Coding ⇒ separation is proved semantically.** The Background page's argument
   ("`(Φ)` entails `QG` by existential generalization on `QR_Q`; `(Ψ)` and `QR_Q` give
   `◇¬R_Q(QR_Q)`, contradicting (RM)") is formalized as `separation_of_coding`: at any arrow
   of any model, `(Φ)` for `A := QR_Q`, `B := ¬G(QR_Q)` gives `QG`, and `(Ψ)` for
   `A := QR_Q` gives `¬QR_Q`, the latter using (RM) at every world of the flag (`Co.self`,
   from the C⁻ derivation `Diagonal.russell_self`). It is applied at the root of `O⟨QR_Q⟩`
   built over a countermodel to `G(QR_Q)`; there `□(QR_Q → NoReturn)` holds because `C`
   contains `NoReturn` (the hypothesis `⊢ □(QR_Q → ∃pq.C(p,q))` is not needed as a
   derivation; it holds semantically at every world, `predecessors`).
9. **No world beneath.** As in the new design, nothing is put beneath the starting model;
   the previous development's `beneath` is not used.

## Build

Machine: 4 CPUs, 15 GiB RAM, no swap. Lean 4.33.1, Mathlib `v4.33.1` from the cache.

- Full library: `lake build Classicism` succeeded (2446 jobs) in 38 min 34 s wall clock
  (77 min user), with Lake's default parallelism (4 jobs). Before it, only the ~1000
  modules imported by the earlier parameter-free files and the new files had been built in
  this session, so most of the library was compiled in this run. Peak system memory in use,
  sampled every 5 s, was 14.0 GiB of 15.7 GiB; there was no out-of-memory failure. The
  build log has no warnings or errors from the new files.
- Single files (`lake env lean`, dependencies built): `CodingTerm` about 1 s,
  `CodingReading` 2 s, `CodingModel` and `CodingProperty` well under a minute each,
  `CodingLicences` 9 s.
- `lake env lean scripts/StrongPossibility.lean` (15.6 s) reports for both exports:
  "uses the separation property of Q derived from the coding property of C and both pure
  permanence licences, and nothing from the earlier parameter-free term or the unary
  proof", and `depends on axioms: [propext, Classical.choice, Quot.sound]`. The script
  requires each export to reach `Coding.canonical_separation`, `predecessors`,
  `separation_of_coding`, `coding_model`, `phi_root`, `psi_root`, `code_iff`, `fits_iff`,
  `old_genuine`, `old_eq_genuine`, `seen_no_new`, `whenNext_iff`, the four Kinds lemmas,
  `ParamFree.aw_decides`, `Layers.isModel`, the Descriptive Sum Lemma and both licences;
  and fails if either reaches a declaration of `ParameterFreeRecorders`,
  `ParameterFreeSeparation` or `ParameterFreeLicences`, the old term's declarations, or the
  unary modules. No `sorry` occurs in the new files.

## `pmap.py lean-check classicism`

`python3 scripts/pmap.py lean-check classicism` exited 0 with the verdict
`classicism: OK (pending proofs remain)`:

- principle definitions 148/153; generated statements 774/1152; verified proofs 607/1152;
  variants 67/95 stated, 62 verified; model verdicts 727 stated, 727 verified; argument
  verdicts 61 stated, 61 verified. These are the same counts as after the previous
  parameter-free formalization.
- `strong-possibility-r-inconsistent` and `strong-possibility-signature-r-inconsistent`:
  **verified**.
- The remaining lines are 378 `definition missing` and 167 `stated / proof pending`
  entries for other records (models and results not yet formalized). They are
  pre-existing and were not caused by this change: no statement or record was touched.
  lean-check found no failure, `sorry`, or disallowed axiom.
- lean-check regenerated `lean/map/index.json`. The only change is the line ranges of the two
  proofs in `StrongPossibilityMap.lean`, which moved by one line because of the longer
  module docstring. That file is committed with this work.
