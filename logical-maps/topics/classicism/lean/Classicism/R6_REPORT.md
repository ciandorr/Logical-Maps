# R6: the Lean models that specific results were waiting for

Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 12 December 2026, on branch
`cloud/r6-result-models` (base `46d09129`, `lean-base-2026-12-12`).

## Outcome

Four records are now `lean: verified` (set by `lean-check --update`):

| record | how |
| --- | --- |
| `maximalism-incompatible-with-intensional-choice` | item 2: the record's `Q` is true in a new Lean model of `symmetry-constrained-full-point-and-three` |
| `maximalism-incompatible-with-modalized-relational-choice` | item 3: from the one above and the certified `modalized-relational-choice-implies-intensional-choice` |
| `pure-possibility-implies-axiom-of-infinity-t` | item 4: the write-up's argument; `Π` true in a new full model on all maps between nonempty finite sets |
| `maximalist-distinctness-incompatible-with-necessary-irrecoverability` | extra: Irrecoverability fails in L3's Lean model of `full-omega-chain-new-individuals` |

Two map models gained Lean models, `symmetry-constrained-full-point-and-three` and
`symmetry-constrained-full-point-and-three-forward`, each wired to the topic's certified
arguments through the conditions it meets. A generic proof of `rigid-haecceity-disjunctions`
also covers the two older members, `symmetry-constrained-full-all-maps` and
`symmetry-constrained-full-collapse`. That gives **31 new certified model verdicts, all from
arguments** (list below). No model has verdicts of its own.

None of the prose proofs I formalized turned out to be wrong. No statement, verdict or condition
text was changed.

## Where things are

All new Lean is in new files with `R6` in the name. The shared hand-written files have one
appended block each.

| file | content |
| --- | --- |
| `Models/R6PointThree.lean` | The point and three: `ptCat` (objects `W₀ = Unit`, `X = Fin 3`, all maps), the symmetries `ptSyms` (permutations at `X`, the identity at `W₀`), `ptBase : SymBase`, `model`, `model_isModel` (Proposition 20). Then `r6_no_unique_below`, the model fact behind `Q`: no property at `W₀` necessarily holding only of individuals other than the image of `x` (when there are such) is necessarily uniquely instantiated. At `h₀ : x ↦ 0` its instance `y ≠ 0` is moved by the transposition `τ = (1 2)`, and `τ ∘ h₀ = h₀`. **Generic lemmas for any finite `SymBase`**: the orbit `r6Orbit`, `r6_extFull_of` (extensionally full) and `r6_finitely_many_propositions_everywhere_of`. Also the model's conditions (below). |
| `Models/R6PointThreeForward.lean` | The forward form: `FwdArr` (everything out of `W₀`, nothing `X → W₀`, the permutations of `X`), `fwdBase`, `model`. The frame lemmas: every arrow from an object to itself is a symmetry (`mem_fwdSyms`), and a world at `X` sees only worlds at `X` (`fwd_target_of_sees`). From these come comparable, directed, maximal preorder up to symmetry and symmetric dead end, each also everywhere. |
| `Models/R6SymRHD.lean` | `r6_rhd_symIdeal`: **`rigid-haecceity-disjunctions` in any symmetric ideally full model with finitely many individuals at each object, on a faithful category**. Each `hInt E` (`k ↦ k · E`) is symmetric and pinned down by all the individuals, so it is in the domain, and L6's `eq_hInt_of_rigid` does the rest. Instances: `R6PointThree.r6_rhd`, `R6PointThreeForward.fwd_rhd`, `SymFull.r6_rhd M` (for `allMaps` and `permsCollapses`). |
| `Models/R6FiniteSets.lean` | `r6PiT`, the quotation of `Π` with its numeral terms named as in `axInf`. `R6Counts` says a cardinality counts `n` at every world, with `r6_counts_zero` and `r6_counts_suc` (the identity-level lemmas of `Semantics/Numerals.lean`, carried along arrows by `sem_push`). **`r6_counts_of_finCard`: in any extensionally full model, a finite cardinality counts some fixed `n` at every world.** **`r6_holds_piT`: `Π` holds at the base of an extensionally full model from which worlds with every positive finite number of individuals are reachable.** The model `R6Sizes.sizesModel` is the full model on all maps between the sets `Fin (n + 1)`, based at `Fin 1`, with `r6_sizes_holds_piT`. |
| `Results/Other/R6Witnesses.lean` | `P.R6SoleNoChoice` (`Q`, quoted by `#classicism_schema`). The shallow `r6_soleNoChoice_ic_contra : ◇Q → IntensionalChoice e → False` is derived in `C` by `#classicism_derive`. `R6PointThree.r6_holds_soleNoChoice` evaluates `Q` in the model. `r6_soleNoChoice_consistent`, then `r6_maximalist_ic_inconsistent`. |
| `Results/Other/R6Infinity.lean` | `P.R6PositiveSizesPossible` (`Π`). In `C⁻`: `r6_pi_of_dia` (`◇Π → Π`), `r6_inj` (Lemma 6), `r6_pi_axInfT` (`Π →` Axiom of Infinity at `t`), and `r6_dia_pi_axInfT`, derived. Then `r6_pi_quoted_eq` (by `rfl`), `r6_pi_consistent`, `r6_possibility_entails_axiomOfInfinityT`. |
| `Results/Other/R6Irrecoverability.lean` | `SmallFull.r6_omega_not_irrecoverability`, then `r6_maximalist_necIrrecoverability_inconsistent` by `maximalist_box_inconsistent_of_model`. |
| `MapR6.lean` | The four certificates (`Classicism.Map.*`). |
| `Classicism.lean` | `import Classicism.MapR6`, under `-- cloud/r6-result-models (12 December 2026)`. |
| `topic.yaml` | `lean.verdict.imports` gains `Models.R6PointThree`, `Models.R6PointThreeForward` and `Models.R6SymRHD`, under the same comment. |
| records | `lean_ref` added to the four results. A `lean:` block (`model`, `is_model`, `meets`) was added to the two point-and-three models. One `meets` line was added to `symmetry-constrained-full-all-maps` and one to `-collapse`, each under the comment. |

`Statements.lean` is unchanged by all of this. `ModelStatements.lean`, `MapDerived.lean` and
`map/index.json` were regenerated (`pmap.py lean`, `lean-check --update`), not hand-edited.

### How the four results go

**`maximalism-incompatible-with-intensional-choice`.** I used the record's `Q` with one change:
`G ≤ F_x` is written as the boxed inclusion `□∀y. Gy → F_x y`, which is what `≤` is
(`le_iff_arrow`). That form is easier to evaluate and does the same work. In `C`, take any
individual `x₀` (`e_exists`; the deep certificate does not depend on it). Intensional Choice at `e`
applied to `F_{x₀}` gives `G`. The boxed inclusion and `□∃!G` are necessary by `4`. Where `Q`
holds with sole individual `a`, `x₀ = a`, so `G` refutes `Q`. No Barcan step is needed. The
evaluation of `Q` at `W₀` reduces by `simp` with the `holds_*` lemmas, as in `holds_ic_iff`, to
`r6_no_unique_below`. Pinning is not used, since `τ ∘ h₀ = h₀` exactly.

**`maximalism-incompatible-with-modalized-relational-choice`.** The record's notes observe that
the first record subsumes it. The certificate composes the first record's certificate with
`modalized_relational_choice_implies_intensional_choice`. The record's own route, the evaluation
of its `P` in `symmetric-class-reflecting-surjections`, was not needed and not done.

**`pure-possibility-implies-axiom-of-infinity-t`.** The shallow proof follows the write-up, but
most of its lemmas were already in the library:

- Lemma 1 is `finiteCardinality_box`.
- Lemmas 2–4, in the form "finite cardinalities that possibly share an instance are identical",
  are `finiteCardinality_eq_of_dia_common` with `common_pred`.
- Lemma 5 is `dedekind_finite_rel` (L4).

New are `◇Π → Π`, Lemma 6, and the Dedekind relation on propositions at `t`; the whole
derivation is in `C⁻`. For consistency I used a simpler model than the record's coalesced sum,
since any model of `Π` will do. The general lemma `r6_holds_piT` lets ext-fullness put "counts
some `n` at every world" in the domain, so `FiniteCardinality(Z)` forces `Z` to count a fixed `n`
everywhere. The world with `n + 1` individuals then verifies `g(Z)`.

**`maximalist-distinctness-incompatible-with-necessary-irrecoverability`** (not on my list, found
cheap). Let `p` hold at the even worlds of the ω-chain. At an even `n`, `q` holds at `n` alone;
`n + 1` falsifies `p`, and `n + 2` verifies `p` while seeing no `q`-world.

## Records, arguments and models: Lean status

| item | Lean status now |
| --- | --- |
| `maximalism-incompatible-with-intensional-choice` | **verified** (was stated) |
| `maximalism-incompatible-with-modalized-relational-choice` | **verified** (was stated) |
| `pure-possibility-implies-axiom-of-infinity-t` | **verified** (was stated) |
| `maximalist-distinctness-incompatible-with-necessary-irrecoverability` | **verified** (was stated) |
| model `symmetry-constrained-full-point-and-three` | Lean model; meets 7 conditions (directed, directed everywhere, crossing persistent propositions somewhere, extensionally full, finitely many propositions, finitely many propositions everywhere, rigid haecceity disjunctions); 8 verdicts. Its whole-model `certificate.lean` stays `stated`, since not every verdict is derived. |
| model `symmetry-constrained-full-point-and-three-forward` | Lean model; meets 12 conditions (comparable, directed, maximal preorder up to symmetry, symmetric dead end, each with `-everywhere`; extensionally full; finitely many propositions, also everywhere; rigid haecceity disjunctions); 13 verdicts |
| models `symmetry-constrained-full-all-maps`, `-collapse` | now also meet `rigid-haecceity-disjunctions`; 2 verdicts each, plus 6 on their Σ variants |
| arguments | no new arguments; the verdicts come from existing certified arguments |

### The 31 new certified model verdicts

| model | verdicts (argument) |
| --- | --- |
| `symmetry-constrained-full-point-and-three` | .2, □.2 hold (`directed-(necessary-)dot-two`); □.3 fails (`crossing-persistent-necessary-dot-three`); Possible Infinity (t) fails (`finitely-many-propositions-everywhere`); Transversal Choice holds (`transversal-choice-extensionally-full`); Rigid Power, □Rigid Power hold (`rigid-power-tight`); Independence (Σ) fails (`sigma-top`) |
| `symmetry-constrained-full-point-and-three-forward` | .2, □.2, .3, □.3 hold; Grz, □Grz hold (`maximal-preorder-up-to-symmetry-(necessary-)grz`); McKinsey, □McKinsey hold (`symmetric-dead-end-(necessary-)mckinsey`); Possible Infinity (t) fails; Transversal Choice holds; Rigid Power, □Rigid Power hold; Independence (Σ) fails |
| `symmetry-constrained-full-all-maps` (+ `-sigma-true-atom`, `-sigma-independent-pair`) | Rigid Power, □Rigid Power hold (2 + 4) |
| `symmetry-constrained-full-collapse` (+ `-sigma-true-atom`) | Rigid Power, □Rigid Power hold (2 + 2) |

The generated variants of the point-and-three models (`individuals: singleton`, the Σ variants)
have no `lean.variants` block, so they get nothing.

## Skipped, and why

**Item 1, `paired-individuals-two-object` and
`maximalist-distinctness-incompatible-with-necessary-five-implies-two-hat-necessity`.** Not
attempted. The model is a finitely pinned ideally full model on block-respecting maps of `ℕ` and
`ℕ ⊔ {⋆}`; building it is routine with `SymBase`/`MonoidModel`-style machinery. The verdict
needed is the failure of `□₅ ⇒ □̂̂` there, which is the hard part. The record's argument
(`two-hat-not-five`) computes the hat tower `C_n(fix_N)` game-theoretically. It needs `□₅` to
satisfy BF at type `t` (Theorem D16 and Corollary D6 of *The Bounds of Possibility*), and it needs
the definable `Y` pinned by `∅`. The library has neither the hat-tower game characterization
nor the Bounds-of-Possibility results on `□₅` and Barcan. Each would be a substantial semantic
development on its own.

**Item 5, `full-retraction-independent-constants`.** Not attempted, for the reason `L3_REPORT.md`
gives. The construction depends on a set-sized signature `Σ` (the category is the retraction
times `⨁_{c∈Σ} C₂`), and its Σ-interpretation is its own. The map's `lean:` wiring has no way to
attach a family of models indexed by the signature. `relative_models` supplies only the topic's
`sigma` values, and the record has none. A Lean construction alone (parametrised over a
`Signature`, with the partner-pair individuals) would not give a `lean:` block the checker
accepts. That needs a change to `pmap.py`'s relative-model support, outside this task.

**Item 4, the two Witnessed Possibility records**
(`witnessed-possibility-implies-infinity-schema-t`,
`witnessed-possibility-and-no-pure-contingency-imply-necessary-axiom-of-infinity-t`). They do not
follow the same way. Their arguments use Witnessed Possibility on a signature constant and the
rank formulas `E_j^b(p)` ("`p` has value `b` and could change value at most `j` times in
succession") as a metalanguage-indexed family of sentences. Formalizing them needs that family as
`Sentence`s with a signature constant, and a metalanguage induction producing derivations. The
second record also needs its internalization along the Frege numbers. `Π` plays no role in
either.

**Item 6.**
- `finitude-and-atoms-are-self-atoms-t-imply-irrecoverability`: not done. Finitude ⇒ Atomicity is
  in Lean (`finitude_atomicity`), and a maximal atom under `b ⪯ c := b ≤ ◇c` comes from
  `finite_minimal_instance`. The step that is missing is (2): `◇` distributing over the finite
  join of the atoms below `t := p ∧ ¬◇a`. Joining them by `∃c. A c ∧ c` needs `A` rigid, or the
  join is not an identity across worlds; `finite_rigid_rep` supplies a rigid representative. The
  distribution `◇(∃c. A'c ∧ c) → ∃c. A'c ∧ ◇c` then needs an induction on the finite cardinality
  of a rigid `A'`, since BF is not available. Neither the rigid-join lemma nor that induction is
  in the shallow layer.
- `forcing-possibilism-implies-axiom-of-infinity-t`: not attempted. It needs what `L5_REPORT.md`
  lists: the power-set algebra of `N` propositions at type `tt` as a complete Boolean algebra,
  smallness of every finite carrier, and `2^N > N` for internal finite cardinalities.

**Condition gaps on the new models.** `symmetric-domains`, `collapse-onto-point`,
`actuality-contingent`, `absorbed-arrow` and the group's counting conditions have no Lean
predicate. `collapse-onto-point` is the condition of the argument `intensional-choice-collapse`,
which has no Lean form either. `R6PointThree.r6_no_unique_below` is the instance of that
argument's core, for this model.

## Found wrong in the records

Nothing wrong. Two small notes:

- `symmetry-constrained-full-point-and-three`'s `notes` end "No Lean verification is claimed." That
  is now out of date: the record has a Lean model, and `Q` is evaluated in Lean. I did not edit
  the note, since it is prose.
- The two point-and-three records' `certificate.lean: stated` (a whole-model claim) is unchanged.
  `lean-check` leaves it.

## Checks

- `#classicism_derive`: `r6_soleNoChoice_ic_contra` "derived ✓ in C", `r6_dia_pi_axInfT` "derived ✓
  in C⁻".
- `#print axioms` of `r6_maximalist_ic_inconsistent`, `r6_possibility_entails_axiomOfInfinityT`
  (and so of the certificates): `[propext, Classical.choice, Quot.sound]`. lean-check audits every
  certificate against these. There is no `sorry`, no new axiom and no `native_decide`, and no
  helper is in `Classicism.Map.Arguments`.
- Build: the first full `lake build Classicism` of the base, from Mathlib's cache, took **1984 s
  (33 min)**. Peak memory in use was **12.8 GB** (`free`, 20 s samples), and nothing was killed.
  `MapDerived` failed in that run only because I regenerated it mid-build. The final full
  `lake build Classicism` (2494 jobs, incremental) took 138 s and succeeded; the earlier
  incremental build after the first R6 changes peaked at 2.5 GB. Each new module elaborates in a
  few seconds.
- `python3 scripts/pmap.py lean-check classicism --update`:

```
  principle definitions: 177/177
  generated statements: 1411/1411
  verified proofs: 691/1411
  variants: 78/103 stated, 72 verified
  model verdicts: 2759 stated, 2759 verified, in 152 models; 2676 of them from arguments
  argument verdicts: 105 stated, 105 verified, in 91 arguments
classicism: OK (pending proofs remain)
```

  (base: `verified proofs: 687/1411`, `model verdicts: 2728 … 2645 of them from arguments`,
  `argument verdicts: 105 … in 91 arguments`.)
- `pmap.py validate classicism`: `classicism: 177 principles, 728 results, 683 models — OK`.
  `pmap.py selftest`: `selftest OK`.
- Statement coverage: all 1468 `/-- \`id\`` headers of the base commit's `Statements.lean` are
  still generated, and the file is byte-identical to the base.

## Merge notes

- New Lean is only in `Models/R6*.lean`, `Results/Other/R6*.lean` and `MapR6.lean`.
- Shared files have one appended block each: `Classicism.lean`, `topic.yaml`
  (`lean.verdict.imports`), and the `lean.meets` of `symmetry-constrained-full-all-maps` and
  `-collapse`.
- After merging, rerun `pmap.py lean classicism` and `lean-check --update`. Do not resolve
  conflicts in `ModelStatements.lean`, `MapDerived.lean` or `map/index.json` by hand.
