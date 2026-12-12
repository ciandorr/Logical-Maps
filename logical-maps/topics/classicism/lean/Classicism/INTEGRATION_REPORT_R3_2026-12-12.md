# Integration audit of round 3, 12 December 2026

Branch `cloud/integrate-r3-2026-12-12`, from `a2aca4e4`. That commit is the local session's merge of the
seven round-3 Lean branches R1–R7, with one predicate per condition for `independent-pair` and
`irreversible-arrow` (R3's), and three record texts corrected. Claude Opus 5.5 (Anthropic), prompted
by Cian Dorr.

## 1. The merge builds

`lake exe cache get`, then `lake build Classicism` on `a2aca4e4`, from a fresh checkout with only
Mathlib's cache: **2545 jobs, no errors**, at default parallelism on 4 CPUs.

- Time: **2990 s (50 min)**.
- Peak memory: **13.1 GB** in use on the machine (`free -m`, sampled every 5 s). No module was killed,
  so `LEAN_NUM_THREADS` was not lowered.

**Merge fixes: none were needed** beyond the local session's own changes in `a2aca4e4`. Further checks
found nothing to fix:

- No duplicate declaration, missing import or renamed namespace showed up in the build. The imports
  that one agent might have expected another to add are all present: `R1Meets` and `R3MeetsSym` reach
  `MapDerived` through `MapR1Arguments` and `MapR3Arguments`.
- No YAML mapping in the topic has a duplicate key. All 1330 YAML files, `lean:` blocks and `meets`
  included, were read with a loader that reports repeated keys, since PyYAML silently keeps the last
  one. So no condition has two `meets` entries in one record.
- R2's `Premodel.IndependentPair` and `Premodel.IrreversibleArrow` (`Models/R2Arrows.lean`) are still
  defined and unused, as the local session left them. They do not clash with R3's
  `R3.IndependentPair` and `R3.IrreversibleArrow`, which live in another namespace. Deleting them was
  not needed for the build.

## 2. Checks on the merge (commit `271f62ad`)

- `pmap.py lean-check classicism --update`: **OK** (pending proofs remain), with no `ERROR` lines, in
  84 s on the built library. It rewrote only `map/index.json`. The generated `Statements.lean`,
  `ModelStatements.lean` and `MapDerived.lean` were already up to date.
- `pmap.py validate classicism`: OK (177 principles, 728 results, 683 models).
- `pmap.py selftest`: OK.
- `scripts/check_public.py`: PASS.
- Statement coverage: all **972** `/-- \`id\`` headers of `Statements.lean` at `63d93d0f` are still
  generated (1479 headers now).

## 3. Cross-wiring

### New Lean: `Models/IntegrationR3Meets.lean`

It is imported through `topic.yaml`'s `lean.verdict.imports`, under
`# integration round 3 (12 December 2026)`. The namespace is `Classicism.Meta.Intensional.IntegrationR3`;
the first lemma is in `Premodel`. Nothing is in `Classicism.Map.Arguments`.

General lemmas:

| lemma | statement |
| --- | --- |
| `Premodel.ideal_finitelyPinnedDomains` | **Every ideally full model meets `finitely-pinned-domains`** (R1), with the individuals as the points: each inner element is finitely pinned (`ideal_inner_finPinned`), and each finitely pinned intension is inner (`ideal_pinned_inner`). |
| `irreversibleArrow_of_isolated` | `actual-world-isolated` and `actuality-contingent` give `irreversible-arrow` (R3). The actual-world proposition is unique, so the two conditions speak of the same `a`. The evaluation point sees a world outside `a`, and by isolation every world that world sees is outside `a` too. |
| `irreversibleArrow_monoid` | In the finite-support model over a monoid whose `{1}` is finitely pinned, a non-injective arrow `g` is irreversible: `k * g = 1` would make `g` injective. |
| `groupProp_pinned_of_all` | In a symmetric base where every arrow from the base object to itself is a symmetry, the symmetry group (as a proposition) is pinned down by `∅`. |
| `symBase_finitelyManyArrowsEverywhere`, `…IndividualsEverywhere`, `symBase_boundedlyManyIndividuals`, `…Propositions` | R2's counting conditions for a symmetric base with finitely many objects and finite sets. |
| `individualsEventuallyEverywhere_of_return`, `propositionsEventuallyEverywhere_of_return` | Where every object has an arrow back to the evaluation object, infinitely many individuals (resp. propositions) there give the `-eventually-everywhere` condition (R2). |
| `retract_free_into_W₁`, `retract_hom_W₀` | The free arrows of the full retract into `W₁`: such an arrow is the identity of `W₁`, since anything else is fixed by `k`. Arrows into the point `W₀` are unique. |

Instances: `pointThree_*` and `pointThreeForward_*` (counting); `twoBase_`, `ptBase_`, `mono01_`,
`monoSurj01_`, `pow2_` and `shifts_irreversibleArrow`; `fit_actualityContingent` and
`fit_independentPair`; `pairedW_` and `pairedV_independentPair`; `ptBase_`, `allMapsBase_` and
`contingentBarcan_finitelyManyIndividualsSomewhere`; `allMaps_` and `pt_individuals`/
`propositionsEventuallyEverywhere`; `freeProduct_fixedArrow`;
`retract_comparableFreeArrowsEverywhere`, `retract_uniquelyFactoredFreeArrowsEverywhere`;
`doubleRetraction_comparableFreeArrows`.

The independent pairs use R3's `symBase_independentPair`:

- for `symmetric-finite-image-target`: the points `0–3`, the transpositions `(0 1)`, `(2 3)`, and
  maps into the second object;
- for the paired sites: the blocks `{0, 1}` and `{2, 3}`, the transpositions within them (block
  permutations), and block-respecting maps into `W`, with `⋆ ↦ 0` at `V`.

There is no `sorry`, no `native_decide` and no new axiom. Every certificate below is audited by
lean-check against `propext`, `Classical.choice` and `Quot.sound`.

### Conditions proved, per model

Entries were added only for conditions the record (directly, through its group or through a parameter
value) says the model meets. Validate checks this.

| model | conditions now proved | from |
| --- | --- | --- |
| `symmetry-constrained-full-point-and-three` (R6) | finitely-many-arrows-everywhere, finitely-many-individuals-everywhere, boundedly-many-individuals, boundedly-many-propositions | R2 |
| `symmetry-constrained-full-point-and-three-forward` (R6) | the same four | R2 |
| `stone-terminal-root`, `stonean-finite-terminals` (R4) | boundedly-many-individuals (R2's `OneIndividual.boundedlyManyIndividuals` on R4's `oneIndividual`) | R2 |
| `symmetric-finite-image-target` (R5) | actuality-contingent, independent-pair | R3 |
| `symmetric-paired-sites-at-v`, `-at-w` (R5) | independent-pair | R3 |
| `one-new-individual-upper-point`, `injective-entrances-to-old-and-new-individuals` (R5) | finitely-pinned-domains (R1's `SymBase.finitelyPinnedDomains`) | R1 |
| the nine finite-support one-object models and `finite-support-two-object-all-maps` | finitely-pinned-domains (`ideal_finitelyPinnedDomains`) | R1 |
| `finite-support-identity-or-collapse`, `-surjections`, `-dyadic-roundings`, `-truncated-shifts` | irreversible-arrow (`irreversibleArrow_monoid`, at the collapsers `0`, `⌊n/2⌋`, `f₂`, `k₁`) | R3 |
| `finite-support-two-object-all-maps` | finitely-many-individuals-somewhere (the point) | R2 |
| `symmetric-two-object-unpinned`, `symmetric-collapse-pair-and-point` | irreversible-arrow (`irreversibleArrow_of_isolated`, from their existing isolation and contingency proofs) | R3 |
| `symmetric-collapse-pair-and-point`, `symmetric-two-object-all-maps` | finitely-many-individuals-somewhere (the point), infinitely-many-individuals- and -propositions-eventually-everywhere (a map back to `ℕ`, then the base's infinitely many individuals and separable collapses); also the older `finite-extension-properties-everywhere` (L6's `SymBase.finiteExtensionPropertiesEverywhere`), which the potential-infinity arguments also require | R2 |
| `full-free-product-glued-constants` | fixed-arrow (`e ∘ e = e`, `e ≠ 1`) | R2 |
| `full-two-object-retract` | comparable-free-arrows-everywhere, uniquely-factored-free-arrows-everywhere | R2 |
| `full-two-object-double-retraction` | comparable-free-arrows (every arrow out of `W₀` is fixed by its target) | R2 |

The entries are under `# integration round 3 (12 December 2026)` in each record's `lean.meets`
(25 records, 46 entries).

**One older wiring gap fixed.** `finite-support-two-object-all-maps` had a Lean model with own
verdicts but no `lean.is_model`. Without it `lean_derived_verdicts` skips the model, so no argument
reached it. It was the only Lean model in the topic lacking one. It now has
`is_model: …ContingentBarcan.model_isModel`, under the same comment.

### Verdicts added

Model verdicts go from 3794 to 3854 (in 170 → 171 models), and those from arguments from 3708 to
3768: **60 new certified verdicts**. `MapDerived.lean` has 64 new certificates. Four of them re-certify a verdict that was
already certified, now through the newly wired argument: Necessity of Second-Order Analysis on the
two point-and-three models, and Potential Infinity (`e`) on the two Stone roots. Each certificate comes
from a recorded argument whose conditions the record claims.

| model (and its generated variants) | new certified verdicts |
| --- | --- |
| `symmetry-constrained-full-point-and-three` | Analytic Necessitism, Second-Order Analytic Necessitism, Finite Weak Inextensibility and its necessitation hold; Potential Infinity at `e` and at `t` fail (6; Necessity of Second-Order Analysis re-certified) |
| `symmetry-constrained-full-point-and-three-forward` | the same (6, and the same re-certification) |
| `stone-terminal-root`, `stonean-finite-terminals` | none new: Potential Infinity (`e`) fails, re-certified through `boundedly-many-individuals` |
| `symmetric-collapse-pair-and-point` | □Axiom of Infinity (`e`) fails; □Potential Infinity (`e`), (`t`) hold. On the record, its `-sigma-independent-pair` and its `-sigma-true-atom` variant: 3 + 3 + 3. B (Σ) fails on `-sigma-true-atom` (+1). |
| `symmetric-two-object-all-maps` | the same three, on the record and on `-sigma-independent-pair` (3 + 3) |
| `symmetric-finite-image-target` | Independence (Σ) holds and Modal Freedom (Σ) fails on `-sigma-independent-pair`; Independence (Σ) and Modal Freedom (Σ) fail on `-sigma-true-atom` (2 + 2) |
| `symmetric-paired-sites-at-v`, `-at-w` | Independence (Σ) holds, Modal Freedom (Σ) fails, on `-sigma-independent-pair` (2 each) |
| `one-new-individual-upper-point` | Arithmetic Necessitism holds (1) |
| `injective-entrances-to-old-and-new-individuals` | Arithmetic Necessitism holds, on the record, `-sigma-top` and `-sigma-independent-pair` (3) |
| `finite-support-identity-or-collapse`, `-surjections`, `-dyadic-roundings`, `-truncated-shifts`; `symmetric-two-object-unpinned` | B (Σ) fails on `-sigma-true-atom` (1 each) |
| `full-free-product-glued-constants` | Self-Atomicity (`t`) and Atoms are self-atoms (`t`) fail (2) |
| `full-two-object-retract` | □Self-atoms are atoms and □Self-atoms are strong atoms hold, on the record and `-sigma-true-atom` (2 + 2) |
| `full-two-object-double-retraction` | Self-atoms are atoms holds, on the record and `-sigma-true-atom` (1 + 1) |
| `finite-support-two-object-all-maps` (through `is_model`) | Arithmetic Necessitism holds and □Axiom of Infinity (`e`) fails, on the record and `-sigma-independent-pair`; Independence (Σ) fails on the record; BF (relational) holds and □BF (relational) fails on `-sigma-independent-pair`, carried over from the member's own verdicts (2 + 2 + 1 + 2) |

Some wiring adds no certificate:

- `finitely-pinned-domains` on the ten finite-support models gives no new verdict. Arithmetic
  Necessitism was already certified there, through `extensionally-full`, and the engine keeps the
  first certificate.
- On the point-and-three models, Finitude still waits for `finitely-many-arrows-and-individuals`.
  That argument requires `full-model`, which these symmetric models do not meet (R2's remark: the
  proof does not use it).

## 4. Skipped, and why

Still unproved, among the conditions that gained predicates this round, where an argument with a
certified Lean verdict would use them (18 member/condition pairs):

- **`independent-pair`**:
  - `injective-entrances-to-old-and-new-individuals`: its arrows `R → R` are injections, so R3's
    pattern lemma (`f a = f b`) cannot apply, and the record's own pair needs its own proof.
  - `symmetric-class-reflecting-surjections`, `symmetric-permutations-infinite-classes`,
    `symmetric-qualitative-links`, `symmetric-finite-compression-entrance`,
    `finite-support-two-object-all-maps`: the obstacles are as in `R3_REPORT.md`. They need patterns
    up to a class relation, a second collapser, a non-one-object base, or the tuples of
    `ContingentBarcan`.
- **`symmetric-entrance-qualitative-links`** (`FixedPointEntrance.Qualitative.model`, an entrance
  construction outside `SymBase`): `actuality-contingent`, `finitely-pinned-domains` and
  `infinitely-many-propositions-eventually-everywhere` all need that model's arrows and domains
  described. Not attempted.
- **`finitely-many-propositions-somewhere`**:
  - `symmetric-collapse-pair-and-point`, `symmetric-two-object-all-maps`: at the point, the
    propositions are the symmetric unions of orbits, which needs an orbit count.
  - the coalesced sums `coalesced-all-finite-individual-domains`,
    `coalesced-all-maps-and-countable-s5-root` (also `finitely-many-individuals-somewhere`): this needs
    the domains of `SumData.model` at a component object.
- **`infinitely-many-propositions-eventually-everywhere`** for
  `absorbing-entrance-swappable-pairs` (R4): its second object has no arrow back, so this needs
  infinitely many propositions there.
- **`boundedly-many-propositions`** for `symmetric-old-new-individuals`, as in R2: this needs a count
  of symmetric propositions at each object.
- **`trivial-left-stabilisers-everywhere`** for `full-monoid-ac-equals-bc`, as in R2: this needs a
  length argument on `ACBC`.

The remaining 49 member-level gaps among this round's conditions have no certified argument that
would use them now, such as `trivial-isomorphisms-everywhere`, `retracted-arrows-invertible-everywhere`
and `noninvertible-retracted-arrow`. They were left alone.

## 5. Records found wrong

None. Every condition proved here was proved with the witnesses the record's `meets` text gives, or
(for the counting conditions and the arrow conditions of the retracts) directly from the
construction.

Two points from the agents' reports are still open for Cian:

- R5's note on `injective-entrances-to-old-and-new-individuals`, `meets.crossing-persistent-propositions`.
- R3's note on the clause "some arrow does not fix it" of `actuality-contingent`.

The local session's three corrected texts were not touched.

## 6. lean-check summary lines

| | base `46d09129` | merge (`271f62ad`) | now |
| --- | --- | --- | --- |
| verified proofs | 687/1411 | 695/1411 | 695/1411 |
| variants | 78/103 stated, 72 verified | 89/103 stated, 83 verified | 89/103 stated, 83 verified |
| model verdicts | 2728 in 150 models, 2645 from arguments | 3794 in 170 models, 3708 from arguments | **3854** in 171 models, **3768** from arguments |
| argument verdicts | 105 in 91 arguments | 146 in 123 arguments | 146 in 123 arguments |

Now, verbatim:

```
  principle definitions: 177/177
  generated statements: 1411/1411
  verified proofs: 695/1411
  variants: 89/103 stated, 83 verified
  model verdicts: 3854 stated, 3854 verified, in 171 models; 3768 of them from arguments
  argument verdicts: 146 stated, 146 verified, in 123 arguments
classicism: OK (pending proofs remain)
```

Other checks after the wiring:

- `pmap.py validate classicism`: OK.
- `pmap.py selftest`: OK.
- `scripts/check_public.py`: PASS.
- `Statements.lean` is unchanged by the wiring, and all 972 base headers are still generated.

## 7. Build time and memory

| run | time | peak memory in use (machine, 5 s samples) |
| --- | --- | --- |
| `lake build Classicism`, full, on the merge | 2990 s | 13.1 GB |
| `lean-check --update` on the merge (library built) | 84 s | — |
| `lean-check --update` after the first wiring (rebuilding `IntegrationR3Meets`, `ModelStatements`, `MapDerived` and dependents) | 256 s | 2.6 GB |
| `lean-check --update` after the retract proofs | 263 s | 3.0 GB |
| `lean-check --update` after the `is_model` fix | 246 s | — |

`IntegrationR3Meets.lean` elaborates in about 4 s.
