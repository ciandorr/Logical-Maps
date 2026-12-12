# R2: the finite and counting arguments, and the condition predicates

Branch `cloud/r2-finite-counting`, from `46d09129` (`lean-base-2026-12-12`). Claude Opus 5.5
(Anthropic), prompted by Cian Dorr, 12 December 2026.

## Summary

- **348 new certified model verdicts**, all from topic arguments (2728 → 3076; from arguments
  2645 → 2993), 191 of them on generated variants.
- **19 new argument verdicts in 15 newly certified topic arguments** (105 → 124, in 91 → 106
  arguments).
- **27 conditions get Lean predicates**: 9 counting conditions, 17 conditions on arrows, and
  `independent-pair`. Decidable table forms of the arrow conditions cover L3's small full models.
- No record's mathematical content was changed, and nothing was found wrong in the records (but see
  "Remarks on the records").

## New Lean

| file | contents |
| --- | --- |
| `Models/R2Conditions.lean` | The counting predicates (below). Also `finite_dom_of_finitelyMany`: with finitely many arrows out of, and finitely many individuals at, every reachable object, every closed type is finite at every reachable object. This is proved by mutual induction on `Ty`/`RTy`: an intension is a set of tuples over the finitely many arrows. Also `finite_prop_at`, `boundedlyManyPropositions_of_finitelyManyArrows` (the reachable objects are the targets of the finitely many arrows out of `W₀`), and small general lemmas such as `finitelyManyArrowsEverywhere_of_finite` and `OneIndividual.finitelyManyIndividualsEverywhere`. |
| `Models/R2Arrows.lean` | The arrow predicates (below), built on `FreeArrow k` (`k ≫ m = k → m = 𝟙`), with a few relations between them. |
| `Models/R2Tables.lean` | Decidable forms on a composition table (`Table.FreeT`, `FixedT`, `TrivialStabAt`, `ComparableFreeT`, `UniquelyFactoredFreeT`, `FreeNonepicT`, `IsoT`, `TrivialIsoAt`, `RetractedInvertibleAt`, `NoninvertibleRetractedT`, `NonidentityIsoT`, `EpicAt`). Each has a transfer lemma to any model on the table's category (`VTable.fixedArrow`, …). The `r2_<table>_<cond>` theorems are the meets for L3's five table models, each one kernel `decide` (no `native_decide`). |
| `Models/R2Meets.lean` | Model-specific meets for the M-set models (idempotent monoid, two-element group), the full action models (chain, retract, double retraction), the symmetry-constrained full models, and the small full models not given by tables (`chainNew`, `omega`, `fan`, `sections`, the chain with a free loop, the loop with an exit). Also general lemmas for preorders (`preorder_trivialLeftStabilisersEverywhere`, `preorder_relationallyEpicArrows`, `preorder_uniquelyFactoredFreeArrowsEverywhere`), linear orders (`linear_comparableFreeArrowsEverywhere`), full models (`full_infinite_prop`) and `inclDe` individuals. |
| `Models/R2Facts.lean` | `holds_finitude_of_finite` (Finitude's instance is the negand of `axInf`, `axInf_eq_neg_finitude`, `rfl`); `holdsAx_finitude` (Finitude in list form from finitely many arrows and individuals everywhere); `holdsAx_nsoa_of_finitude` (the Necessity of Second-Order Analysis holds vacuously under Finitude); `holds_at_of_entails` (an entailment is sound at any world); `R2.finitude_entails_soan` and `R2.finitude_entails_nfwi`. |
| `Models/R2SelfAtoms.lean` | Self-atoms of propositions in full models. `not_atomAt_map_of_fixed`, and from it `not_holds_aasaT_of_fixed` and `not_holds_selfAtomicityT_of_fixed`. `holds_selfAtomicityT_of_free` gives Self-Atomicity (`t`) at a world all of whose arrows out are free; `holds_box_selfAtomicityT_of_trivial`. `holds_selfAtomsAreAtomsT_of_comparable` (and `holds_box_…`) gives Self-atoms are atoms (`t`) at a world whose free arrows are comparable. Also `full_atom_eq_singleton`, `atomAt_of_singleton` and `tuple_t_eq`. |
| `Models/R2Bounded.lean` | `numeral_map`: transport carries the numerals at `h` to the numerals at `h ≫ k`. `not_holds_potInf_of_bounded`: with at most `n` entities of type `σ` at every reachable object, Potential Infinity at `σ` fails. The numeral `n + 1` is a finite cardinality (the induction of `not_holds_axInf_of_finite`), and after transport it holds only of properties with `n + 1` instances. |
| `Results/Other/R2Finite.lean` | Shallow lemmas, derived in `C⁻`. `finitude_of_finitude_props` (Finitude at `σ → t` gives Finitude at `σ`) has `.listEntails : P.Finitude.schema ⟹ P.Finitude.listSchema`, so Finitude at single types gives the map's list form. `finitude_no_possible_real_r2` restates `Proofs.finitude_no_possible_real`, whose derivation lives downstream of `Map.lean` (in `MapL4Analysis.lean`). |
| `Results/Other/R2Atoms.lean` | `nec_saa_implies_nec_sasa_r2`, with `.entails`: `Proofs.necessary_self_atoms_are_atoms_r_implies_necessary_self_atoms_are_strong_atoms_r` restated (same proof) upstream of `Map.lean`. Its own file, `Results/Research/SelfAtomsUnderNecessity.lean`, imports `Map.lean`, which imports `MapDerived.lean`, so the map's arguments cannot cite it. |
| `MapR2Arguments.lean` | The 19 argument certificates, imported by `MapArguments.lean` under the branch marker. |

Shared files touched, each in one marked block: `MapArguments.lean` (one import) and `topic.yaml`'s
`lean.verdict.imports` (`R2Conditions`, `R2Meets`, `R2SelfAtoms`, `R2Tables`). Records got only
Lean wiring: conditions' `lean`, arguments' `lean`, and models' `lean.meets` and
`lean.variants.*.meets`, the last under `# cloud/r2-finite-counting (12 December 2026)`.
`Statements.lean` is unchanged. `ModelStatements.lean` and `MapDerived.lean` are regenerated.

## Condition predicates (`conditions.yaml`, `lean`)

Counting: `finitely-many-arrows-everywhere`, `finitely-many-individuals-everywhere`,
`finitely-many-individuals-somewhere`, `finitely-many-propositions-somewhere`,
`boundedly-many-individuals`, `boundedly-many-propositions` (`∃ n, ∀` reachable `V`, finite with
`Nat.card ≤ n`), `countably-many-arrows` (the arrows out of `W₀` are equivalent to `ℕ`),
`infinitely-many-propositions-eventually-everywhere` and
`infinitely-many-individuals-eventually-everywhere`.

Arrows: `fixed-arrow`, `trivial-left-stabilisers-everywhere`, `comparable-free-arrows`(`-everywhere`),
`incomparable-free-arrows`, `uniquely-factored-free-arrows`(`-everywhere`), `free-nonepic-composite`,
`trivial-isomorphisms-everywhere`, `nonidentity-isomorphism`, `retracted-arrows-invertible-everywhere`,
`noninvertible-retracted-arrow`, `relationally-epic-arrows`, `irreversible-arrow`,
`numbered-returning-arrows` and `independent-pair`.

Encoding choices worth checking:

- `irreversible-arrow` reads "the actual-world proposition is true at `i`" as `ActualAt i`: every
  proposition in the domain true at the identity is true at `i`. So it does not ask the proposition
  to be in the domain.
- `numbered-returning-arrows` drops "given by the construction without choice", which concerns the
  choiceless metatheory and has no Lean counterpart.
- `trivial-isomorphisms-everywhere` and `nonidentity-isomorphism` compare arrows as elements of
  `Σ U, V ⟶ U`.

Meets proved, besides those listed in the table of arguments below:

- `comparable-free-arrows` for the fork and the loop with an exit;
- `free-nonepic-composite` for the fork;
- `retracted-arrows-invertible-everywhere` for the fork, the diamond, the folded involution and the
  involution with exit;
- `trivial-isomorphisms-everywhere` for the retract at `W₁`;
- `nonidentity-isomorphism` for the involution with exit;
- `finitely-many-individuals-everywhere` for every one-individual full model that claims it.

Every proof was entered only where the record (or its variant) lists the condition in `met`. Every
`decide` on the tables succeeded, so the records' claims of these conditions are confirmed.

## Arguments certified, and their new verdicts

| argument | verdicts certified | records (variants) | new verdicts |
| --- | --- | --- | --- |
| `analysis-finite-everywhere` | Analytic Necessitism, Second-Order Analytic Necessitism, Necessity of Second-Order Analysis hold | 13 (+15 variants) | 84 |
| `finite-rigidity-finite-everywhere` | Finite Weak Inextensibility, its necessitation hold | 13 (+15) | 56 |
| `finitely-many-arrows-and-individuals` | Finitude holds | 11 (+12) | 23 |
| `finitely-many-individuals-somewhere` | □Axiom of Infinity (`e`) fails | `full-omega-chain-new-individuals` | 2 |
| `finitely-many-propositions-somewhere` | □Axiom of Infinity (`t`) fails | `full-free-loop-with-exit` | 4 |
| `full-fixed-arrow-no-self-atom` | Self-Atomicity (`t`), Atoms are self-atoms (`t`) fail | 6 | 35 |
| `full-self-atomicity-trivial-stabilisers` | □Self-Atomicity holds | fork, diamond, ω-chain, loop with exit | 14 |
| `full-epic-barcan-relational` | □BF (relational) holds | chain-new, ω-chain, fan | 6 |
| `necessary-potential-infinity-propositions` | □Potential Infinity (`t`) holds | chain with free loop | 4 |
| `necessary-potential-infinity-individuals` | □Potential Infinity (`e`) holds | none wired yet | 0 |
| `full-comparable-free-arrows-self-atoms` | Self-atoms are atoms holds | 5 | 20 |
| `full-comparable-free-arrows-everywhere-self-atoms` | □Self-atoms are atoms holds | 9 | 28 |
| `full-uniquely-factored-everywhere-self-atoms-strong` | □Self-atoms are strong atoms holds | 9 | 28 |
| `boundedly-many-individuals` | Potential Infinity (`e`) fails | 5 | 13 |
| `boundedly-many-propositions` | Potential Infinity (`t`) fails | 10 | 31 |
| total | 19 argument verdicts in 15 arguments | | **348** |

How the proofs go:

- **The finite family.** Finitude is proved semantically, with every closed type finite at
  `W₀`. The other verdicts follow from entailments already certified:
  `finitude-implies-second-order-analytic-necessitism` (restated upstream),
  `second-order-analytic-necessitism-implies-analytic-necessitism`,
  `finitude-implies-necessary-finite-weak-inextensibility`, and
  `Proofs.finitude_finite_weak_inextensibility.listEntails`. The Necessity of Second-Order Analysis
  is semantic: `¬◇∃𝔑. Real_σ(𝔑)` holds at the base by soundness, so the first disjunct holds
  vacuously. Fullness, required by `finitely-many-arrows-and-individuals`, is not used.
- **`full-self-atomicity-trivial-stabilisers`.** □Self-Atomicity (`t`) is proved semantically.
  □Intensional Choice comes from L6's `intensional-choice-well-ordering` certificate, since a full
  model meets `codomain-intensions`. Together they give the verdict by
  `necessary-self-atomicity-t-and-necessary-intensional-choice-imply-necessary-self-atomicity-r`
  (`Results/Arity.lean`). The argument's other verdict, □Atoms are self-atoms, is **not**
  certified: its route is `map_boxed` in `MapAtoms.lean`, downstream of the map. The engine derives
  it from the certified verdict by the Lean-verified
  `necessary-self-atomicity-r-implies-necessary-atoms-are-self-atoms-r`.
- **The comparable-free arguments.** Self-atoms are atoms (`t`) is proved semantically, and lifted
  to every relational type by `self-atoms-are-atoms-t-implies-self-atoms-are-atoms-r` and its
  necessitated form.

## Skipped, and why

- **`finite-rigidity-codomain-constants-propositions`, `-individuals`.** The conditions have
  predicates, but the semantic proof is missing. It needs the codomain-constant entity `C` of type
  `(σt)t` shown rigid in the sense of `GenRigid.RigidData`, and its non-finiteness: no finite
  cardinality holds of it, by the "finite-extension cardinalities" property, as in
  `holds_axInf_of_finiteCards` but at type `((σt)t)t`. It also needs the quoted `Rigid` matched to
  `RigidData` at that type (`holds_formulaUnaryRigid` exists) and `FiniteRigidity.quoted` unfolded.
  The engine already derives all but 18 of their 97 verdicts from Lean-checked evidence (`reach`
  below), so they came after the others.
- **`finite-rigidity-pinned-size-classes`.** Needs a predicate for `finitely-pinned-domains`, a
  per-model statement about pinning sets, together with the symmetric machinery. Not attempted.
- **`no-atoms-no-self-atoms`, `no-actuality-no-self-atoms`.** Easy to state, as `¬ AtomAt` at every
  reachable object. Their models with Lean are the finite-support monoid models, which already have
  Atomlessness in Lean, and symmetric models with no atomlessness or actuality proof in Lean. So the
  meets would need new per-model proofs for the symmetric ideal models. The verdicts on the monoid
  models are mostly derived by the engine already. The predicates are not defined, to avoid
  unverified claims.
- **`two-hat-nd-retracted-invertible`, `five-necessity-trivial-isomorphisms`,
  `five-necessity-nonidentity-isomorphism`, `two-hat-nd-noninvertible-retraction`.** The conditions
  now have predicates, and the meets for the table models are proved. The arguments need the
  semantics of `□_≠`, `\hat{\hat\Box}` and `□_5` (Appendix D, Proposition D21) in Lean, which do not
  exist yet.
- **`full-incomparable-free-arrows-self-atom`, `full-free-nonepic-composite-self-atom-not-strong`.**
  These need the semantic forms of Self-atoms are atoms (`t`), now available (see the proof of
  `holds_selfAtomsAreAtomsT_of_comparable`), and of Self-atoms are strong atoms (`t`), which is not.
  The models also need meets: the surjection monoid of `ℕ` and `ACBC` for `incomparable-free-arrows`
  (the first is easy: halving and `n ↦ ⌈n/2⌉`).
- **Meets not proved:**
  - `comparable-free-arrows`(`-everywhere`) and `uniquely-factored-free-arrows-everywhere` for the
    retract (a case analysis of `retractCat`'s function arrows) and the double retraction at the
    base;
  - `trivial-left-stabilisers-everywhere` for `full-monoid-ac-equals-bc` (needs a length argument
    on `ACBC`);
  - `infinitely-many-propositions-eventually-everywhere` for the three symmetric models;
  - `fixed-arrow` for the glued free product;
  - `boundedly-many-propositions` for `symmetric-old-new-individuals`;
  - `finitely-many-*-somewhere` for the coalesced and symmetric models that claim them;
  - `infinitely-many-individuals-eventually-everywhere` for any model;
  - `countably-many-arrows` (no argument needs it).
- **Not in this remit:** the arithmetic and analysis arguments of R1 (except
  `analysis-finite-everywhere`, which was mine), and the Σ arguments of R3. The `independent-pair`
  predicate is defined here for R3 to use.
- **Choiceless variants** get nothing, by the map's rule.

`reach`: the scratch analysis counted, for each uncertified argument, its verdicts on Lean models
not yet certified, and how many of those the engine does not already derive from the Lean-checked
evidence. That decided the order above.

## Remarks on the records (nothing changed)

- `full-uniquely-factored-everywhere-self-atoms-strong` requires
  `uniquely-factored-free-arrows-everywhere`, but its verdict follows without it: □Self-atoms are
  atoms, from `comparable-free-arrows-everywhere` alone, gives □Self-atoms are strong atoms by the
  recorded `necessary-self-atoms-are-atoms-r-implies-necessary-self-atoms-are-strong-atoms-r`. The
  Lean proof is that route, and it takes the condition as an unused hypothesis. The argument is not
  wrong, just stronger in its hypotheses than needed.
- `finitely-many-arrows-and-individuals` requires `full-model`, which its proof does not use. Every
  model with finitely many arrows and individuals everywhere satisfies Finitude.
- `full-self-atomicity-trivial-stabilisers` is marked `choice: free`. The Lean certificate of its
  first verdict goes through □Intensional Choice, which uses choice, but the record's own argument
  does not, so the mark is right.

## Checks

- `python3 scripts/pmap.py lean-check classicism --update`: **OK**. Final summary, verbatim:

```
  principle definitions: 177/177
  generated statements: 1411/1411
  verified proofs: 687/1411
  variants: 78/103 stated, 72 verified
  model verdicts: 3076 stated, 3076 verified, in 150 models; 2993 of them from arguments
  argument verdicts: 124 stated, 124 verified, in 106 arguments
classicism: OK (pending proofs remain)
```

- `python3 scripts/pmap.py validate` (all topics): OK. `python3 scripts/pmap.py selftest`: OK.
  `scripts/check_public.py`: PASS.
- Statement coverage: `Statements.lean` is byte-identical to the base's; all 1468 `/-- \`id\``
  headers are generated.
- No `sorry`, no new axiom, no `native_decide`. Every certificate is audited by lean-check against
  `propext`, `Classical.choice` and `Quot.sound`. No helper theorem is in `Classicism.Map.Arguments`:
  the facts are in `Classicism.Meta.Intensional.*`, `Classicism.Meta.R2`, `Classicism.R2Finite` and
  `Classicism.R2Atoms`.

## Build time and memory

| run | time | peak memory used (machine, 5 s samples) |
| --- | --- | --- |
| `lake build Classicism`, full, on the base (with single-file checks of the new modules running alongside) | 2717 s | 13.6 GB |
| `lean-check --update` after each batch (rebuilding `ModelStatements`, `MapArguments`, `MapDerived` and what depends on them) | 179–219 s | 2.8 GB |

The new modules elaborate in seconds; the table `decide`s included.
