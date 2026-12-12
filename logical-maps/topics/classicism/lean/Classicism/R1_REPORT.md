# R1: arithmetic, and real number structures, inside models

Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 12 December 2026, on branch
`cloud/r1-arithmetic-models` (base `46d09129`, `lean-base-2026-12-12`). Nothing was merged.

## What was done, and where

All new Lean is in new files. Shared files gained one marked block each
(`cloud/r1-arithmetic-models (12 December 2026)`).

| file | contents |
| --- | --- |
| `Classicism/Semantics/RArithmetic.lean` (new) | The model theory of the quoted arithmetic vocabulary, namespace `Classicism.Meta.Intensional.RArith` (`.Sem` for the semantic lemmas). See below. |
| `Classicism/Semantics/RAnalysis.lean` (new) | The same for real number structures and the analytical sentences, namespace `Classicism.Meta.Intensional.RAnal` (`.Sem`). |
| `Classicism/Models/R1Conditions.lean` (new) | `Premodel.FinitelyPinnedDomains`, the predicate of the condition `finitely-pinned-domains` (with `Premodel.SymUnder`, `Premodel.DomSymmetric`). |
| `Classicism/Models/R1Meets.lean` (new) | `SymBase.finitelyPinnedDomains`: every symmetric ideally full model meets it. |
| `Classicism/MapR1Arguments.lean` (new) | The four argument certificates, `Classicism.Map.Arguments.<argument>.<principle>`. |
| `Classicism/MapArguments.lean` | One import line (`Classicism.MapR1Arguments`), marked. |
| `topic.yaml` | `Classicism.Models.R1Conditions` appended to `lean.verdict.imports`, marked. |
| `conditions.yaml` | `lean:` for `finitely-pinned-domains`, marked. |
| `arguments/*.yaml` | `lean:` blocks for the four arguments below (appended at the end of each file). |
| `models/symmetric-*.yaml` (16 records) | `lean.meets` entry `finitely-pinned-domains`, marked. |
| `Statements.lean`, `ModelStatements.lean`, `MapDerived.lean`, `map/index.json` | Regenerated (`pmap lean`, `lean-check --update`). |

No helper theorem is in `Classicism.Map.Arguments`. No record's mathematical content, write-up,
Background page or rating was touched.

### The machinery (`Semantics/RArithmetic.lean`)

The quoted terms are fully inlined λ-terms. Each is, **by `rfl`**, a presentation built from the
`zeroT`/`sucT` of `Semantics/Numerals.lean` and single-variable renamings (`ren1`, `ren3`):
`N_term_eq` (`Arith.N.term σ = λ. NBody σ`), `zero_term_eq`, `suc_term_eq`, `Sum_term_eq`,
`Prod_term_eq` (with `SumBody`, `ProdBody`, and the β-reduced `NAt v`, `sucAt v`, `zeroAt`), and
`an_quoted_eq` (the quoted Arithmetic Necessitism is `□I*_σ → formulaUnaryRigid (NBody σ)`, in
`GenRigid`'s unary form). So no conversion argument is needed. The items of L6's list:

1. **Numbers are numerals.** `IsNum M h σ Y` is the reading of `ℕ_σ Y` at a world
   (`holds_NAt`, `holds_N_app`, `holds_NBody`). Every numeral is a number in any model
   (`isNum_numeral`). Where the numerals are *cut out* at the world, some property's extension
   being exactly the numerals (`NumeralsCut`), every number is a numeral (`eq_numeral_of_isNum`,
   `isNum_iff`). Extensional fullness at the world cuts them out (`numeralsCut_of_extFullAt`);
   so does a finitely pinned model at every reachable world (`numeralsCut_of_finitelyPinned`).
   `map_numeral`: transport carries numerals to numerals; `numeral_indep`: the numerals do not
   depend on the arrow to the world (`sem_indep`: in a pure premodel no value does).
2. **`Sum_σ`/`Prod_σ`.** `SumS`/`ProdS` are their readings (`holds_SumBody`, `holds_ProdBody`,
   `holds_SumBody_ren`). On numerals they are the graphs of `+` and `·` where the world is
   extensionally full (`ExtFullAt`) and the numerals are distinct (`NumeralsDistinct`):
   `sumS_numeral`, `prodS_numeral`.
3. **Evaluation of `AForm.toTerm σ`.** `tval`, `Sat`: truth in `ℕ`; `envOf`: the assignment of
   numerals. `holds_toTerm`: under extensional fullness and distinct numerals, an arithmetical
   formula holds iff it is true in `ℕ`, by induction on `AForm` with the bounded quantifier.
4. **`I_σ` fails where numerals coincide.** `numeralsDistinct_of_holds_arithI`. This does not use
   `◇I*_σ → I*_σ` from `C`: if two numerals coincide at a world, their transports coincide at every
   later world (`map_numeral`). There the body of `I*_σ` fails, because zero is no successor and
   successor is injective on numbers, so the numerals would be distinct
   (`numeralsDistinct_of_iStarBody`). So `◇I*_σ` fails. The reading of `arithI σ`'s body is
   checked against the hand-built `arithI` directly.
5. **Rigidity of `ℕ_σ`.** `holds_rigid_N`, through `GenRigid.holds_formulaUnaryRigid`. Persistence
   holds because transport carries numerals to numerals. Inextensibility holds because the numbers
   at each later world are the numerals there, which are transports of the numbers here. `Rigid(ℕ_σ)`
   holds outright, so the antecedent `□I*_σ` is not needed.

The theorems used by the certificates are `holds_arithmeticNecessitism` (from `NumeralsCut` at
every reachable world), `holds_arithmeticNecessitism_of_extFull`,
`holds_arithmeticNecessitism_of_finitelyPinned`, `holds_necessityOfArithmetic` (from `ExtFullAt` at
every reachable world) and `holds_necessityOfArithmetic_of_extFull`.

### The analysis half (`Semantics/RAnalysis.lean`)

- `SForm.Std` (named `RAnal.Std`): truth of an analytical formula in the standard model of
  second-order arithmetic under full semantics, with `SortVal`, `SArgs`, `SVal`, `SEnv`, `tsval`
  and `asval`.
- `RealS`: the clauses of `Real_σ(𝔑)` read at a world. `holds_realF` proves that the quoted
  `realF` gives them. The quoted `Anal.Real/Sum/Prod.term` are flat, so `simp` with the holds
  lemmas evaluates them. `holds_sum_app` and `holds_prod_app` give `SumS` and `ProdS`.
- Under `ExtFullAt` the structure is standard. `RealS.num` gives its numbers, which are injective
  (`num_injective`) and exhaust `N` (`eq_num`). `RealS.reals` maps reals to sets of numbers,
  injectively on `X` (`reals_injOn`) and onto all sets (`reals_surj`, `realOf`). `sum_num` and
  `prod_num` give the graphs of `+` and `·`.
- `RealS.Corr` relates the model's assignment to the standard one. `RealS.holds_read` then proves
  that an analytical formula holds iff it holds in the standard model, by induction on `SForm`.
  Its cases include relation atoms (`holds_apply`) and the unrestricted `∀R`, which uses
  extensional fullness at the relation's type and the injectivity of `embArgs`.
- `holds_necessityOfSecondOrderAnalysis` (and `_of_extFull`).

## Argument certificates

| argument | verdict | proof | new Lean status |
| --- | --- | --- | --- |
| `arithmetic-necessitism-extensionally-full` | Arithmetic Necessitism holds | `RArith.Sem.holds_arithmeticNecessitism_of_extFull` | verified |
| `necessity-of-arithmetic-extensionally-full` | Necessity of Arithmetic holds | `RArith.Sem.holds_necessityOfArithmetic_of_extFull` | verified |
| `arithmetic-necessitism-finitely-pinned` | Arithmetic Necessitism holds | `RArith.Sem.holds_arithmeticNecessitism_of_finitelyPinned` | verified |
| `second-order-analysis-extensionally-full` | Necessity of Second-Order Analysis holds | `RAnal.Sem.holds_necessityOfSecondOrderAnalysis_of_extFull` | verified |

Each rests on `propext`, `Classical.choice` and `Quot.sound` only (`#print axioms`). There is no
`sorry` and no `native_decide`. The arguments are marked `choice: free` on the map. As for L6, Lean's
metatheory uses `Classical.choice` (for the numerals' and the structure's chosen values); the
mathematics does not need it.

## The condition `finitely-pinned-domains`

`Premodel.FinitelyPinnedDomains A` says the following. Some action `P : C ⥤ Type` (the points)
exists such that:

- every element of a relational domain at the evaluation object is pinned down by a finite set of
  points (arrows agreeing on it transport it equally);
- the relational domains there hold every intension that is pinned down by a finite set of points
  and is `DomSymmetric`, that is, symmetric (in the sense of `symmetric-domains`) under every arrow
  `g : V ⟶ V` under which every element of every relational domain at the evaluation object is
  symmetric.

Two readings were needed:

- **"In a symmetric model, every symmetric one"** is read, as L6 suggested, as symmetric under every
  symmetry of the domains. A model's symmetry group consists of such symmetries, so the condition
  implies the predicate.
- **"Every entity in a domain is pinned down by a finite set"** is required at the evaluation object
  only. The condition's text opens with entities at the evaluation object. In the two-object
  `symmetric-two-object-unpinned` the pinning ideal at the other object is not the finite sets, so
  requiring finite pinning at every object would not be met as the record claims it.

The argument needs only the second clause. The intension whose value at each arrow is the set of
numerals at its target is pinned down by `∅` and symmetric under every arrow, so it lies in the
domain.

**Models wired:** the 16 symmetric ideally full records with Lean models (`SymBase` parameters)
that claim the condition:

- `symmetric-all-surjections`, `-collapse-pair`, `-two-object-unpinned`, `-range-gap`,
  `-range-gap-without-actuality`, `-qualitative-links`, `-qualitative-contrast`,
  `-qualitative-contrast-at-w1`, `-collapse-pair-and-point`, `-two-object-all-maps`,
  `-infinite-classes`, `-permutations-infinite-classes`, `-class-reflecting-surjections`,
  `-finite-compression-entrance`, `-recurrent-colours`, `-old-new-individuals`;
- each by `SymBase.finitelyPinnedDomains (param)`.

A group-level `lean.meets` in `symmetric-ideally-full` is refused by `validate`, because not every
member meets the condition, so the entries are per record. The finite-support members already get
Arithmetic Necessitism from `extensionally-full`. `symmetric-entrance-qualitative-links`, whose
Lean model is not a `SymBase`, is not wired.

## New certified model verdicts

From `lean-check` (base → final):

- **Model verdicts:** 2728 → **3071**, **343 new**, all from the four arguments. Verdicts from
  arguments went from 2645 to 2988.
- **Argument verdicts:** 105 in 91 arguments → **109 in 95 arguments**.

By argument (`pmap.lean_derived_verdicts`; "records" counts model records and "variants" their
generated variants):

| argument | verdict | records | variants | total |
| --- | --- | --- | --- | --- |
| `arithmetic-necessitism-extensionally-full` | Arithmetic Necessitism holds | 39 | 63 | 102 |
| `necessity-of-arithmetic-extensionally-full` | Necessity of Arithmetic holds | 39 | 63 | 102 |
| `second-order-analysis-extensionally-full` | Necessity of Second-Order Analysis holds | 39 | 63 | 102 |
| `arithmetic-necessitism-finitely-pinned` | Arithmetic Necessitism holds | 16 | 21 | 37 |

## Skipped, and why

- **`analytic-necessitism-codomain-*` (four arguments).** Each verdict is Analytic Necessitism
  and its second-order form. They need the following, none of which exists yet:
  - the reading of the quoted `RigidStr(𝔑)` (`Anal.RigidStr.term`): four `Rigid`s at types
    `σt` and `σσt`, plus the necessary distinctness clause. `GenRigid.holds_formulaRigid` gives
    the `Rigid` parts once the term is presented through `formulaRigid`, which still has to be
    checked by `rfl` as done here for `N`;
  - the reading of `□Real_σ(𝔑)`, which follows from `holds_realF` at every world plus its
    converse (`RealS → Holds`, not yet proved; only `Holds → RealS` is);
  - the construction. At each reachable object, an injection of `Set ℕ` into the sets of
    propositions there, assembled into codomain-only intensions `Y_A`, then the numbers,
    successor, reals and membership as codomain-only intensions over them. Rigidity then follows
    because a codomain-only intension's transport is the like intension at the target;
  - for the second-order form, the reading of `repPower`/`dTuple`;
  - predicates for `fixed-infinite-individuals`, for the variants that need it.

  The standardness half (`RealS.*`) is reusable as it stands.
- **`second-order-analysis-full-continuum`, `analytic-necessitism-full-continuum`,
  `second-order-analytic-necessitism-full-continuum*`.** They need a predicate for
  `full-continuum-everywhere`. Its proofs would reuse `holds_read` with a weaker hypothesis than
  `ExtFullAt`: only the sets of numbers and the relations on the structure must be present.
  `holds_read` asks extensional fullness only through `exists_prop`/`exists_rel` and at the
  relation types, so the generalization is mechanical.
- **Other Infinity arguments.**
  - `necessary-potential-infinity-*` needs a predicate for
    `infinitely-many-*-eventually-everywhere` and the `C`-derivation of Possible Infinity ⇒
    Potential Infinity in quoted form. It does not need the arithmetic machinery, and only two
    models claim the condition.
  - The `boundedly-many-*` and `finitely-many-*-somewhere` arguments are counting arguments, R2's
    remit, so they were left alone.
- **(b), a Lean model with two arithmetics** (`coalesced-two-extensional-arithmetics-root`).
  - What exists: the semantics is ready. `holds_N_app`, `holds_SumBody` and `holds_ProdBody` read
    `ℕ_σ`, `Sum_σ` and `Prod_σ` in *any* model, as the internal `IsNum`/`SumS`/`ProdS`, without
    fullness. `holds_toTerm` is the template for evaluating an `AForm` against an internal
    structure (in place of `Sat` in `ℕ`). The coalesced-sum infrastructure (`Coalesced/`) exists.
  - What is missing is the components. The record's components are one-world Henkin models of
    `T + Con(T)` and `T + ¬Con(T)`, whose existence rests on Gödel's second incompleteness
    theorem for `T` (C with Extensionality, Well-Ordering and `I*`). No such theorem, and no
    Henkin-model existence from consistency (a completeness theorem for `T`), is in the library.
  - Any pair of models disagreeing on an arithmetical sentence needs an independence result of
    this kind. Ultrapowers of the full model, for instance, are elementarily equivalent to it.
  - What would remain once the components exist: the arithmetical sentence `Con(T)` as an
    `AForm 0`, and its evaluation in each component through the internal structure.

## Found wrong in the records

Nothing found wrong. Two remarks:

- `arithmetic-necessitism-extensionally-full` and `-finitely-pinned` derive the necessary
  distinctness of the numbers "given `□I*_σ`" as a theorem of C. The official statement no longer
  has that conjunct (30 November), and the proof here does not need the antecedent, since
  `Rigid(ℕ_σ)` holds outright in these models. The prose is not wrong, only more than is needed.
- `necessity-of-arithmetic-extensionally-full` says `I_σ` fails where numerals coincide "`I*_σ`
  being true if possible". The proof here instead transports the coincidence to every later
  world, which avoids the `C`-theorem `◇I*_σ → I*_σ`. Both routes are sound.

## Build and check

- Toolchain `leanprover/lean4:v4.33.1`, Mathlib from `lake exe cache get`.
- **Full library build** of the base, from a fresh checkout after the cache: **2461 s (41 min)**.
  Peak memory on the machine, sampled every 5 s: **13.2 GB**.
- Each `lean-check --update` after a change: about 215–220 s. The final `lake build Classicism`
  has nothing left to do (2491 jobs).
- Iterating: `lake env lean` on `RArithmetic.lean` takes about 5 s, and on `RAnalysis.lean`
  about 10 s.
- lean-check summary (final run):

```
  principle definitions: 177/177
  generated statements: 1411/1411
  verified proofs: 687/1411
  variants: 78/103 stated, 72 verified
  model verdicts: 3071 stated, 3071 verified, in 150 models; 2988 of them from arguments
  argument verdicts: 109 stated, 109 verified, in 95 arguments
classicism: OK (pending proofs remain)
```

  (Base: `verified proofs: 687/1411`, `model verdicts: 2728 … 2645 of them from arguments`,
  `argument verdicts: 105 … in 91 arguments`.) This branch adds no principle form, so the
  variants line is not its doing. `--update` changed no principle or result record; it rewrote
  `map/index.json` and the generated Lean files.
- `pmap.py validate`: all topics OK. `pmap.py selftest`: OK.
- Statement coverage: all 1468 distinct ``/-- `id` `` headers of the base commit's
  `Statements.lean` are generated again.
