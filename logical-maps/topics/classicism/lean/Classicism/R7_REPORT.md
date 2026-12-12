# R7 report: induction over arithmetical formulas under a hypothesis

Branch `cloud/r7-arithmetic-induction`, 12 December 2026, from `46d09129`
(`lean-base-2026-12-12`). Claude Opus 5.5 (Anthropic), prompted by Cian Dorr.

## Summary

The four Necessity of Arithmetic records that `L5_REPORT.md` skipped for want of an induction
relative to a hypothesis are now `lean: verified`:

| record | certificate (`Classicism.Map.…`) | entailment proved |
| --- | --- | --- |
| `arithmetic-necessitism-and-pure-b-imply-necessity-of-arithmetic` | `arithmetic_necessitism_and_pure_b_imply_necessity_of_arithmetic` | `r7_an_pureB_entails_necessityOfArithmetic` |
| `arithmetic-necessitism-and-necessary-potential-infinity-e-imply-necessity-of-arithmetic` | `…_e_imply_necessity_of_arithmetic` | `r7_an_necPotInfE_entails_necessityOfArithmetic` |
| `arithmetic-necessitism-and-necessary-potential-infinity-t-imply-necessity-of-arithmetic` | `…_t_imply_necessity_of_arithmetic` | `r7_an_necPotInfT_entails_necessityOfArithmetic` |
| `countable-boolean-completeness-implies-necessity-of-arithmetic` (Goodsell's Theorem 9) | `countable_boolean_completeness_implies_necessity_of_arithmetic` | `r7_cbc_entails_necessityOfArithmetic` |

All four rest on `propext` and `Quot.sound` only. No statement, verdict, proof text or write-up
was changed; the records gained only `certificate.lean_ref`, and `lean-check --update` set
`lean: verified`.

None of the analytical records reduces to the new induction alone (see *Skipped*).

## The mathematics as formalized

The key observation: in `C` alone, with the guard `I_σ` written inside the box, the induction
needs exactly one hypothesis, **guarded weak inextensibility of the numbers**

    WIg_σ(ℕ_σ, I_σ) := ∀X. (∀v ∈ ℕ_σ. □(I_σ → Xv)) → □(I_σ → ∀v ∈ ℕ_σ. Xv).

What is proved by induction is guarded non-contingency,
`NCg(g, A) := (A → □(g → A)) ∧ (¬A → □(g → ¬A))`, which gives `□(I_σ → A) ∨ □(I_σ → ¬A)` by
excluded middle. Every atomic step is a theorem of `C`, with no `B`, `BF` or `ND`:

* inside the box `I_σ` gives `I*_σ` (`◇I* → I*` in `C`, through Potential Infinity);
* **Goodsell's Lemma 4 relativised**: `m ≠ n → □(I* → m ≠ n)` for numbers, by the double
  induction of `finiteCardinality_nd`, which needs no `I*` at the actual world (`r7_nd_guard`);
* **sums and products**: true ones are necessary (as before); for a false `Sum(m, n, o)`, the true
  sum `Sum(m, n, o')` exists (`r7_sum_total`), persists, `o ≠ o'` persists where `I*` holds, and
  sums are functional under `I*` (`r7_sum_inv`, `r7_sum_fun`); products likewise, using the sum
  lemmas;
* `ℕt` is true of every arithmetical term, so its step is trivial; the connectives are as in
  `Arithmetic.lean`, relativised;
* the **restricted universal quantifier** (`r7_ncg_all`) is the only place the hypothesis is used:
  a true `∀v ∈ ℕ. Xv` gives `□(g → Xv)` at each number and `WIg` collects them; a false one keeps
  its counterexample, which is necessarily a number (persistence for `∃`).

`WIg` follows from each premise set:

* **Countable Boolean Completeness** at `σ`, `ν_σ → t`: the numbers are weakly inextensible
  outright (the existing `finiteCardinality_weaklyInextensible_of_cbc`, Goodsell's Lemma 8);
  `r7_wig_of_cbc`.
* **Arithmetic Necessitism and Pure B**: if `I_σ`, the B instance at the closed pure sentence
  `I_σ` gives `□◇◇I*`, so `□I*` in `C`, and Arithmetic Necessitism makes the numbers rigid; if not,
  `□¬I*` makes the guard necessarily false. No case split survives to the metalogical level
  (`r7_wig_of_an_b`).
* **Arithmetic Necessitism and `□`Potential Infinity at `τ` (`e` or `t`)**: the numbers at `τ` are
  rigid and necessarily Peano. The **Peano comparison** `r7Iso σ τ` (the least relation matching
  `𝟎_σ` with `𝟎_τ` and successors with successors) is persistent, total from `ℕ_σ`, onto `ℕ_τ`, and
  injective wherever `I*_τ` holds; so weak inextensibility passes from `ℕ_τ` to `ℕ_σ`, for any guard
  (`r7_wig_of_rigid`). This differs from the record's prose route, which proves the Necessity of
  Arithmetic at `τ` and then carries each sentence's truth value along the isomorphism; carrying
  weak inextensibility instead avoids a second, two-sorted induction over formulas, and needs `I*`
  only at `τ`. Both arguments are sound; the record's prose is not wrong.

## Where things are

* `Results/SentenceSchemas/R7ArithmeticGuarded.lean`: the shallow steps above, each also stated
  with the vocabulary as variables (`*_rel`, the convention of `Arithmetic.lean`), and derived in
  `C⁻` by `#classicism_derive`; `Arith.WIg` quoted by `#classicism_quote_term`; the Peano comparison
  `Arith.r7Iso` with its lemmas.
* `Results/SentenceSchemas/R7ArithmeticHyp.lean`: the reusable induction.
  - `r7_ncg_of_aform σ Δ hW φ`: in `C ∪ A` for any axiom set `A`, from hypotheses `Δ` (closed
    sentences, carried in the derivation's context and weakened under each number binder) with
    `hW : Derivable (C.axioms ∪ A) Δ (wigS σ)`, the guarded non-contingency of every `AForm k`,
    given that its variables are numbers;
  - `r7_necessityOfArithmetic_of_wig`: for a sentence, `Δ ⊢ □(I_σ → A) ∨ □(I_σ → ¬A)`;
  - `r7_entails_necessityOfArithmetic`: if `C ∪ A ⊢ wigS σ` at every closed `σ`, then
    `A ⟹ necessityOfArithmetic`; the four records are one-line applications.
  - `#classicism_check` of the shallow steps (gate and axioms).
* `Tools/R7Coerce.lean`: `#r7_coerce_premises`. The translator quotes a principle used as a
  premise inside a derived lemma with its order operations (`incl`, `boxAt`) unreduced, while
  `P.X.quoted` has them reduced, so `Theorem.ax ⟨σ, hσ, rfl⟩` does not typecheck against such a
  premise (this is what `#classicism_entails` handles internally with `convertDeriv`). The command
  restates a σ-parametric `.derivable` with the schema instances as its premises, using the same
  `convertDeriv` under the type parameters. Reusable for any derived lemma that is not record-shaped.
* `MapR7.lean`: the four `map_cert` certificates; imported at the end of `Classicism.lean`.

Note for the merge: `Results/Research/GuardedArithmetic.lean` (base, used by
`RecurrentArithmetic.lean`) already has a guarded induction of the same kind in `C⁻`, with the
guarded Barcan formula and `□(G → I*)` as context hypotheses and the disjunction itself as the
induction invariant (`sentence_agreement`). It is fixed to `C⁻` and to those two hypotheses, and
was not wired to any record. `R7ArithmeticHyp.lean` is independent of it (written before I found it),
works over any `C ∪ A` and hypothesis list, derives `□(I_σ → I*_σ)` itself, and its hypothesis
is the single sentence `wigS σ`. The two could be unified later; I did not touch the research file.

## Lean status after this branch

* Records: the four above, `stated` → `verified`.
* Arguments, models: none changed. **New certified model verdicts: 0.** These results are
  implications; certifying more verdicts that use Necessity of Arithmetic in models needs the
  semantic side (R1's remit).

`lean-check` (base → now):

    verified proofs: 687/1411  →  691/1411
    model verdicts: 2728 stated, 2728 verified, in 150 models; 2645 of them from arguments  (unchanged)
    argument verdicts: 105 stated, 105 verified, in 91 arguments  (unchanged)
    classicism: OK (pending proofs remain)

`validate classicism`: OK (177 principles, 728 results, 683 models). `selftest`: OK.
Statement coverage: `pmap lean classicism` regenerates `Statements.lean` unchanged; every
`/-- \`id\`` header of the base commit's `Statements.lean` is still generated (0 missing).

## Skipped, and why

The analytical records of L5's list do not reduce to arithmetic by this induction alone; each
needs real-number structures in the shallow layer.

* `necessary-transversal-and-necessity-of-analysis-imply-necessity-of-arithmetic`: needs (i) a real
  number structure built from the Frege numbers' haecceities and Transversal's representatives,
  with `Anal.Real` proved of it; (ii) the translation of arithmetical into analytical sentences
  (`AForm → SForm`) and its preservation lemma along the haecceity map, a two-sorted induction
  over formulas; (iii) the Necessity of Analysis applied to the translation. The guarded machinery
  here would supply the final step (`NCg`-style relativisation), but not (i)–(ii).
* `analytic-necessitism-and-transversal-imply-arithmetic-necessitism`,
  `analytic-necessitism-and-countable-boolean-completeness-imply-arithmetic-necessitism`: their
  last step is the transfer of weak inextensibility along a matching of zeros and successors,
  which `r7_wig_of_rigid` now does in general (from any rigid, necessarily Peano structure of
  numbers). Still missing: the real number structure (as above) and a shallow statement of
  Analytic Necessitism (it exists only as a deep `AxiomSet`; the translator cannot take it as a
  hypothesis, as L5 noted), and the rigid structure's numbers as a `ν`-type to compare with.
* `analytic-necessitism-and-necessary-potential-infinity-t-imply-possible-infinity-t`: depends on
  the previous record.
* The second-order analysis records and `no-pure-contingency-implies-necessity-of-second-order-analysis`:
  need the induction over `SForm` (Lemmas 1–3 of the write-ups) and categoricity
  (`real-structures-isomorphic`), as `ANALYSIS_REPORT.md` describes. The design of
  `R7ArithmeticHyp.lean` (hypotheses in the context, steps instantiated at closed vocabulary then
  at ≤ 3 object terms) carries over to `SForm`, with a second-order quantifier step.
* `possibility-and-necessity-of-arithmetic-incompatible`: needs incompleteness for `C` or a model
  with two arithmetics (unchanged from L5).

## Records found wrong

None. All four records are `status: proved`; their premises say what the proofs use. For the
Potential Infinity records the Lean proof takes a different route from the prose (above), and for
Pure B the case where `I_σ` fails is handled inside the box rather than by cases at the
metalevel; neither is a defect of the record.

## Build

* Full library from the base (cache of Mathlib, everything else built): 2225 s (~37 min), with
  default lake parallelism; peak memory used on the machine about 13.0 GB (sampled every 10 s
  with `free`).
* Incremental build of the R7 modules: 70 s; `R7ArithmeticHyp.lean` alone 65 s (the `∀` case of
  the induction needs `maxHeartbeats 4000000`), peak under 1.3 GB.
* `lean-check classicism --update`: 42 s on the built library.
