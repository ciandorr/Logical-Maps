# The principles of analysis in Lean

Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 6 December 2026. Branch
`cloud/real-structures`.

The five principles of the map's Background section *Analysis* (`background/arithmetic.md`)
had no Lean definition. They now have one, in `Classicism/Certified/Analysis.lean`, wired as
each record's `lean_def`, and three of the results among them have Lean proofs.

## Definitions

All in `Classicism/Certified/Analysis.lean`.

| Background | Lean | kind |
| --- | --- | --- |
| $\operatorname{Real}_\sigma(N,0,S,X,E)$ | `Classicism.Anal.Real σ N z S X E`, quoted as `Anal.Real.term`; in the structure variables, `Meta.realF σ` | shallow, quoted (reflection checked) |
| $\operatorname{Sum}_{\mathfrak R}$, $\operatorname{Prod}_{\mathfrak R}$ | `Anal.Sum σ z S m n k`, `Anal.Prod σ z S m n k`, quoted | shallow, quoted |
| $\operatorname{RigidStr}(\mathfrak R)$ | `Anal.RigidStr σ N z S X E`, quoted; `Meta.rigidStrF σ` | shallow, quoted |
| $\operatorname{CH}(\mathfrak R)$ as displayed, with $\precsim$, $\approx$ | `Anal.CH σ N X`, `Anal.Inj`, `Anal.Bij`, quoted (reference only, see below) | shallow, quoted |
| $\forall\mathfrak R$, $\exists\mathfrak R$ | `forallBlock (strTys σ)`, `existsBlock (strTys σ)`: the five variables as a block, `N` outermost, `E` innermost (`strCtx σ`, `Str.vN` … `Str.vE`) | deep |
| $\operatorname{Rigid}$ at the type of $k$-ary relations | `Meta.rigidF` (Background/Rigidity's `Persistent ∧ Inextensible`, written with `inclR`/`boxR`) | deep |
| $\operatorname{RepPower}_k(\mathcal P,\mathfrak R)$ | `Meta.repPower N X k P`, with `Meta.dTuple N X k` $=\lambda\bar u.\bigwedge_i(Nu_i\lor Xu_i)$ | deep |
| analytical formulas | `Meta.SForm K` (kinds `AKind`, sorts `ASort`, variables `AVar`, terms `ATerm'`, tuples `AArgs`); first-order: `SForm.FirstOrder` | deep syntax |
| $A(\mathfrak R)$ | `SForm.read σ : SForm K → Formula pure (actx σ K)` | deep |
| CH as an analytical sentence | `Meta.chSentence : SForm []` (with `chInj`, `chBij`) | deep syntax |
| Analytic Necessitism | `Meta.AxiomSet.analyticNecessitism` (instances `analyticNecessitismAt σ`) | `AxiomSet Signature.pure` |
| Second-Order Analytic Necessitism | `Meta.AxiomSet.secondOrderAnalyticNecessitism` (`secondOrderAnalyticNecessitismAt σ n`, `n ≥ 1`) | `AxiomSet Signature.pure` |
| Necessity of Analysis | `Meta.AxiomSet.necessityOfAnalysis` (`analysisInstance σ A`, `A.FirstOrder`) | `AxiomSet Signature.pure` |
| Necessity of Second-Order Analysis | `Meta.AxiomSet.necessityOfSecondOrderAnalysis` (`analysisInstance σ A`) | `AxiomSet Signature.pure` |
| Non-contingency of CH | `Meta.AxiomSet.nonContingencyOfCH` (`analysisInstance σ chSentence`) | `AxiomSet Signature.pure` |

Each principle ranges over closed `σ`, as `necessityOfArithmetic` does, and its `lean_def` is
`(Classicism.Meta.AxiomSet.ofPure Classicism.Meta.AxiomSet.<name>)`. `Statements.lean` was
regenerated with `python3 scripts/pmap.py lean`, and `topic.yaml`'s `lean.imports` now lists
`Classicism.Certified.Analysis`.

There are no shallow `P.<Name>` statements for the five principles: the two necessity schemas
and Second-Order Analytic Necessitism are indexed by sentences or by an arity bound, which a
shallow statement cannot quantify over, and Analytic Necessitism is kept deep so that the drop
from its second-order form is a short derivation between sentences built by the same
functions. The vocabulary they use is shallow and quoted, as `Arith.N`, `Arith.Sum` and
`Arith.Prod` are for the Necessity of Arithmetic.

## Choices

1. **Structure variables as a block.** `∀𝔑`/`∃𝔑` are `forallBlock`/`existsBlock` over
   `[σt, σ, σσt, σt, σσt]`, so the block rules of `Syntax/Blocks.lean` (`exEBlock`,
   `exIBlock_vars`) apply.
2. **Real number structures.** `Anal.Real` is the Background's four clauses, with these
   readings: "S holds only of instances of N" as `S m n → N m ∧ N n`; "each instance of N bears
   it to exactly one thing" as existence and uniqueness of an `S`-successor; "N is the least
   property containing 0 and closed under S" as `N 0` (above) and the induction clause
   `∀Y. Y0 → (∀m n. Ym → Smn → Yn) → ∀n. Nn → Yn` (closure of `N` under `S` follows from the
   first clause).
3. **Analytical sentences.** Terms: number terms are `0` or number variables, real terms real
   variables (no successor terms; successor enters as the atom `Smn`, as in the Background).
   Atoms `Smn`, `Sum`, `Prod`, `Enx`, `m = n` (numbers), `x = y` (reals), `R ū`; connectives
   `¬ ∨ ∧`; `∀n ∈ N`, `∀x ∈ X` read as `∀n. Nn → …`, `∀x. Xx → …`; and `∀R` unrestricted,
   over all of `σ → … → σ → t`. **Relation variables** carry their place sorts in their kind
   (`AKind.rel s l`, places `s :: l`, so arity ≥ 1), and an atom `R ū` must have terms of those
   sorts (`AArgs K (s :: l)`); the variable's object type does not depend on the sorts. Arity 0
   (propositional variables) is excluded, reading "relations of any finite arity" as positive
   arity. A **first-order** sentence is a second-order one with no relation variable
   (`SForm.FirstOrder`), so the reading of a first-order sentence is literally its reading as a
   second-order one.
4. **CH.** `non-contingency-of-ch` is the instance of the necessity schema at the specific
   second-order sentence `chSentence`: `∀Y. Y ≾ N ∨ Y ≈ X`, `Y` a relation variable with one
   place for reals, `≾` and `≈` as functional, injective (and, for `≈`, surjective) relations
   between the relevant sorts, every real quantifier restricted to `X`. This makes
   NSOA ⇒ NCCH an inclusion of axiom sets. The Background's displayed form is kept as
   `Anal.CH` for reference (see "Remarks on the definitions", 1).
5. **Second-Order Analytic Necessitism.** The instance at `σ`, `n` is
   `◇∃𝔑. Real(𝔑) → ∃𝔑. (RigidStr(𝔑) ∧ □Real(𝔑)) ∧ ∃𝒫₁. RepPower₁(𝒫₁) ∧ ∃𝒫₂. … ∃𝒫ₙ. RepPowerₙ(𝒫ₙ)`:
   the record's prenex `∃𝔑 𝒫₁ … 𝒫ₙ` with each `∃𝒫ₖ` moved inward past conjuncts not
   mentioning it, which is logically equivalent. `n ≥ 1` as in the record.
6. **Represented powers.** `RepPower_k(𝒫, 𝔑) := Rigid(𝒫) ∧ (∀Q. 𝒫Q → Rigid(Q) ∧ Q ⊆ D^k) ∧
   □∀R ∃Q. 𝒫Q ∧ (D^k ∧ Q) ≡ (D^k ∧ R)`, with `⊆` and `≡` the pointwise inclusion and
   coextensiveness constants (`inclR`, `coextR`); `(D^k ∧ Q)ū ↔ (D^k ∧ R)ū` for all `ū` is the
   Background's `∀ū. ⋀Duᵢ → (Qū ↔ Rū)` in another propositional form.
7. **Necessity schemas.** The instance at `σ` and `A` is
   `□∀𝔑. Real_σ(𝔑) → A(𝔑) ∨ □∀𝔑. Real_σ(𝔑) → ¬A(𝔑)`, exactly the records' `formal`.

## Proofs

In `Certified/Analysis.lean`, with Map wrappers in `Classicism/Map.lean` (`map_cert`):

| record | Lean | how |
| --- | --- | --- |
| `second-order-analytic-necessitism-implies-analytic-necessitism` | `Meta.secondOrderAnalyticNecessitism_entails_analyticNecessitism`, `Map.second_order_analytic_necessitism_implies_analytic_necessitism` | the instance at `σ` and `n = 1`, under the same antecedent, then `∃`-block monotonicity (`Derivable.existsBlock_mono`) dropping the conjunct with the powers |
| `necessity-of-second-order-analysis-implies-necessity-of-analysis` | `Meta.necessityOfSecondOrderAnalysis_entails_necessityOfAnalysis`, `Map.necessity_of_second_order_analysis_implies_necessity_of_analysis` | inclusion of axiom sets |
| `necessity-of-second-order-analysis-implies-non-contingency-of-ch` | `Meta.necessityOfSecondOrderAnalysis_entails_nonContingencyOfCH`, `Map.necessity_of_second_order_analysis_implies_non_contingency_of_ch` | inclusion of axiom sets |

Not attempted, as they need substantial new formal mathematics:

- `analytic-necessitism-implies-necessity-of-analysis` and
  `second-order-analytic-necessitism-implies-necessity-of-second-order-analysis`. Their
  write-ups need (a) Lemmas 1–3 (atomic facts of rigid relations among necessarily distinct
  elements are non-contingent; so are `Sum` and `Prod` by induction along the structure; and
  then every analytical formula, by induction on the formula, with the quantifier steps using
  rigidity of `N`, `X` and, for the second-order case, the represented powers), carried out as
  object-language derivations in C, uniformly in the sentence; and (b) the theorem
  `real-structures-isomorphic` (any two real number structures agree on every analytical
  sentence), to pass from the rigid structure to all structures in every world. Each is a
  derivation-building induction over `SForm`, plus a categoricity proof inside C; neither the
  shallow translator (one fixed sentence per theorem) nor the existing block rules give them
  directly.
- `maximalism-incompatible-with-non-contingency-of-ch` and
  `maximalism-incompatible-with-necessity-of-analysis`. Both rest on the consistency with C of
  a closed sentence, witnessed by a model in which CH, or a first-order sentence encoding
  `Con(T)`, takes different values in two components
  (`full-boolean-valued-atom-and-atomless`, `coalesced-two-extensional-arithmetics-root`). A
  Lean proof needs those models' semantics in Lean together with the evaluation of real number
  structures and of CH (a Boolean-valued forcing argument), or of an arithmetised consistency
  statement, in them. That is new model theory, not a short proof.

## Remarks on the definitions

1. **The displayed CH is not literally an analytical sentence.** The Background writes
   $\operatorname{CH}(\mathfrak R)$ as
   $\forall Y^{\sigma t}.(\forall x.\,Yx\to Xx)\to(Y\precsim N\lor Y\approx X)$ and calls it a
   second-order analytical sentence, but `∀x` there is unrestricted, while the analytical
   language quantifies over reals only by `∀x ∈ X`. The analytical rendering drops the
   antecedent and reads `Y` on the reals: `∀Y. Y∩X ≾ N ∨ Y∩X ≈ X` with `Y∩X` the relativized
   quantifiers. In C the two are equivalent (given `Y ⊆ X`, `Y` and `Y∩X` are coextensive and
   relations witnessing `≾`/`≈` transfer; conversely `λu. Yu ∧ Xu` is a subproperty of `X`), so
   the principle is unaffected, but the displayed form is not itself in the language it is said
   to belong to. Not proved in Lean.
2. **`≾` and `≈` are left informal** in the Background ("some relation is an injection"); the
   map now reads them as: a relation taking each `Y` to exactly one `Z`, distinct `Y`s to
   distinct `Z`s (and, for `≈`, onto). With choice the weaker "total and injective" reading is
   equivalent; without it the functional reading is the standard one.
3. **Arity.** "Relations of any finite arity" is read as positive arity; propositional
   variables would add nothing within one world but are excluded to keep the syntax as stated.
4. **Second-order sentences can mention the structure's `0` only as a number term**, and
   identity only within a sort, as the Background specifies; there is no mixed `n = x`. Since a
   number may also be a real, a sentence cannot ask whether it is; this matches the Background
   and is invariant under the isomorphisms of `real-structures-isomorphic`, as it should be.

No record's mathematical content was changed.

## Lean status

`python3 scripts/pmap.py lean-check classicism --update`, after a full build of `Classicism`:

```
classicism: building Classicism …
classicism: OK (pending proofs remain)
```

The three proofs export only `propext` and `Quot.sound` (`#print axioms` on the Map
wrappers); no `sorry`, no new axioms.

**Verified** (`lean: verified`, set by `--update`):

- `second-order-analytic-necessitism-implies-analytic-necessitism`
- `necessity-of-second-order-analysis-implies-necessity-of-analysis`
- `necessity-of-second-order-analysis-implies-non-contingency-of-ch`

**Newly stated** (`none` → `stated`): every other result whose premises or conclusion
include one of the five principles:

- `analytic-necessitism-and-countable-boolean-completeness-imply-arithmetic-necessitism`
- `analytic-necessitism-and-necessary-potential-infinity-t-imply-possible-infinity-t`
- `analytic-necessitism-and-transversal-imply-arithmetic-necessitism`
- `analytic-necessitism-implies-necessity-of-analysis`
- `atomicity-and-necessary-rigid-comprehension-imply-necessity-of-second-order-analysis`
- `c5-and-necessary-rigid-comprehension-imply-second-order-analytic-necessitism`
- `mathematical-possibilism-and-relational-choice-incompatible-with-non-contingency-of-ch`
- `maximalism-incompatible-with-necessity-of-analysis`
- `maximalism-incompatible-with-non-contingency-of-ch`
- `necessary-rigid-comprehension-rigid-power-and-necessary-axiom-of-infinity-e-imply-necessity-of-second-order-analysis`
- `necessary-rigid-comprehension-rigid-power-and-necessary-axiom-of-infinity-t-imply-necessity-of-second-order-analysis`
- `necessary-rigid-comprehension-rigid-power-and-necessary-potential-infinity-e-imply-necessity-of-second-order-analysis`
- `necessary-rigid-comprehension-rigid-power-and-necessary-potential-infinity-t-imply-necessity-of-second-order-analysis`
- `necessary-transversal-and-necessity-of-analysis-imply-necessity-of-arithmetic`
- `no-pure-contingency-implies-necessity-of-second-order-analysis`
- `second-order-analytic-necessitism-implies-necessity-of-second-order-analysis`

Also 171 model records. Their statements had been skipped while some principle in their
verdicts had no Lean definition, and `Statements.lean` grew from 829 to 1353 declarations:

`absorbing-entrance-hyperfinite-group`, `absorbing-entrance-swappable-pairs`, `atomic-partial-multiset-site-with-return`, `boolean-retraction-disagreeing-arithmetic`, `boolean-retraction-fixed-ch`, `boolean-valued-cohen-with-fixed-analysis`, `boolean-valued-collapse-without-new-reals`, `bounded-partial-injections-logical-necessity`, `bounded-partial-injections`, `cantor-entrance-to-nonstandard-cantor-arithmetic`, `cardinal-ideal-retraction-with-cohen-returns`, `cardinal-ideal-retraction-with-continuum-collapse`, `closed-cohen-forcing-with-free-words`, `coalesced-all-finite-individual-domains`, `coalesced-all-maps-and-countable-s5-root`, `coalesced-analytic-agreement-disagreeing-arithmetic`, `coalesced-constant-indexed-root`, `coalesced-definable-root-signature`, `coalesced-definable-root-unary-signature`, `coalesced-definable-root`, `coalesced-finite-support-involution`, `coalesced-finite-support-rigid-root`, `coalesced-maximalist-root`, `coalesced-pinned-interpretations-root`, `coalesced-pinned-substitutions-ch-root`, `coalesced-pinned-substitutions-nonstandard-root`, `coalesced-pinned-substitutions-one-world-root`, `coalesced-pinned-substitutions-root`, `coalesced-pinned-substitutions-truncations-root`, `coalesced-single-individual-root`, `coalesced-substitutions-fullest-root`, `coalesced-swappable-pairs-root`, `coalesced-two-extensional-arithmetics-root`, `coalesced-two-extensional-ch-models-root`, `cofinite-entrance-idempotent`, `countable-entrances-with-finite-ideal-returns`, `countable-ideal-retraction`, `countable-terminal-fan-new-individual`, `countable-words-supported-pair-flips`, `countably-many-sections`, `countably-pinned-partial-injections`, `entrance-to-one-nonstandard-classical`, `entrance-to-one-nonstandard-group`, `finite-cohen-forcing-with-free-words`, `finite-support-cantor-fan`, `finite-support-dyadic-roundings`, `finite-support-identity-or-collapse-surjections`, `finite-support-identity-or-collapse`, `finite-support-monotone-maps`, `finite-support-monotone-surjections`, `finite-support-pair-injections-or-collapses`, `finite-support-permutations-and-doubled-points`, `finite-support-permutations`, `finite-support-sections-and-projection`, `finite-support-single-flip-sections`, `finite-support-truncated-shifts`, `finite-support-truncations`, `finite-support-two-object-all-maps-at-singleton`, `finite-support-two-object-all-maps`, `finite-witness-trees-over-diagonal-ultrapowers`, `free-witness-words-over-diagonal-ultrapowers`, `free-words-over-disagreeing-arithmetics`, `free-words-over-infinite-arithmetic-shifts`, `free-words-supported-pair-flips`, `full-boolean-valued-atom-and-atomless`, `full-boolean-valued-atom-and-cohen-real`, `full-double-retraction-glued-constants`, `full-free-monoid-glued-constants-singleton`, `full-free-monoid-glued-constants`, `full-free-product-glued-constants`, `full-henkin-finite-base`, `full-henkin-infinite-base`, `full-henkin-singleton-base`, `full-idempotent-monoid`, `full-involution-group`, `full-monoid-ac-equals-bc`, `full-omega-chain-new-individuals`, `full-permutation-group-infinite-set`, `full-retraction-independent-constants`, `full-surjection-monoid`, `full-three-object-fork`, `full-two-object-chain-free-loop`, `full-two-object-chain-new-individual`, `full-two-object-chain`, `full-two-object-retract`, `functional-choice-over-atomic-partial-multiset-sites-two-returns`, `functional-choice-over-atomic-partial-multiset-sites`, `functional-choice-over-supported-stages`, `functional-choice-with-two-site-returns`, `graded-maps-with-a-preserved-pair`, `henkin-without-relational-choice`, `hyperfinite-retracts-of-infinite-sites`, `injective-entrances-to-old-and-new-individuals`, `integer-stages-with-decreasing-subgroups`, `iterated-ultrafilter-fronts`, `mixed-reduced-power-retraction`, `modalized-cohen-cloud`, `modalized-cohen-idempotent-sum`, `modalized-lottery-cloud`, `one-new-individual-upper-point`, `paired-individuals-two-object-surjective-at-v`, `paired-individuals-two-object-surjective`, `paired-individuals-two-object`, `paired-stages-with-zero-arrows`, `partial-embeddings-of-infinite-classes`, `partitioned-graded-maps-with-free-words`, `periodic-entrance-over-finite-cycles`, `periodic-integer-entrance`, `pinned-substitutions-over-rooted-components`, `principal-entrances-over-cardinal-ideals`, `principal-entrances-with-an-ultrafilter-return`, `principal-entrances-with-generic-returns`, `profinite-cosets-with-finite-stabilizers`, `profinite-s5-fixed-world`, `profinite-s5-regular-world`, `reduced-power-retraction`, `sequence-cover-reduced-retraction`, `split-return-between-two-permutation-sites`, `split-root-before-integer-stages`, `stationary-entrance-successor`, `stitched-ch-reversing`, `stitched-cohen-extension`, `stitched-countably-closed-collapse`, `stone-terminal-root`, `stone-terminals-disagreeing-arithmetic`, `stone-terminals-fixed-ch`, `stone-terminals-standard-arithmetic`, `stone-words-disagreeing-arithmetic`, `stone-words-fixed-ch`, `stone-words-standard-arithmetic`, `stonean-finite-terminals`, `supported-boolean-complete-component`, `supported-boolean-complete-predecessor`, `supported-pairs-descriptor-powers`, `supported-product-free-monoids-glued-constants`, `supported-product-surjections-glued-constants`, `symmetric-all-surjections`, `symmetric-boolean-prefix-recurrent-colours`, `symmetric-class-reflecting-surjections`, `symmetric-cohen-classes-disagreeing-arithmetic`, `symmetric-cohen-classes-with-new-numbers`, `symmetric-collapse-pair-and-point`, `symmetric-collapse-pair`, `symmetric-finite-compression-entrance`, `symmetric-infinite-classes-glued-constants`, `symmetric-infinite-classes`, `symmetric-integer-paired-stages`, `symmetric-permutations-infinite-classes`, `symmetric-qualitative-contrast-at-w1`, `symmetric-qualitative-contrast`, `symmetric-qualitative-links`, `symmetric-range-gap-without-actuality`, `symmetric-range-gap`, `symmetric-recurrent-colours`, `symmetric-surjections-free-words-glued-monoid-words-idempotent`, `symmetric-surjections-free-words-glued`, `symmetric-two-object-all-maps`, `symmetric-two-object-unpinned`, `symmetry-constrained-full-all-maps`, `symmetry-constrained-full-collapse`, `symmetry-constrained-full-point-and-three-forward`, `symmetry-constrained-full-point-and-three`, `three-object-diagonal-ultrapower`, `truncated-paired-stages`, `truncation-words`, `two-returning-sites-with-named-witnesses`, `ultralimit-fork`, `ultraproduct-finite-binary-trees`, `uncountable-words-supported-pair-flips`, `universal-actual-diagonal-tails`, `universal-boolean-retraction`

## Build

The machine had about 4 CPUs, about 15 GiB of memory and no swap. The first full
`lake build Classicism` (Mathlib from the cache, the library from scratch) ran for 1924 s and
peaked at 14.1 GB in use. `Classicism.Certified.Derivations`, an existing module, was killed
for memory (exit 137) under parallel load. A second `lake build Classicism` finished the
remaining modules in 624 s, peaking at 7.5 GB: `Build completed successfully (2435 jobs)`.
`Certified/Analysis.lean` alone elaborates in about 7 s. `pmap.py validate` printed
`classicism: 153 principles, 636 results, 649 models — OK`.
