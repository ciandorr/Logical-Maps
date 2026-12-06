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

(filled in below from `lean-check`)
