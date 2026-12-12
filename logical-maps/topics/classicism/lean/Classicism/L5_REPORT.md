# L5: the arithmetic/analysis chain and the Maximalism/Possibility incompatibilities

Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 12 December 2026, on branch
`cloud/l5-arithmetic-analysis` (base `63d93d0f`, with `cloud/l4-older-results` merged as
permitted; that merge brings the L1 definitions commit `9c80c80b`).

## Outcome

12 records are now `lean: verified` (set by `lean-check --update`): the 7 of part A and 5 of part
B. The other 33 records of part B are still `lean: stated`. Every one of them has `status: proved`
(none is a conjecture), and for each the section *Skipped* names the missing lemma or piece of
machinery. None of the prose proofs I formalized turned out to be wrong, and no statement was
changed.

## Where things are

All new Lean is in new files. The shared hand-written files have one appended block each.

| file | content |
| --- | --- |
| `Syntax/VecClosedTypes.lean` (new) | **the general lemma L1 found missing**: vectorization keeps a term in the paper's language. `Ty.closedOn`/`RTy.closedOn`/`Term.closedOn p` (every type closed but for the type variables `p` admits, a `Bool` computed by evaluation); `Term.vecData_closedTypes`/`Term.vec1_closedTypes`: if `θ` gives each admitted variable a list of closed types, `t.vec1 θ hc` has only closed types. The proof is a logical relation on the readable translation's views (`Ty.VecOK`, mirroring `Ty.VecSound`), with `closedTypes` lemmas for `appBlock`, `lamBlock`, `forallBlock`, `existsBlock`, `eqBlock`, `allC`, `exC`, `eqC`, `Terms.vars`, renaming and `Terms.cast` (suffix `_of`; `closedTypes_forallBlock`/`existsBlock` already exist in `Syntax/WitnessedPossibility.lean` in `Bool`-equation form). `AxiomSet.listSchema_closedTypes_of q (by decide)` gives `ClosedTypes` of a principle's list schema from the evaluation of `closedOn (· == 0)` on `q (.var 0)`. |
| `Tools/Coerce.lean` (new) | `#classicism_coerce new := old to q`: moves a derivation `old : Theorem Ax p` to a convertible sentence `q`, through the translator's own conversion certificate (`Translate.coerce`: shadows normalized at the meta level, `Conv.of_nf` only where the trees differ). It was needed because `Conv.of_nf 8 _ _ rfl` on the whole Forcing Possibilism sentence (quoted by `#classicism_quote_term`, `StoneMP.MPAt.term`) timed out at 4 000 000 heartbeats. |
| `Results/Records/L5.lean` (new) | the three boxed finite-rigidity records (shallow) |
| `Results/Other/L5Witnesses.lean` (new) | Maximalism (pure) against Self-atoms are atoms at `t`: principles `P.TopAtom`, `P.AtMostOneIndividual`, `P.TopAtomOne`, `P.TopAtomMany` (quoted here by `#classicism_schema`), the shallow lemma `topAtom_selfAtoms_contra` and its `□` forms, the two consistency facts in `Interp.ofDomain Unit` and `Bool`, and the three inconsistencies |
| `Results/Other/L5Forcing.lean` (new) | Forcing Possibilism against Atomlessness: the two-element algebra `B2`/`E2` is a complete Boolean algebra (`cba_two`) and small (`small_two`), `mp_atomlessness_contra : StoneMP.MPAt Prop → P.Atomlessness → False`; `Term.ofPure_pure`, `ofPure_revisedMP_subset`, and `atomlessness_revisedMP_inconsistent` |
| `Results/Other/L5Infinity.lean` (new) | Distinctness Maximalism gives the Infinity schema at `t`, by completeness: `henkin_count_iff` (in `Henkin.model (Fin (m+1))` there are at least `k` individuals iff `k ≤ m+1`), `not_theorem_eq_count`, `distinctness_entails_infinityT` |
| `Certified/L5.lean` (new) | `#classicism_audit`, `#classicism_types_audit`, `#classicism_entails_audit` of `Records/L5`; `#classicism_check` and `#classicism_types` of the four shallow lemmas behind the incompatibilities |
| `MapL5.lean` (new) | the list-schema `ClosedTypes` lemmas `P.Finite{Rigidity,WeakRigidity,Inextensibility,WeakInextensibility}.listSchema_closedTypes`, the meta-level entailments, and the 12 certificates (`Classicism.Map.*`), under the comment `-- cloud/l5-arithmetic-analysis (12 December 2026)` |
| `Classicism.lean` | `import Classicism.MapL5` appended, under the same comment |
| `results/*.yaml` | `certificate.lean_ref` added to the 12 records; statuses written by `lean-check --update` |

`Statements.lean`, `ModelStatements.lean` and `MapDerived.lean` were not edited, and
`pmap.py lean classicism` regenerates `Statements.lean` with no diff. `map/index.json` was updated
by `lean-check --update`.

## Records and their Lean status

### Part A

| record | status | proof |
| --- | --- | --- |
| `necessary-finite-rigidity-implies-necessary-rigid-power` | **verified** | L4's `finite_rigidity_implies_rigid_power` necessitated, then `K`; list-form certificate, every relational type by `schema_subset_args` |
| `necessary-finite-weak-rigidity-implies-necessary-tame-rigidity` | **verified** | the same, from `finite_weak_rigidity_implies_tame_rigidity` |
| `necessary-finite-weak-rigidity-implies-necessary-weakly-rigid-power` | **verified** | the same, from `finite_weak_rigidity_implies_weakly_rigid_power` |
| `no-pure-contingency-and-finite-rigidity-imply-necessary-finite-rigidity` | **verified** | `npc_union_entails_box_pure` with `P.FiniteRigidity.listSchema_closedTypes`; the boxed list instance is the box of the list instance by `rfl` |
| `no-pure-contingency-and-finite-weak-rigidity-imply-necessary-finite-weak-rigidity` | **verified** | the same |
| `no-pure-contingency-and-finite-inextensibility-imply-necessary-finite-inextensibility` | **verified** | the same |
| `no-pure-contingency-and-finite-weak-inextensibility-imply-necessary-finite-weak-inextensibility` | **verified** | the same |

### Part B, proved

| record | status | proof |
| --- | --- | --- |
| `maximalism-incompatible-with-self-atoms-are-atoms-t` | **verified** | the record's argument. `p := Atom_t(⊤)`; `p ∧ E` and `p ∧ ¬E` hold in the full Henkin models on `Unit` and `Bool` (with `E := ∀x y. x = y` in place of the record's `∃x∀y. y = x`), so Maximalism makes both possible (`maximalist_entails_possibility`); in `C⁻`, `p` is a self-atom, an atom by the principle, and the two possible propositions below it are both `p`, so `□(p → E)` and `□(p → ¬E)`, against `◇p` |
| `possibility-and-necessary-self-atoms-are-atoms-t-incompatible` | **verified** | the same with `T` |
| `possibility-and-necessary-self-atoms-are-strong-atoms-t-incompatible` | **verified** | the same with `T` and `atom_of_satom_rel`. The record's own route (a failure in `full-free-monoid-glued-constants`) has no Lean verdict, and the record above makes it unnecessary |
| `atomlessness-incompatible-with-forcing-possibilism` | **verified** | the record's argument at `σ = t`. `B₂ := λp. p = ⊥ ∨ p = ⊤` ordered by `≤` is a complete Boolean algebra (suprema and infima by cases on `⊤ ∈ X`, `⊥ ∈ X`; joins, meets and complements are `∨`, `∧`, `¬`, by uniqueness of bounds) and is small: a part `Y` of `B₂` with `Ordinal ≺ Y` is nonempty, and is not power-closed, since the power of `∅` (one member) or of `{⊥}` (two members) would be a part of `Y` not smaller than `Y`. Forcing Possibilism then gives `p` with exactly the images of `⊥`, `⊤` below it; `p ≠ ⊥`, and Atomlessness's `q` makes `⊥, q, p` three. The derivation is moved to `StoneMP.MPAt.term (.rel .t)` by `#classicism_coerce`, and `revisedMP Sig` includes the pure schema read in `Sig` (`Term.ofPure_pure`) |
| `pure-distinctness-implies-infinity-t` | **verified** | the record's numeral-by-numeral argument, semantically: `A_k` (at least `k` individuals) and `A_j` differ in `Henkin.model (Fin k)`, so `C ⊬ A_k = A_j` and Distinctness Maximalism has `A_k ≠ A_j`; in every model of it `A_1, …, A_n` are `n` distinct propositions (`holds_count`), and completeness (`Completeness.theorem_of_valid`) gives the instance. The record uses "exactly `k`"; "at least `k`" does the same work |

## Skipped, and why

All 33 are `status: proved`. Grouped by what is missing.

**Gödel's incompleteness theorem for C, or a Lean model with two arithmetics.** These need a
closed pure `A` (arithmetical, analytical, or CH) such that `I ∧ A` and `I ∧ ¬A` (or the analytical
analogues) are both consistent with `C`. Lean has no incompleteness theorem for `C` (recursive
enumerability, representability, the diagonal lemma), and no Lean model of `C` whose number
structures disagree on an arithmetical sentence. The models the map cites,
`coalesced-two-extensional-arithmetics-root`, `stone-terminals-disagreeing-arithmetic`,
`coalesced-analytic-agreement-disagreeing-arithmetic` and `full-boolean-valued-atom-and-atomless`,
have no `lean:` block.
- `possibility-and-necessity-of-arithmetic-incompatible`
- `possibility-and-countable-boolean-completeness-incompatible`: this one also needs Goodsell's
  Theorem 9, below.
- `maximalist-distinctness-incompatible-with-rigid-comprehension`: also needs Theorem 9.
- `maximalism-incompatible-with-necessity-of-analysis`
- `maximalism-incompatible-with-non-contingency-of-ch`: CH needs a Boolean-valued forcing model in Lean.
- `mathematical-possibilism-and-relational-choice-incompatible-with-non-contingency-of-ch`
- `pure-maximalism-and-countable-boolean-completeness-t-incompatible`: Rosser's theorem, and the S5
  model of finitely supported relations with its labels `J(n)`.

**Induction over arithmetical formulas relative to a hypothesis.** The existing induction
`nc_of_aform` (`Results/SentenceSchemas/ArithmeticMeta.lean`) builds derivations of `NC(A)` in
`C5Ax` from global theorems (BF and ND at the number type, and B). These records need the same
induction where those facts hold only under a hypothesis: the numbers are rigid (Arithmetic
Necessitism under `□I*_σ`), or Countable Boolean Completeness supplies Barcan for numerical
quantifiers. The induction would carry that hypothesis in the derivation's context, with new
shallow step lemmas: weak inextensibility for `∀`, persistence for `∃`, Goodsell's Lemma 4 for
atoms. The potential-infinity forms also need the Peano isomorphism between the Frege numbers of
two counting types, to carry a verdict from one type to another.
- `arithmetic-necessitism-and-pure-b-imply-necessity-of-arithmetic`
- `arithmetic-necessitism-and-necessary-potential-infinity-e-imply-necessity-of-arithmetic`
- `arithmetic-necessitism-and-necessary-potential-infinity-t-imply-necessity-of-arithmetic`
- `countable-boolean-completeness-implies-necessity-of-arithmetic` (Goodsell's Theorem 9)

**Real number structures, and induction over analytical formulas.** These are as
`ANALYSIS_REPORT.md` describes. Two pieces are missing:
- a derivation-building induction over `SForm` (Lemmas 1–3 of the write-ups: rigid relations among
  necessarily distinct elements, `Sum`/`Prod`, then every analytical formula, with the represented
  powers for second order);
- the categoricity theorem `real-structures-isomorphic`, with preservation of analytical sentences
  under isomorphism.

Several records also need a real number structure built in the shallow layer: from Frege numbers,
their haecceities, and transversal representatives or countable-completeness bounds, with
`Anal.Real` proved for it. Analytic Necessitism exists only as a deep `AxiomSet` (no shallow
`P.X`), so the translator cannot take it as a hypothesis. A shallow statement, bridged to
`analyticNecessitismAt σ` by `#classicism_coerce`, would be the way in.
- `analytic-necessitism-implies-necessity-of-analysis`
- `second-order-analytic-necessitism-implies-necessity-of-second-order-analysis`
- `no-pure-contingency-implies-necessity-of-second-order-analysis`
- `analytic-necessitism-and-transversal-imply-arithmetic-necessitism`
- `analytic-necessitism-and-countable-boolean-completeness-imply-arithmetic-necessitism`
- `analytic-necessitism-and-necessary-potential-infinity-t-imply-possible-infinity-t`: this
  depends on the previous record and on Goodsell's argument (`potential-infinity-and-possible-infinity`).
- `necessary-transversal-and-necessity-of-analysis-imply-necessity-of-arithmetic`: this also needs
  the translation of arithmetical into analytical sentences, with its preservation lemma.
- `atomicity-and-necessary-rigid-comprehension-imply-necessity-of-second-order-analysis`
- `c5-and-necessary-rigid-comprehension-imply-second-order-analytic-necessitism`: this also needs
  the rigid represented powers.
- `necessary-rigid-comprehension-rigid-power-and-necessary-{axiom,potential}-of-infinity-{e,t}-imply-necessity-of-second-order-analysis` (4 records)

**A model of C in Lean, or the evaluation of a sentence in one.**
- `maximalist-distinctness-incompatible-with-necessary-five-implies-two-hat-necessity`: this needs
  a Lean model where 5-necessity ⇒ two-hat necessity fails. The record's model,
  `paired-individuals-two-object`, has no `lean:` block. An engine query found no model with a
  `lean:` block where the failure is derivable.
- `maximalism-incompatible-with-intensional-choice`: this needs `Q` consistent. `Q` is true in
  `symmetry-constrained-full-point-and-three`, which has no Lean model.
- `maximalism-incompatible-with-modalized-relational-choice`: `symmetric-class-reflecting-surjections`
  is in Lean (`SymIdeal.classReflect`). But evaluating the record's `P` there, that no functional
  relation takes each individual to one contingently distinct from it, is new model theory about the
  symmetric ideal's supports at type `e → e → t`.
- `maximalist-distinctness-incompatible-with-atomicity-t`: this needs the Jech–Shelah rigid
  complete Boolean algebra model.
- `pure-possibility-implies-axiom-of-infinity-t`: `Π` is true at the root of
  `coalesced-all-finite-individual-domains` (in Lean), but its evaluation there (possibility over
  the components, finite cardinalities) is not. The write-up's six lemmas (finite cardinalities
  identical or necessarily disjoint, injectivity of `g`) are not in the shallow layer.

**Other.**
- `forcing-possibilism-implies-axiom-of-infinity-t`: the two-element case is done
  (`L5Forcing.small_two`, `cba_two`). The general case needs the power-set algebra of `N` propositions
  at type `tt` as a complete Boolean algebra, smallness of every finite carrier, and `2^N > N` for
  internal finite cardinalities. That is finite cardinal comparison in the shallow layer; L4's
  `FiniteRelations` gives Dedekind finiteness but no counting of power sets.
- `witnessed-possibility-implies-infinity-schema-t` and
  `witnessed-possibility-and-no-pure-contingency-imply-necessary-axiom-of-infinity-t`: these need
  the rank formulas `E_j^b(p)` as a metalanguage family of sentences with a signature constant, and
  for the second their internalization along the Frege numbers. Not attempted.
- `mathematical-possibilism-and-potential-infinity-e-incompatible-with-atomicity-t`: this needs the
  Cohen algebra over the inexact ordinals and Bacon's finite-power smallness lemma. Not attempted.

## Checks

- `#classicism_audit Classicism.Results.Records.L5`: 3/3 theorems pass, 3 in C⁻.
  `#classicism_types_audit`: 3/3 inside R. Entailment audit: "3 of 3 record theorems certified as
  entailments; 3 of 3 record theorems with a Ty-parameter certified in list form".
  `#classicism_check`/`#classicism_types` of `topAtom_selfAtoms_contra`, its two `□` forms and
  `L5Forcing.mp_atomlessness_contra`: all ✓, C⁻, type system ✓.
- `#print axioms` of the 12 certificates: `[propext, Quot.sound]`, except the three self-atom
  incompatibilities and `pure_distinctness_implies_infinity_t`, which use
  `[propext, Classical.choice, Quot.sound]` (meta-level case analysis in the Henkin models, and
  completeness). No `sorry`, no new axioms.
- Build: the full `lake build Classicism` after the L4 merge (before the L5 modules were imported)
  took 29 min 43 s (03:56:37–04:26:20 UTC) on 4 CPUs. Peak memory in use was 13 083 MiB (`free -m`,
  sampled every 10 s), and no module was killed. The L5 modules were then built incrementally, each
  well under a minute (`Results/Other/L5Forcing.lean` about 20 s, mostly `#classicism_derive`). The
  final `lake build Classicism` after the last change took 42 s:
  `Build completed successfully (2463 jobs)`.
- `python3 scripts/pmap.py lean-check classicism --update`:

```
  principle definitions: 177/177
  generated statements: 1411/1411
  verified proofs: 666/1411
  variants: 78/103 stated, 66 verified
  model verdicts: 883 stated, 883 verified, in 102 models; 800 of them from arguments
  argument verdicts: 61 stated, 61 verified, in 50 arguments
  updated Lean certificates after successful audit
classicism: OK (pending proofs remain)
```

- `pmap.py validate classicism`: `classicism: 177 principles, 728 results, 683 models — OK`.
  `pmap.py selftest`: `selftest OK`.
- Statement coverage: all 972 `/-- \`id\`` headers of the base commit's `Statements.lean` are
  still generated; there are 1468 now.
