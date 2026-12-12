import Classicism.Models.SmallFull.Table

/-!
# Small full action models on finite categories

Members of the map's group `full-action-models` whose category is finite, each with one
individual (the records' setting), as composition tables (`SmallFull.Table`): the category, one
`decide` for its laws, and one for each condition on arrows the record says it meets. Arrows are
numbered with the identities first.

- `full-three-object-fork`: `h : W₀ → V`, `g₁, g₂ : V → U`, `g₁ ∘ h = g₂ ∘ h =: d`, at `W₀`;
- `full-diamond`: `hᵢ : W₀ → Vᵢ`, `gᵢ : Vᵢ → U`, `g₁ ∘ h₁ = g₂ ∘ h₂ =: d`, at `W₀`;
- `full-folded-involution`: `f : W₀ → W₁`, an involution `k` of `W₁` with `k ∘ f = f`, at `W₀`;
- `full-involution-with-exit`: an involution `k` of `R` and `f : R → T` with `f ∘ k = f`, at `R`;
- `full-two-object-retract-at-w1`: the retract `h : W₀ → W₁`, `j : W₁ → W₀`, `j ∘ h = 1`,
  `k := h ∘ j`, at `W₁` (the category of `full-two-object-retract`, there as sets and
  functions);
- `full-two-object-chain-new-individual`: the chain `Fin 2` (as in `full-two-object-chain`)
  with `{a}` at `W₀` and `{b, c}` at `W₁`, `a ↦ b` (`inclDe`: `{false} ⊆ Bool`).

Added 11 December 2026 by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr.
-/

namespace Classicism.Meta.Intensional

open CategoryTheory FullActionModels

namespace SmallFull

/-! ### The three-object fork -/

/-- Objects `W₀ = 0`, `V = 1`, `U = 2`; arrows `0, 1, 2` the identities, `3 = h : W₀ → V`,
`4 = g₁`, `5 = g₂ : V → U`, `6 = d = g₁ ∘ h = g₂ ∘ h : W₀ → U`. -/
abbrev forkTable : Table where
  nObj := 3
  nArr := 7
  src := ![0, 1, 2, 0, 1, 1, 0]
  tgt := ![0, 1, 2, 1, 2, 2, 2]
  ident := ![0, 1, 2]
  comp := ![![0, 0, 0, 3, 0, 0, 6],
            ![0, 1, 0, 0, 4, 5, 0],
            ![0, 0, 2, 0, 0, 0, 0],
            ![0, 3, 0, 0, 6, 6, 0],
            ![0, 0, 4, 0, 0, 0, 0],
            ![0, 0, 5, 0, 0, 0, 0],
            ![0, 0, 6, 0, 0, 0, 0]]

abbrev fork : VTable := ⟨forkTable, by decide⟩

/-- `full-three-object-fork`, at `W₀`. -/
noncomputable abbrev forkModel : Premodel Signature.pure fork.Ob := unitModel (0 : Fin 3)

theorem fork_nonidentity : forkModel.NonidentityArrow := fork.nonidentity _ _ _ (by decide)
theorem fork_unretracted : forkModel.UnretractedArrow := fork.unretracted _ _ _ (by decide)
theorem fork_nonepic : forkModel.NonepicArrow := fork.nonepic _ _ _ (by decide)
theorem fork_isolated : forkModel.ActualWorldIsolated := fork.isolated _ _ _ (by decide)
theorem fork_unique_retractions : forkModel.UniqueRetractionsEverywhere :=
  fork.unique_retractions _ _ _ (by decide)
theorem fork_finitely_many_everywhere : forkModel.FinitelyManyPropositionsEverywhere :=
  finitely_many_everywhere _ _ _
theorem fork_finitely_many : forkModel.FinitelyManyPropositions := finitely_many_of_finite _ _ _

/-! ### The diamond -/

/-- Objects `W₀ = 0`, `V₁ = 1`, `V₂ = 2`, `U = 3`; arrows `0–3` the identities, `4 = h₁`,
`5 = h₂`, `6 = g₁`, `7 = g₂`, `8 = d = g₁ ∘ h₁ = g₂ ∘ h₂`. -/
abbrev diamondTable : Table where
  nObj := 4
  nArr := 9
  src := ![0, 1, 2, 3, 0, 0, 1, 2, 0]
  tgt := ![0, 1, 2, 3, 1, 2, 3, 3, 3]
  ident := ![0, 1, 2, 3]
  comp := ![![0, 0, 0, 0, 4, 5, 0, 0, 8],
            ![0, 1, 0, 0, 0, 0, 6, 0, 0],
            ![0, 0, 2, 0, 0, 0, 0, 7, 0],
            ![0, 0, 0, 3, 0, 0, 0, 0, 0],
            ![0, 4, 0, 0, 0, 0, 8, 0, 0],
            ![0, 0, 5, 0, 0, 0, 0, 8, 0],
            ![0, 0, 0, 6, 0, 0, 0, 0, 0],
            ![0, 0, 0, 7, 0, 0, 0, 0, 0],
            ![0, 0, 0, 8, 0, 0, 0, 0, 0]]

abbrev diamond : VTable := ⟨diamondTable, by decide⟩

/-- `full-diamond`, at `W₀`. -/
noncomputable abbrev diamondModel : Premodel Signature.pure diamond.Ob := unitModel (0 : Fin 4)

theorem diamond_nonidentity : diamondModel.NonidentityArrow := diamond.nonidentity _ _ _ (by decide)
theorem diamond_unretracted : diamondModel.UnretractedArrow := diamond.unretracted _ _ _ (by decide)
theorem diamond_isolated : diamondModel.ActualWorldIsolated := diamond.isolated _ _ _ (by decide)
theorem diamond_finitely_many_everywhere : diamondModel.FinitelyManyPropositionsEverywhere :=
  finitely_many_everywhere _ _ _
theorem diamond_finitely_many : diamondModel.FinitelyManyPropositions :=
  finitely_many_of_finite _ _ _

/-! ### The folded involution -/

/-- Objects `W₀ = 0`, `W₁ = 1`; arrows `0, 1` the identities, `2 = f : W₀ → W₁`, `3 = k` the
involution of `W₁`, with `k ∘ k = 1` and `k ∘ f = f`. -/
abbrev foldedTable : Table where
  nObj := 2
  nArr := 4
  src := ![0, 1, 0, 1]
  tgt := ![0, 1, 1, 1]
  ident := ![0, 1]
  comp := ![![0, 0, 2, 0],
            ![0, 1, 0, 3],
            ![0, 2, 0, 2],
            ![0, 3, 0, 1]]

abbrev folded : VTable := ⟨foldedTable, by decide⟩

/-- `full-folded-involution`, at `W₀`. -/
noncomputable abbrev foldedModel : Premodel Signature.pure folded.Ob := unitModel (0 : Fin 2)

theorem folded_nonidentity : foldedModel.NonidentityArrow := folded.nonidentity _ _ _ (by decide)
theorem folded_unretracted : foldedModel.UnretractedArrow := folded.unretracted _ _ _ (by decide)
theorem folded_nonepic : foldedModel.NonepicArrow := folded.nonepic _ _ _ (by decide)
theorem folded_isolated : foldedModel.ActualWorldIsolated := folded.isolated _ _ _ (by decide)
theorem folded_unique_retractions : foldedModel.UniqueRetractionsEverywhere :=
  folded.unique_retractions _ _ _ (by decide)
theorem folded_finitely_many_everywhere : foldedModel.FinitelyManyPropositionsEverywhere :=
  finitely_many_everywhere _ _ _
theorem folded_finitely_many : foldedModel.FinitelyManyPropositions :=
  finitely_many_of_finite _ _ _

/-! ### The involution with an exit -/

/-- Objects `R = 0`, `T = 1`; arrows `0, 1` the identities, `2 = k` the involution of `R`,
`3 = f : R → T`, with `k ∘ k = 1` and `f ∘ k = f`. -/
abbrev invExitTable : Table where
  nObj := 2
  nArr := 4
  src := ![0, 1, 0, 0]
  tgt := ![0, 1, 0, 1]
  ident := ![0, 1]
  comp := ![![0, 0, 2, 3],
            ![0, 1, 0, 0],
            ![2, 0, 0, 3],
            ![0, 3, 0, 0]]

abbrev invExit : VTable := ⟨invExitTable, by decide⟩

/-- `full-involution-with-exit`, at `R`. -/
noncomputable abbrev invExitModel : Premodel Signature.pure invExit.Ob := unitModel (0 : Fin 2)

theorem invExit_nonidentity : invExitModel.NonidentityArrow := invExit.nonidentity _ _ _ (by decide)
theorem invExit_unretracted : invExitModel.UnretractedArrow := invExit.unretracted _ _ _ (by decide)
theorem invExit_returning : invExitModel.ReturningArrow := invExit.returning _ _ _ (by decide)
theorem invExit_unique_retractions : invExitModel.UniqueRetractionsEverywhere :=
  invExit.unique_retractions _ _ _ (by decide)
theorem invExit_finitely_many_everywhere : invExitModel.FinitelyManyPropositionsEverywhere :=
  finitely_many_everywhere _ _ _
theorem invExit_finitely_many : invExitModel.FinitelyManyPropositions :=
  finitely_many_of_finite _ _ _

/-! ### The retract, at its second object -/

/-- Objects `W₀ = 0`, `W₁ = 1`; arrows `0, 1` the identities, `2 = h : W₀ → W₁`,
`3 = j : W₁ → W₀`, `4 = k = h ∘ j`, with `j ∘ h = 1`, `k ∘ k = k`, `k ∘ h = h`, `j ∘ k = j`. -/
abbrev retractTable : Table where
  nObj := 2
  nArr := 5
  src := ![0, 1, 0, 1, 1]
  tgt := ![0, 1, 1, 0, 1]
  ident := ![0, 1]
  comp := ![![0, 0, 2, 0, 0],
            ![0, 1, 0, 3, 4],
            ![0, 2, 0, 0, 2],
            ![3, 0, 4, 0, 0],
            ![0, 4, 0, 3, 4]]

abbrev retractT : VTable := ⟨retractTable, by decide⟩

/-- `full-two-object-retract-at-w1`, at `W₁`. -/
noncomputable abbrev retractW1Model : Premodel Signature.pure retractT.Ob := unitModel (1 : Fin 2)

theorem retractW1_nonidentity : retractW1Model.NonidentityArrow :=
  retractT.nonidentity _ _ _ (by decide)
theorem retractW1_unretracted : retractW1Model.UnretractedArrow :=
  retractT.unretracted _ _ _ (by decide)
theorem retractW1_nonepic : retractW1Model.NonepicArrow := retractT.nonepic _ _ _ (by decide)
theorem retractW1_isolated : retractW1Model.ActualWorldIsolated := retractT.isolated _ _ _ (by decide)
theorem retractW1_unique_retractions : retractW1Model.UniqueRetractionsEverywhere :=
  retractT.unique_retractions _ _ _ (by decide)
theorem retractW1_finitely_many_everywhere : retractW1Model.FinitelyManyPropositionsEverywhere :=
  finitely_many_everywhere _ _ _
theorem retractW1_finitely_many : retractW1Model.FinitelyManyPropositions :=
  finitely_many_of_finite _ _ _

/-! ### The chain with a new individual -/

/-- `{a}` at `W₀` and `{b, c}` at `W₁`, `a ↦ b`: the individuals `{false} ⊆ Bool` growing to
`Bool`. -/
def chainNewS : Fin 2 → Set Bool := fun i => if i = 0 then {false} else Set.univ

theorem chainNewS_mono : Monotone chainNewS := by
  intro i j h
  by_cases hi : i = 0
  · by_cases hj : j = 0 <;> simp [chainNewS, hi, hj]
  · have hj : j ≠ 0 := fun hj => hi (le_antisymm (hj ▸ h) (Fin.zero_le i))
    simp [chainNewS, hi, hj]

/-- The individuals of `full-two-object-chain-new-individual`. -/
def chainNewDe : Fin 2 ⥤ Type := inclDe chainNewS chainNewS_mono

theorem chainNewDe_ne : ∀ W : Fin 2, Nonempty (chainNewDe.obj W) := fun W =>
  ⟨⟨false, by fin_cases W <;> simp [chainNewS]⟩⟩

/-- `full-two-object-chain-new-individual`, at `W₀`. -/
noncomputable abbrev chainNewModel : Premodel Signature.pure (Fin 2) :=
  fullModel chainNewDe 0 chainNewDe_ne

theorem chainNew_isModel : chainNewModel.IsModel := fullModel_isModel _ _ _
theorem chainNew_full : chainNewModel.Full := fullModel_full _ _ _
theorem chainNew_isolated : chainNewModel.ActualWorldIsolated := order_isolated _ _ _
theorem chainNew_nonidentity : chainNewModel.NonidentityArrow :=
  order_nonidentity _ _ _ (V := 1) (by decide)
theorem chainNew_unretracted : chainNewModel.UnretractedArrow :=
  order_unretracted _ _ _ (V := 1) (by decide)

instance (V U : Fin 2) : Finite (V ⟶ U) := inferInstanceAs (Finite (ULift (PLift _)))

theorem chainNew_finitely_many_everywhere : chainNewModel.FinitelyManyPropositionsEverywhere :=
  finitely_many_everywhere _ _ _
theorem chainNew_finitely_many : chainNewModel.FinitelyManyPropositions :=
  finitely_many_of_finite _ _ _

/-- `W₀` has four propositions, and `W₁`, after which there is only itself, two. -/
theorem chainNew_fewer_after : chainNewModel.FewerPropositionsAfter :=
  fewer_after _ _ _ (homOfLE (by decide : (0 : Fin 2) ≤ 1))
    (fun e => absurd (congrArg Sigma.fst e) (by decide))
    (order_subsingleton_of_maximal (V := (1 : Fin 2)) fun U h => le_antisymm (Fin.le_last U) h)

end SmallFull

end Classicism.Meta.Intensional
