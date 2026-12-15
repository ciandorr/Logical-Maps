import Classicism.Results.Other.Meta
import Classicism.Models.Henkin

/-!
# Distinctness Maximalism gives the Infinity schema at `t` (L5, 12 December 2026)

The record `pure-distinctness-implies-infinity-t`, by its numeral-by-numeral argument, read
semantically through completeness.

Let `A_k` be the closed pure sentence that there are at least `k` individuals, the `k`-th
instance of the Infinity schema at `e` (`Count.count`). For `1 ≤ i < j`, `C` does not prove
`A_i = A_j`: in the full Henkin model on `i` individuals (`Henkin.model (Fin i)`) `A_i` is true
and `A_j` false (`henkin_count_iff`). So Distinctness Maximalism (pure) has `A_i ≠ A_j`. In any
model of it the propositions `A_1, …, A_n` are then pairwise distinct, which is the `n`-th
instance of the Infinity schema at `t` (`Premodel.holds_count`); by completeness
(`Completeness.theorem_of_valid`) it is a theorem.

The record uses the sentences that there are exactly `k` individuals; at least `k` does the same
work.

Claude Opus 5.5 (Anthropic), prompted by Cian Dorr (branch `cloud/l5-arithmetic-analysis`).
-/

namespace Classicism.Meta

open AxiomSet Intensional CategoryTheory

namespace L5Infinity

/-- `A_k`: there are at least `k` individuals. -/
abbrev cntE (k : Nat) : Sentence Signature.pure := Count.count Signature.pure .e k

/-- In the full Henkin model on `m + 1` individuals there are at least `k` iff `k ≤ m + 1`. -/
theorem henkin_count_iff (m k : Nat) :
    (Henkin.model (Fin (m + 1))).HoldsSentence (cntE k) ↔ k ≤ m + 1 := by
  refine (Premodel.holds_count (Henkin.isModel _) (𝟙 _) .e k).trans ⟨?_, ?_⟩
  · rintro ⟨f, hf⟩
    have := Fintype.card_le_of_injective (α := Fin k) (β := Fin (m + 1)) f hf
    simpa using this
  · intro h
    exact ⟨Fin.castLE h, Fin.castLE_injective h⟩

/-- `C` does not prove `A_{i+1} = A_{j+1}` for `i < j`. -/
theorem not_theorem_eq_count (i j : Nat) (hij : i < j) :
    ¬ Theorem (C.axioms ∪ empty) (Term.eq' (cntE (i + 1)) (cntE (j + 1))) := fun hd => by
  have H := (Henkin.model (Fin (i + 1))).theoremWith_holds (Henkin.isModel _)
    (Premodel.holdsAx_empty _) hd
  have e := ((Henkin.model (Fin (i + 1))).holds_eq (Henkin.isModel _) _ _ _ _).1 H
  have h1 : (Henkin.model (Fin (i + 1))).HoldsSentence (cntE (i + 1)) :=
    (henkin_count_iff i (i + 1)).2 le_rfl
  have h2 : (Henkin.model (Fin (i + 1))).HoldsSentence (cntE (j + 1)) := by
    unfold Premodel.HoldsSentence Premodel.Holds at h1 ⊢
    rw [← e]; exact h1
  have := (henkin_count_iff i (j + 1)).1 h2
  omega

theorem closedTypes_eq_count (i j : Nat) :
    (Term.eq' (cntE i) (cntE j)).closedTypes = true := by
  rw [Term.closedTypes_eq', Count.closedTypes_count (by decide), Count.closedTypes_count (by decide)]
  rfl

/-- In a model of Distinctness Maximalism, `A_{i+1}` and `A_{j+1}` differ for `i < j`. -/
theorem sem_ne {W : Type} [SmallCategory W] (A : Premodel Signature.pure W) (hA : A.IsModel)
    (hAx : A.HoldsAx (distinctness empty)) (i j : Nat) (hij : i < j) :
    A.sem (𝟙 _) (cntE (i + 1)) .nil ≠ A.sem (𝟙 _) (cntE (j + 1)) .nil := fun e =>
  (A.holdsSentence_neg hA _).1
    (hAx _ (distinctness_mem (closedTypes_eq_count _ _) (not_theorem_eq_count i j hij)))
    ((A.holds_eq hA _ _ _ _).2 e)

end L5Infinity

open L5Infinity

/-- **`pure-distinctness-implies-infinity-t`**: Distinctness Maximalism (pure) entails every
instance of the Infinity schema at `t`. -/
theorem distinctness_entails_infinityT :
    distinctness (empty : AxiomSet Signature.pure) ⟹ infinityT Signature.pure := by
  rintro a ⟨n, _, rfl⟩
  refine Completeness.theorem_of_valid Coalesced.pure_closed (fun b hb => hb.1)
    (Count.closedTypes_count (by decide) n) ?_
  intro W _ A hA hAx
  have hr := fun i : Fin n => Set.mem_range.mp (hA (𝟙 _) (cntE (i.val + 1)) .nil)
  refine (Premodel.holds_count hA (𝟙 _) (.rel .t) n).2 ⟨fun i => (hr i).choose, ?_⟩
  intro i j hij
  have e : A.sem (𝟙 _) (cntE (i.val + 1)) .nil = A.sem (𝟙 _) (cntE (j.val + 1)) .nil := by
    rw [← (hr i).choose_spec, ← (hr j).choose_spec]
    exact congrArg _ hij
  by_contra hne
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
  · exact sem_ne A hA hAx _ _ h e
  · exact sem_ne A hA hAx _ _ h e.symm

end Classicism.Meta
