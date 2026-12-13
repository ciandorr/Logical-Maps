import DenseFilter
namespace Classicism.GenericStep
open Heights Uniform RegularNames DenseFilter
variable (g c r p : Prop) (A : Prop → Prop)
def accepts := dense g r ∧ later r c ∧ later g (A r)
def next := ∃ q, accepts g c q A
def fails := ∃ b, dense g b ∧ later g (¬next g b A)
def available := ¬fails g A
def meets := ∃ q, accepts g c q A ∧ q
theorem keep (h : accepts g c r A) : □ (accepts g c r A) :=
  modal_K _ _ (modal_K _ _ (modal_K _ _ (nec% (show dense g r → later r c →
    later g (A r) → accepts g c r A from fun a b e => ⟨a,b,e⟩)) (kept _ _ h.1))
    (bare h.2.1)) (bare h.2.2)
theorem compose (h : accepts g c r A) (s : later p r) : later p c :=
  GuardCompare.narrow s h.2.1
theorem reaches (d : dense g c) (a : available g A) : poss g (next g c A) :=
  fun n => a ⟨c,d,n⟩
theorem future (u : g) (a : next g c A) : poss g (meets g c A) := by
  obtain ⟨q,e⟩ := a
  exact liftPoss (mpG (carry (nec% (show accepts g c q A → q → meets g c A from
    fun t n => ⟨q,t,n⟩))) (carry (keep _ _ _ _ e))) (now u e.1.2)
theorem find (d : dense g c) (a : available g A) : poss g (meets g c A) :=
  flatten (liftPoss (mpG (carry (nec% (future g c A))) (trueThere g)) (reaches g c A d a))
theorem failed (b : fails g A) : later g (fails g A) := by
  obtain ⟨z,h,j⟩ := b
  exact mpG (mpG (carry (nec% (show dense g z → later g (¬next g z A) →
    fails g A from fun x y => ⟨z,x,y⟩))) (carry (kept _ _ h))) (again j)
theorem decide (d : dense g c) : later g (fails g A) ∨ poss g (meets g c A) := by
  em_cases h : fails g A
  · exact Or.inl (failed _ _ h)
  · exact Or.inr (find g c A d h)
theorem amend (d : dense g c) (a : available g A) :
    poss g (∃ r, dense g r ∧ later r c ∧ A r ∧ r) := by
  have j : g → meets g c A → ∃ r, dense g r ∧ later r c ∧ A r ∧ r := by
    rintro b ⟨q,e,h⟩
    exact ⟨q,e.1,e.2.1,now b e.2.2,h⟩
  exact liftPoss (mpG (carry (nec% j)) (trueThere g)) (find _ _ _ d a)

#classicism_check keep compose reaches future find failed decide amend
#classicism_types keep compose reaches future find failed decide amend
end Classicism.GenericStep
