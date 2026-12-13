import DenseBranch
namespace Classicism.DensePress
open Heights Uniform RegularNames FinHist DenseCut
set_option linter.unusedSectionVars false
variable {α : Type} [Ty α] (g : Prop) (A B : Pred α) (P : Prop) (F : Pred α)
def keeps := later g (∀ i, B i → P → F i → later g (P ∧ F i))
theorem dense (k : dwi g B) (v : g)
    (m : poss g (∃ i, B i ∧ P ∧ F i)) (h : keeps g B P F)
    (w : later g (steady g B)) :
    ∃ i, B i ∧ poss g (P ∧ F i) := by
  have t : (∀ i, B i → P → F i → later g (P ∧ F i)) → (∃ i, B i ∧ P ∧ F i) →
      RegularSup.occurs g B (fun i => P ∧ F i) := by
    rintro y ⟨i,b,u,f⟩
    exact ⟨i,b,intoCore g _ (y i b u f)⟩
  obtain ⟨i,b,d⟩ := (RegularSup.iffRef g B w v).mp k (fun i => P ∧ F i)
    (liftPoss (mpG (carry (nec% t)) h) m)
  exact ⟨i,b,flatten (liftPoss (mpG (carry (nec% (show g → core g (P ∧ F i) →
    poss g (P ∧ F i) from now))) (trueThere g)) d)⟩
theorem press (a : ∀ i, A i ↔ B i) (k : dwi g B) (v : g)
    (r : later g (P → ∃ i, B i ∧ F i)) (m : poss g P)
    (h : keeps g B P F) (w : later g (steady g B)) :
    ∃ i, A i ∧ poss g (P ∧ F i) := by
  have t : (P → ∃ i, B i ∧ F i) → P → ∃ i, B i ∧ P ∧ F i := by
    intro j e
    obtain ⟨i,f,d⟩ := j e
    exact ⟨i,f,e,d⟩
  obtain ⟨i,b,d⟩ := dense g B P F k v (liftPoss (mpG (carry (nec% t)) r) m) h w
  exact ⟨i,(a i).mpr b,d⟩
theorem transfer (k : dwi g B) (v : g) (h : keeps g B P F)
    (w : later g (steady g B))
    (t : ∀ i, B i → later g (P → ¬F i)) :
    later g (P → ∀ i, B i → ¬F i) := by
  have u : ¬poss g (∃ i, B i ∧ P ∧ F i) := by
    intro m
    obtain ⟨i,b,d⟩ := dense g B P F k v m h w
    exact d (mpG (carry (nec% (show (P → ¬F i) → ¬(P ∧ F i)
      from fun l e => l e.1 e.2))) (t i b))
  exact mpG (carry (nec% (show ¬(∃ i, B i ∧ P ∧ F i) → P → ∀ i, B i → ¬F i
    from fun n d i b f => n ⟨i,b,d,f⟩))) (byPoss u)

#classicism_check dense press transfer
#classicism_types dense press transfer
end Classicism.DensePress
