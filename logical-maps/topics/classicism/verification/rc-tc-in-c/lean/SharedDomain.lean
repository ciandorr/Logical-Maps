import SharedCut
import Decode
import CutBound
namespace Classicism.SharedDomain
open FutureRec Forest Heights Uniform UniformForest CurrentHeight Overlap BothTests MaskTest CutSwitch
open SharedCut
set_option linter.unusedSectionVars false
variable {ι τ α : Type} [Ty ι] [Ty τ] [Ty α] (g : Prop)
variable (A T : D ι) (F : ι → τ)
def image (y : τ) := ∃ i, A i ∧ F i = y
def fixed := ∀ i, A i → (T i → later g (T i)) ∧ (¬ T i → later g (¬ T i))
def rest (i : ι) := A i ∧ T i
theorem mapAt (a : tight g A) : tight g (image A F) := by
  constructor
  · rintro _ ⟨i,h,rfl⟩
    exact mpG (carry (nec% (show A i → image A F (F i) from fun t => ⟨i,t,rfl⟩))) (a.1 i h)
  · intro P u
    have w := a.2 (fun i => P (F i)) (fun i h => u _ ⟨i,h,rfl⟩)
    exact mpG (carry (nec% (show (∀ i, A i → P (F i)) → ∀ z, image A F z → P z from
       fun t z h => h.elim fun i b => b.2 ▸ t i b.1))) w
theorem map (a : small g A) : small g (image A F) :=
  ⟨CutBound.packImage g A (image A F) F (carry (nec% (show CutBound.onto A (image A F) F from
    fun _ => Iff.rfl))) a.1,mpG (carry (nec% (mapAt g A F))) a.2⟩
theorem subAt (a : tight g A) (h : fixed g A T) : tight g (rest A T) := by
  refine ⟨fun i k => both (a.1 i k.1) ((h i k.1).1 k.2),?_⟩
  intro P t
  have u : ∀ i, A i → later g (T i → P i) := by
    intro i b
    em_cases e : T i
    · exact mpG (carry (nec% (show P i → T i → P i from fun r _ => r))) (t i ⟨b,e⟩)
    · exact mpG (carry (nec% (show ¬T i → T i → P i from fun r m => False.elim (r m))))
        ((h i b).2 e)
  exact mpG (carry (nec% (show (∀ i, A i → T i → P i) → ∀ i, rest A T i → P i from
    fun v i m => v i m.1 m.2))) (a.2 _ u)
theorem restrict (a : small g A) (h : later g (fixed g A T)) : small g (rest A T) :=
  ⟨Uniform.subset g _ _ (carry (nec% (show each (rest A T) A from fun _ t => t.1))) a.1,
    mpG (mpG (carry (nec% (subAt g A T))) a.2) h⟩
variable (P : D (Tree α)) (x : Tree α)
def read (z : Tree α) := ∃ y, permanent g y ∧ P y ∧ SharedCut.closed g y z
theorem decoder (h : permanent g x) (e : P = BranchLabel.single g x) :
    read g P = SharedCut.closed g x := by
  subst P
  have j : (g → permanent g x) → ∀ z,
      read g (BranchLabel.single g x) z ↔ SharedCut.closed g x z := by
    intro b z
    constructor
    · rintro ⟨y,t,w,k⟩
      rw [BranchLabel.identified _ _ _ _ (stablePart g).1.2.2 t (b w.1) w] at k
      exact k
    · intro k
      have u : g := k.elim (fun r => (priorPersistent g _ _ r).1) And.left
      exact ⟨x,b u,BranchLabel.marked g _ u,k⟩
  exact intensionality _ _ (modal_K _ _ (nec% j) ((stablePart g).1.1 _ h).2.2)

#classicism_check mapAt map subAt restrict decoder
#classicism_types mapAt map subAt restrict decoder
end Classicism.SharedDomain
