import AboveSpine
namespace Classicism.MixedEdge
open FutureRec Heights Forest CurrentHeight MaskTest DenseCut CutSwitch BranchEnd
open NarrowChain RegularNames DenseSpine DenseFill DenseTrim MoveSpine Uniform AboveSpine
set_option linter.unusedSectionVars false
variable {σ : Type} [Ty σ]
variable (g c : Prop) (x y a : N σ) (K : D σ → D σ) (E : σ → D σ)
def firstFail (y : N σ) := member g y ∧ ¬DenseFill.copy g c y ∧
    ∀ z, member g z → forced g c z y → DenseFill.copy g c z
def varies (y a : N σ) := member g a ∧ poss c (prior g a y) ∧ ¬forced g c a y ∧
    ∀ z, forced g c z y → forced g c z a
def breach := ∃ y, (y = x ∨ forced g c y x) ∧ firstFail g c y ∧ ∃ a, varies g c y a
theorem arises (h : accNow (forced g c) x) (m : member g x) (j : ¬DenseFill.copy g c x) :
    ∃ y, (y = x ∨ forced g c y x) ∧ firstFail g c y := by
  let P := fun (y : N σ) => member g y → ¬DenseFill.copy g c y →
    ∃ z, (z = y ∨ forced g c z y) ∧ firstFail g c z
  apply h P _ m j
  intro y ih d n
  em_cases e : ∃ z, member g z ∧ forced g c z y ∧ ¬DenseFill.copy g c z
  · obtain ⟨z,u,t,f⟩ := e
    obtain ⟨i,k,b⟩ := ih z t u f
    rcases k with k|k
    · subst i
      exact ⟨z,Or.inr t,b⟩
    · exact ⟨i,Or.inr (ForcedRange.also g c y z i (Or.inr t) k),b⟩
  · refine ⟨y,Or.inl rfl,d,n,?_⟩
    intro z u t
    em_cases f : DenseFill.copy g c z
    · exact f
    · exact False.elim (e ⟨z,u,t,f⟩)
theorem belowCode (k : □ (keeps g c)) (d : DenseFill.copy g c a) (h : forced g c a y) :
    earlierCode g c y a := by
  obtain ⟨q,w,b,i,e,t⟩ := d
  have l := MoveSpine.translate g c q w k
  have f : q = g → b = a → prior g a y → prior q b y := by
    intro p j v
    rw [p,j]
    exact v
  exact ⟨q,w,b,⟨i,mpG (mpG (mpG (carry (nec% f)) l) e) h,t⟩,codeEq c b a e⟩
theorem allOld (s : later c g) (k : □ (keeps g c))
    (a0 : ∃ a : σ, a = a) (v : active g K E) (f : firstFail g c y) (h : forced g c a y) :
    earlierCode g c y a := by
  obtain ⟨z,m,e⟩ := ForcedRange.anyMatch g c K E y a a0 v s h
  have r := ForcedRange.move g c y a z e h
  have j := belowCode g c y z k (f.2.2 z m r) r
  unfold earlierCode at j ⊢
  rw [← codeEq c z a e]
  exact j
theorem mixed (s : later c g) (k : □ (keeps g c)) (f : ¬c) (u : g)
    (a0 : ∃ a : σ, a = a) (v : active g K E)
    (b : Reaching.boundedWO) (z : RC Prop) (n : ◇ c) (t : RC (N σ)) (h : firstFail g c y) :
    ∃ a, varies g c y a := by
  em_cases r : escape g c y
  · obtain ⟨i,d,p,w⟩ := r
    have l : ∀ j, forced g c j y → forced g c j i :=
      fun j e => w j (allOld g c y j K E s k a0 v h e)
    exact ⟨i,d,p,fun e => noEdge g c i n (l i e),l⟩
  · exact False.elim (h.2.1 ((criteria g c y K E s k f u a0 v h.1 b z n t).mpr r))
theorem gap (s : later c g) (k : □ (keeps g c)) (f : ¬c) (u : g)
    (a0 : ∃ a : σ, a = a) (v : active g K E) (m : member g x)
    (b : Reaching.boundedWO) (z : RC Prop) (n : ◇ c) (t : RC (N σ))
    (h : accNow (forced g c) x) (j : ¬DenseFill.copy g c x) : breach g c x := by
  obtain ⟨i,l,d⟩ := arises g c x h m j
  exact ⟨i,l,d,mixed g c i K E s k f u a0 v b z n t d⟩

#classicism_check arises belowCode allOld mixed gap
#classicism_types arises belowCode allOld mixed gap
end Classicism.MixedEdge
