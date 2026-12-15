import MixedEdge
namespace Classicism.ConditionalCut
open FutureRec Heights Forest CurrentHeight MaskTest DenseCut CutSwitch BranchEnd
open NarrowChain RegularNames DenseSpine DenseFill DenseTrim MoveSpine Uniform AboveSpine
set_option linter.unusedSectionVars false
variable {σ : Type} [Ty σ]
variable (g c d : Prop) (K : D σ → D σ) (E : σ → D σ)
variable (i x : N σ)
def settled := ∀ b : Prop, □ (keeps g b) → poss c b → later c b
def captures (σ : Type) [Ty σ] := ∀ y : N σ, member g y → accNow (forced g c) y →
    DenseFill.copy g c y
def single (z : N σ) := g ∧ d ∧ z = i
def empty := endOf g K E (fun _ => False)
def test := endOf g K E (single g d (empty g K E))
theorem singleBranch (m : member g i) (f : keeps g d) (n : ∀ z, ¬prior g z i) :
    branch g (single g d i) := by
  refine ⟨?_,?_,?_⟩
  · rintro y ⟨u,v,e⟩
    subst y
    exact ⟨u,m,both (trueThere g) (both (f v) (carry (nec% (show i = i from rfl))))⟩
  · rintro _ y ⟨_,_,rfl⟩ h
    exact False.elim (n y h)
  · rintro _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ h
    exact False.elim (h rfl)
theorem emptyCut (a0 : ∃ a : σ, a = a) (v : active g K E) :
    □ (∀ z, ¬prior g z (empty g K E)) := by
  have w : □ (branch g (fun _ : N σ => False)) :=
    nec% (show branch g (fun _ : N σ => False) from ⟨fun _ h => False.elim h,
      fun _ _ h => False.elim h,fun _ _ h => False.elim h⟩)
  exact modal_K _ _ (nec% (show (∀ z, prior g z (empty g K E) ↔ False) →
    ∀ z, ¬prior g z (empty g K E) from fun t z => (t z).mp))
    (BranchEnd.represents g K E _ a0 w v)
theorem testCut (a0 : ∃ a : σ, a = a) (v : active g K E) (k : □ (keeps g d)) :
    □ (∀ z, prior g z (test g d K E) ↔ single g d (empty g K E) z) :=
  BranchEnd.represents g K E _ a0 (modal_K _ _ (modal_K _ _ (modal_K _ _
    (nec% (singleBranch g d (empty g K E))) (BranchCore.keepMember g _ (isRank g _ _))) k)
    (emptyCut g K E a0 v)) v
theorem noPrior (a0 : ∃ a : σ, a = a) (v : active g K E) (k : □ (keeps g d))
    (n : ¬later c d) : ¬forced g c i (test g d K E) := by
  intro h
  apply n
  exact mpG (mpG (carry (nec% (show (∀ z, prior g z (test g d K E) ↔ single g d (empty g K E) z) →
      prior g i (test g d K E) → d from fun t j => ((t i).mp j).2.1)))
    (carry (testCut g d K E a0 v k))) h
theorem mayGrow (s : later c g) (a0 : ∃ a : σ, a = a) (v : active g K E)
    (k : □ (keeps g d)) (n : poss c d) :
    poss c (prior g (empty g K E) (test g d K E)) := by
  let b := empty g K E
  have l : (∀ z, prior g z (test g d K E) ↔ single g d b z) → g → d →
      prior g b (test g d K E) := fun t u j => (t b).mpr ⟨u,j,rfl⟩
  exact liftPoss (mpG (mpG (carry (nec% l)) (carry (testCut g d K E a0 v k))) s) n
theorem forces (s : later c g) (w : □ (keeps g c)) (a0 : ∃ a : σ, a = a)
    (v : active g K E) (h : captures g c σ) : settled g c := by
  intro b k p
  em_cases n : later c b
  · exact n
  · have j : ∀ z : N σ, ¬forced g c z (test g b K E) := fun z => noPrior g c b K E z a0 v k n
    have t := h _ (isRank g _ _) (ForcedRange.introA _ _ (fun z e => False.elim (j z e)))
    exact False.elim (noRoom g c _ (completeOf g c _ w t)
      ⟨empty g K E,isRank g _ _,mayGrow g c b K E s a0 v k p,
       fun z l => False.elim (j z (lies g c _ z l w))⟩)
theorem gives (s : later c g) (k : □ (keeps g c)) (f : ¬c) (u : g)
    (a0 : ∃ a : σ, a = a) (v : active g K E) (b : Reaching.boundedWO) (z : RC Prop)
    (n : ◇ c) (t : RC (N σ)) (j : settled g c) : captures g c σ := by
  intro y m h
  em_cases e : DenseFill.copy g c y
  · exact e
  · obtain ⟨i,_,_,a,_,p,d,_⟩ := MixedEdge.gap g c y K E s k f u a0 v m b z n t h e
    exact False.elim (d (j _ (nec% (show keeps g (prior g a i) from
      fun w => (priorPersistent g a i w).2)) p))

#classicism_check singleBranch emptyCut testCut noPrior mayGrow forces gives
#classicism_types singleBranch emptyCut testCut noPrior mayGrow forces gives
end Classicism.ConditionalCut
