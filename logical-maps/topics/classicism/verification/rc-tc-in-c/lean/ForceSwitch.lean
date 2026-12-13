import ForcedRange
namespace Classicism.ForceSwitch
open FutureRec Heights Forest CurrentHeight MaskTest DenseCut CutSwitch ForcedRange CurrentLevels
set_option linter.unusedSectionVars false
variable {σ : Type} [Ty σ] (g c : Prop) (K : (σ → Prop) → σ → Prop) (E : σ → σ → Prop)
variable (x y a b : N σ)
def signal := ∃ d : Prop, ¬d ∧ later c d ∧ later d g ∧ □ (keeps g d)
theorem signalOf (k : ill g c x) : signal g c := by
  em_cases h : ∃ y a : N σ, forced g c y a ∧ ¬prior g y a
  · obtain ⟨z,u,t,m⟩ := h
    exact ⟨prior g z u,m,t,nec% (show prior g z u → g from
      fun l => (priorPersistent g _ _ l).1),
      nec% (show keeps g (prior g z u) from fun l => (priorPersistent g _ _ l).2)⟩
  · apply False.elim
    apply k
    have f : ∀ z : N σ, accNow (forced g c) z := by
      apply ordinary g (accNow (forced g c))
      intro z ih
      apply introA
      intro w d
      em_cases i : prior g w z
      · exact ih w i
      · exact False.elim (h ⟨w,z,d,i⟩)
    exact f x
theorem pick (k : lt (prior g) x y) :
    ∃ z, prior g z y ∧ level g x z := by
  have w : ∀ a : N σ, lt (prior g) x a → ∃ z, prior g z a ∧ level g x z := by
    apply ordinary g (fun a => lt (prior g) x a → ∃ z, prior g z a ∧ level g x z)
    rintro a ih ⟨i,d,h⟩
    rcases total _ (ordinary g) x i with m|m
    · exact ⟨i,d,(priorMember g _ _ d).1,h,m⟩
    · obtain ⟨z,t,f⟩ := ih i d m
      exact ⟨z,(forestLaws g).1 _ _ _ t d,f⟩
  exact w _ k
theorem replaceLevel (h : level g x y) (v : twins g y a) : level g x a := by
  have m : le (prior g) y a := build _ _ _ (fun i w => CurrentLevels.edge _ _ _ ((v.2 i).mpr w))
  have t : le (prior g) a y := build _ _ _ (fun i w => CurrentLevels.edge _ _ _ ((v.2 i).mp w))
  exact ⟨v.1,trans _ _ _ _ h.2.1 m,trans _ _ _ _ t h.2.2⟩
theorem realize (a0 : ∃ a : σ, a = a) (v : BranchEnd.active g K E)
    (u : signal g c) : fullRange (σ := σ) g c := by
  rintro z i _ ⟨w,k,t,m⟩
  rcases total _ (ordinary g) i w with h|h
  · exact ⟨w,⟨k,m,h⟩,t⟩
  · obtain ⟨b,l,j⟩ := pick g i w h
    obtain ⟨d,n,p,s,e⟩ := u
    have b' := guardEdge g d s _ _ l
    have q := sameCut g d K E b w a0 v e n b'
    have r := onCut g c d K E b w a0 v e k p b'
    exact ⟨_,replaceLevel g _ _ _ j q,mpG (mpG (carry (nec% (show
      graft g d K E b w = w → w = z → graft g d K E b w = z from Eq.trans))) r) t⟩

#classicism_check signalOf pick replaceLevel realize
#classicism_types signalOf pick replaceLevel realize
end Classicism.ForceSwitch
