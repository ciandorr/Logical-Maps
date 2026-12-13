import JoinOrder
namespace Classicism.ForceFit
open FutureRec Heights Forest CurrentHeight MaskTest DenseCut CutSwitch JoinOrder BranchEnd
set_option linter.unusedSectionVars false
variable {σ : Type} [Ty σ]
variable (g c p : Prop) (A : D (N σ)) (r : N σ → D (N σ)) (x : N σ)
variable (K : D σ → D σ) (E : σ → D σ)
def relation := target r A (lab r A K E)
def top := rank g (relation A r K E) (BranchEnd.full (σ := σ))
def label (z : N σ) := rank g (relation A r K E) (Compression.mask A (lab r A K E) z)
theorem reach (w : legal g r) : ∀ y, accessible r y := by
  intro y
  apply accProgress
  exact modal_K _ _ (nec% (show laws g r → ∀ z, r z y → accessible r z from
    fun i z => i.2.2.2 z y)) w
theorem induct (w : legal g r) : inductionOn r := fun P t a => accAt _ P t a (reach g r w a)
theorem good (w : legal g r) (f : □ (field g r A)) (a0 : ∃ a : σ, a = a)
    (v : active g K E) : legal g (relation A r K E) := by
  obtain ⟨x,_⟩ := a0
  have m : □ (inductionOn r) := modal_K _ _ (nec% (induct g r)) (modal_four _ w)
  have t := modal_K _ _ (modal_K _ _ (modal_K _ _ (modal_K _ _
    (nec% (okLab g r A K E)) (nec% (show ∃ x : σ, x = x from ⟨x,rfl⟩)))
    (modal_four _ m)) f) (bare v)
  exact modal_K _ _ (modal_K _ _ (modal_K _ _ (modal_K _ _
    (nec% (lawsTarget g r A (lab r A K E))) (modal_four _ t))
    (modal_K _ _ (nec% (reach g r)) (modal_four _ w))) f) w
theorem embedding (w : legal g r) (f : □ (field g r A)) (a0 : ∃ a : σ, a = a)
    (v : active g K E) :
    PersistentOrder.depicts A r g (top g A r K E) (label g A r K E) := by
  have l := good g A r K E w f a0 v
  constructor
  · intro y
    constructor
    · intro h
      obtain ⟨z,k,rfl⟩ := liftRank g _ _ _ h
      obtain ⟨a,d,rfl⟩ := (preTop _ _ _ z).mp k
      exact ⟨a,d,rfl⟩
    · rintro ⟨a,d,rfl⟩
      exact rankLt g _ _ _ l (toTop _ _ _ a d)
  · intro i j a b h
    exact rankLt g _ _ _ l (toEdge _ _ _ i j a b h)
def endpoint := top (p ∨ c) (domain g c A x) (combined g c r) K E
theorem here (w : profile g c p A r x) (u : ¬ c) (a0 : ∃ a : σ, a = a)
    (v : active g K E) : ∃ F, PersistentOrder.depicts A r (p ∨ c)
      (endpoint g c p A r x K E) F := by
  have m := embedding _ _ _ K E (allLaws g c p A r x w) (allField g c p A r x w)
    a0 (GuardCompare.narrow (inside g c p w.1) v)
  refine ⟨_,?_,fun i j a b h => m.2 i j (Or.inl a) (Or.inl b) (Or.inl h)⟩
  intro y
  refine (m.1 y).trans ?_
  constructor
  · rintro ⟨z,d,h⟩
    exact ⟨z,d.elim id (fun e => False.elim (u e.1)),h⟩
  · rintro ⟨z,d,h⟩
    exact ⟨z,Or.inl d,h⟩
theorem there (w : profile g c p A r x) (u : c) (a0 : ∃ a : σ, a = a)
    (v : active g K E) (m : member g x) :
    endpoint g c p A r x K E = x := by
  unfold endpoint
  rw [atCond g c p w.1 u,relCond g c p r w.1 u w.2.1,domCond g c p A r x w.1 u w.2.2.2.1]
  exact roundTrip g K E a0 v x m
theorem matchAtC (w : profile g c p A r x) (a0 : ∃ a : σ, a = a)
    (v : active g K E) (m : member g x) :
    later c (endpoint g c p A r x K E = x) := by
  obtain ⟨a,_⟩ := a0
  exact mpG (mpG (mpG (mpG (mpG (carry (nec% (there g c p A r x K E)))
    (carry (stays g c p A r x w))) (trueThere c))
    (carry (nec% (show ∃ a : σ, a = a from ⟨a,rfl⟩)))) (carry (bare v)))
    (carry (BranchCore.keepMember g x m))

#classicism_check reach induct good embedding here there matchAtC
#classicism_types reach induct good embedding here there matchAtC
end Classicism.ForceFit
