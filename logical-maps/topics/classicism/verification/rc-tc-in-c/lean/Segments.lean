import Eventual
namespace Classicism.Segments
open Forest Heights FinHist FutureRec CurrentHeight AtomicJoin BranchEnd Contract
set_option linter.unusedSectionVars false
variable {α σ : Type} [Ty α] [Ty σ]
variable (g p : Prop) (S : Pred (Tree α)) (K : Pred σ → Pred σ) (E : σ → Pred σ)
theorem legalOf (s : later p g) (w : □ (BranchEnd.field p (cut g p) S))
    (a0 : ∃ x : σ, x = x) (v : BranchEnd.active p K E) : legal p (rel g p S K E) := by
  obtain ⟨x,_⟩ := a0
  have t := modal_K _ _ (modal_K _ _ (modal_K _ _ (modal_K _ _
    (nec% (okLab p (cut g p) S K E)) (nec% (show ∃ x : σ, x = x from ⟨x,rfl⟩)))
    (nec% (nec% (induction (α := α) g p)))) w) (bare v)
  have l := modal_K _ _ (nec% (cutLaws (α := α) g p)) (bare s)
  exact modal_K _ _ (modal_K _ _ (modal_K _ _ (modal_K _ _
    (nec% (lawsTarget p (cut g p) S (rows g p S K E))) (modal_four _ t))
    (nec% (accessibleCut g p))) w) l

def slice (S : Pred (Tree α)) (σ : Type) :=
  ∃ z : Tree (Pred σ), ready p z ∧ ∃ f : Tree α → Tree (Pred σ),
    (∀ y, prior p y z ↔ ∃ x, S x ∧ f x = y) ∧
    ∀ x y, S x → S y → prior g x y → prior p (f x) (f y)
theorem image (s : later p g) (u : p)
    (v : BranchEnd.active p K E) (a0 : ∃ x : σ, x = x)
    (w : □ (BranchEnd.field p (cut g p) S)) (b : wi p S) :
    slice g p S σ := by
  have l := legalOf g p S K E s w a0 v
  exact ⟨_,isReady g p S K E l b,pos g p S K E,pre g p S K E l,
    fun x y a d t => rankLt p _ _ _ l (toEdge (cut g p) S (rows g p S K E)
      x y a d ⟨u,t⟩)⟩
theorem isField (s : later p g) (a : Tree α) :
    BranchEnd.field p (cut g p) (fun x => cut g p x a) := by
  have t := cutLaws (α := α) g p s
  refine ⟨fun x h => t.2.2.1 x a h,?_⟩
  exact fun x y h k d => (t.2.1 x y a h k).elim (fun z => False.elim (d z)) id
theorem narrow (s : later p g) (u : p) (v : BranchEnd.active p K E)
    (a0 : ∃ x : σ, x = x) (a : Tree α) (h : ready g a) :
    slice g p (segment g a) σ := by
  have w := modal_K _ _ (nec% (fun t : later p g => isField g p t a)) (bare s)
  obtain ⟨z,i,f,l,k⟩ := image g p _ K E s u v a0 w (atCut g p s u a h)
  refine ⟨z,i,f,?_,fun x y c d => k x y ⟨u,c⟩ ⟨u,d⟩⟩
  intro y
  apply (l y).trans
  exact ⟨fun o => o.elim fun x t => ⟨x,t.1.2,t.2⟩,
    fun o => o.elim fun x t => ⟨x,⟨u,t.1⟩,t.2⟩⟩

#classicism_check legalOf image isField narrow
#classicism_types legalOf image isField narrow
end Classicism.Segments
