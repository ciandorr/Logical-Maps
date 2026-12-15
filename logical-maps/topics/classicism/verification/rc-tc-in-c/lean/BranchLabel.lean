import Overlap
namespace Classicism.BranchLabel
open Forest Heights FinHist FutureRec BranchJoin Uniform UniformForest RegularNames CurrentHeight
set_option linter.unusedSectionVars false
variable {α : Type} [Ty α] (g : Prop) (D P : Pred (Tree α))
def single (y : Tree α) := rd g (fun x => x = y)
def value (z : Tree α) := ∃ y, D y ∧ P y ∧ prior g z y
variable (x y : Tree α)
theorem apart (k : Chain (prior g) D) (u : D x) (v : D y) (h : x ≠ y) :
    later g (x ≠ y) := by
  rcases k x y u v h with l|l
  · exact mpG (carry (nec% (show prior g x y → x ≠ y from
      fun t e => strict g _ (show prior g y y from e ▸ t)))) (priorPersistent _ _ _ l).2
  · exact mpG (carry (nec% (show prior g y x → x ≠ y from
      fun t e => strict g _ (show prior g y y from e ▸ t)))) (priorPersistent _ _ _ l).2
theorem identified (k : Chain (prior g) D) (u : D x) (v : D y) (h : single g y x) :
    x = y := by
  em_cases d : x = y
  · exact d
  · exact False.elim (now h.1 h.2 (apart g D x y k u v d))
theorem marked (u : g) : single g y y := ⟨u,intoCore g _ (carry (nec% (Eq.refl y)))⟩
theorem recognized (k : branch g D) (h : g → D y) :
    ∀ z, value g D (single g y) z ↔ prior g z y := by
  intro z
  constructor
  · rintro ⟨x,t,w,l⟩
    rw [identified g D x y k.2.2 t (h w.1) w] at l
    exact l
  · intro l
    have u := (priorPersistent g _ _ l).1
    exact ⟨y,h u,marked g y u,l⟩
theorem read (k : □ (branch g D)) (v : D y) (d : P = single g y) :
    value g D P = segment g y := by
  subst P
  exact intensionality _ _ (modal_K _ _ (modal_K _ _
    (nec% (recognized g D y)) k) ((box_elim k).1 y v).2.2)

#classicism_check apart identified marked recognized read
#classicism_types apart identified marked recognized read
end Classicism.BranchLabel
