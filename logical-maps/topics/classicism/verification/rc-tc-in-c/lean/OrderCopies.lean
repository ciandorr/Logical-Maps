import Recover
import FixedTrees
namespace Classicism.OrderCopies
open FinHist Heights Forest CurrentHeight AtomicJoin Recover FixedTrees
set_option linter.unusedSectionVars false
variable {ι σ : Type} [Ty ι] [Ty σ]
variable (g : Prop) (I S : Pred ι) (P : ι → Pred ι)
def restrict (j i : ι) := S j ∧ P j i
def trace (i j : ι) := I j ∧ P j i
theorem subHull (m : g) (u : hull g I S) (i : ι) (d : ∀ j, I j → decided g (P j i)) :
    hull g (trace I P i) (row (restrict S P) i) := by
  constructor
  · rintro j ⟨b,t⟩
    rcases d j b with h|h
    · exact both (u.1 j b) h
    · exact False.elim (now m h t)
  · intro Y l
    have h : upperAt g I (fun j => P j i → Y j) := by
      intro j b
      rcases d j b with t|t
      · exact mpG (carry (nec% (show Y j → P j i → Y j from fun v _ => v)))
          (l j ⟨b,now m t⟩)
      · exact mpG (carry (nec% (show ¬ P j i → P j i → Y j from
          fun v k => False.elim (v k)))) t
    exact modal_K _ _ (nec% (show (∀ j, S j → P j i → Y j) →
      ∀ j, row (restrict S P) i j → Y j from fun k j b => k j b.1 b.2)) (u.2 _ h)
variable (J : ι → Pred (Tree (Pred σ)))
def precise := ∀ i x, J i x → I i ∧ ready g x ∧ ∀ y, J i y → y = x
def ordering (j i : ι) := ∃ y x, J j y ∧ J i x ∧ prior g y x
def compares := ∀ j, I j → ∀ i, I i → decided g (P j i) ∧ (P j i ↔ ordering g J j i)
theorem presented (m : g) (u : hull g I S) (d : precise g I J) (w : wholeDisplay g I J)
    (t : compares g I P J) :
    displays g (restrict S P) J (trace I P) := by
  intro i x a
  have h := d i x a
  refine ⟨subHull g I S P m u i (fun j b => (t j b i h.1).1),?_,?_⟩
  · rintro j ⟨b,k⟩
    obtain ⟨y,z,o,l,v⟩ := (t j b i h.1).2.mp k
    exact ⟨y,o,h.2.2 z l ▸ v⟩
  · intro y b
    obtain ⟨j,c,l⟩ := w.2 y (inheritCut g x y h.2.1 b)
    exact ⟨j,⟨c,(t j c i h.1).2.mpr ⟨y,x,l,a,b⟩⟩,l⟩
variable (K : Pred σ → Pred σ) (E : σ → Pred σ)
theorem unstable (m : g) (a0 : ∃ x : σ, x = x) (v : BranchEnd.active g K E)
    (u : hull g I S) (d : precise g I J) (w : wholeDisplay g I J) :
    ¬ compares g I P J :=
  fun t => Recover.limit g I S _ K E J _ m a0 v (presented g I S P J m u d w t) w u
theorem noCopy (m : g) (a0 : ∃ x : σ, x = x) (v : BranchEnd.active g K E)
    (u : hull g I S) (d : precise g I J) (w : wholeDisplay g I J) :
    ¬ stableCopies I g := by
  intro s
  obtain ⟨Q,l⟩ := s (ordering g J)
  exact unstable g I S Q J K E m a0 v u d w
    (fun j b i t => ⟨(l j b).1 i t,(l j b).2 i t⟩)
#classicism_check subHull presented unstable noCopy
#classicism_types subHull presented unstable noCopy
end Classicism.OrderCopies
