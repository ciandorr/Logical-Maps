import DenseParts
import CutTest
namespace Classicism.CutLanding
open Heights RegularNames Uniform DenseCut Forest FutureRec CutTest MaskTest CurrentHeight
set_option linter.unusedSectionVars false
variable {α : Type} [Ty α] (g : Prop) (S B : D (Tree α))
def lands := ∃ x, S x ∧ B = segment g x
theorem impossible (u : g) (h : ∀ i, S i → core g (B i)) : ¬lands g S B := by
  rintro ⟨x,m,e⟩
  subst B
  exact now u (h _ m) (carry (nec% (show ¬segment g x x from strict g x)))
theorem never (t : piece g S B) (w : dwi g S) (f : each S B) : ¬poss g (lands g S B) := by
  have k := w B (fun i h => ((box_elim t.1).1 i (f i h)).2.2)
  exact fun e => e (mpG (mpG (carry (nec% (impossible g S B))) (trueThere g)) k)
theorem often (u : g) (t : piece g S B) (k : CutTest.order g S) (h : pack g S)
    (n : ¬poss g (lands g S B)) : core g (B = S) := by
  have a : ¬lands g S B → exact g S B → B = S :=
    fun l r => r.elim id (fun e => False.elim (l e))
  exact liftCore g _ _ (mpG (carry (nec% a)) (byPoss n)) (recover g S B t k u h)
theorem same (k : CutTest.order g S) (e : core g (B = S)) :
    later g (∀ i, S i → core g (B i)) := by
  have a : CutTest.order g S → core g (B = S) → ∀ i, S i → core g (B i) := by
    intro p j i m
    have v : S i → B = S → B i := fun d r => r.symm ▸ d
    exact liftCore g _ _ (mpG (carry (nec% v)) (((box_elim p).1.1 i m).2.2)) j
  exact mpG (mpG (carry (nec% a)) (persOrder g S k)) (corePersist g _ e)
theorem sufficient (w : wi g B) (f : each B S) (k : CutTest.order g S)
    (e : core g (B = S)) : dwi g S := by
  intro P t
  have b := w P (fun i d => t i (f i d))
  have a : later g (∀ i, B i → P i) → (∀ i, S i → core g (B i)) →
      ∀ i, S i → core g (P i) :=
    fun r m i d => liftCore g _ _
      (mpG (carry (nec% (show (∀ z, B z → P z) → B i → P i from fun v => v i))) r)
      (m i d)
  exact mpG (mpG (carry (nec% a)) (again b)) (same g S B k e)
theorem dichotomy (u : g) (t : piece g S B) (k : CutTest.order g S) (h : pack g S)
    (w : wi g B) (f : each S B) : dwi g S ↔ ¬poss g (lands g S B) :=
  ⟨fun a => never g S B t a f,fun n => sufficient g S B w (box_elim t.2) k (often g S B u t k h n)⟩
#classicism_check impossible never often same sufficient dichotomy
#classicism_types impossible never often same sufficient dichotomy
end Classicism.CutLanding
