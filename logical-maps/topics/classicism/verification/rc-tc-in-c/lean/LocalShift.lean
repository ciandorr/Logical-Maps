import TailBits
import OpenCone
import Visibility
namespace Classicism.LocalShift
open TestJoins Reaching Switches Heights MaskTest
set_option linter.unusedSectionVars false
variable (g x y : Prop) (B : D Prop)
def blind := ¬∃ v : Prop, v ∧ ∀ b, B b → later (g ∧ ◇v) b
def gap := g ∧ ¬(x ↔ y)
def touchAt (b : Prop) := (g ∧ ◇(gap g x y)) ∧ ¬b
theorem blindOfWide (u : g) (w : wide B) : blind g B := by
  rintro ⟨v,h,k⟩
  exact w.2 ⟨_,⟨u,dia_intro _ h⟩,k⟩
def mask (q : Prop) := g ∧ ¬◇q
theorem difference (a : later x g) (b : later y g) (d : x ≠ y) :
    ◇(gap g x y) := by
  em_cases z : ◇(gap g x y)
  · exact z
  · have j : (x → g) → (y → g) → ¬gap g x y → (x ↔ y) := by
      intro t r n
      constructor
      · intro w
        em_cases k : y
        · exact k
        · exact False.elim (n ⟨t w,fun e => k (e.mp w)⟩)
      · intro w
        em_cases k : x
        · exact k
        · exact False.elim (n ⟨r w,fun e => k (e.mpr w)⟩)
    exact False.elim (d (modalized_fregean x y
      (modal_K _ _ (modal_K _ _ (modal_K _ _ (nec% j) a) b)
        (box_not_of_not_dia _ z))))
theorem hit (u : g) (w : blind g B) (d : ◇(gap g x y)) :
    ∃ b, B b ∧ ◇(touchAt g x y b) := by
  em_cases j : ∃ b, B b ∧ ¬later (g ∧ ◇(gap g x y)) b
  · obtain ⟨b,l,k⟩ := j
    exact ⟨b,l,Visibility.missed _ _ k⟩
  · apply False.elim
    apply w
    refine ⟨g ∧ ◇(gap g x y),⟨u,d⟩,?_⟩
    intro b l
    have s := Visibility.close _ _ (nec% (show g ∧ ◇(gap g x y) → ◇(gap g x y)
      from And.right))
    have t : later (g ∧ ◇(g ∧ ◇(gap g x y))) (g ∧ ◇(gap g x y)) :=
      both (nec% (show g ∧ ◇(g ∧ ◇(gap g x y)) → g from And.left))
        (bTrans (nec% (show g ∧ ◇(g ∧ ◇(gap g x y)) → ◇(g ∧ ◇(gap g x y))
           from And.right)) s)
    em_cases k : later (g ∧ ◇(gap g x y)) b
    · exact bTrans t k
    · exact False.elim (j ⟨b,l,k⟩)

theorem test (z q : Prop) (l : later z (◇(gap g x y)))
    (k : ◇(◇z ∧ ¬◇q)) : (mask g q ∧ x) ≠ (mask g q ∧ y) := by
  intro e
  have j : (mask g q ∧ x) = (mask g q ∧ y) → gap g x y → ◇q := by
    intro d f
    em_cases t : ◇q
    · exact t
    · have a : mask g q := ⟨f.1,t⟩
      exact False.elim (f.2 ⟨fun m => ((Iff.of_eq d).mp ⟨a,m⟩).2,
        fun m => ((Iff.of_eq d).mpr ⟨a,m⟩).2⟩)
  have u := Visibility.close _ _ (modal_K _ _ (nec% j) (necessity_of_identity _ _ e))
  have v := Visibility.close _ _ (bTrans l u)
  exact not_dia_of_box_not _ (modal_K _ _
    (nec% (show (◇z → ◇q) → ¬(◇z ∧ ¬◇q) from fun h a => a.2 (h a.1))) v) k
theorem locate (u : g) (w : blind g B) (n : ¬vicinity)
    (a : later x g) (b : later y g) (d : x ≠ y) :
    ∃ p, B p ∧ ◇(touchAt g x y p) ∧ ∃ q : Prop, q ∧
       ∀ t v, touchAt g t v p = touchAt g x y p → (mask g q ∧ t) ≠ (mask g q ∧ v) := by
  obtain ⟨p,f,h⟩ := hit g x y B u w (difference g x y a b d)
  obtain ⟨q,l,j⟩ := anywhere _ n h
  refine ⟨p,f,h,q,l,?_⟩
  intro t v k
  apply test g t v (touchAt g x y p) q _ j
  rw [← k]
  exact nec% (show touchAt g t v p → ◇(gap g t v) from fun e => e.1.2)

#classicism_check blindOfWide difference hit test locate
#classicism_types blindOfWide difference hit test locate
end Classicism.LocalShift
