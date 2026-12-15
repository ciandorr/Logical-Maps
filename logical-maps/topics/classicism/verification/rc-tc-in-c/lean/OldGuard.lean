import Visibility
namespace Classicism.OldGuard
open Visibility Switches OrderReach Heights
set_option linter.unusedSectionVars false
def allVisible := ∀ x : Prop, x → visible (¬x)
def basis := ∀ x : Prop, x → ∃ u, op u ∧ later u x
theorem fromAll (n : ¬vicinity) (s : allVisible) : basis := by
  intro x a
  obtain ⟨v,t,j⟩ := s x a
  em_cases w : ∃ u, op u ∧ later u x
  · exact w
  · apply False.elim
    apply n
    refine ⟨v,t,?_⟩
    intro q f
    have h := opening q (dia_intro q f)
    exact (split v x _ j h).elim (fun b => False.elim (w ⟨_,h,b⟩)) id
theorem uniformAll (s : allVisible) : uniform :=
  fun q b => s _ (dia_intro q b)
theorem toAll (u : uniform) (s : basis) : allVisible := by
  intro x a
  obtain ⟨p,d,h⟩ := s x a
  obtain ⟨v,l,j⟩ := u p d.1
  have b := implications _ _ _ d.2 h
  have k : later (¬x) (¬◇ p) := modal_K _ _
    (nec% (show (◇ p → x) → ¬x → ¬◇ p from fun e y z => y (e z))) b
  exact ⟨v,l,part _ _ _ j k⟩
theorem viaSubpart (p u v : Prop) (l : later v u) (w : later v (◇ (p ∧ ¬u))) :
    later v (◇ (p ∧ ¬v)) := by
  have a := modal_K _ _ (nec% (show (v → u) → p ∧ ¬u → p ∧ ¬v from
    fun j s => ⟨s.1,fun t => s.2 (j t)⟩)) l
  exact implications _ _ _ w (monotone _ _ a)
theorem erase (p v : Prop) (w : later v (◇ (p ∧ ¬v))) :
    ◇ (p ∧ ¬v) = ◇ p := by
  have f : (v → ◇ (p ∧ ¬v)) → p → ◇ (p ∧ ¬v) := by
    intro e a
    em_cases s : v
    · exact e s
    · exact dia_intro _ ⟨a,s⟩
  have j := close p (p ∧ ¬v) (modal_K _ _ (nec% f) w)
  have m := monotone _ _ (nec% (show p ∧ ¬v → p from And.left))
  exact modalized_fregean _ _ (modal_K _ _ (modal_K _ _ (nec% (show
    (◇ (p ∧ ¬v) → ◇ p) → (◇ p → ◇ (p ∧ ¬v)) → (◇ (p ∧ ¬v) ↔ ◇ p)
      from Iff.intro)) m) j)
def past (B : Prop → Prop) (v : Prop) :=
  ∀ u : Prop, B u → u → later v (◇ u)
def closedOff (B : Prop → Prop) :=
  ∀ p q, B p → B q → B (◇ (p ∧ ¬◇ q))
def losses (B : Prop → Prop) :=
  ∀ p, B p → ◇ p → ∃ q : Prop, B q ∧ q ∧ ¬later p (◇ q)
theorem after (B : Prop → Prop) (a : closedOff B) (n : losses B)
    (v p : Prop) (d : past B v) (t : B p) (h : ◇ p) : later v (◇ (p ∧ ¬v)) := by
  obtain ⟨q,b,l,m⟩ := n p t h
  have k := d _ (a p q t b) (missed p (◇ q) m)
  have j := implications _ _ _ k (nec% (dia_dia (p ∧ ¬◇ q)))
  exact viaSubpart p (◇ q) v (d q b l) j
theorem same (B : Prop → Prop) (a : closedOff B) (n : losses B)
    (v p : Prop) (d : past B v) (t : B p) : ◇ (p ∧ ¬v) = ◇ p := by
  em_cases m : ◇ p
  · exact erase p v (after B a n v p d t m)
  · have k : □ (¬◇ p) :=
      modal_K _ _ (nec% (not_dia_of_box_not _)) (modal_four _ (box_not_of_not_dia _ m))
    have u := monotone _ _ (nec% (show p ∧ ¬v → p from And.left))
    exact modalized_fregean _ _ (modal_K _ _ (modal_K _ _ (nec% (show
      (◇ (p ∧ ¬v) → ◇ p) → ¬◇ p → (◇ (p ∧ ¬v) ↔ ◇ p) from
        fun j h => ⟨j,fun i => False.elim (h i)⟩)) u) k)
#classicism_check fromAll uniformAll toAll viaSubpart erase after same
#classicism_types fromAll uniformAll toAll viaSubpart erase after same
end Classicism.OldGuard
