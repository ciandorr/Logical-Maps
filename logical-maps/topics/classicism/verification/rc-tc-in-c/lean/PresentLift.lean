import GapValues
import PowerProxy
import DenseCut
namespace Classicism.PresentLift
open Heights Uniform FinHist CriticalCut PowerProxy WideCofinal DenseCut
set_option linter.unusedSectionVars false
variable {α : Type} [Ty α] (g : Prop) (D : Pred α)
def visible := ∀ x, poss g (D x) → ∃ i, D i ∧ poss g (x = i)
def locked := ∀ x, poss g (D x) → ∃ i, D i ∧ later g (D x → x = i)
theorem needed (k : dwi g D) : visible g D := by
  intro x m
  em_cases b : ∃ i, D i ∧ poss g (x = i)
  · exact b
  · have j := k (fun i => x ≠ i) (fun a h => byPoss (fun v => b ⟨a,h,v⟩))
    have t : g → (∀ a, D a → RegularNames.core g (x ≠ a)) → ¬D x :=
      fun u e w => now u (e x w) (carry (nec% (show ¬ x ≠ x from fun n => n rfl)))
    exact False.elim (m (mpG (mpG (carry (nec% t)) (trueThere g)) j))
theorem together (d : directed g) (s : steady g D) (h : later g (rigid g D))
    (x i : α) (a : D i) (b : poss g (x = i)) : later g (D x → x = i) := by
  have z : x = i → later g (x = i) := fun e => carry (necessity_of_identity _ _ e)
  have c := d _ (liftPoss (carry (nec% z)) b)
  have f : rigid g D → D i → poss g (x = i) → D x → x = i := by
    intro r m e l
    em_cases w : x = i
    · exact w
    · exact False.elim (e (r x l i m w))
  exact mpG (mpG (mpG (carry (nec% f)) h) (s i a)) c
theorem fromVisible (d : directed g) (s : steady g D) (h : later g (rigid g D))
    (v : visible g D) : locked g D := by
  intro x m
  obtain ⟨i,a,b⟩ := v _ m
  exact ⟨i,a,together g D d s h x i a b⟩
theorem fixed (b : BF α g) (t : locked g D) : wi g D := by
  intro P h
  apply b (fun i => D i → P i)
  intro x
  em_cases e : poss g (D x)
  · obtain ⟨i,m,l⟩ := t _ e
    have f : (D x → x = i) → P i → D x → P x := fun a y r => (a r).symm ▸ y
    exact mpG (mpG (carry (nec% f)) l) (h i m)
  · exact mpG (carry (nec% (show ¬D x → D x → P x from
      fun a r => False.elim (a r)))) (byPoss e)
theorem same (b : BF α g) (d : directed g) (s : steady g D) (h : later g (rigid g D)) :
    dwi g D ↔ wi g D :=
  ⟨fun w => fixed g D b (fromVisible g D d s h (needed g D w)),weaken g D⟩
#classicism_check needed together fromVisible fixed same
#classicism_types needed together fromVisible fixed same
end Classicism.PresentLift
