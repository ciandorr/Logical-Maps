import FiniteTasks
namespace Classicism.DecisionTasks
open FinHist Heights Uniform DenseFilter GuardCompare FiniteTasks RegularNames
variable (g c p : Prop)
def commit (p r : Prop) := later r p ∨ later r (¬p)
theorem inherit : ready g commit := by
  rintro a b (k|k)
  · exact mpG (carry (nec% (show later b a → ∀ r, later r b → commit a r from
      fun w r t => Or.inl (narrow t w)))) (carry (bare k))
  · exact mpG (carry (nec% (show later b (¬a) → ∀ r, later r b → commit a r from
      fun w r t => Or.inr (narrow t w)))) (carry (bare k))
theorem inc : later (c ∧ p) c :=
  nec% (show c ∧ p → c from And.left)
theorem positive (d : dense g c) (t : core g (c ∧ p)) : one g commit p c :=
  ⟨c ∧ p,⟨narrow (inc c p) d.1,t⟩,inc c p,Or.inl (nec% (show c ∧ p → p from And.right))⟩
theorem negative (d : dense g c) (t : later g (¬(c ∧ p))) : one g commit p c := by
  have k : later g (c → c ∧ ¬p) :=
    mpG (carry (nec% (show ¬(c ∧ p) → c → c ∧ ¬p from fun y b => ⟨b,fun i => y ⟨b,i⟩⟩))) t
  have e : core g (c ∧ ¬p) :=
    mpG (mpG (carry (nec% (show later g (c → c ∧ ¬p) → poss g c → poss g (c ∧ ¬p) from
      liftPoss))) (again k)) d.2
  exact ⟨c ∧ ¬p,⟨narrow (inc c (¬p)) d.1,e⟩,inc c (¬p),
    Or.inr (nec% (show c ∧ ¬p → ¬p from And.right))⟩
theorem obtainSign : possible g commit := by
  intro a b u d
  em_cases w : core g (b ∧ a)
  · exact here u (positive g b a d w)
  · have i : poss g (later g (¬(b ∧ a))) := fun n => w n
    exact liftPoss (mpG (carry (nec% (negative g b a))) (carry (kept _ _ d))) i
theorem choose (P : Pred Prop) (z : small P) : possibleAll g commit P :=
  finite g _ _ z (both (carry (nec% (inherit g))) (carry (nec% (obtainSign g))))

#classicism_check inherit inc positive negative obtainSign choose
#classicism_types inherit inc positive negative obtainSign choose
end Classicism.DecisionTasks
