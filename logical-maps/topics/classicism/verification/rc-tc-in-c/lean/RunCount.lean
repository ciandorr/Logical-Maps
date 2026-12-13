import FirstEvent
namespace Classicism.RunCount
open Heights Uniform Alternate ChangeRank
set_option linter.unusedSectionVars false
variable (g x a b : Prop) (F : Test)
def jump := (¬x ∧ poss g (x ∧ a)) ∨ (x ∧ poss g (¬x ∧ a))
theorem toPoss {p : Prop} (t : ◇(g ∧ p)) : poss g p :=
  fun m => not_dia_of_box_not _ (modal_K _ _
    (nec% (show (g → ¬p) → ¬(g ∧ p) from fun e v => e v.1 v.2)) m) t
theorem toDia {p : Prop} (t : poss g p) : ◇(g ∧ p) := by
  em_cases d : ◇(g ∧ p)
  · exact d
  · exact False.elim (t (modal_K _ _ (nec% (show ¬(g ∧ p) → g → ¬p from
      fun n c a => n ⟨c,a⟩)) (box_not_of_not_dia _ d)))
theorem starts (t : reaches (nextAt g F) x) : jump g x (reaches F x) := by
  rcases t with e|e
  · have k : x ∧ F (¬x) → x ∧ reaches F x := fun h => ⟨h.1,Or.inr h⟩
    exact Or.inl ⟨e.1,liftPoss (carry (nec% k)) (toPoss g e.2)⟩
  · have k : ¬x ∧ F (¬¬x) → ¬x ∧ reaches F x := by
      intro h
      rw [doubleNeg x] at h
      exact ⟨h.1,Or.inl h⟩
    exact Or.inr ⟨e.1,liftPoss (carry (nec% k)) (toPoss g e.2)⟩
theorem back (t : jump g x (reaches F x)) : reaches (nextAt g F) x := by
  rcases t with e|e
  · have k : x ∧ reaches F x → x ∧ F (¬x) := by
      rintro ⟨u,v|v⟩
      · exact False.elim (v.1 u)
      · exact v
    exact Or.inl ⟨e.1,toDia g (liftPoss (carry (nec% k)) e.2)⟩
  · have k : ¬x ∧ reaches F x → ¬x ∧ F (¬¬x) := by
      rintro ⟨u,v|v⟩
      · rw [doubleNeg x]
        exact v
      · exact False.elim (u v.1)
    exact Or.inr ⟨e.1,toDia g (liftPoss (carry (nec% k)) e.2)⟩
theorem rise (h : later g (a → b)) (d : jump g x a) : jump g x b := by
  rcases d with m|m
  · exact Or.inl ⟨m.1,liftPoss (mpG (carry (nec% (show (a → b) → x ∧ a → x ∧ b
      from fun k t => ⟨t.1,k t.2⟩))) h) m.2⟩
  · exact Or.inr ⟨m.1,liftPoss (mpG (carry (nec% (show (a → b) → ¬x ∧ a → ¬x ∧ b
      from fun k t => ⟨t.1,k t.2⟩))) h) m.2⟩
theorem formula (k : later g (reaches F x ↔ a)) :
    reaches (nextAt g F) x ↔ jump g x a := by
  have d := mpG (carry (nec% (show (reaches F x ↔ a) → reaches F x → a from Iff.mp))) k
  have r := mpG (carry (nec% (show (reaches F x ↔ a) → a → reaches F x from Iff.mpr))) k
  exact ⟨fun t => rise g x _ _ d (starts g x F t),fun t => back g x F (rise g x _ _ r t)⟩

def flat := later g (reaches F x ↔ reaches (nextAt g F) x)
theorem advance (h : flat g x F) : flat g x (nextAt g F) := by
  have f : flat g x F → (reaches (nextAt g F) x ↔ reaches (nextAt g (nextAt g F)) x) :=
    fun a => (formula g x _ F a).trans ⟨back g x _,starts g x _⟩
  exact mpG (carry (nec% f)) (again h)
theorem excluded (h : flat g x F) : later g (¬mark g F x) := by
  have d : (reaches F x ↔ reaches (nextAt g F) x) → ¬mark g F x := by
    intro k t
    rcases t with m|m
    · have z := k.mp (Or.inl ⟨m.1,m.2.1⟩)
      exact z.elim (fun l => m.2.2 l.2) (fun l => m.1 l.1)
    · have z := k.mp (Or.inr ⟨m.1,m.2.1⟩)
      exact z.elim (fun l => l.1 m.1) (fun l => m.2.2 l.2)
  exact mpG (carry (nec% d)) h
#classicism_check toPoss toDia starts back rise formula advance excluded
#classicism_types toPoss toDia starts back rise formula advance excluded
end Classicism.RunCount
