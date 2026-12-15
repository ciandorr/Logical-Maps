import ExactRank
import EntryGuards
namespace Classicism.ChangeRank
open Heights Uniform Alternate ExactRank Switches
set_option linter.unusedSectionVars false
variable (g : Prop) (F : Test) (x : Prop)
def mark := (¬x ∧ rank g F x) ∨ (x ∧ rank g F (¬x))
theorem doubleNeg : (¬¬x) = x := by
  have k : ¬¬x ↔ x := by
    constructor
    · intro p
      em_cases h : x
      · exact h
      · exact False.elim (p h)
    · exact fun a b => b a
  exact modalized_fregean _ _ (nec% k)
theorem symm (h : mark g F (¬x)) : mark g F x := by
  rcases h with h|h
  · rw [doubleNeg x] at h
    exact Or.inr h
  · rw [doubleNeg x] at h
    exact Or.inl h
theorem dropOne (h : rank g (nextAt g F) x) : poss g (x ∧ rank g F (¬x)) := by
  have k : (g → ¬(x ∧ rank g F (¬x))) →
      (g ∧ x ∧ F (¬x)) → (g ∧ x ∧ nextAt g F (¬x)) := by
    intro n t
    em_cases e : nextAt g F (¬x)
    · exact ⟨t.1,t.2.1,e⟩
    · exact False.elim (n t.1 ⟨t.2.1,t.2.2,e⟩)
  exact fun t => h.2 (dia_mono _ _ (modal_K _ _ (nec% k) t) h.1)
theorem previous (h : mark g (nextAt g F) x) : poss g (mark g F x) := by
  rcases h with a|a
  · exact liftPoss (carry (nec% (show x ∧ rank g F (¬x) → mark g F x from Or.inr)))
      (dropOne g F x a.2)
  · exact liftPoss (carry (nec% (show ¬x ∧ rank g F (¬¬x) → mark g F x from
      fun t => symm g F x (Or.inr t)))) (dropOne g F (¬x) a.2)
theorem hits (u : g) (n : ¬vicinity) (f : generated g F) :
    ∃ x, mark g F x := by
  obtain ⟨z,t,r⟩ := ExactRank.realize g F u n f
  exact ⟨z,Or.inl ⟨r,t⟩⟩

def reaches (F : Test) (x : Prop) := (¬x ∧ F x) ∨ (x ∧ F (¬x))
theorem sign (d : below (nextAt g F) F) (u : g) (q : reaches F x) : F x := by
  rcases q with t|t
  · exact t.2
  · exact now (dia_intro _ (And.intro u t)) (d x)
theorem bothSigns (d : below (nextAt g F) F) (u : g) (q : reaches F x) : F x ∧ F (¬x) := by
  refine ⟨sign g F x d u q,?_⟩
  rcases q with t|t
  · have a : F (¬¬x) := (doubleNeg x).symm ▸ t.2
    exact now (dia_intro _ (And.intro u (And.intro t.1 a))) (d (¬x))
  · exact t.2
theorem prevent (h : mark g F x) : ¬(nextAt g F x ∧ nextAt g F (¬x)) := by
  intro m
  exact h.elim (fun i => i.2.2 m.1) (fun i => i.2.2 m.2)
theorem reflect (p : Prop) (h : poss g (nextAt g F p)) : nextAt g F p := by
  have r : ¬ nextAt g F p → later g (¬ nextAt g F p) := by
    intro a
    have k : ¬◇ (nextAt g F p) := fun k => a (dia_dia _ k)
    exact carry (box_not_of_not_dia _ k)
  em_cases t : nextAt g F p
  · exact t
  · exact False.elim (h (r t))
theorem guarded (d : generated g F) : □ (generated g F) :=
  d (fun H => □ (generated g H)) (nec% (generatedStart g))
    (fun H b => modal_K _ _ (nec% (nextGenerated g H)) b)
theorem disallows (d : generated g F) (h : mark g F x) :
    ¬poss g (reaches (nextAt g F) x) := by
  intro k
  have t : later g (reaches (nextAt g F) x → nextAt g F x ∧ nextAt g F (¬x)) := by
    have a : generated g F → g → reaches (nextAt g F) x →
        nextAt g F x ∧ nextAt g F (¬x) :=
      fun b => bothSigns g _ x (descends g _ (nextGenerated g F b))
    exact modal_K _ _ (nec% a) (guarded g F d)
  have s := liftPoss t k
  exact prevent g F x h ⟨reflect g F x (liftPoss
    (carry (nec% (show nextAt g F x ∧ nextAt g F (¬x) → nextAt g F x from And.left))) s),
    reflect g F (¬x) (liftPoss
    (carry (nec% (show nextAt g F x ∧ nextAt g F (¬x) → nextAt g F (¬x) from And.right))) s)⟩
theorem lower (H : Test) (d : below H F) (t : mark g H x) : reaches F x := by
  rcases t with a|a
  · exact Or.inl ⟨a.1,now a.2.1 (d x)⟩
  · exact Or.inr ⟨a.1,now a.2.1 (d (¬x))⟩
#classicism_check doubleNeg symm dropOne previous hits sign bothSigns prevent reflect guarded disallows lower
#classicism_types doubleNeg symm dropOne previous hits sign bothSigns prevent reflect guarded disallows lower
end Classicism.ChangeRank
