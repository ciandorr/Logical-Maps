import PersistentChain
namespace Classicism.Switches
open PersistentChain
set_option linter.unusedSectionVars false
variable {σ τ : Type} [Ty σ] [Ty τ]
def vicinity := ∃ v : Prop, v ∧ ∀ q : Prop, q → □ (v → ◇ q)
def coex (X Y : σ → Prop) := ∀ x, X x ↔ Y x
def mix (q : Prop) (X Y : σ → Prop) := fun z => (q ∧ X z) ∨ (¬q ∧ Y z)
variable (p q : Prop) (X Y : σ → Prop)
theorem same (h : q) : coex (mix q X Y) X :=
  fun _ => ⟨fun t => t.elim And.right (fun k => False.elim (k.1 h)),
    fun t => Or.inl ⟨h,t⟩⟩
theorem revert (d : ¬◇ q) : mix q X Y = Y := by
  apply intensionality
  exact modal_K _ _ (nec% (show ¬q → ∀ z, mix q X Y z ↔ Y z from
    fun n _ => ⟨fun h => h.elim (fun t => False.elim (n t.1)) And.right,
      fun h => Or.inr ⟨n,h⟩⟩)) (box_not_of_not_dia q d)
theorem anywhere (n : ¬vicinity) (u : p) :
    ∃ r : Prop, r ∧ ◇ (p ∧ ¬◇r) := by
  em_cases h : ∃ r : Prop, r ∧ ◇ (p ∧ ¬◇r)
  · exact h
  · apply False.elim
    apply n
    refine ⟨p,u,?_⟩
    intro r t
    have b : □ (¬(p ∧ ¬◇r)) := box_not_of_not_dia _ (fun w => h ⟨r,t,w⟩)
    have l : ¬(p ∧ ¬◇r) → p → ◇r := by
      intro k z
      em_cases i : ◇r
      · exact i
      · exact False.elim (k ⟨z,i⟩)
    exact modal_K _ _ (nec% l) b

theorem switchAll (n : ¬vicinity) (u : p) :
    ∃ F : (σ → Prop) → (σ → Prop) → σ → Prop,
      (∀ A B, coex (F A B) A) ∧ ◇ (p ∧ ∀ A B, F A B = B) := by
  obtain ⟨r,t,w⟩ := anywhere p n u
  exact ⟨mix r,fun A B => same r A B t,
    dia_mono _ _ (nec% (show p ∧ ¬◇r → p ∧ ∀ A B : σ → Prop, mix r A B = B from
      fun d => ⟨d.1,fun A B => revert r A B d.2⟩)) w⟩

variable (A : (σ → Prop) → Prop)
theorem spread (n : ¬vicinity) (per : ∀ Z, A Z → □ (A Z))
    (h : ∀ Z, coex Z X → A Z) : A Y := by
  em_cases k : A Y
  · exact k
  · obtain ⟨r,t,w⟩ := anywhere _ n k
    have a := per _ (h _ (same r X Y t))
    have b : (A (mix r X Y) → ¬(¬ A Y ∧ ¬◇r)) :=
      fun s f => f.1 ((revert r X Y f.2) ▸ s)
    exact False.elim (not_dia_of_box_not _ (modal_K _ _ (nec% b) a) w)

theorem openDense (n : ¬vicinity) (per : ∀ Z, ¬ A Z → □ (¬ A Z)) (k : A Y) :
    ∃ Z, coex Z X ∧ A Z := by
  em_cases e : ∃ Z, coex Z X ∧ A Z
  · exact e
  · exact False.elim (spread X Y (fun z => ¬A z) n per
      (fun z h a => e ⟨z,h,a⟩) k)

theorem localCollapse (n : ¬vicinity) (f : (σ → Prop) → τ)
    (h : ∀ Z, coex Z X → f Z = f X) : f Y = f X :=
  spread X Y (fun z => f z = f X) n (fun _ => necessity_of_identity _ _) h

theorem eventOfSeparation (f : (σ → Prop) → τ)
    (h : ∀ Z, coex Z X → f Z = f X) :
    ∀ r : Prop, r → □ (f Y ≠ f X → ◇ r) := by
  intro r t
  have e := necessity_of_identity _ _ (h _ (same r X Y t))
  have b : f (mix r X Y) = f X → f Y ≠ f X → ◇r := by
    intro k i
    em_cases w : ◇r
    · exact w
    · rw [revert r X Y w] at k
      exact False.elim (i k)
  exact modal_K _ _ (nec% b) e

theorem unif (f : (σ → Prop) → τ) (h : ∀ Z, coex Z X → f Z = f X)
    (v : f Y ≠ f X) : vicinity :=
  ⟨f Y ≠ f X,v,eventOfSeparation X Y f h⟩

theorem noSeparation (n : ¬vicinity) (f : (σ → Prop) → σ → Prop)
    (c : ∀ Z, coex (f Z) Z) (e : ∃ z : σ, X z ↔ ¬Y z) :
    ¬ (∀ Z, coex Z X → f Z = f X) := by
  intro j
  have w := localCollapse X Y n f j
  obtain ⟨z,b⟩ := e
  have t := c Y z
  rw [w] at t
  have s := (c X z).symm.trans t
  em_cases h : Y z
  · exact (b.mp (s.mpr h)) h
  · exact h (s.mp (b.mpr h))

#classicism_check same revert anywhere switchAll spread openDense localCollapse eventOfSeparation unif noSeparation
#classicism_types same revert anywhere switchAll spread openDense localCollapse eventOfSeparation unif noSeparation
end Classicism.Switches
