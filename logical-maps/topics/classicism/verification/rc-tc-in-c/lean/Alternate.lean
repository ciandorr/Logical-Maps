import EventOrder
namespace Classicism.Alternate
open Heights GateWords Switches EventOrder
set_option linter.unusedSectionVars false
abbrev Test := Prop → Prop
def start : Test := fun _ => True
def nextAt (g : Prop) (F : Test) : Test := fun x => ◇ (g ∧ x ∧ F (¬ x))
def extendsAway (v y x : Prop) := □ (¬ v → (x ↔ y))
def freedom (g : Prop) (F : Test) :=
  ∃ v y : Prop, v ∧ later v g ∧ ∀ x, extendsAway v y x → later v (F x)
def below (F H : Test) := ∀ x, later (F x) (H x)
def generated (g : Prop) (F : Test) :=
  ∀ U : Test → Prop, U start → (∀ H, U H → U (nextAt g H)) → U F

variable (g v y w x : Prop) (F H : Test)
theorem fresh (n : ¬vicinity) (u : v) :
    ∃ w : Prop, w ∧ later w v ∧ later w (◇ (v ∧ ¬ w)) := by
  obtain ⟨q,h,b⟩ := Switches.anywhere v n u
  let z := v ∧ q ∧ ◇ (v ∧ ¬◇q)
  have t : later (v ∧ ¬◇q) (v ∧ ¬ z) :=
    nec% (show (v ∧ ¬◇q) → (v ∧ ¬ (v ∧ q ∧ ◇ (v ∧ ¬◇q))) from
      fun a => ⟨a.1,fun r => a.2 (dia_intro _ r.2.1)⟩)
  have m : later (◇ (v ∧ ¬◇q)) (◇ (v ∧ ¬ z)) :=
    modal_K _ _ (nec% (show later (v ∧ ¬◇q) (v ∧ ¬ z) →
      ◇ (v ∧ ¬◇q) → ◇ (v ∧ ¬ z) from dia_mono _ _)) (bare t)
  exact ⟨z,⟨u,h,b⟩,nec% (show z → v from And.left),
    link _ _ _ (nec% (show z → ◇ (v ∧ ¬◇q) from fun a => a.2.2)) m⟩
theorem initial (u : g) : freedom g start :=
  ⟨g,True,u,trueThere _,fun _ _ => carry (nec% trivial)⟩
theorem flip (t : later w v) (a : extendsAway w (v ∨ ¬y) x) :
    extendsAway v y (¬x) := by
  have k : (w → v) → (¬w → (x ↔ v ∨ ¬y)) → ¬ v → (¬x ↔ y) := by
    intro p q s
    have r := q (fun u => s (p u))
    constructor
    · intro m
      em_cases h : y
      · exact h
      · exact False.elim (m (r.mpr (Or.inr h)))
    · intro m l
      exact (r.mp l).elim s (fun e => e m)
  exact modal_K _ _ (modal_K _ _ (nec% k) t) a
theorem turn (i : later v g) (j : later w (◇ (v ∧ ¬w)))
    (a : extendsAway w (v ∨ ¬y) x) (z : later v (F (¬x))) : later w (nextAt g F x) := by
  have k : (v → g) → (¬w → (x ↔ v ∨ ¬y)) → (v → F (¬x)) →
      (v ∧ ¬w) → (g ∧ x ∧ F (¬x)) :=
    fun r s f e => ⟨r e.1,(s e.2).mpr (Or.inl e.1),f e.1⟩
  have d := modal_K _ _ (modal_K _ _ (modal_K _ _ (nec% k) i) a) z
  exact link _ _ _ j (modal_K _ _ (nec% (show later (v ∧ ¬w) (g ∧ x ∧ F (¬x)) →
    ◇ (v ∧ ¬w) → nextAt g F x from dia_mono _ _)) (modal_four _ d))
theorem extend (n : ¬vicinity) (f : freedom g F) : freedom g (nextAt g F) := by
  obtain ⟨b,z,ub,r,m⟩ := f
  obtain ⟨p,d,t,j⟩ := fresh b n ub
  exact ⟨p,b ∨ ¬z,d,link _ _ _ t r,fun a e =>
    turn g b z p a F r j e (m _ (flip b z p a t e))⟩
theorem attain (u : g) (n : ¬vicinity) (f : generated g F) :
    ∃ x, F x := by
  obtain ⟨b,z,h,_,k⟩ := f (freedom g) (initial g u) (fun H => extend g H n)
  exact ⟨z,now h (k z (nec% (show ¬ b → (z ↔ z) from fun _ => Iff.rfl)))⟩

theorem shrink (s : below F H) : below (nextAt g F) (nextAt g H) := by
  intro q
  have t : later (g ∧ q ∧ F (¬q)) (g ∧ q ∧ H (¬q)) :=
    modal_K _ _ (nec% (show (F (¬q) → H (¬q)) → (g ∧ q ∧ F (¬q)) →
      (g ∧ q ∧ H (¬q)) from fun f r => ⟨r.1,r.2.1,f r.2.2⟩)) (s (¬q))
  exact modal_K _ _ (nec% (show later (g ∧ q ∧ F (¬q)) (g ∧ q ∧ H (¬q)) →
    nextAt g F q → nextAt g H q from dia_mono _ _)) (bare t)
theorem descends (f : generated g F) : below (nextAt g F) F :=
  f (fun I => below (nextAt g I) I) (fun _ => carry (nec% trivial))
    (fun _ t => shrink g _ _ t)
theorem nextGenerated (f : generated g F) : generated g (nextAt g F) :=
  fun U s h => h F (f U s h)
theorem generatedStart : generated g start := fun _ k _ => k
theorem neverStops (u : g) (n : ¬vicinity) (f : generated g F) :
    ∃ x, nextAt g F x ∧ F x := by
  obtain ⟨z,t⟩ := attain g _ u n (nextGenerated g F f)
  exact ⟨z,t,now t (descends g F f z)⟩
#classicism_check fresh initial flip turn extend attain shrink descends nextGenerated generatedStart neverStops
#classicism_types fresh initial flip turn extend attain shrink descends nextGenerated generatedStart neverStops
end Classicism.Alternate
