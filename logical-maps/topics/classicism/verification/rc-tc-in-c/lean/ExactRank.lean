import Alternate
namespace Classicism.ExactRank
open Heights GateWords Switches OpenCone Alternate
set_option linter.unusedSectionVars false
variable (g v y w x : Prop) (F : Test)

theorem interior (p : Prop) (t : p) : O True (◇ p) :=
  ⟨dia_intro p t,carry (nec% trivial),
   nec% (show True ∧ ◇◇ p → ◇ p from fun a => dia_dia p a.2)⟩
theorem narrow (k : O g v) (p : Prop) (t : p) : O g (v ∧ ◇ p) := by
  have s : (g ∧ ◇ v → v) → g ∧ ◇ (v ∧ ◇ p) → v ∧ ◇ p := by
    intro l a
    exact ⟨l ⟨a.1,dia_mono _ _ (nec% (show v ∧ ◇ p → v from And.left)) a.2⟩,
      dia_dia p (dia_mono _ _ (nec% (show v ∧ ◇ p → ◇ p from And.right)) a.2)⟩
  exact ⟨⟨k.1,dia_intro p t⟩,link _ _ _ (nec% (show v ∧ ◇ p → v from And.left)) k.2.1,
    modal_K _ _ (nec% s) k.2.2⟩
theorem freshOpen (n : ¬vicinity) (k : O g v) :
    ∃ z, O g z ∧ later z v ∧ later z (◇ (v ∧ ¬z)) := by
  obtain ⟨q,h,b⟩ := Switches.anywhere v n k.1
  let a := v ∧ ¬◇q
  let z := (v ∧ ◇q) ∧ ◇a
  have f : (g ∧ ◇ (v ∧ ◇q) → v ∧ ◇q) → g ∧ ◇z → z := by
    intro l e
    exact ⟨l ⟨e.1,dia_mono _ _ (nec% (show z → v ∧ ◇q from And.left)) e.2⟩,
      dia_dia a (dia_mono _ _ (nec% (show z → ◇a from And.right)) e.2)⟩
  have o : O g (v ∧ ◇q) := narrow g v k q h
  have t : later a (v ∧ ¬ z) := nec% (show a → v ∧ ¬ z from
    fun r => ⟨r.1,fun l => r.2 l.1.2⟩)
  have d : later z (v ∧ ◇q) := nec% (show z → v ∧ ◇q from And.left)
  exact ⟨z,⟨⟨o.1,b⟩,link _ _ _ d o.2.1,modal_K _ _ (nec% f) o.2.2⟩,
    nec% (show z → v from fun e => e.1.1),link _ _ _ (nec% (show z → ◇a from And.right))
      (modal_K _ _ (nec% (show later a (v ∧ ¬z) → ◇a → ◇(v ∧ ¬z)
        from dia_mono _ _)) (bare t))⟩

def upper (v x : Prop) (F : Test) := later (g ∧ ¬v) (¬(x ∧ F (¬x)))
def bands (F : Test) :=
  ∃ v y : Prop, O g v ∧ ∀ x, extendsAway v y x → later v (F x) ∧ upper g v x F
theorem initial (u : g) : bands g start := by
  refine ⟨g,True,⟨u,trueThere _,nec% (show g ∧ ◇g → g from And.left)⟩,?_⟩
  intro p _
  exact ⟨carry (nec% trivial), nec% (show g ∧ ¬g → ¬(p ∧ start (¬p))
    from fun z _ => z.2 z.1)⟩

theorem upperStep (o : O g w) (e : extendsAway w (v ∨ ¬ y) x)
    (m : upper g v (¬x) F) : upper g w x (nextAt g F) := by
  have a : (¬w → (x ↔ v ∨ ¬y)) → (g ∧ ¬v → ¬(¬x ∧ F (¬¬x))) →
      (g ∧ ¬x ∧ F (¬¬x)) → w := by
    intro l k s
    em_cases h : w
    · exact h
    · exact False.elim (k ⟨s.1,fun t => s.2.1 ((l h).mpr (Or.inl t))⟩ s.2)
  have b : later (g ∧ ¬x ∧ F (¬¬x)) w := modal_K _ _ (modal_K _ _ (nec% a) e) m
  have r : (g ∧ ◇ w → w) → later (g ∧ ¬x ∧ F (¬¬x)) w →
      (g ∧ ¬w) → ¬(x ∧ nextAt g F (¬x)) :=
    fun f d i c => i.2 (f ⟨i.1,dia_mono _ _ d c.2⟩)
  exact modal_K _ _ (modal_K _ _ (nec% r) o.2.2) (bare b)
theorem extend (n : ¬vicinity) (f : bands g F) : bands g (nextAt g F) := by
  obtain ⟨b,z,h,m⟩ := f
  obtain ⟨p,d,t,j⟩ := freshOpen g b n h
  refine ⟨p,b ∨ ¬z,d,?_⟩
  intro a e
  obtain ⟨l,k⟩ := m _ (flip b z p a t e)
  exact ⟨turn g b z p a F h.2.1 j e l,upperStep g b z p a F d e k⟩

def rank (F : Test) (x : Prop) := F x ∧ ¬nextAt g F x
theorem realize (u : g) (n : ¬vicinity) (f : generated g F) :
    ∃ x, rank g F x ∧ ¬x := by
  obtain ⟨b,z,h,m⟩ := f (bands g) (initial g u) (fun H => extend g H n)
  have a : extendsAway b z (¬b ∧ z) :=
    nec% (show ¬b → (¬b ∧ z ↔ z) from fun k => ⟨And.right,And.intro k⟩)
  obtain ⟨l,j⟩ := m _ a
  have d : (g ∧ ¬b → ¬((¬b ∧ z) ∧ F (¬(¬b ∧ z)))) →
      ¬ (g ∧ (¬b ∧ z) ∧ F (¬(¬b ∧ z))) := fun k s => k ⟨s.1,s.2.1.1⟩ s.2
  exact ⟨_,⟨now h.1 l,not_dia_of_box_not _ (modal_K _ _ (nec% d) j)⟩,fun s => s.1 h.1⟩
#classicism_check interior narrow freshOpen initial upperStep extend realize
#classicism_types interior narrow freshOpen initial upperStep extend realize
end Classicism.ExactRank
