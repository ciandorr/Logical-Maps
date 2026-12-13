import Support
namespace Classicism.GateWords
open Switches Support SetChoices MaskBasis Blocks FutureRec
set_option linter.unusedSectionVars false
abbrev W := Prop → Prop → Prop
def active (p : Prop) := p
def refineAt (p q : Prop) := □ (q → p) ∧ ¬□ (p → q)
def domain : W → Prop := words refineAt active
def tag (H : W) (b : Prop) (X : W) :=
    domain X ∧ wordAdd refineAt active b X H
theorem link (p q r : Prop) (h : □ (p → q)) (k : □ (q → r)) : □ (p → r) :=
  modal_K _ _ (modal_K _ _ (nec% (show (p → q) → (q → r) → p → r from
    fun f l a => l (f a))) h) k
theorem order : OrderLaws refineAt active :=
  ⟨fun _ _ h => h.2 h.1,fun _ _ _ _ _ _ h k =>
    ⟨link _ _ _ k.1 h.1,fun d => h.2 (link _ _ _ d k.1)⟩⟩
theorem asym : Asym refineAt active := fun _ _ _ _ h k => k.2 h.1
theorem unbounded (n : ¬vicinity) (i : Prop) (d : active i) :
    ∃ j, active j ∧ refineAt i j := by
  obtain ⟨q,u,v⟩ := anywhere i n d
  refine ⟨i ∧ q,⟨d,u⟩,nec% (show i ∧ q → i from And.left),?_⟩
  intro h
  have k : (i → i ∧ q) → ¬ (i ∧ ¬◇q) := fun l t => t.2 (dia_intro q (l t.1).2)
  exact not_dia_of_box_not _ (modal_K _ _ (nec% k) h) v
theorem fit (n : ¬vicinity) : room domain tag := by
  have a := wordsAlphabet (σ := Prop) refineAt active asym order (unbounded n) ⟨True,trivial⟩
  intro b x v
  obtain ⟨w,h,k⟩ := a.1 b x v
  exact ⟨w,h,⟨v,k⟩,fun c y j => a.2 b c x y w v j.1 h k j.2⟩
theorem existsBig (n : ¬vicinity) (rc : RC (Table W)) (g : Prop) (u : g) :
    ∃ b : Prop, b ∧ large domain (g ∧ ¬b) :=
  Support.split domain g tag n u (fit n) rc
theorem possible (c : Prop) (k : large domain c) : ◇ c := by
  em_cases h : ◇ c
  · exact h
  · apply False.elim
    apply k
    refine ⟨fun _ Y => Y = nilSet,?_⟩
    intro V t
    have f : (¬c) → (∀ z, V z → domain z ∧ c) → coex V nilSet :=
      fun d l z => ⟨fun i => False.elim (d (l z i).2),fun i => False.elim i⟩
    have e : V = nilSet := intensionality _ _ (modal_K _ _ (modal_K _ _ (nec% f)
      (box_not_of_not_dia c h)) t)
    exact ⟨noneAt Prop Prop,SetChoices.nil _ _,e,fun _ d => e.trans d.symm⟩

#classicism_check link order asym unbounded fit existsBig possible
#classicism_types link order asym unbounded fit existsBig possible
end Classicism.GateWords
