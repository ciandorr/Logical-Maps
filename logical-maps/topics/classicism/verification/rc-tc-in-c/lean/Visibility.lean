import EventOrder
import OrderReach
namespace Classicism.Visibility
open FinHist Heights OrderReach
set_option linter.unusedSectionVars false
def op (x : Prop) := x ∧ later (◇ x) x
def sees (v c : Prop) := ∀ d, ◇ d → later d c → later v (◇ d)
def visible (c : Prop) := ∃ v, v ∧ sees v c
def uniform := ∀ u : Prop, u → visible (¬◇ u)
theorem monotone (x y : Prop) (h : later x y) : later (◇ x) (◇ y) :=
  modal_K _ _ (nec% (show □ (x → y) → ◇ x → ◇ y from dia_mono x y)) (bare h)
theorem close (x y : Prop) (h : later x (◇ y)) : later (◇ x) (◇ y) :=
  implications _ _ _ (monotone x (◇ y) h) (nec% (dia_dia y))
theorem opening (x : Prop) (t : ◇ x) : op (◇ x) := ⟨t,nec% (dia_dia x)⟩
theorem unionOpen (x y : Prop) (a : op x) (b : op y) : op (x ∨ y) := by
  have h : (◇ x → x) → (◇ y → y) → ◇ (x ∨ y) → x ∨ y := by
    intro p q k
    em_cases w : ◇ x
    · exact Or.inl (p w)
    · have r := box_not_of_not_dia x w
      exact Or.inr (q (dia_mono _ _ (nec% (show (x ∨ y) ∧ ¬x → y from
        fun t => t.1.elim (fun j => False.elim (t.2 j)) id)) (dia_and_of_dia_box _ _ k r)))
  exact ⟨Or.inl a.1,modal_K _ _ (modal_K _ _ (nec% h) a.2) b.2⟩
theorem missed (x y : Prop) (h : ¬later x y) : ◇ (x ∧ ¬y) := by
  em_cases k : ◇ (x ∧ ¬y)
  · exact k
  · have a : ¬ (x ∧ ¬y) → x → y := by
      intro g d
      em_cases f : y
      · exact f
      · exact False.elim (g ⟨d,f⟩)
    exact False.elim (h (modal_K _ _ (nec% a) (box_not_of_not_dia _ k)))
theorem part (v c d : Prop) (s : sees v c) (l : later d c) : sees v d :=
  fun z m a => s z m (implications _ _ _ a l)
theorem keep (v c w : Prop) (s : sees v c) (l : later w v) : sees w c :=
  fun z m a => implications _ _ _ l (s z m a)
theorem split (v x z : Prop) (h : sees v (¬x)) (f : op z) : later z x ∨ later v z := by
  em_cases e : later z x
  · exact Or.inl e
  · have a := h (z ∧ ¬x) (missed z x e) (nec% (show z ∧ ¬x → ¬x from And.right))
    have b := monotone _ _ (nec% (show z ∧ ¬x → z from And.left))
    exact Or.inr (implications _ _ _ (implications _ _ _ a b) f.2)
theorem recovers (v x : Prop) (h : ∀ z, op z → later z x ∨ later v z) : sees v (¬x) := by
  intro d m l
  rcases h (◇ d) (opening d m) with k|k
  · have t := implications _ _ _ (nec% (dia_intro d)) k
    have a := both t l
    exact False.elim (not_dia_of_box_not d (modal_K _ _
      (nec% (show (d → x ∧ ¬x) → ¬d from fun b z => (b z).2 (b z).1)) a) m)
  · exact k
theorem opened (v c : Prop) (h : sees v c) : sees (◇ v) c :=
  fun d a l => close v d (h d a l)
theorem equivGap (u : Prop) : visible (¬◇ u) ↔
    ∃ v, op v ∧ ∀ z, op z → later z (◇ u) ∨ later v z := by
  constructor
  · rintro ⟨v,t,h⟩
    exact ⟨◇ v,opening _ (dia_intro v t),fun z => split _ _ z (opened v _ h)⟩
  · rintro ⟨v,t,h⟩
    exact ⟨v,t.1,recovers v _ h⟩
theorem fixes (v c x : Prop) (s : sees v c) :
    later v (◇ (c ∧ x)) ∨ later v (¬◇ (c ∧ x)) := by
  em_cases h : ◇ (c ∧ x)
  · exact Or.inl (s _ h (nec% (show c ∧ x → c from And.left)))
  · have k := box_not_of_not_dia _ h
    exact Or.inr (carry (modal_K _ _ (nec% (not_dia_of_box_not _)) (modal_four _ k)))
theorem fixesNeg (v c x : Prop) (s : sees v c) (h : ¬later c x) :
    later v (¬later c x) := by
  have t := s _ (missed c x h) (nec% (show c ∧ ¬x → c from And.left))
  have m : ◇ (c ∧ ¬x) → ¬later c x := by
    intro k b
    exact not_dia_of_box_not _ (modal_K _ _ (nec% (show (c → x) → ¬(c ∧ ¬x) from
      fun f z => z.2 (f z.1))) b) k
  exact mpG (carry (nec% m)) t
theorem unequal {σ : Type} [Ty σ] (v c : Prop) (s : sees v c)
    (P Q : Pred σ) (a : □ (∀ x, P x → c)) (b : □ (∀ x, Q x → c))
    (e : P ≠ Q) : later v (P ≠ Q) := by
  have f : ¬later c (∀ x, P x ↔ Q x) := by
    intro j
    have h : (∀ x, P x → c) → (∀ x, Q x → c) →
        (c → ∀ x, P x ↔ Q x) → ∀ x, P x ↔ Q x :=
      fun r t l x => ⟨fun u => (l (r x u) x).mp u,fun u => (l (t x u) x).mpr u⟩
    exact e (intensionality _ _ (modal_K _ _ (modal_K _ _ (modal_K _ _ (nec% h) a) b) j))
  have m : ¬later c (∀ x, P x ↔ Q x) → P ≠ Q := by
    intro z k
    have j : P = Q → c → ∀ x, P x ↔ Q x :=
      fun g _ x => Iff.of_eq (congrFun g x)
    exact z (modal_K _ _ (nec% j) (necessity_of_identity _ _ k))
  exact mpG (carry (nec% m)) (fixesNeg v c _ s f)
theorem linearGives (h : ∀ u v, op u → op v → later u v ∨ later v u) : uniform := by
  intro u t
  apply (equivGap u).mpr
  have a := opening u (dia_intro u t)
  exact ⟨_,a,fun z b => h z _ b a⟩
#classicism_check monotone close opening unionOpen missed part keep split recovers opened equivGap fixes fixesNeg unequal linearGives
#classicism_types monotone close opening unionOpen missed part keep split recovers opened equivGap fixes fixesNeg unequal linearGives
end Classicism.Visibility
