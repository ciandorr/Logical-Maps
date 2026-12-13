import ExtendGuard
namespace Classicism.GuardRec
open FutureRec ExtendGuard
set_option linter.unusedSectionVars false
variable {ι σ : Type} [Ty ι] [Ty σ]
variable (r : ι → ι → Prop)
abbrev Label (ι : Type) := ι → Prop → Prop
def mark (a : ι) (p : Prop) : Label ι := fun b q => a = b ∧ p = q
def edge (Y X : Label ι) := ∃ b q a p, mark b q = Y ∧ mark a p = X ∧
    q ∧ □ (q → p) ∧ r b a ∧ reached r q b
theorem distinct (a b : ι) (p q : Prop) (h : mark a p = mark b q) : a = b ∧ p = q := by
  have t : mark b q b q := ⟨rfl,rfl⟩
  rw [←h] at t
  exact t
variable (P : Label ι → Prop) (p : Prop)
def over (a : ι) := ∀ q, □ (q → p) → P (mark a q)
theorem climb (a : ι) (q : Prop) (d : □ (q → p))
    (e : ∀ b, dep r p b a → over P p b) : ∀ Y, edge r Y (mark a q) → P Y := by
  rintro _ ⟨b,u,x,v,rfl,t,k,l,m,_⟩
  obtain ⟨rfl,rfl⟩ := distinct x a v q t
  have f : □ (u → v) → □ (u → p) :=
    modal_K _ _ (modal_K _ _ (nec% (show (v → p) → (u → v) → u → p from
      fun i j a => i (j a))) d)
  exact e b ⟨box_elim (f l) k,m⟩ u (f l)

theorem liftStep (h : progressive (edge r) P) : ∀ a, below (dep r p) (over P p) a → over P p a :=
  fun a w q d => box_elim h _ (modal_K _ _ (modal_K _ _ (nec% (climb r P p a q))
    (modal_four _ d)) w)
theorem useAt (a : ι) (w : reached r p a) (h : progressive (edge r) P) : P (mark a p) :=
  accAt (dep r p) (over P p) (modal_K _ _ (nec% (liftStep r P p)) (modal_four _ h)) a w
    p (nec% (show p → p from id))
theorem allEarlier (h : progressive (edge r) P) : ∀ X Y, edge r Y X → P Y := by
  rintro _ _ ⟨b,q,a,_,rfl,_,_,_,_,m⟩
  exact useAt r P q b m h
theorem induction : inductionOn (edge r) := by
  intro Z h X
  exact box_elim h X (converse_barcan _ (modal_K _ _ (nec% (allEarlier r Z))
    (modal_four _ h)) X)
theorem choose (rc : RC σ) (U : Label ι → (Label ι → σ → Prop) → σ → Prop)
    (s : ∀ x H, ∃ y, U x H y) :
    ∃ G, ∀ a, Row (G a) ∧ ∀ y, G a y → U a (cut (edge r) G a) y :=
  dependentChoice (edge r) U (nec% (induction r)) rc s

#classicism_check distinct climb liftStep useAt allEarlier induction choose
#classicism_types distinct climb liftStep useAt allEarlier induction choose
end Classicism.GuardRec
