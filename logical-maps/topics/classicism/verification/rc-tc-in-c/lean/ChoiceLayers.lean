import OrbitMasks
namespace Classicism.ChoiceLayers
open FinHist FutureRec Heights Uniform
set_option linter.unusedSectionVars false
variable {α : Type} [Ty α]
variable (p : Prop) (D R : Pred α) (K : Pred α → Pred α)
def req (z : α) := D z ∧ R z
def test (z : α) := R z ∧ K (req D R) z
def bit (z : α) := p ∧ D z ∧ test D R K z
def layer (z : α) := poss p (D z ∧ test D R K z)
theorem hit (w : ∃ z, req D R z) (h : Selector K) :
    ∃ z, D z ∧ test D R K z := by
  obtain ⟨z,t,u,_⟩ := h _ w
  exact ⟨z,t.1,t.2,u⟩
theorem possible (h : later p (Selector K)) (a : α) (d : poss p (D a))
    (u : later p (R a)) : poss p (∃ z, D z ∧ test D R K z) :=
  liftPoss (mpG (mpG (carry (nec% (show Selector K → R a → D a →
    ∃ z, D z ∧ test D R K z from fun k b c => hit D R K ⟨a,c,b⟩ k))) h) u) d
theorem inD (a : α) (t : layer p D R K a) : poss p (D a) :=
  liftPoss (carry (nec% (show D a ∧ test D R K a → D a from fun k => k.1))) t
theorem inR (a : α) (t : layer p D R K a) (u : later p (R a) ∨ later p (¬ R a)) :
    later p (R a) :=
  u.elim id (fun j => False.elim (t (mpG (carry (nec% (show ¬R a →
    ¬(D a ∧ test D R K a) from fun k w => k w.2.1))) j)))
theorem occurs (a : α) (t : layer p D R K a) : ◇ (bit p D R K a) := by
  em_cases l : ◇ (bit p D R K a)
  · exact l
  · have w := box_not_of_not_dia _ l
    exact False.elim (t (modal_K _ _ (nec% (show ¬bit p D R K a →
      p → ¬(D a ∧ test D R K a) from fun g k b => g ⟨k,b⟩)) w))
theorem points (a b : α) (h : Selector K) (j : D a ∧ test D R K a)
    (l : D b ∧ test D R K b) : a = b := by
  obtain ⟨z,_,_,w⟩ := h (req D R) ⟨a,j.1,j.2.1⟩
  exact (w a j.2.2).trans (w b l.2.2).symm
theorem apart (h : later p (Selector K)) (a b : α) (d : later p (a ≠ b)) :
    □ (¬(bit p D R K a ∧ bit p D R K b)) := by
  exact modal_K _ _ (modal_K _ _ (nec% (show (p → Selector K) → (p → a ≠ b) →
    ¬(bit p D R K a ∧ bit p D R K b) from fun k z t =>
      z t.1.1 (points D R K a b (k t.1.1) t.1.2 t.2.2))) h) d
theorem separate (h : later p (Selector K)) (a b : α) (d : later p (a ≠ b))
    (u : layer p D R K a) : bit p D R K a ≠ bit p D R K b := by
  intro m
  have k := apart p D R K h a b d
  rw [← m] at k
  exact not_dia_of_box_not _ (modal_K _ _ (nec% (show ¬(bit p D R K a ∧ bit p D R K a) →
    ¬bit p D R K a from fun l z => l ⟨z,z⟩)) k) (occurs p D R K a u)

#classicism_check hit possible inD inR occurs points apart separate
#classicism_types hit possible inD inR occurs points apart separate
end Classicism.ChoiceLayers
