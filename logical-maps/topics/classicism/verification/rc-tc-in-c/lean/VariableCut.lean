import ManyValues
namespace Classicism.VariableCut
open Heights Uniform FinHist CriticalCut
set_option linter.unusedSectionVars false
variable {α : Type} [Ty α] (g : Prop) (A B : Pred α) (R : α → Pred α)
def first (x : α) := A x ∧ ∀ y, B y ↔ A y ∧ R y x
def omitted := ∃ x, first A B R x
def earlier (T : Pred α) := ∃ x, first A B R x ∧ T x
def cell (T : Pred α) (F : α → Pred α) (i : α) :=
  ∃ x, first A B R x ∧ T x ∧ R i x ∧ F x i
def regressive (T : Pred α) (F : α → Pred α) :=
  ∀ x, A x → T x → ∃ i, A i ∧ R i x ∧ F x i
theorem noPoint (n : ∃ i, B i) (e : unbounded B R)
    (f : each A (leastOrNext A R)) : ¬omitted A B R := by
  rintro ⟨x,k,r⟩
  exact atLimit A B R x r n e (f x k)
theorem notNatural (h : ∀ i, A i ↔ B i) (s : steady g B) (k : wi g B)
    (j : ∀ i, A i → ∀ y, A y → R i y → later g (R i y))
    (f : unbounded A R) (n : ∃ y, A y) (m : poss g (omitted A B R)) :
    ¬later g (each A (leastOrNext A R)) := by
  intro a
  obtain ⟨y,t⟩ := n
  have c := mpG (carry (nec% (show B y → ∃ z, B z from fun p => ⟨y,p⟩))) (s y ((h y).mp t))
  exact m (mpG (mpG (mpG (carry (nec% (noPoint A B R))) c) (bounds g A B R h s k j f)) a)
variable (T : Pred α) (F : α → Pred α)
theorem recover (f : regressive A R T F) (w : earlier A B R T) :
    ∃ i, B i ∧ cell A B R T F i := by
  obtain ⟨x,t,e⟩ := w
  obtain ⟨i,m,l,h⟩ := f x t.1 e
  exact ⟨i,(t.2 i).mpr ⟨m,l⟩,x,t,e,l,h⟩
theorem press (h : ∀ i, A i ↔ B i) (k : wi g B)
    (f : later g (regressive A R T F)) (q : Prop)
    (m : poss g (q ∧ earlier A B R T)) :
    ∃ i, A i ∧ poss g (q ∧ cell A B R T F i) := by
  have l : regressive A R T F → q ∧ earlier A B R T →
      ∃ i, B i ∧ q ∧ cell A B R T F i := by
    intro u z
    obtain ⟨i,b,c⟩ := recover A B R T F u z.2
    exact ⟨i,b,z.1,c⟩
  obtain ⟨i,b,c⟩ := occurs g B (fun i => q ∧ cell A B R T F i) k
    (liftPoss (mpG (carry (nec% l)) f) m)
  exact ⟨i,(h i).mpr b,c⟩
theorem upper (h : ∀ i, A i ↔ B i) (k : wi g B)
    (f : later g (regressive A R T F)) (w : Prop)
    (b : ∀ i, A i → later g (cell A B R T F i → w)) :
    later g (earlier A B R T → w) := by
  have r := k (fun i => cell A B R T F i → w)
    (fun i d => b i ((h i).mpr d))
  have t : regressive A R T F → (∀ i, B i → cell A B R T F i → w) →
      earlier A B R T → w := by
    intro l z e
    obtain ⟨i,y,d⟩ := recover A B R T F l e
    exact z i y d
  exact mpG (mpG (carry (nec% t)) f) r
#classicism_check noPoint notNatural recover press upper
#classicism_types noPoint notNatural recover press upper
end Classicism.VariableCut
