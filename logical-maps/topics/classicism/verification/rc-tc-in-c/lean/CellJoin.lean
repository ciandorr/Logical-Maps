import WideCofinal
namespace Classicism.CellJoin
open Heights Uniform FutureRec FinHist CriticalCut WideCofinal
set_option linter.unusedSectionVars false
variable {α : Type} [Ty α] (g : Prop) (B T X : Pred α)
def le (a b : Prop) := □ (a → b)
def value := g ∧ ∃ i, B i ∧ X i ∧ T i
def supremum (q : Prop) :=
  (∀ i, B i → X i → le (g ∧ T i) q) ∧
  ∀ u, (∀ i, B i → X i → le (g ∧ T i) u) → le q u
theorem above (s : steady g B) (e : exactOn g B X) (i : α) (a : B i) (x : X i) :
    le (g ∧ T i) (value g B T X) := by
  have h : (g → B i ∧ X i) → g ∧ T i → value g B T X :=
    fun p t => ⟨t.1,i,(p t.1).1,(p t.1).2,t.2⟩
  exact modal_K _ _ (nec% h) (both (s i a) ((e i a).1 x))
theorem upper (e : exactOn g B X) (u : Prop)
    (f : ∀ i, B i → X i → le (g ∧ T i) u) (i : α) (a : B i) :
    later g (X i → T i → u) := by
  em_cases n : X i
  · have t : (g ∧ T i → u) → g → X i → T i → u := fun d v _ b => d ⟨v,b⟩
    exact modal_K _ _ (nec% t) (f i a n)
  · have t : ¬X i → X i → T i → u := fun b l _ => False.elim (b l)
    exact mpG (carry (nec% t)) ((e i a).2 n)
theorem join (s : steady g B) (k : wi g B) (e : exactOn g B X) :
    supremum g B T X (value g B T X) := by
  refine ⟨above g B T X s e,?_⟩
  intro u f
  have t : (g → ∀ i, B i → X i → T i → u) → value g B T X → u :=
    fun d l => l.2.elim fun i b => d l.1 i b.1 b.2.1 b.2.2
  exact modal_K _ _ (nec% t) (k (fun i => X i → T i → u) (upper g B T X e u f))
theorem openValue (s : steady g B) (k : wi g B) (e : exactOn g B X)
    (o : ∀ i, B i → openCell g (T i)) : openCell g (value g B T X) := by
  have f : ∀ i, B i → later g (X i → T i → later g (value g B T X)) := by
    intro i a
    have t : later g (B i) → later g (X i) → (T i → later g (T i)) →
        X i → T i → later g (value g B T X) := by
      intro b y c _ v
      have m : g → B i → X i → T i → value g B T X :=
        fun l r j z => ⟨l,i,r,j,z⟩
      exact mpG (mpG (mpG (mpG (carry (nec% m)) (trueThere g)) b) y) (c v)
    em_cases h : X i
    · exact mpG (mpG (mpG (carry (nec% t)) (again (s _ a))) (again ((e _ a).1 h))) (o _ a)
    · have l : ¬X i → X i → T i → later g (value g B T X) :=
        fun n x _ => False.elim (n x)
      exact mpG (carry (nec% l)) ((e _ a).2 h)
  have v : (∀ i, B i → X i → T i → later g (value g B T X)) →
      value g B T X → later g (value g B T X) :=
    fun d a => a.2.elim fun i b => d i b.1 b.2.1 b.2.2
  exact mpG (carry (nec% v)) (k _ f)
#classicism_check above upper join openValue
#classicism_types above upper join openValue
end Classicism.CellJoin
