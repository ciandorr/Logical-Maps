import GenericStep
import DecideFields
namespace Classicism.FiniteTasks
open FinHist Heights Uniform DenseFilter GuardCompare
set_option linter.unusedSectionVars false
variable {ι : Type} [Ty ι]
variable (g : Prop) (T : ι → Prop → Prop) (A : Pred ι) (x : ι) (c r : Prop)
def ready := ∀ y b, T y b → later g (∀ a, later a b → T y a)
def one := ∃ a, dense g a ∧ later a c ∧ T x a
def possible := ∀ y b, g → dense g b → poss g (one g T y b)
def good := later g (ready g T ∧ possible g T)
def allAt := ∀ y, A y → T y c
def many := ∃ a, dense g a ∧ later a c ∧ allAt T A a
def possibleAll := ∀ p, g → dense g p → poss g (many g T A p)
def process := small A ∧ (good g T → possibleAll g T A)
theorem persist (h : small A) (s : ready g T) (j : allAt T A c) :
    later g (∀ b, later b c → allAt T A b) := by
  have f := liftOf h (fun y => g → ∀ b, later b c → T y b) (fun y k => s y c (j y k))
  exact modal_K _ _ (nec% (show (∀ y, A y → g → ∀ b, later b c → T y b) →
    g → ∀ b, later b c → allAt T A b from fun n u b p y a => n _ a u b p)) f
theorem first (u : g) (t : dense g c) : poss g (many g T nilH c) :=
  here u ⟨c,t,trueThere c,fun _ y => False.elim y⟩
theorem more (m : later r c) (f : ∀ b, later b r → allAt T A b)
    (z : one g T x r) : many g T (addH A x) c := by
  obtain ⟨b,k,e,h⟩ := z
  exact ⟨b,k,narrow e m,fun y a => a.elim (f b e y) (fun v => v.symm ▸ h)⟩
theorem after (u : g) (w : good g T) (a : small A) (k : many g T A c) :
    poss g (many g T (addH A x) c) := by
  obtain ⟨b,d,i,h⟩ := k
  have e := now u w
  exact liftPoss (mpG (mpG (carry (nec% (more g T A x c b))) (carry (bare i)))
    (persist g T A b a e.1 h)) (e.2 x b u d)
theorem adjoin (h : process g T A) : process g T (addH A x) := by
  refine ⟨smallAdd _ _ h.1,?_⟩
  intro t b u d
  exact flatten (liftPoss (mpG (mpG (mpG (carry (nec% (after g T A x b))) (trueThere g))
    (again t)) (carry (modal_four _ h.1))) (h.2 t b u d))
theorem start : process g T nilH := ⟨smallZero,fun _ b => first g T b⟩
theorem finite (a : small A) (k : good g T) : possibleAll g T A :=
  (recH a (process g T) ⟨nec% (start g T),nec% (adjoin g T)⟩).2 k

open GenericStep
def handles (D : Pred Prop) (b : Prop) :=
  fails g D ∨ ∃ p, dense g p ∧ later b p ∧ later g (D p)
theorem inherit : ready g (handles g) := by
  rintro D b (k|⟨p,t,e,f⟩)
  · exact mpG (carry (nec% (show fails g D → ∀ a, later a b → handles g D a from
      fun h _ _ => Or.inl h))) (failed g D k)
  · have w : dense g p → later b p → later g (D p) →
        ∀ a, later a b → handles g D a :=
      fun i j m _ s => Or.inr ⟨p,i,narrow s j,m⟩
    exact mpG (mpG (mpG (carry (nec% w)) (carry (kept g p t))) (carry (bare e))) (again f)
theorem single : possible g (handles g) := by
  intro D b u t
  em_cases h : fails g D
  · exact here u ⟨b,t,trueThere _,Or.inl h⟩
  · have e : GenericStep.next g b D → one g (handles g) D b := by
      rintro ⟨a,k,l,i⟩
      exact ⟨a,k,l,Or.inr ⟨a,k,trueThere _,i⟩⟩
    exact liftPoss (carry (nec% e)) (reaches _ _ _ t h)
theorem handle (P : Pred (Pred Prop)) (z : small P) : possibleAll g (handles g) P :=
  finite g _ _ z (both (carry (nec% (inherit g))) (carry (nec% (single g))))

#classicism_check persist first more after adjoin start finite inherit single handle
#classicism_types persist first more after adjoin start finite inherit single handle
end Classicism.FiniteTasks
