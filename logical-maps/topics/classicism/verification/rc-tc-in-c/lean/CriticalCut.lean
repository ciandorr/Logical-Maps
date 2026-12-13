import SlidingRank
namespace Classicism.CriticalCut
open Heights Uniform FutureRec FinHist
set_option linter.unusedSectionVars false
variable {α β : Type} [Ty α] [Ty β] (g : Prop)
variable (A B : Pred α) (H : Pred β) (R : α → Pred α)
def constant (P : Prop) := (P → later g P) ∧ (¬P → later g (¬P))
def exactOn (P : Pred α) := ∀ a, A a → constant g (P a)
def witness (x : α) := ∃ a, A a ∧ R x a
theorem agree (h : ∀ x, A x ↔ B x) (s : steady g A) (k : wi g B) :
    later g (each B A) := k A (fun a t => s a ((h a).mpr t))
theorem moves (s : steady g B) (x y : α) (e : B y) (j : later g (R x y)) :
    later g (witness B R x) :=
  mpG (mpG (carry (nec% (show B y → R x y → witness B R x from
    fun a b => ⟨y,a,b⟩))) (s y e)) j
theorem transferOne (h : ∀ x, A x ↔ B x) (s : steady g B)
    (w : exactOn g A (witness A R)) (j : ∀ x, A x → exactOn g A (R x))
    (x : α) (d : B x) : later g (witness A R x → witness B R x) := by
  have b := (h x).mpr d
  em_cases m : witness A R x
  · obtain ⟨y,a,r⟩ := m
    exact mpG (carry (nec% (show witness B R x → witness A R x → witness B R x from
      fun f _ => f))) (moves g B R s x y ((h y).mp a) ((j x b y a).1 r))
  · exact mpG (carry (nec% (show ¬witness A R x → witness A R x → witness B R x from
      fun v t => False.elim (v t)))) ((w x b).2 m)
theorem transfer (h : ∀ x, A x ↔ B x) (s : steady g B) (k : wi g B)
    (w : exactOn g A (witness A R)) (j : ∀ x, A x → exactOn g A (R x)) :
    later g (∀ x, B x → witness A R x → witness B R x) :=
  k (fun x => witness A R x → witness B R x) (transferOne g A B R h s w j)
theorem occurs (P : Pred β) (k : wi g H) (m : poss g (∃ y, H y ∧ P y)) :
    ∃ y, H y ∧ poss g (P y) := by
  em_cases n : ∃ y, H y ∧ poss g (P y)
  · exact n
  · have b := k (fun y => ¬P y) (fun y t => byPoss (fun p => n ⟨y,t,p⟩))
    have l : (∀ y, H y → ¬P y) → ¬∃ y, H y ∧ P y :=
      fun d e => e.elim fun y c => d y c.1 c.2
    exact False.elim (m (mpG (carry (nec% l)) b))
theorem press (P : Prop) (F : Pred α) (h : ∀ x, A x ↔ B x) (k : wi g B)
    (r : later g (P → ∃ i, B i ∧ F i)) (m : poss g P) :
    ∃ i, A i ∧ poss g (P ∧ F i) := by
  have f : (P → ∃ i, B i ∧ F i) → P → ∃ i, B i ∧ (P ∧ F i) := by
    intro j p
    obtain ⟨i,d,v⟩ := j p
    exact ⟨i,d,p,v⟩
  obtain ⟨i,t,d⟩ := occurs g B (fun i => P ∧ F i) k
    (liftPoss (mpG (carry (nec% f)) r) m)
  exact ⟨i,(h i).mpr t,d⟩
def unbounded (D : Pred α) (R : α → Pred α) := ∀ y, D y → witness D R y
def maximum (D : Pred α) (R : α → Pred α) (i : α) := D i ∧ ¬witness D R i
def leastOrNext (x : α) :=
  (¬∃ i, A i ∧ R i x) ∨ ∃ i, maximum (fun z => A z ∧ R z x) R i
theorem boundOne (h : ∀ x, A x ↔ B x) (s : steady g B)
    (j : ∀ x, A x → ∀ y, A y → R x y → later g (R x y))
    (f : unbounded A R) (x : α) (d : B x) : later g (witness B R x) := by
  have m := (h x).mpr d
  obtain ⟨y,e,t⟩ := f x m
  exact moves g B R s x y ((h y).mp e) (j x m y e t)
theorem bounds (h : ∀ x, A x ↔ B x) (s : steady g B) (k : wi g B)
    (j : ∀ x, A x → ∀ y, A y → R x y → later g (R x y))
    (f : unbounded A R) : later g (unbounded B R) :=
  k (witness B R) (boundOne g A B R h s j f)
theorem atLimit (x : α) (l : ∀ y, B y ↔ A y ∧ R y x) (m : ∃ y, B y)
    (b : unbounded B R) : ¬leastOrNext A R x := by
  intro t
  rcases t with h | ⟨i,u,v⟩
  · obtain ⟨j,a⟩ := m
    exact h ⟨j,(l j).mp a⟩
  · obtain ⟨y,d,e⟩ := b i ((l i).mpr u)
    exact v ⟨y,(l y).mp d,e⟩
theorem notNat (x : α) (h : ∀ i, A i ↔ B i) (s : steady g B) (k : wi g B)
    (j : ∀ i, A i → ∀ y, A y → R i y → later g (R i y))
    (f : unbounded A R) (n : ∃ y, A y)
    (l : later g (A x → ∀ y, B y ↔ A y ∧ R y x)) (m : poss g (A x)) :
    ¬later g (each A (leastOrNext A R)) := by
  intro a
  obtain ⟨y,t⟩ := n
  have c := mpG (carry (nec% (show B y → ∃ z, B z from fun p => ⟨y,p⟩))) (s y ((h y).mp t))
  have e : each A (leastOrNext A R) → (A x → ∀ y, B y ↔ A y ∧ R y x) →
      (∃ i, B i) → unbounded B R → ¬A x :=
    fun u v p q z => atLimit A B R x (v z) p q (u x z)
  exact m (mpG (mpG (mpG (mpG (carry (nec% e)) a) l) c) (bounds g A B R h s k j f))
def directed := ∀ p, poss g (later g p) → later g (poss g p)
theorem two {p q : Prop} (d : directed g) (a : poss g (later g p))
    (b : poss g (later g q)) : poss g (p ∧ q) := by
  have h : g → later g (poss g q) → later g p → poss g (p ∧ q) := by
    intro v f z
    exact liftPoss (mpG (carry (nec% (show p → q → p ∧ q from And.intro))) z) (now v f)
  exact flatten (liftPoss (mpG (mpG (carry (nec% h)) (trueThere g)) (again (d q b))) a)
theorem unique {p q : Prop} (d : directed g)
    (s : later g (p → later g p)) (t : later g (q → later g q))
    (a : poss g p) (b : poss g q) : poss g (p ∧ q) :=
  two g d (liftPoss s a) (liftPoss t b)
#classicism_check agree moves transferOne transfer occurs press boundOne bounds atLimit notNat two unique
#classicism_types agree moves transferOne transfer occurs press boundOne bounds atLimit notNat two unique
end Classicism.CriticalCut
