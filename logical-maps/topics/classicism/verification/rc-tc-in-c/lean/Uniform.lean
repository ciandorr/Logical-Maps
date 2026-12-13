import DenseAcc
import BranchTower
namespace Classicism.Uniform
open Heights FutureRec FinHist RegularNames
set_option linter.unusedSectionVars false
variable {ι τ : Type} [Ty ι] [Ty τ] (g : Prop)
def poss (p : Prop) := ¬later g (¬p)
def firm (p : Prop) := core g (later g p)
def each (D P : Pred ι) := ∀ x, D x → P x
def pointwise (D P : Pred ι) := later g (∀ x, D x → firm g (P x))
def test (D : Pred ι) := ∀ P, pointwise g D P → firm g (each D P)
def pack (D : Pred ι) := later g (test g D)
variable {g : Prop} {p q r : Prop}
theorem liftPoss (m : later g (p → q)) (h : poss g p) : poss g q :=
  DenseAcc.maybeMap g p q m h
theorem liftFirm (k : later g (p → q)) (h : firm g p) : firm g q :=
  mpG (mpG (carry (nec% (show later g (p → q) → poss g (later g p) →
    poss g (later g q) from fun e => liftPoss
      (mpG (carry (nec% (show later g (p → q) → later g p → later g q from mpG)))
        (again e))))) (again k)) h
theorem byPoss (h : ¬poss g p) : later g (¬p) := by
  em_cases k : later g (¬p)
  · exact k
  · exact False.elim (h k)
theorem here (u : g) (h : p) : poss g p :=
  fun k => now u k h
theorem certain (h : later g p) : firm g p := intoCore g _ (again h)
theorem repeated (h : firm g p) : later g (firm g p) := again h
theorem realize (u : g) (h : firm g p) : poss g p :=
  liftPoss (mpG (carry (nec% (show g → later g p → p from now))) (trueThere g)) (now u h)
theorem combineAt (u : g) (t : later g p) (h : firm g q) : poss g (later g (p ∧ q)) :=
  liftPoss (mpG (carry (nec% (show later g p → later g q → later g (p ∧ q)
    from both))) (again t)) (now u h)
theorem flatten (h : poss g (poss g p)) : poss g p :=
  fun t => h (mpG (carry (nec% (show later g (¬p) → ¬poss g p from fun k a => a k))) (again t))
theorem together (t : firm g p) (h : firm g q) : firm g (p ∧ q) := by
  have l : g → firm g p → firm g q → poss g (later g (p ∧ q)) := by
    intro u i j
    exact flatten (liftPoss (mpG (mpG (carry (nec% (show g → firm g q →
      later g p → poss g (later g (p ∧ q)) from fun w e k => combineAt w k e)))
        (trueThere g)) (repeated j)) (now u i))
  exact mpG (mpG (mpG (carry (nec% l)) (trueThere g)) (repeated t)) (repeated h)
theorem ruled (h : ¬firm g p) : poss g (¬poss g (later g p)) := by
  intro k
  apply h
  exact mpG (carry (nec% (show ¬¬poss g (later g p) → poss g (later g p) from
    fun t j => t (fun c => c j)))) k
theorem introFirm (h : later g (¬poss g (later g p) → False)) : firm g p :=
  mpG (carry (nec% (show (¬poss g (later g p) → False) → poss g (later g p) from
    fun i k => i (fun t => t k)))) h

variable (g : Prop) (A B : Pred ι)
theorem get (u : g) (k : pack g A) (P : Pred ι)
    (z : pointwise g A P) : firm g (each A P) := now u k P z
theorem pers (k : pack g A) : later g (pack g A) := again k
theorem subsetAt (h : later g (each B A)) (k : test g A) : test g B := by
  intro P v
  let Q := fun x => B x → P x
  have l : pointwise g B P → later g (∀ x, A x → firm g (Q x)) := by
    intro t
    have j : later g (∀ x, B x → firm g (P x)) →
        ∀ x, A x → firm g (Q x) := by
      intro d x _
      have a : later g (B x → firm g (P x)) :=
        mpG (carry (nec% (show (∀ y, B y → firm g (P y)) → B x → firm g (P x)
          from fun c => c x))) d
      have f : g → later g (B x → firm g (P x)) → poss g (later g (Q x)) := by
        intro u e
        em_cases b : poss g (B x)
        · have r := liftPoss e b
          apply flatten
          apply liftPoss _ r
          exact mpG (carry (nec% (show g → firm g (P x) → poss g (later g (Q x)) from
            fun w y => now w (liftFirm
              (carry (nec% (show P x → B x → P x from fun t _ => t))) y)))) (trueThere g)
        · exact here u (mpG (carry (nec% (show ¬B x → B x → P x from
            fun r c => False.elim (r c)))) (byPoss b))
      exact mpG (mpG (carry (nec% f)) (trueThere g)) (again a)
    exact mpG (carry (nec% j)) (again t)
  exact liftFirm (mpG (carry (nec% (show each B A → each A Q → each B P from
    fun t r x w => r x (t x w) w))) h) (k Q (l v))
theorem subset (h : later g (each B A)) (k : pack g A) : pack g B :=
  mpG (mpG (carry (nec% (subsetAt g A B))) (again h)) k

variable (D : Pred τ) (R : ι → τ → Prop)
def row (x : ι) := each D (R x)
def over := later g (∀ x y, A x → D y → firm g (R x y))
theorem rowAt (w : test g D) (a : steady g A) (h : over g A D R) :
    ∀ x, A x → firm g (row D R x) := by
  intro x t
  apply w (R x)
  exact mpG (mpG (carry (nec% (show (∀ i y, A i → D y → firm g (R i y)) →
    A x → ∀ y, D y → firm g (R x y) from fun e b y => e x y b))) h) (a x t)
theorem bothFields (u : g) (k : pack g A) (w : pack g D) (a : later g (steady g A))
    (h : over g A D R) : firm g (∀ x y, A x → D y → R x y) := by
  have t : pointwise g A (row D R) :=
    mpG (mpG (mpG (carry (nec% (rowAt g A D R))) w) a) (again h)
  exact liftFirm (carry (nec% (show each A (row D R) → ∀ x y, A x → D y → R x y
    from fun e x y l => e x l y))) (get g A u k _ t)

#classicism_check liftPoss liftFirm byPoss here certain repeated realize combineAt flatten together ruled introFirm get pers subsetAt subset rowAt bothFields
#classicism_types liftPoss liftFirm byPoss here certain repeated realize combineAt flatten together ruled introFirm get pers subsetAt subset rowAt bothFields
end Classicism.Uniform
