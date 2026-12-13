import UniformForest
namespace Classicism.PackedAcc
open FutureRec Heights FinHist Uniform UniformForest DenseAcc RegularNames
set_option linter.unusedSectionVars false
variable {ι : Type} [Ty ι] (g : Prop) (r : ι → ι → Prop)
def acc (x : ι) := accessible (restriction g r) x
def pre (x y : ι) := r y x
def strong (x : ι) := firm g (acc g r x)
def fields := ∀ x, pack g (pre r x)
variable (x : ι)
theorem extend (h : later g (each (pre r x) (acc g r))) : acc g r x :=
  accProgress _ x (modal_K _ _ (nec% (show (g → each (pre r x) (acc g r)) →
    ∀ y, restriction g r y x → acc g r y from fun t y v => t v.1 y v.2)) h)
theorem realizeStep (u : g) (v : test g (pre r x)) (t : pointwise g (pre r x) (acc g r)) :
    poss g (later g (acc g r x)) := by
  apply liftPoss _ (now u (v _ t))
  exact carry (nec% (show later g (each (pre r x) (acc g r)) → later g (acc g r x) from
    fun d => carry (modal_four _ (extend g r x d))))
theorem higher (k : pack g (pre r x)) (t : pointwise g (pre r x) (acc g r)) :
    strong g r x :=
  mpG (mpG (mpG (carry (nec% (realizeStep g r x))) (trueThere g)) k) (again t)
theorem fromNeed (s : stays g r) (h : need g r (strong g r) x) :
    pointwise g (pre r x) (acc g r) := by
  have f : g → stays g r → need g r (strong g r) x →
      ∀ y, r y x → strong g r y := by
    intro u a b y d
    exact coreIdem g _ (mpG (mpG (carry (nec% (show (∀ z, r z x →
      poss g (strong g r z)) → r y x → poss g (strong g r y)
      from fun e => e y))) b) (now u a _ _ d))
  exact mpG (mpG (mpG (carry (nec% f)) (trueThere g)) (again s)) (again h)
theorem induction (s : stays g r) (k : later g (fields g r)) :
    closedD g r (strong g r) :=
  mpG (mpG (carry (nec% (show stays g r → fields g r →
    ∀ y, need g r (strong g r) y → strong g r y from
    fun a b y h => higher g r y (b y) (fromNeed g r y a h)))) (again s)) k
theorem coincides (u : g) (s : stays g r) (k : later g (fields g r)) :
    denseA g r x ↔ strong g r x := by
  constructor
  · exact fun h => now u h _ (induction g r s k)
  · intro h
    apply acceptCore g r x s
    have m : later g (later g (acc g r x) → denseA g r x) :=
      mpG (carry (nec% (show g → later g (acc g r x) → denseA g r x from
        fun a b => toDense g r x (now a b)))) (trueThere g)
    exact mpG (mpG (carry (nec% (show later g (later g (acc g r x) → denseA g r x) →
      poss g (later g (acc g r x)) → poss g (denseA g r x) from liftPoss))) (again m)) h

#classicism_check extend realizeStep higher fromNeed induction coincides
#classicism_types extend realizeStep higher fromNeed induction coincides
end Classicism.PackedAcc
