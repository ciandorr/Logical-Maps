import UniformEnd
namespace Classicism.Escape
open Forest Heights FutureRec FinHist CurrentHeight Uniform RegularNames UniformForest
set_option linter.unusedSectionVars false
variable {ι σ : Type} [Ty ι] [Ty σ] (g : Prop)
def escaping (D P : Pred ι) := pointwise g D P ∧ core g (¬each D P)
def found (D : Pred ι) := ∃ P, escaping g D P
variable (D P : Pred ι)
theorem escapeStays (k : escaping g D P) : later g (escaping g D P) :=
  both (again k.1) (corePersist _ _ k.2)
theorem foundStays (k : found g D) : later g (found g D) := by
  obtain ⟨F,t⟩ := k
  exact mpG (carry (nec% (show escaping g D F → found g D from fun e => ⟨F,e⟩)))
    (escapeStays g D F t)
theorem incompatible (u : g) (k : escaping g D P) (h : test g D) : False := by
  have v := now u (h P k.1)
  have l : later g (¬ later g (each D P)) :=
    mpG (carry (nec% (show poss g (¬each D P) → ¬later g (each D P) from
      fun b z => b (mpG (carry (nec% (show each D P → ¬¬each D P from
        fun s w => w s))) z)))) k.2
  exact v l
theorem split (h : ¬poss g (later g (each D P))) : core g (¬each D P) :=
  mpG (carry (nec% (show ¬later g (each D P) → poss g (¬each D P) from fun k t =>
    k (mpG (carry (nec% (show ¬¬each D P → each D P from fun r x a => by
      em_cases q : P x
      · exact q
      · exact False.elim (r (fun j => q (j x a))))) ) t)))) (byPoss h)
theorem toWitness (z : pointwise g D P) (k : ¬firm g (each D P)) : poss g (found g D) :=
  liftPoss (mpG (carry (nec% (show pointwise g D P → ¬poss g (later g (each D P)) →
    found g D from fun l j => ⟨P,l,split g D P j⟩))) (again z)) (ruled k)
theorem ifNone (h : ¬poss g (found g D)) : test g D := by
  intro Q l
  em_cases j : firm g (each D Q)
  · exact j
  · exact False.elim (h (toWitness g D Q l j))
theorem classified : pack g D ↔ later g (¬found g D) := by
  constructor
  · intro h
    exact mpG (mpG (carry (nec% (show g → test g D → ¬found g D from
      fun u t z => z.elim fun Q k => incompatible g D Q u k t))) (trueThere g)) h
  · intro h
    exact mpG (carry (nec% (show later g (¬found g D) → test g D from
      fun t => ifNone g D (fun z => z t)))) (again h)
theorem failure (n : ¬pack g D) : poss g (found g D) :=
  fun h => n ((classified g D).mpr h)
theorem hit : ¬each D P → ∃ x, D x ∧ ¬P x := by
  intro h
  em_cases e : ∃ x, D x ∧ ¬P x
  · exact e
  · apply False.elim
    apply h
    intro x a
    em_cases b : P x
    · exact b
    · exact False.elim (e ⟨x,a,b⟩)
theorem recurrent (z : escaping g D P) : core g (∃ x, D x ∧ ¬P x) :=
  mpG (carry (nec% (show poss g (¬each D P) → poss g (∃ x, D x ∧ ¬P x) from
    liftPoss (carry (nec% (hit D P)))))) z.2

variable (K : Pred σ → Pred σ) (E : σ → Pred σ)
theorem recurrentWitness (a0 : ∃ x : σ, x = x) (v : BranchEnd.active g K E) :
    core g (found g (sound (α := Pred σ) g)) :=
  mpG (carry (nec% (failure g _))) (UniformEnd.everywhere g K E a0 v)

#classicism_check escapeStays foundStays incompatible split toWitness ifNone classified failure hit recurrent recurrentWitness
#classicism_types escapeStays foundStays incompatible split toWitness ifNone classified failure hit recurrent recurrentWitness
end Classicism.Escape
