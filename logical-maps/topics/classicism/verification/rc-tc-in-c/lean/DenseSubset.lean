import GenericStep
namespace Classicism.DenseSubset
open Heights Uniform RegularNames GuardCompare DenseFilter Escape
set_option linter.unusedSectionVars false
variable {ι : Type} [Ty ι] (g c : Prop) (A P : ι → Prop)
def on (x : ι) := c ∧ A x
theorem into (d : dense g c) (t : pointwise c A P) :
    ∀ i, on c A i → firm g (ifThere c P i) :=
  fun i h => back g c _ d (now h.1 t i h.2)
theorem testAt (d : dense g c) (k : test g (on c A)) : test c A := by
  intro Q t
  have h : pointwise g (on c A) (ifThere c Q) :=
    mpG (mpG (carry (nec% (into g c A Q))) (carry (kept _ _ d))) (carry (bare t))
  exact liftFirm (mpG (carry (nec% (show c → each (on c A) (ifThere c Q) → each A Q
    from fun u e i a => e _ ⟨u,a⟩ u))) (trueThere c)) (forward g c _ d (k _ h))
theorem restrict (d : dense g c) (k : pack g A) : pack c A := by
  have a := Uniform.subset g A (on c A)
    (carry (nec% (show each (on c A) A from fun _ h => h.2))) k
  exact mpG (mpG (carry (nec% (testAt g c A))) (carry (kept _ _ d))) (narrow d.1 a)
def rare := later g (∀ i, ¬core g (P i))
def avoids (x : ι) := ¬P x
theorem disappear (x : ι) (a : rare g P) : firm g (¬P x) := by
  have h : ¬core g (P x) → poss g (later g (¬P x)) := by
    intro n b
    apply n
    exact b
  exact mpG (carry (nec% (show (∀ i, ¬core g (P i)) → poss g (later g (¬P x)) from
    fun r => h (r x)))) a
theorem point (a : rare g P) : pointwise g A (avoids P) :=
  mpG (carry (nec% (show rare g P → ∀ i, A i → firm g (avoids P i) from
    fun t i _ => disappear g P i t))) (again a)
theorem inheritRare (d : dense g c) (a : rare g P) : pointwise c A (avoids P) :=
  mpG (mpG (carry (nec% (show dense g c → rare g P → ∀ i, A i → firm c (avoids P i)
    from fun b t i _ => forward g c _ b (disappear g P i t)))) (carry (kept _ _ d)))
    (carry (bare a))
theorem obstruct (u : c) (d : dense g c) (a : rare g P)
    (h : later c (∃ i, A i ∧ P i)) : ¬pack c A := by
  intro k
  apply realize u (get c A u k _ (inheritRare g c A P d a))
  have j : (∃ i, A i ∧ P i) → ¬each A (avoids P) :=
    fun e y => e.elim fun i b => y i b.1 b.2
  exact mpG (carry (nec% j)) h

#classicism_check into testAt restrict disappear point inheritRare obstruct
#classicism_types into testAt restrict disappear point inheritRare obstruct
end Classicism.DenseSubset
