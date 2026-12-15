import DecisionTasks
namespace Classicism.Freeze
open FinHist Heights Uniform RegularNames DenseFilter GuardCompare DenseSubset FiniteTasks
set_option linter.unusedSectionVars false
variable {ι : Type} [Ty ι] (g c a : Prop) (X : Pred ι)
def fixed (c : Prop) := ∃ i, later c (X i)
def status (c : Prop) := fixed X c ∨ rare g (on c X)
theorem onto (s : later a c) (b : Prop) (h : core g (a ∧ b)) :
    core g (c ∧ b) := by
  have k : later g (a ∧ b → c ∧ b) :=
    mpG (carry (nec% (show (a → c) → a ∧ b → c ∧ b from
      fun r i => ⟨r i.1,i.2⟩))) (carry s)
  exact mpG (mpG (carry (nec% (show later g (a ∧ b → c ∧ b) → poss g (a ∧ b) →
    poss g (c ∧ b) from liftPoss))) (again k)) h
theorem reduce (s : later a c) (t : rare g (on c X)) : rare g (on a X) :=
  mpG (mpG (carry (nec% (show later a c → (∀ i, ¬core g (on c X i)) →
    ∀ i, ¬core g (on a X i) from fun l w i k => w i (onto g c a l _ k))))
    (carry (bare s))) t
theorem inherit : ready g (status (ι := ι) g) := by
  rintro Y b (⟨i,t⟩|t)
  · exact mpG (carry (nec% (show later b (Y i) → ∀ r, later r b → status g Y r from
      fun k _ l => Or.inl ⟨i,narrow l k⟩))) (carry (bare t))
  · exact mpG (carry (nec% (show rare g (on b Y) → ∀ r, later r b → status g Y r from
      fun k r l => Or.inr (reduce g b r Y l k)))) (again t)
theorem reach (d : dense g c) (w : ∃ i, core g (on c X i)) :
    one g (status g) X c := by
  obtain ⟨i,m⟩ := w
  have e := DecisionTasks.inc c (X i)
  exact ⟨c ∧ X i,⟨narrow e d.1,m⟩,e,Or.inl ⟨i,nec% (show c ∧ X i → X i from And.right)⟩⟩
theorem possible : FiniteTasks.possible g (status (ι := ι) g) := by
  intro Y b u d
  em_cases f : poss g (∃ i, core g (on b Y i))
  · exact liftPoss (mpG (carry (nec% (reach g b Y))) (carry (kept g b d))) f
  · have j : rare g (on b Y) := mpG (carry (nec% (show (¬∃ i, core g (on b Y i)) →
      ∀ i, ¬core g (on b Y i) from fun n i k => n ⟨i,k⟩))) (byPoss f)
    exact here u ⟨b,d,trueThere _,Or.inr j⟩
theorem process (S : Pred (Pred ι)) (k : small S) : possibleAll g (status g) S :=
  finite _ _ _ k (both (carry (nec% (inherit g))) (carry (nec% (possible g))))

#classicism_check onto reduce inherit reach possible process
#classicism_types onto reduce inherit reach possible process
end Classicism.Freeze
