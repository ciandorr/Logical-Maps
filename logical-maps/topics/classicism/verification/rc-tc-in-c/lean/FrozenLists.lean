import Freeze
namespace Classicism.FrozenLists
open FinHist Heights Uniform RegularNames DenseFilter GuardCompare DenseSubset DecisionTasks
set_option linter.unusedSectionVars false
variable {ι τ : Type} [Ty ι] [Ty τ] (g c : Prop) (X : Pred ι) (H : Pred ι)
def pair (Q : Pred (Pred ι)) := ∀ y Z, H y → Q Z → commit (Z y) c
theorem keepSign (b : Prop) (u : c) (m : commit b c) (p : b) : later c b :=
  m.elim id (fun q => False.elim (now u q p))
theorem recurrent (u : c) (d : dense g c) (b : Prop) (m : commit b c) (t : b) :
    core g (c ∧ b) :=
  let j := keepSign c b u m t
  have k : later g (c → c ∧ b) :=
    mpG (carry (nec% (show (c → b) → c → c ∧ b from fun a e => ⟨e,a e⟩))) (carry j)
  mpG (mpG (carry (nec% (show later g (c → c ∧ b) → poss g c → poss g (c ∧ b)
    from liftPoss))) (again k)) d.2
theorem misses (u : c) (d : dense g c) (b : rare g (on c X)) (x : ι) (i : commit (X x) c) :
    ¬X x := fun t => now (now u d.1) b x (recurrent g c u d (X x) i t)
theorem fixed (u : c) (j : ∀ x, H x → commit (X x) c) (k : ∃ x, H x ∧ X x) :
    ∃ x, H x ∧ later c (X x) :=
  k.elim fun x t => ⟨x,t.1,keepSign c _ u (j x t.1) t.2⟩
theorem avoid (d : dense g c) (j : later c (∀ x, H x → commit (X x) c))
    (b : rare g (on c X)) : later c (∀ x, H x → ¬X x) :=
  mpG (mpG (mpG (mpG (carry (nec% (show c → dense g c → rare g (on c X) →
    (∀ x, H x → commit (X x) c) → ∀ x, H x → ¬X x from
    fun f h a e x i => misses g c X f h a x (e x i)))) (trueThere c))
    (carry (kept g c d))) (carry (bare b))) j

#classicism_check keepSign recurrent misses fixed avoid
#classicism_types keepSign recurrent misses fixed avoid
end Classicism.FrozenLists
