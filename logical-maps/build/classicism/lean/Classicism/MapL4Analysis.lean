import Classicism.Certified.L4
import Classicism.Certified.Analysis
import Classicism.MapL4

/-!
# Finitude and Second-Order Analytic Necessitism (L4, 12 December 2026)

`finitude-implies-second-order-analytic-necessitism`: the shallow lemma
`Proofs.finitude_no_possible_real` (Finitude at the type of the numbers counted at `σ` refutes
the possibility of a real number structure at `σ`), derived in `C⁻` at every type, refutes the
antecedent of every instance of Second-Order Analytic Necessitism. The derivation's sentence
is the instance's antecedent up to `β`-conversion (`Theorem.of_nf`).
-/

#classicism_derive Classicism.Proofs.finitude_no_possible_real

namespace Classicism.Meta
open AxiomSet

set_option maxHeartbeats 4000000 in
/-- `finitude-implies-second-order-analytic-necessitism`. -/
theorem finitude_entails_secondOrderAnalyticNecessitism :
    P.Finitude.listSchema ⟹ AxiomSet.secondOrderAnalyticNecessitism := by
  rintro a ⟨σ, hσ, n, _, rfl⟩
  have hF : Theorem (C.axioms ∪ P.Finitude.listSchema)
      (P.Finitude.quoted (.rel (.arr (.rel (.arr σ .t)) .t))) :=
    P.Finitude.listSchema_entails_schema _ ⟨.rel (.arr (.rel (.arr σ .t)) .t),
      (show RTy.Closed (.arr (.rel (.arr σ .t)) .t) from ⟨show RTy.Closed (.arr σ .t) from ⟨hσ, trivial⟩, trivial⟩), rfl⟩
  have hD : Theorem (C.axioms ∪ P.Finitude.listSchema)
      (Term.imp (P.Finitude.quoted (.rel (.arr (.rel (.arr σ .t)) .t)))
        (Term.neg (Term.dia (Term.existsBlock (strTys σ) (realF σ))))) :=
    Theorem.ofCMinus (Theorem.of_nf (Proofs.finitude_no_possible_real.derivable σ) 8 rfl)
  exact Derivable.impI (Derivable.notE Derivable.hyp₀ (Derivable.weaken₁ (Theorem.mp hD hF)))

end Classicism.Meta

namespace Classicism.Map
open Meta Meta.AxiomSet

-- cloud/l4-older-results (12 December 2026)

/-- `finitude-implies-second-order-analytic-necessitism` -/
theorem finitude_implies_second_order_analytic_necessitism : Statements.finitude_implies_second_order_analytic_necessitism := by
  map_cert Meta.finitude_entails_secondOrderAnalyticNecessitism

end Classicism.Map
