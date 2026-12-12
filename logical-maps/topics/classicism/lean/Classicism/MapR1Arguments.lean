import Classicism.MapModels
import Classicism.Semantics.RArithmetic
import Classicism.Models.R1Meets
import Classicism.Semantics.RAnalysis

/-!
# Topic arguments certified on branch `cloud/r1-arithmetic-models`

Each verdict is one theorem, `Classicism.Map.Arguments.<argument>.<principle>`, whose type is the
statement the map generates (`ModelStatements.lean`): for every intensional action model meeting
the argument's conditions, the verdict. The semantic facts are in `Semantics/RArithmetic.lean`
(arithmetic inside a model) and `Semantics/RAnalysis.lean` (real number structures). Claude Opus 5.5 (Anthropic), prompted by Cian Dorr,
12 December 2026.
-/

namespace Classicism.Map.Arguments

open CategoryTheory Meta Meta.Intensional Meta.Intensional.Premodel

namespace arithmetic_necessitism_extensionally_full

/-- At every reachable world the numbers are the numerals, which transport to numerals, so
`ℕ_σ` is rigid (`RArith.Sem.holds_arithmeticNecessitism_of_extFull`). -/
theorem arithmetic_necessitism :
    Statements.Arguments.arithmetic_necessitism_extensionally_full.arithmetic_necessitism := by
  intro Sig C _ A M hE
  rw [holdsAx_ofPure]
  exact RArith.Sem.holds_arithmeticNecessitism_of_extFull (A.reduct_isModel M) hE

end arithmetic_necessitism_extensionally_full

namespace necessity_of_arithmetic_extensionally_full

/-- At every reachable world where `I_σ` holds the numerals are distinct, so the arithmetical
sentences have their standard truth values there
(`RArith.Sem.holds_necessityOfArithmetic_of_extFull`). -/
theorem necessity_of_arithmetic :
    Statements.Arguments.necessity_of_arithmetic_extensionally_full.necessity_of_arithmetic := by
  intro Sig C _ A M hE
  rw [holdsAx_ofPure]
  exact RArith.Sem.holds_necessityOfArithmetic_of_extFull (A.reduct_isModel M) hE

end necessity_of_arithmetic_extensionally_full

namespace arithmetic_necessitism_finitely_pinned

/-- The intension whose value at each arrow is the set of numerals at its target is pinned down by
`∅` and symmetric, so in the domain; its transport to each reachable world cuts out the numerals
there, and `ℕ_σ` is rigid (`RArith.Sem.holds_arithmeticNecessitism_of_finitelyPinned`). -/
theorem arithmetic_necessitism :
    Statements.Arguments.arithmetic_necessitism_finitely_pinned.arithmetic_necessitism := by
  intro Sig C _ A M hP
  rw [holdsAx_ofPure]
  exact RArith.Sem.holds_arithmeticNecessitism_of_finitelyPinned (A.reduct_isModel M) hP

end arithmetic_necessitism_finitely_pinned

namespace second_order_analysis_extensionally_full

/-- At every reachable world a real number structure is standard, so an analytical sentence holds
of it iff it holds in the standard model of second-order arithmetic
(`RAnal.Sem.holds_necessityOfSecondOrderAnalysis_of_extFull`). -/
theorem necessity_of_second_order_analysis :
    Statements.Arguments.second_order_analysis_extensionally_full.necessity_of_second_order_analysis := by
  intro Sig C _ A M hE
  rw [holdsAx_ofPure]
  exact RAnal.Sem.holds_necessityOfSecondOrderAnalysis_of_extFull (A.reduct_isModel M) hE

end second_order_analysis_extensionally_full

end Classicism.Map.Arguments
