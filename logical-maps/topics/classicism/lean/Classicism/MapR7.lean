import Classicism.Map
import Classicism.Results.SentenceSchemas.R7ArithmeticHyp

/-!
# The R7 results, certified (12 December 2026)

Certificates, as in `Map.lean`, for the records proved on branch
`cloud/r7-arithmetic-induction` (Claude Opus 5.5 (Anthropic), prompted by Cian Dorr): the
Necessity of Arithmetic from hypotheses that make the numbers weakly inextensible under the
guard `I_σ`, by the induction over arithmetical formulas relative to a hypothesis
(`Results/SentenceSchemas/R7ArithmeticHyp.lean`, with its shallow steps in
`R7ArithmeticGuarded.lean`).
-/

namespace Classicism.Map

open Meta Meta.AxiomSet

-- cloud/r7-arithmetic-induction (12 December 2026)

/-- `arithmetic-necessitism-and-pure-b-imply-necessity-of-arithmetic` -/
theorem arithmetic_necessitism_and_pure_b_imply_necessity_of_arithmetic : Statements.arithmetic_necessitism_and_pure_b_imply_necessity_of_arithmetic := by
  map_cert r7_an_pureB_entails_necessityOfArithmetic

/-- `arithmetic-necessitism-and-necessary-potential-infinity-e-imply-necessity-of-arithmetic` -/
theorem arithmetic_necessitism_and_necessary_potential_infinity_e_imply_necessity_of_arithmetic : Statements.arithmetic_necessitism_and_necessary_potential_infinity_e_imply_necessity_of_arithmetic := by
  map_cert r7_an_necPotInfE_entails_necessityOfArithmetic

/-- `arithmetic-necessitism-and-necessary-potential-infinity-t-imply-necessity-of-arithmetic` -/
theorem arithmetic_necessitism_and_necessary_potential_infinity_t_imply_necessity_of_arithmetic : Statements.arithmetic_necessitism_and_necessary_potential_infinity_t_imply_necessity_of_arithmetic := by
  map_cert r7_an_necPotInfT_entails_necessityOfArithmetic

/-- `countable-boolean-completeness-implies-necessity-of-arithmetic` -/
theorem countable_boolean_completeness_implies_necessity_of_arithmetic : Statements.countable_boolean_completeness_implies_necessity_of_arithmetic := by
  map_cert r7_cbc_entails_necessityOfArithmetic

end Classicism.Map

#print axioms Classicism.Map.arithmetic_necessitism_and_pure_b_imply_necessity_of_arithmetic
#print axioms Classicism.Map.arithmetic_necessitism_and_necessary_potential_infinity_e_imply_necessity_of_arithmetic
#print axioms Classicism.Map.arithmetic_necessitism_and_necessary_potential_infinity_t_imply_necessity_of_arithmetic
#print axioms Classicism.Map.countable_boolean_completeness_implies_necessity_of_arithmetic
