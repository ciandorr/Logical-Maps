import Classicism.Map
import Classicism.Results.SentenceSchemas.R3Duals
import Classicism.Certified.R3

/-!
# Certificates added on branch `cloud/r3-sigma-interpretations`

The `dual` forms of No Contingency and B (for the signature and for pure sentences),
Witnessed Possibility, Converse and Possibly Witnessed Possibility, Logical Necessity and Modal
Freedom: each equivalent to the official form at every signature
(`Results/SentenceSchemas/R3Duals.lean`); and the greatest-lower-bound forms of (necessary)
Countable Boolean Completeness (`Principles/R3.lean`, certified in `Certified/R3.lean`).

Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 12 December 2026.
-/

namespace Classicism.Map

open Meta Meta.AxiomSet

/-- `no-contingency-signature-r`, variant `dual`. -/
theorem no_contingency_signature_r.dual : Statements.no_contingency_signature_r.dual := by
  map_form_sig Meta.r3_noContingency_entails_dual Meta.r3_noContingencyDual_entails

/-- `no-pure-contingency-r`, variant `dual`. -/
theorem no_pure_contingency_r.dual : Statements.no_pure_contingency_r.dual := by
  map_form Meta.r3_noContingency_entails_dual Meta.r3_noContingencyDual_entails

/-- `signature-b-r`, variant `dual`. -/
theorem signature_b_r.dual : Statements.signature_b_r.dual := by
  map_form_sig Meta.r3_signatureB_entails_dual Meta.r3_signatureBDual_entails

/-- `pure-b-r`, variant `dual`. -/
theorem pure_b_r.dual : Statements.pure_b_r.dual := by
  map_form Meta.r3_signatureB_entails_dual Meta.r3_signatureBDual_entails

/-- `witnessed-possibility-r`, variant `dual`. -/
theorem witnessed_possibility_r.dual : Statements.witnessed_possibility_r.dual := by
  map_form_sig Meta.r3_witnessedPossibility_entails_dual Meta.r3_witnessedPossibilityDual_entails

/-- `converse-witnessed-possibility-r`, variant `dual`. -/
theorem converse_witnessed_possibility_r.dual : Statements.converse_witnessed_possibility_r.dual := by
  map_form_sig Meta.r3_converseWitnessedPossibility_entails_dual
    Meta.r3_converseWitnessedPossibilityDual_entails

/-- `possibly-witnessed-possibility-r`, variant `dual`. -/
theorem possibly_witnessed_possibility_r.dual : Statements.possibly_witnessed_possibility_r.dual := by
  map_form_sig Meta.r3_possiblyWitnessedPossibility_entails_dual
    Meta.r3_possiblyWitnessedPossibilityDual_entails

/-- `logical-necessity-r`, variant `dual`. -/
theorem logical_necessity_r.dual : Statements.logical_necessity_r.dual := by
  map_form_sig Meta.r3_logicalNecessity_entails_dual Meta.r3_logicalNecessityDual_entails

/-- `modal-freedom-signature-r`, variant `dual`. -/
theorem modal_freedom_signature_r.dual : Statements.modal_freedom_signature_r.dual := by
  map_form_sig Meta.r3_modalFreedom_entails_dual Meta.r3_modalFreedomDual_entails

/-- `countable-boolean-completeness-r`, variant `glb`: the greatest-lower-bound form. -/
theorem countable_boolean_completeness_r.glb : Statements.countable_boolean_completeness_r.glb := by
  map_form P.CountableBooleanCompleteness.to_glb.entails
    P.CountableBooleanCompleteness.of_glb.entails

/-- `necessary-countable-boolean-completeness-r`, variant `glb`. -/
theorem necessary_countable_boolean_completeness_r.glb :
    Statements.necessary_countable_boolean_completeness_r.glb := by
  map_form P.NecCountableBooleanCompleteness.to_glb.entails
    P.NecCountableBooleanCompleteness.of_glb.entails

end Classicism.Map
