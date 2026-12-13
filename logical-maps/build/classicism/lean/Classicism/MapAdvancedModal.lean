import Classicism.Map
import Classicism.Certified.AdvancedModal
import Classicism.Results.Other.AdvancedModalWitnesses

/-!
# The map's results about McKinsey, .2 and .3, certified

The certificates, as in `Map.lean`, of the records of 9–11 December 2026 about McKinsey, .2
and .3 and their connections with Grz, Irrecoverability, B, 5 and the Fregean Axiom: the
shallow proofs are in `Results/Records/AdvancedModal.lean`, certified as entailments in
`Certified/AdvancedModal.lean`; the forms of the three principles are in
`Principles/AdvancedModal.lean`.

Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 12 December 2026.
-/

namespace Classicism.Map

open Meta Meta.AxiomSet

/-! ### The forms -/

/-- `mckinsey`, form `settled` -/
theorem mckinsey.settled : Statements.mckinsey.settled := by
  map_form P.McKinsey.to_settled.entails
    P.McKinsey.of_settled.entails

/-- `modal-dot-two`, form `convergence` -/
theorem modal_dot_two.convergence : Statements.modal_dot_two.convergence := by
  map_form P.DotTwo.to_convergence.entails
    P.DotTwo.of_convergence.entails

/-- `modal-dot-three`, form `no-branching` -/
theorem modal_dot_three.no_branching : Statements.modal_dot_three.no_branching := by
  map_form P.DotThree.to_no_branching.entails
    P.DotThree.of_no_branching.entails

/-- `necessary-atomicity-t`, form `dual` -/
theorem necessary_atomicity_t.dual : Statements.necessary_atomicity_t.dual := by
  map_form P.NecAtomicityT.to_dual.entails
    P.NecAtomicityT.of_dual.entails

/-- `necessary-boolean-completeness-t`, form `lub` -/
theorem necessary_boolean_completeness_t.lub : Statements.necessary_boolean_completeness_t.lub := by
  map_form P.NecBooleanCompletenessT.to_lub.entails
    P.NecBooleanCompletenessT.of_lub.entails

/-- `necessary-truths-are-nd-necessary`, form `dual` -/
theorem necessary_truths_are_nd_necessary.dual : Statements.necessary_truths_are_nd_necessary.dual := by
  map_form P.NecTruthsAreNDNecessary.to_dual.entails
    P.NecTruthsAreNDNecessary.of_dual.entails

/-! ### The records -/

/-- `necessary-mckinsey-implies-mckinsey` -/
theorem necessary_mckinsey_implies_mckinsey : Statements.necessary_mckinsey_implies_mckinsey := by
  map_cert Proofs.necessary_mckinsey_implies_mckinsey.entails

/-- `necessary-modal-dot-two-implies-modal-dot-two` -/
theorem necessary_modal_dot_two_implies_modal_dot_two : Statements.necessary_modal_dot_two_implies_modal_dot_two := by
  map_cert Proofs.necessary_modal_dot_two_implies_modal_dot_two.entails

/-- `necessary-modal-dot-three-implies-modal-dot-three` -/
theorem necessary_modal_dot_three_implies_modal_dot_three : Statements.necessary_modal_dot_three_implies_modal_dot_three := by
  map_cert Proofs.necessary_modal_dot_three_implies_modal_dot_three.entails

/-- `modal-dot-three-implies-modal-dot-two` -/
theorem modal_dot_three_implies_modal_dot_two : Statements.modal_dot_three_implies_modal_dot_two := by
  map_cert Proofs.modal_dot_three_implies_modal_dot_two.entails

/-- `modal-five-implies-modal-dot-three` -/
theorem modal_five_implies_modal_dot_three : Statements.modal_five_implies_modal_dot_three := by
  map_cert Proofs.modal_five_implies_modal_dot_three.entails

/-- `grz-implies-mckinsey` -/
theorem grz_implies_mckinsey : Statements.grz_implies_mckinsey := by
  map_cert Proofs.grz_implies_mckinsey.entails

/-- `necessary-grz-implies-necessary-mckinsey` -/
theorem necessary_grz_implies_necessary_mckinsey : Statements.necessary_grz_implies_necessary_mckinsey := by
  map_cert Proofs.necessary_grz_implies_necessary_mckinsey.entails

/-- `necessary-modal-dot-three-implies-necessary-modal-dot-two` -/
theorem necessary_modal_dot_three_implies_necessary_modal_dot_two : Statements.necessary_modal_dot_three_implies_necessary_modal_dot_two := by
  map_cert Proofs.necessary_modal_dot_three_implies_necessary_modal_dot_two.entails

/-- `mckinsey-and-five-imply-fregean-axiom` -/
theorem mckinsey_and_five_imply_fregean_axiom : Statements.mckinsey_and_five_imply_fregean_axiom := by
  map_cert Proofs.mckinsey_and_five_imply_fregean_axiom.entails

/-- `modal-b-implies-irrecoverability` -/
theorem modal_b_implies_irrecoverability : Statements.modal_b_implies_irrecoverability := by
  map_cert Proofs.modal_b_implies_irrecoverability.entails

/-- `necessary-modal-b-implies-necessary-irrecoverability` -/
theorem necessary_modal_b_implies_necessary_irrecoverability : Statements.necessary_modal_b_implies_necessary_irrecoverability := by
  map_cert Proofs.necessary_modal_b_implies_necessary_irrecoverability.entails

/-- `fregean-axiom-implies-grz` -/
theorem fregean_axiom_implies_grz : Statements.fregean_axiom_implies_grz := by
  map_cert Proofs.fregean_axiom_implies_grz.entails

/-- `barcan-t-and-modal-dot-two-imply-necessary-modal-dot-two` -/
theorem barcan_t_and_modal_dot_two_imply_necessary_modal_dot_two : Statements.barcan_t_and_modal_dot_two_imply_necessary_modal_dot_two := by
  map_cert Proofs.barcan_t_and_modal_dot_two_imply_necessary_modal_dot_two.entails

/-- `barcan-t-and-modal-dot-three-imply-necessary-modal-dot-three` -/
theorem barcan_t_and_modal_dot_three_imply_necessary_modal_dot_three : Statements.barcan_t_and_modal_dot_three_imply_necessary_modal_dot_three := by
  map_cert Proofs.barcan_t_and_modal_dot_three_imply_necessary_modal_dot_three.entails

/-- `barcan-t-mckinsey-and-modal-dot-two-imply-necessary-mckinsey` -/
theorem barcan_t_mckinsey_and_modal_dot_two_imply_necessary_mckinsey : Statements.barcan_t_mckinsey_and_modal_dot_two_imply_necessary_mckinsey := by
  map_cert Proofs.barcan_t_mckinsey_and_modal_dot_two_imply_necessary_mckinsey.entails

/-! ### No Pure Contingency -/

/-- `no-pure-contingency-and-mckinsey-imply-necessary-mckinsey` -/
theorem no_pure_contingency_and_mckinsey_imply_necessary_mckinsey : Statements.no_pure_contingency_and_mckinsey_imply_necessary_mckinsey := by
  map_cert (Entails.mono_right (Ax₃ := P.NecMcKinsey.schema) (by map_box) (npc_union_entails_box_pure P.McKinsey.schema_closedTypes))

/-- `no-pure-contingency-and-modal-dot-two-imply-necessary-modal-dot-two` -/
theorem no_pure_contingency_and_modal_dot_two_imply_necessary_modal_dot_two : Statements.no_pure_contingency_and_modal_dot_two_imply_necessary_modal_dot_two := by
  map_cert (Entails.mono_right (Ax₃ := P.NecDotTwo.schema) (by map_box) (npc_union_entails_box_pure P.DotTwo.schema_closedTypes))

/-- `no-pure-contingency-and-modal-dot-three-imply-necessary-modal-dot-three` -/
theorem no_pure_contingency_and_modal_dot_three_imply_necessary_modal_dot_three : Statements.no_pure_contingency_and_modal_dot_three_imply_necessary_modal_dot_three := by
  map_cert (Entails.mono_right (Ax₃ := P.NecDotThree.schema) (by map_box) (npc_union_entails_box_pure P.DotThree.schema_closedTypes))

/-! ### Maximalism (pure)

Proofs in `Results/Other/AdvancedModalWitnesses.lean`. -/

/-- `maximalist-distinctness-implies-mckinsey` -/
theorem maximalist_distinctness_implies_mckinsey : Statements.maximalist_distinctness_implies_mckinsey := by
  map_cert possibility_entails_mcKinsey

/-- `maximalist-distinctness-incompatible-with-necessary-mckinsey` -/
theorem maximalist_distinctness_incompatible_with_necessary_mckinsey : Statements.maximalist_distinctness_incompatible_with_necessary_mckinsey := by
  map_cert_incompatible maximalist_necMcKinsey_inconsistent

/-- `maximalist-distinctness-incompatible-with-modal-dot-two` -/
theorem maximalist_distinctness_incompatible_with_modal_dot_two : Statements.maximalist_distinctness_incompatible_with_modal_dot_two := by
  map_cert_incompatible maximalist_dotTwo_inconsistent

end Classicism.Map
