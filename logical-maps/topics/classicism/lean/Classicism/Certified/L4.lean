import Classicism.Certified.Schemas
import Classicism.Results.Records.L4
import Classicism.Tools.Audit

/-!
# The L4 records, as entailments

Every record theorem of `Results/Records/L4.lean`, checked by the gate and the type-system check,
derived in the object language by the translator and read as an entailment between schemas,
`foo.entails` (and `foo.listEntails` with a Ty-parameter), as `Certified/Atoms.lean` does for
the records about self-atoms (kept apart so that the other audits need not rerun).
-/

#classicism_audit Classicism.Background.FiniteRelations Classicism.Background.FinitePower Classicism.Results.Records.L4
#classicism_types_audit Classicism.Background.FiniteRelations Classicism.Background.FinitePower Classicism.Results.Records.L4

set_option maxHeartbeats 0 in
#classicism_entails_audit Classicism.Results.Records.L4

-- The incompatibilities, derived in the object language for `MapL4.lean`.
#classicism_derive Classicism.Proofs.barcan_and_axiom_of_infinity_t_incompatible_with_finite_weak_rigidity
  Classicism.Proofs.necessary_barcan_and_axiom_of_infinity_t_incompatible_with_finite_rigidity
  Classicism.Proofs.fregean_and_axiom_of_infinity_e_exclude_finite_rigidity
  Classicism.Proofs.finitude_and_potential_infinity_e_incompatible
  Classicism.Proofs.finitude_and_potential_infinity_t_incompatible
