import Classicism.Certified.Signatures
import Classicism.Certified.Arithmetic
import Classicism.Certified.Analysis
import Classicism.Coalesced.StoneCatalogueModel
import Classicism.Semantics.IntensionalTheory
import Classicism.Models.Permutations
import Classicism.Models.Monoids
import Classicism.Models.ContingentBarcan
import Classicism.Semantics.IntensionalExamples
import Classicism.Models.Conditions
import Classicism.Models.FullActionModels
import Classicism.Semantics.Interpretations
import Classicism.Models.SymmetricFull
import Classicism.Models.SymmetricIdeal
import Classicism.Models.SymmetricIdealMeets
import Classicism.Models.QualitativeLinksMeets
import Classicism.Models.SymmetricCollapsePoint
import Classicism.Models.PairInjCollapse
import Classicism.Models.OldNewBase
import Classicism.Models.FiniteCompressionBase
import Classicism.Models.FixedPointEntranceModel
import Classicism.Coalesced.SumData
import Classicism.Models.CoalescedFinite
import Classicism.Models.CoalescedInterpretations
import Classicism.Models.CoalescedInterpretationSums
import Classicism.Models.Henkin
import Classicism.Models.GluedFreeMonoid
import Classicism.Models.GluedFreeProduct
import Classicism.Models.FrameConditions
import Classicism.Models.SmallFull
import Classicism.Models.L6Conditions
import Classicism.Models.FiniteSupportL7

/-!
# Generated statements: models' verdicts

Written by `pmap lean classicism` from the YAML records. **Do not edit.**

One declaration per verdict a model record proves in Lean (its `lean.verdicts`): that
the principle holds, or fails, in the record's Lean model.
-/

namespace Classicism.Statements
open Classicism

/-- `full-idempotent-monoid`: Atoms are self-atoms (type t) fails. -/
def Models.full_idempotent_monoid.atoms_are_self_atoms_t : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).HoldsAx Classicism.P.AtomsAreSelfAtomsT.schemaIn

/-- `full-free-monoid-glued-constants`: Logical Necessity holds. -/
def Models.full_free_monoid_glued_constants.logical_necessity_r : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidThread)).Admitted ∧ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidThread)).IsModel ∧ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidThread)).HoldsAx (Classicism.Meta.AxiomSet.logicalNecessity _)

/-- `full-free-monoid-glued-constants`: Axiom of Infinity (type e) holds. -/
def Models.full_free_monoid_glued_constants.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidThread)).IsModel ∧ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidThread)).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `full-free-monoid-glued-constants`: BF holds. -/
def Models.full_free_monoid_glued_constants.barcan_r : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidThread)).IsModel ∧ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidThread)).HoldsAx Classicism.P.Barcan.schemaIn

/-- `full-free-monoid-glued-constants-singleton`: Logical Necessity holds. -/
def Models.full_free_monoid_glued_constants_singleton.logical_necessity_r : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidSingleton)).Admitted ∧ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidSingleton)).IsModel ∧ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidSingleton)).HoldsAx (Classicism.Meta.AxiomSet.logicalNecessity _)

/-- `full-free-monoid-glued-constants-singleton`: BF holds. -/
def Models.full_free_monoid_glued_constants_singleton.barcan_r : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidSingleton)).IsModel ∧ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidSingleton)).HoldsAx Classicism.P.Barcan.schemaIn

/-- `full-double-retraction-glued-constants`: Witnessed Possibility holds. -/
def Models.full_double_retraction_glued_constants.witnessed_possibility_r : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.doubleRetractionSites)).Admitted ∧ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.doubleRetractionSites)).IsModel ∧ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.doubleRetractionSites)).HoldsAx (Classicism.Meta.AxiomSet.witnessedPossibility _)

/-- `full-double-retraction-glued-constants`: Possibly Witnessed Possibility fails. -/
def Models.full_double_retraction_glued_constants.possibly_witnessed_possibility_r : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.doubleRetractionSites)).Admitted ∧ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.doubleRetractionSites)).IsModel ∧ ¬ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.doubleRetractionSites)).HoldsAx (Classicism.Meta.AxiomSet.possiblyWitnessedPossibility _)

/-- `full-double-retraction-glued-constants`: B for pure sentences holds. -/
def Models.full_double_retraction_glued_constants.pure_b_r : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.doubleRetractionSites)).IsModel ∧ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.doubleRetractionSites)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.signatureB)

/-- `full-free-product-glued-constants`: Logical Necessity holds. -/
def Models.full_free_product_glued_constants.logical_necessity_r : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeProductSites)).Admitted ∧ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeProductSites)).IsModel ∧ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeProductSites)).HoldsAx (Classicism.Meta.AxiomSet.logicalNecessity _)

/-- `finite-support-permutations`: ND holds. -/
def Models.finite_support_permutations.distinctness_necessary_r : Prop :=
  (Classicism.Meta.Intensional.Perms.model).IsModel ∧ (Classicism.Meta.Intensional.Perms.model).HoldsAx Classicism.P.NecessityOfDistinctness.schemaIn

/-- `finite-support-permutations`: Atomlessness holds. -/
def Models.finite_support_permutations.atomlessness : Prop :=
  (Classicism.Meta.Intensional.Perms.model).IsModel ∧ (Classicism.Meta.Intensional.Perms.model).HoldsAx Classicism.P.Atomlessness.schemaIn

/-- `finite-support-permutations`: Boolean Completeness fails. -/
def Models.finite_support_permutations.boolean_completeness_r : Prop :=
  (Classicism.Meta.Intensional.Perms.model).IsModel ∧ ¬ (Classicism.Meta.Intensional.Perms.model).HoldsAx Classicism.P.BooleanCompleteness.schemaIn

/-- `finite-support-monotone-surjections`: Atomlessness holds. -/
def Models.finite_support_monotone_surjections.atomlessness : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)).HoldsAx Classicism.P.Atomlessness.schemaIn

/-- `finite-support-monotone-surjections`: ND fails. -/
def Models.finite_support_monotone_surjections.distinctness_necessary_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)).HoldsAx Classicism.P.NecessityOfDistinctness.schemaIn

/-- `finite-support-monotone-surjections`: Boolean Completeness fails. -/
def Models.finite_support_monotone_surjections.boolean_completeness_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)).HoldsAx Classicism.P.BooleanCompleteness.schemaIn

/-- `finite-support-monotone-maps`: Atomlessness holds. -/
def Models.finite_support_monotone_maps.atomlessness : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).HoldsAx Classicism.P.Atomlessness.schemaIn

/-- `finite-support-monotone-maps`: Boolean Completeness fails. -/
def Models.finite_support_monotone_maps.boolean_completeness_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).HoldsAx Classicism.P.BooleanCompleteness.schemaIn

/-- `finite-support-identity-or-collapse`: Boolean Completeness fails. -/
def Models.finite_support_identity_or_collapse.boolean_completeness_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).HoldsAx Classicism.P.BooleanCompleteness.schemaIn

/-- `finite-support-identity-or-collapse-surjections`: Boolean Completeness fails. -/
def Models.finite_support_identity_or_collapse_surjections.boolean_completeness_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).HoldsAx Classicism.P.BooleanCompleteness.schemaIn

/-- `finite-support-truncations`: Actuality fails. -/
def Models.finite_support_truncations.actuality : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)).HoldsAx Classicism.P.Actuality.schemaIn

/-- `finite-support-truncations`: Boolean Completeness fails. -/
def Models.finite_support_truncations.boolean_completeness_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)).HoldsAx Classicism.P.BooleanCompleteness.schemaIn

/-- `finite-support-truncations`: Truths are ND-necessary holds. -/
def Models.finite_support_truncations.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `finite-support-truncations`: Boolean Completeness (type t) fails. -/
def Models.finite_support_truncations.boolean_completeness_t : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)).HoldsAx Classicism.P.BooleanCompletenessT.schemaIn

/-- `finite-support-dyadic-roundings`: BF fails. -/
def Models.finite_support_dyadic_roundings.barcan_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).HoldsAx Classicism.P.Barcan.schemaIn

/-- `finite-support-dyadic-roundings`: Boolean Completeness fails. -/
def Models.finite_support_dyadic_roundings.boolean_completeness_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).HoldsAx Classicism.P.BooleanCompleteness.schemaIn

/-- `finite-support-truncated-shifts`: Boolean Completeness fails. -/
def Models.finite_support_truncated_shifts.boolean_completeness_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)).HoldsAx Classicism.P.BooleanCompleteness.schemaIn

/-- `finite-support-two-object-all-maps`: BF holds. -/
def Models.finite_support_two_object_all_maps.barcan_r : Prop :=
  (Classicism.Meta.Intensional.ContingentBarcan.model).IsModel ∧ (Classicism.Meta.Intensional.ContingentBarcan.model).HoldsAx Classicism.P.Barcan.schemaIn

/-- `finite-support-two-object-all-maps`: □BF fails. -/
def Models.finite_support_two_object_all_maps.necessary_barcan_r : Prop :=
  (Classicism.Meta.Intensional.ContingentBarcan.model).IsModel ∧ ¬ (Classicism.Meta.Intensional.ContingentBarcan.model).HoldsAx Classicism.P.NecBarcan.schemaIn

/-- `finite-support-pair-injections-or-collapses`: Vicinity holds. -/
def Models.finite_support_pair_injections_or_collapses.vicinity : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)).HoldsAx Classicism.P.Vicinity.schemaIn

/-- `finite-support-pair-injections-or-collapses`: BF holds. -/
def Models.finite_support_pair_injections_or_collapses.barcan_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)).HoldsAx Classicism.P.Barcan.schemaIn

/-- `finite-support-pair-injections-or-collapses`: Atomlessness holds. -/
def Models.finite_support_pair_injections_or_collapses.atomlessness : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)).HoldsAx Classicism.P.Atomlessness.schemaIn

/-- `finite-support-pair-injections-or-collapses`: Rigid Power fails. -/
def Models.finite_support_pair_injections_or_collapses.rigid_power_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)).HoldsAx Classicism.P.RigidPower.schemaIn

/-- `coalesced-maximalist-root`: Maximalism (signature Σ) holds. -/
def Models.coalesced_maximalist_root.distinctness_signature_r : Prop :=
  (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.maximalistRoot)).Admitted ∧ (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.maximalistRoot)).IsModel ∧ (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.maximalistRoot)).HoldsAx (Classicism.Meta.AxiomSet.distinctnessC _)

/-- `coalesced-maximalist-root`: Axiom of Infinity (type e) holds. -/
def Models.coalesced_maximalist_root.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.maximalistRoot)).IsModel ∧ (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.maximalistRoot)).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `coalesced-maximalist-root`: □Two-hat necessities are ND-necessary fails. -/
def Models.coalesced_maximalist_root.necessary_two_hat_implies_nd_necessity : Prop :=
  (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.maximalistRoot)).IsModel ∧ ¬ (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.maximalistRoot)).HoldsAx Classicism.P.NecTwoHatImpliesNdNecessity.schemaIn

/-- `coalesced-maximalist-root`: □Truths are 5-necessary fails. -/
def Models.coalesced_maximalist_root.necessary_truth_implies_five_necessity : Prop :=
  (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.maximalistRoot)).IsModel ∧ ¬ (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.maximalistRoot)).HoldsAx Classicism.P.NecTruthImpliesFiveNecessity.schemaIn

/-- `coalesced-maximalist-root`: □Vicinity fails. -/
def Models.coalesced_maximalist_root.necessary_vicinity : Prop :=
  (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.maximalistRoot)).IsModel ∧ ¬ (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.maximalistRoot)).HoldsAx Classicism.P.NecVicinity.schemaIn

/-- `coalesced-maximalist-root`: □Weakly Inextensible Comprehension fails. -/
def Models.coalesced_maximalist_root.necessary_weakly_inextensible_comprehension_r : Prop :=
  (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.maximalistRoot)).IsModel ∧ ¬ (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.maximalistRoot)).HoldsAx Classicism.P.NecWeaklyInextensibleComprehension.schemaIn

/-- `coalesced-maximalist-root`: □Transversal fails. -/
def Models.coalesced_maximalist_root.necessary_transversal_r : Prop :=
  (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.maximalistRoot)).IsModel ∧ ¬ (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.maximalistRoot)).HoldsAx Classicism.P.NecTransversal.schemaIn

/-- `coalesced-single-individual-root`: Infinity Schema (type e) fails. -/
def Models.coalesced_single_individual_root.infinity_e : Prop :=
  (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.singleIndividualData)).IsModel ∧ ¬ (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.singleIndividualData)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- `coalesced-single-individual-root`: □Two-hat necessities are ND-necessary fails. -/
def Models.coalesced_single_individual_root.necessary_two_hat_implies_nd_necessity : Prop :=
  (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.singleIndividualData)).IsModel ∧ ¬ (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.singleIndividualData)).HoldsAx Classicism.P.NecTwoHatImpliesNdNecessity.schemaIn

/-- `coalesced-single-individual-root`: □Truths are 5-necessary fails. -/
def Models.coalesced_single_individual_root.necessary_truth_implies_five_necessity : Prop :=
  (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.singleIndividualData)).IsModel ∧ ¬ (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.singleIndividualData)).HoldsAx Classicism.P.NecTruthImpliesFiveNecessity.schemaIn

/-- `coalesced-single-individual-root`: □Vicinity fails. -/
def Models.coalesced_single_individual_root.necessary_vicinity : Prop :=
  (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.singleIndividualData)).IsModel ∧ ¬ (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.singleIndividualData)).HoldsAx Classicism.P.NecVicinity.schemaIn

/-- `coalesced-single-individual-root`: □Weakly Inextensible Comprehension fails. -/
def Models.coalesced_single_individual_root.necessary_weakly_inextensible_comprehension_r : Prop :=
  (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.singleIndividualData)).IsModel ∧ ¬ (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.singleIndividualData)).HoldsAx Classicism.P.NecWeaklyInextensibleComprehension.schemaIn

/-- `coalesced-single-individual-root`: □Transversal fails. -/
def Models.coalesced_single_individual_root.necessary_transversal_r : Prop :=
  (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.singleIndividualData)).IsModel ∧ ¬ (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.singleIndividualData)).HoldsAx Classicism.P.NecTransversal.schemaIn

/-- `coalesced-constant-indexed-root`: Axiom of Infinity (type e) holds. -/
def Models.coalesced_constant_indexed_root.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.constantIndexedData)).IsModel ∧ (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.constantIndexedData)).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `coalesced-constant-indexed-root`: □Two-hat necessities are ND-necessary fails. -/
def Models.coalesced_constant_indexed_root.necessary_two_hat_implies_nd_necessity : Prop :=
  (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.constantIndexedData)).IsModel ∧ ¬ (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.constantIndexedData)).HoldsAx Classicism.P.NecTwoHatImpliesNdNecessity.schemaIn

/-- `coalesced-constant-indexed-root`: □Truths are 5-necessary fails. -/
def Models.coalesced_constant_indexed_root.necessary_truth_implies_five_necessity : Prop :=
  (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.constantIndexedData)).IsModel ∧ ¬ (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.constantIndexedData)).HoldsAx Classicism.P.NecTruthImpliesFiveNecessity.schemaIn

/-- `coalesced-constant-indexed-root`: □Vicinity fails. -/
def Models.coalesced_constant_indexed_root.necessary_vicinity : Prop :=
  (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.constantIndexedData)).IsModel ∧ ¬ (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.constantIndexedData)).HoldsAx Classicism.P.NecVicinity.schemaIn

/-- `coalesced-constant-indexed-root`: □Weakly Inextensible Comprehension fails. -/
def Models.coalesced_constant_indexed_root.necessary_weakly_inextensible_comprehension_r : Prop :=
  (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.constantIndexedData)).IsModel ∧ ¬ (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.constantIndexedData)).HoldsAx Classicism.P.NecWeaklyInextensibleComprehension.schemaIn

/-- `coalesced-constant-indexed-root`: □Transversal fails. -/
def Models.coalesced_constant_indexed_root.necessary_transversal_r : Prop :=
  (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.constantIndexedData)).IsModel ∧ ¬ (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.constantIndexedData)).HoldsAx Classicism.P.NecTransversal.schemaIn

/-- `coalesced-all-finite-individual-domains`: □Truths are 5-necessary holds. -/
def Models.coalesced_all_finite_individual_domains.necessary_truth_implies_five_necessity : Prop :=
  (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.SumData.ofAppendixE Classicism.Meta.Coalesced.AllFinite.comp Classicism.Meta.Coalesced.AllFinite.comp_isModel)).IsModel ∧ (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.SumData.ofAppendixE Classicism.Meta.Coalesced.AllFinite.comp Classicism.Meta.Coalesced.AllFinite.comp_isModel)).HoldsAx Classicism.P.NecTruthImpliesFiveNecessity.schemaIn

/-- `coalesced-pinned-interpretations-root`: BF holds. -/
def Models.coalesced_pinned_interpretations_root.barcan_r : Prop :=
  (Classicism.Meta.Coalesced.pinnedInterpRoot).IsModel ∧ (Classicism.Meta.Coalesced.pinnedInterpRoot).HoldsAx Classicism.P.Barcan.schemaIn

/-- `coalesced-pinned-interpretations-root`: Maximalism (signature Σ) holds. -/
def Models.coalesced_pinned_interpretations_root.distinctness_signature_r : Prop :=
  (Classicism.Meta.Coalesced.pinnedInterpRoot).Admitted ∧ (Classicism.Meta.Coalesced.pinnedInterpRoot).IsModel ∧ (Classicism.Meta.Coalesced.pinnedInterpRoot).HoldsAx (Classicism.Meta.AxiomSet.distinctnessC _)

/-- `coalesced-pinned-substitutions-root`: BF holds. -/
def Models.coalesced_pinned_substitutions_root.barcan_r : Prop :=
  (Classicism.Meta.Coalesced.pinnedSubstRoot).IsModel ∧ (Classicism.Meta.Coalesced.pinnedSubstRoot).HoldsAx Classicism.P.Barcan.schemaIn

/-- `coalesced-pinned-substitutions-root`: Maximalism (signature Σ) holds. -/
def Models.coalesced_pinned_substitutions_root.distinctness_signature_r : Prop :=
  (Classicism.Meta.Coalesced.pinnedSubstRoot).Admitted ∧ (Classicism.Meta.Coalesced.pinnedSubstRoot).IsModel ∧ (Classicism.Meta.Coalesced.pinnedSubstRoot).HoldsAx (Classicism.Meta.AxiomSet.distinctnessC _)

/-- `coalesced-substitutions-fullest-root`: Actuality holds. -/
def Models.coalesced_substitutions_fullest_root.actuality : Prop :=
  (Classicism.Meta.Coalesced.substitutionsFullestRoot).IsModel ∧ (Classicism.Meta.Coalesced.substitutionsFullestRoot).HoldsAx Classicism.P.Actuality.schemaIn

/-- `coalesced-definable-root`: Maximalism (pure) holds. -/
def Models.coalesced_definable_root.distinctness_schema_r : Prop :=
  (Classicism.Meta.Coalesced.definableRoot).IsModel ∧ (Classicism.Meta.Coalesced.definableRoot).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.distinctnessC)

/-- `coalesced-definable-root`: Infinity Schema (type e) fails. -/
def Models.coalesced_definable_root.infinity_e : Prop :=
  (Classicism.Meta.Coalesced.definableRoot).IsModel ∧ ¬ (Classicism.Meta.Coalesced.definableRoot).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- `coalesced-definable-root`: Axiom of Infinity (type e) fails. -/
def Models.coalesced_definable_root.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Coalesced.definableRoot).IsModel ∧ ¬ (Classicism.Meta.Coalesced.definableRoot).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `coalesced-definable-root`: □Vicinity fails. -/
def Models.coalesced_definable_root.necessary_vicinity : Prop :=
  (Classicism.Meta.Coalesced.definableRoot).IsModel ∧ ¬ (Classicism.Meta.Coalesced.definableRoot).HoldsAx Classicism.P.NecVicinity.schemaIn

/-- `coalesced-definable-root`: □Weakly Inextensible Comprehension fails. -/
def Models.coalesced_definable_root.necessary_weakly_inextensible_comprehension_r : Prop :=
  (Classicism.Meta.Coalesced.definableRoot).IsModel ∧ ¬ (Classicism.Meta.Coalesced.definableRoot).HoldsAx Classicism.P.NecWeaklyInextensibleComprehension.schemaIn

/-- `coalesced-definable-root`: □Transversal fails. -/
def Models.coalesced_definable_root.necessary_transversal_r : Prop :=
  (Classicism.Meta.Coalesced.definableRoot).IsModel ∧ ¬ (Classicism.Meta.Coalesced.definableRoot).HoldsAx Classicism.P.NecTransversal.schemaIn

/-- `coalesced-definable-root`: Arithmetic Necessitism holds. -/
def Models.coalesced_definable_root.arithmetic_necessitism : Prop :=
  (Classicism.Meta.Coalesced.definableRoot).IsModel ∧ (Classicism.Meta.Coalesced.definableRoot).HoldsAx Classicism.P.ArithmeticNecessitism.schemaIn

/-- `coalesced-definable-root`: □Axiom of Infinity (type e) fails. -/
def Models.coalesced_definable_root.necessary_axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Coalesced.definableRoot).IsModel ∧ ¬ (Classicism.Meta.Coalesced.definableRoot).HoldsAx Classicism.P.NecAxiomOfInfinityE.schemaIn

/-- `coalesced-definable-root`: □Axiom of Infinity (type t) fails. -/
def Models.coalesced_definable_root.necessary_axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Coalesced.definableRoot).IsModel ∧ ¬ (Classicism.Meta.Coalesced.definableRoot).HoldsAx Classicism.P.NecAxiomOfInfinityT.schemaIn

/-- `coalesced-definable-root`: Actuality holds. -/
def Models.coalesced_definable_root.actuality : Prop :=
  (Classicism.Meta.Coalesced.definableRoot).IsModel ∧ (Classicism.Meta.Coalesced.definableRoot).HoldsAx Classicism.P.Actuality.schemaIn

/-- `symmetric-all-surjections`: Intensional Choice fails. -/
def Models.symmetric_all_surjections.intensional_choice_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj)).HoldsAx Classicism.P.IntensionalChoice.schemaIn

/-- `symmetric-two-object-unpinned`: □Boolean Completeness holds. -/
def Models.symmetric_two_object_unpinned.necessary_boolean_completeness_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)).HoldsAx Classicism.P.NecBooleanCompleteness.schemaIn

/-- `symmetric-infinite-classes`: Transversal fails. -/
def Models.symmetric_infinite_classes.transversal_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.infClasses)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.infClasses)).HoldsAx Classicism.P.Transversal.schemaIn

/-- `symmetric-entrance-qualitative-links`: Relational Choice holds. -/
def Models.symmetric_entrance_qualitative_links.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.FixedPointEntrance.Qualitative.model).IsModel ∧ (Classicism.Meta.Intensional.FixedPointEntrance.Qualitative.model).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `symmetric-entrance-qualitative-links`: BF (type t) fails. -/
def Models.symmetric_entrance_qualitative_links.barcan_t : Prop :=
  (Classicism.Meta.Intensional.FixedPointEntrance.Qualitative.model).IsModel ∧ ¬ (Classicism.Meta.Intensional.FixedPointEntrance.Qualitative.model).HoldsAx Classicism.P.BarcanT.schemaIn

/-- `symmetric-entrance-qualitative-links`: BF (relational types) fails. -/
def Models.symmetric_entrance_qualitative_links.barcan_relational : Prop :=
  (Classicism.Meta.Intensional.FixedPointEntrance.Qualitative.model).IsModel ∧ ¬ (Classicism.Meta.Intensional.FixedPointEntrance.Qualitative.model).HoldsAx Classicism.P.BarcanRelational.schemaIn

/-- `symmetric-finite-compression-entrance`: Tame Rigidity holds. -/
def Models.symmetric_finite_compression_entrance.tame_rigidity_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.FiniteCompression.base Classicism.Meta.Intensional.FiniteCompression.A)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.FiniteCompression.base Classicism.Meta.Intensional.FiniteCompression.A)).HoldsAx Classicism.P.TameRigidity.schemaIn

/-- `symmetric-finite-compression-entrance`: Rigid Power holds. -/
def Models.symmetric_finite_compression_entrance.rigid_power_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.FiniteCompression.base Classicism.Meta.Intensional.FiniteCompression.A)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.FiniteCompression.base Classicism.Meta.Intensional.FiniteCompression.A)).HoldsAx Classicism.P.RigidPower.schemaIn

/-- `symmetric-finite-compression-entrance`: Weakly Rigid Power fails. -/
def Models.symmetric_finite_compression_entrance.weakly_rigid_power_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.FiniteCompression.base Classicism.Meta.Intensional.FiniteCompression.A)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.FiniteCompression.base Classicism.Meta.Intensional.FiniteCompression.A)).HoldsAx Classicism.P.WeaklyRigidPower.schemaIn

/-- `symmetric-old-new-individuals`: ND holds. -/
def Models.symmetric_old_new_individuals.distinctness_necessary_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.OldNew.base)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.OldNew.base)).HoldsAx Classicism.P.NecessityOfDistinctness.schemaIn

/-- `symmetric-old-new-individuals`: Boolean Completeness holds. -/
def Models.symmetric_old_new_individuals.boolean_completeness_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.OldNew.base)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.OldNew.base)).HoldsAx Classicism.P.BooleanCompleteness.schemaIn

/-- `symmetric-old-new-individuals`: □Boolean Completeness fails. -/
def Models.symmetric_old_new_individuals.necessary_boolean_completeness_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.OldNew.base)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.OldNew.base)).HoldsAx Classicism.P.NecBooleanCompleteness.schemaIn

/-- `stone-terminal-bounded-catalogue`: Maximalism (pure) holds. -/
def Models.stone_terminal_bounded_catalogue.distinctness_schema_r : Prop :=
  (Classicism.Meta.Coalesced.StoneFan.CatalogueModel.model).IsModel ∧ (Classicism.Meta.Coalesced.StoneFan.CatalogueModel.model).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.distinctnessC)

/-- `stone-terminal-bounded-catalogue`: Maximalism (signature Σ) holds. -/
def Models.stone_terminal_bounded_catalogue.distinctness_signature_r : Prop :=
  (Classicism.Meta.Coalesced.StoneFan.CatalogueModel.model).Admitted ∧ (Classicism.Meta.Coalesced.StoneFan.CatalogueModel.model).IsModel ∧ (Classicism.Meta.Coalesced.StoneFan.CatalogueModel.model).HoldsAx (Classicism.Meta.AxiomSet.distinctnessC _)

/-- `stone-terminal-bounded-catalogue`: Mathematical Possibilism holds. -/
def Models.stone_terminal_bounded_catalogue.forcing_possibilism : Prop :=
  (Classicism.Meta.Coalesced.StoneFan.CatalogueModel.model).IsModel ∧ (Classicism.Meta.Coalesced.StoneFan.CatalogueModel.model).HoldsAx (Classicism.Meta.Coalesced.StoneFan.CatalogueModel.revisedMP _)

/-- `full-henkin-singleton-base`: Extensionality holds. -/
def Models.full_henkin_singleton_base.extensionality_r : Prop :=
  (Classicism.Meta.Intensional.Henkin.model (Unit)).IsModel ∧ (Classicism.Meta.Intensional.Henkin.model (Unit)).HoldsAx Classicism.P.Extensionality.schemaIn

/-- `full-henkin-singleton-base`: Functional Choice holds. -/
def Models.full_henkin_singleton_base.functional_choice_r : Prop :=
  (Classicism.Meta.Intensional.Henkin.model (Unit)).IsModel ∧ (Classicism.Meta.Intensional.Henkin.model (Unit)).HoldsAx Classicism.P.FunctionalChoice.schemaIn

/-- `full-henkin-singleton-base`: Infinity Schema (type e) fails. -/
def Models.full_henkin_singleton_base.infinity_e : Prop :=
  (Classicism.Meta.Intensional.Henkin.model (Unit)).IsModel ∧ ¬ (Classicism.Meta.Intensional.Henkin.model (Unit)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- `full-henkin-singleton-base`: Axiom of Infinity (type e) fails. -/
def Models.full_henkin_singleton_base.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.Henkin.model (Unit)).IsModel ∧ ¬ (Classicism.Meta.Intensional.Henkin.model (Unit)).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `full-henkin-singleton-base`: Possible Infinity (type e) fails. -/
def Models.full_henkin_singleton_base.possible_infinity_e : Prop :=
  (Classicism.Meta.Intensional.Henkin.model (Unit)).IsModel ∧ ¬ (Classicism.Meta.Intensional.Henkin.model (Unit)).HoldsAx Classicism.P.PossibleInfinityE.schemaIn

/-- `full-henkin-singleton-base`: Potential Infinity (type e) fails. -/
def Models.full_henkin_singleton_base.potential_infinity_e : Prop :=
  (Classicism.Meta.Intensional.Henkin.model (Unit)).IsModel ∧ ¬ (Classicism.Meta.Intensional.Henkin.model (Unit)).HoldsAx Classicism.P.PotentialInfinityE.schemaIn

/-- `full-henkin-singleton-base`: Transversal Choice holds. -/
def Models.full_henkin_singleton_base.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.Henkin.model (Unit)).IsModel ∧ (Classicism.Meta.Intensional.Henkin.model (Unit)).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `full-henkin-singleton-base`: Independence (signature Σ) fails. -/
def Models.full_henkin_singleton_base.independence_signature_r : Prop :=
  (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.Henkin.model (Unit)) (Classicism.Meta.Intensional.Henkin.isModel (Unit))).Admitted ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.Henkin.model (Unit)) (Classicism.Meta.Intensional.Henkin.isModel (Unit))).IsModel ∧ ¬ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.Henkin.model (Unit)) (Classicism.Meta.Intensional.Henkin.isModel (Unit))).HoldsAx (Classicism.Meta.AxiomSet.independence _)

/-- `full-henkin-infinite-base`: Extensionality holds. -/
def Models.full_henkin_infinite_base.extensionality_r : Prop :=
  (Classicism.Meta.Intensional.Henkin.model (ℕ)).IsModel ∧ (Classicism.Meta.Intensional.Henkin.model (ℕ)).HoldsAx Classicism.P.Extensionality.schemaIn

/-- `full-henkin-infinite-base`: Functional Choice holds. -/
def Models.full_henkin_infinite_base.functional_choice_r : Prop :=
  (Classicism.Meta.Intensional.Henkin.model (ℕ)).IsModel ∧ (Classicism.Meta.Intensional.Henkin.model (ℕ)).HoldsAx Classicism.P.FunctionalChoice.schemaIn

/-- `full-henkin-infinite-base`: Axiom of Infinity (type e) holds. -/
def Models.full_henkin_infinite_base.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.Henkin.model (ℕ)).IsModel ∧ (Classicism.Meta.Intensional.Henkin.model (ℕ)).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `full-henkin-infinite-base`: Infinity Schema (type e) holds. -/
def Models.full_henkin_infinite_base.infinity_e : Prop :=
  (Classicism.Meta.Intensional.Henkin.model (ℕ)).IsModel ∧ (Classicism.Meta.Intensional.Henkin.model (ℕ)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- `full-henkin-infinite-base`: □Axiom of Infinity (type e) holds. -/
def Models.full_henkin_infinite_base.necessary_axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.Henkin.model (ℕ)).IsModel ∧ (Classicism.Meta.Intensional.Henkin.model (ℕ)).HoldsAx Classicism.P.NecAxiomOfInfinityE.schemaIn

/-- `full-henkin-infinite-base`: Transversal Choice holds. -/
def Models.full_henkin_infinite_base.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.Henkin.model (ℕ)).IsModel ∧ (Classicism.Meta.Intensional.Henkin.model (ℕ)).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `full-henkin-infinite-base`: Independence (signature Σ) fails. -/
def Models.full_henkin_infinite_base.independence_signature_r : Prop :=
  (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.Henkin.model (ℕ)) (Classicism.Meta.Intensional.Henkin.isModel (ℕ))).Admitted ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.Henkin.model (ℕ)) (Classicism.Meta.Intensional.Henkin.isModel (ℕ))).IsModel ∧ ¬ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.Henkin.model (ℕ)) (Classicism.Meta.Intensional.Henkin.isModel (ℕ))).HoldsAx (Classicism.Meta.AxiomSet.independence _)

/-- `full-henkin-infinite-base-sigma-independent`: Extensionality holds. -/
def Models.full_henkin_infinite_base_sigma_independent.extensionality_r : Prop :=
  (Classicism.Meta.Intensional.Henkin.model (ℕ)).IsModel ∧ (Classicism.Meta.Intensional.Henkin.model (ℕ)).HoldsAx Classicism.P.Extensionality.schemaIn

/-- `full-henkin-infinite-base-sigma-independent`: Functional Choice holds. -/
def Models.full_henkin_infinite_base_sigma_independent.functional_choice_r : Prop :=
  (Classicism.Meta.Intensional.Henkin.model (ℕ)).IsModel ∧ (Classicism.Meta.Intensional.Henkin.model (ℕ)).HoldsAx Classicism.P.FunctionalChoice.schemaIn

/-- `full-henkin-infinite-base-sigma-independent`: Axiom of Infinity (type e) holds. -/
def Models.full_henkin_infinite_base_sigma_independent.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.Henkin.model (ℕ)).IsModel ∧ (Classicism.Meta.Intensional.Henkin.model (ℕ)).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `full-henkin-infinite-base-sigma-independent`: Infinity Schema (type e) holds. -/
def Models.full_henkin_infinite_base_sigma_independent.infinity_e : Prop :=
  (Classicism.Meta.Intensional.Henkin.model (ℕ)).IsModel ∧ (Classicism.Meta.Intensional.Henkin.model (ℕ)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- `full-henkin-infinite-base-sigma-independent`: □Axiom of Infinity (type e) holds. -/
def Models.full_henkin_infinite_base_sigma_independent.necessary_axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.Henkin.model (ℕ)).IsModel ∧ (Classicism.Meta.Intensional.Henkin.model (ℕ)).HoldsAx Classicism.P.NecAxiomOfInfinityE.schemaIn

/-- `full-henkin-infinite-base-sigma-independent`: Transversal Choice holds. -/
def Models.full_henkin_infinite_base_sigma_independent.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.Henkin.model (ℕ)).IsModel ∧ (Classicism.Meta.Intensional.Henkin.model (ℕ)).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `full-henkin-finite-base`: Extensionality holds. -/
def Models.full_henkin_finite_base.extensionality_r : Prop :=
  (Classicism.Meta.Intensional.Henkin.model (Fin 2)).IsModel ∧ (Classicism.Meta.Intensional.Henkin.model (Fin 2)).HoldsAx Classicism.P.Extensionality.schemaIn

/-- `full-henkin-finite-base`: Functional Choice holds. -/
def Models.full_henkin_finite_base.functional_choice_r : Prop :=
  (Classicism.Meta.Intensional.Henkin.model (Fin 2)).IsModel ∧ (Classicism.Meta.Intensional.Henkin.model (Fin 2)).HoldsAx Classicism.P.FunctionalChoice.schemaIn

/-- `full-henkin-finite-base`: Infinity Schema (type e) fails. -/
def Models.full_henkin_finite_base.infinity_e : Prop :=
  (Classicism.Meta.Intensional.Henkin.model (Fin 2)).IsModel ∧ ¬ (Classicism.Meta.Intensional.Henkin.model (Fin 2)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- `full-henkin-finite-base`: Transversal Choice holds. -/
def Models.full_henkin_finite_base.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.Henkin.model (Fin 2)).IsModel ∧ (Classicism.Meta.Intensional.Henkin.model (Fin 2)).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `full-henkin-finite-base`: Independence (signature Σ) fails. -/
def Models.full_henkin_finite_base.independence_signature_r : Prop :=
  (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.Henkin.model (Fin 2)) (Classicism.Meta.Intensional.Henkin.isModel (Fin 2))).Admitted ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.Henkin.model (Fin 2)) (Classicism.Meta.Intensional.Henkin.isModel (Fin 2))).IsModel ∧ ¬ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.Henkin.model (Fin 2)) (Classicism.Meta.Intensional.Henkin.isModel (Fin 2))).HoldsAx (Classicism.Meta.AxiomSet.independence _)

/-- `full-henkin-finite-base-sigma-independent`: Extensionality holds. -/
def Models.full_henkin_finite_base_sigma_independent.extensionality_r : Prop :=
  (Classicism.Meta.Intensional.Henkin.model (Fin 2)).IsModel ∧ (Classicism.Meta.Intensional.Henkin.model (Fin 2)).HoldsAx Classicism.P.Extensionality.schemaIn

/-- `full-henkin-finite-base-sigma-independent`: Functional Choice holds. -/
def Models.full_henkin_finite_base_sigma_independent.functional_choice_r : Prop :=
  (Classicism.Meta.Intensional.Henkin.model (Fin 2)).IsModel ∧ (Classicism.Meta.Intensional.Henkin.model (Fin 2)).HoldsAx Classicism.P.FunctionalChoice.schemaIn

/-- `full-henkin-finite-base-sigma-independent`: Infinity Schema (type e) fails. -/
def Models.full_henkin_finite_base_sigma_independent.infinity_e : Prop :=
  (Classicism.Meta.Intensional.Henkin.model (Fin 2)).IsModel ∧ ¬ (Classicism.Meta.Intensional.Henkin.model (Fin 2)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- `full-henkin-finite-base-sigma-independent`: Transversal Choice holds. -/
def Models.full_henkin_finite_base_sigma_independent.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.Henkin.model (Fin 2)).IsModel ∧ (Classicism.Meta.Intensional.Henkin.model (Fin 2)).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `full-idempotent-monoid`: .3 holds. -/
def Models.full_idempotent_monoid.modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).HoldsAx Classicism.P.DotThree.schemaIn

/-- `full-idempotent-monoid`: □.3 holds. -/
def Models.full_idempotent_monoid.necessary_modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).HoldsAx Classicism.P.NecDotThree.schemaIn

/-- `full-idempotent-monoid`: McKinsey holds. -/
def Models.full_idempotent_monoid.mckinsey : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).HoldsAx Classicism.P.McKinsey.schemaIn

/-- `full-idempotent-monoid`: □McKinsey holds. -/
def Models.full_idempotent_monoid.necessary_mckinsey : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).HoldsAx Classicism.P.NecMcKinsey.schemaIn

/-- `full-idempotent-monoid`: .2 holds. -/
def Models.full_idempotent_monoid.modal_dot_two : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).HoldsAx Classicism.P.DotTwo.schemaIn

/-- `full-idempotent-monoid`: □.2 holds. -/
def Models.full_idempotent_monoid.necessary_modal_dot_two : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).HoldsAx Classicism.P.NecDotTwo.schemaIn

/-- `full-idempotent-monoid`: Possible Infinity (type t) fails. -/
def Models.full_idempotent_monoid.possible_infinity_t : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).HoldsAx Classicism.P.PossibleInfinityT.schemaIn

/-- `full-idempotent-monoid`: Infinity Schema (type t) fails. -/
def Models.full_idempotent_monoid.infinity_t : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `full-idempotent-monoid`: Axiom of Infinity (type t) fails. -/
def Models.full_idempotent_monoid.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `full-idempotent-monoid`: □Atomicity holds. -/
def Models.full_idempotent_monoid.necessary_atomicity_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).HoldsAx Classicism.P.NecAtomicity.schemaIn

/-- `full-idempotent-monoid`: □Rigid Comprehension holds. -/
def Models.full_idempotent_monoid.necessary_rigid_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).HoldsAx Classicism.P.NecRigidComprehension.schemaIn

/-- `full-idempotent-monoid`: □Intensional Choice holds. -/
def Models.full_idempotent_monoid.necessary_intensional_choice_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).HoldsAx Classicism.P.NecIntensionalChoice.schemaIn

/-- `full-idempotent-monoid`: Truths are ND-necessary holds. -/
def Models.full_idempotent_monoid.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `full-idempotent-monoid`: □Relational Choice holds. -/
def Models.full_idempotent_monoid.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `full-idempotent-monoid`: □Transversal Choice holds. -/
def Models.full_idempotent_monoid.necessary_transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).HoldsAx Classicism.P.NecTransversalChoice.schemaIn

/-- `full-idempotent-monoid`: No Pure Contingency holds. -/
def Models.full_idempotent_monoid.no_pure_contingency_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.noContingency)

/-- `full-idempotent-monoid`: Strong Atomicity (type t) fails. -/
def Models.full_idempotent_monoid.strong_atomicity_t : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).HoldsAx Classicism.P.StrongAtomicityT.schemaIn

/-- `full-idempotent-monoid`: Fregean Axiom fails. -/
def Models.full_idempotent_monoid.fregean_axiom : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).HoldsAx Classicism.P.FregeanAxiom.schemaIn

/-- `full-idempotent-monoid`: Infinity Schema (type e) fails. -/
def Models.full_idempotent_monoid.infinity_e : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- `full-idempotent-monoid`: Axiom of Infinity (type e) fails. -/
def Models.full_idempotent_monoid.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `full-idempotent-monoid`: Possible Infinity (type e) fails. -/
def Models.full_idempotent_monoid.possible_infinity_e : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).HoldsAx Classicism.P.PossibleInfinityE.schemaIn

/-- `full-idempotent-monoid`: Potential Infinity (type e) fails. -/
def Models.full_idempotent_monoid.potential_infinity_e : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).HoldsAx Classicism.P.PotentialInfinityE.schemaIn

/-- `full-idempotent-monoid`: Relational Choice holds. -/
def Models.full_idempotent_monoid.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `full-idempotent-monoid`: Rigid Power holds. -/
def Models.full_idempotent_monoid.rigid_power_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).HoldsAx Classicism.P.RigidPower.schemaIn

/-- `full-idempotent-monoid`: □Rigid Power holds. -/
def Models.full_idempotent_monoid.necessary_rigid_power_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).HoldsAx Classicism.P.NecRigidPower.schemaIn

/-- `full-idempotent-monoid`: Transversal Choice holds. -/
def Models.full_idempotent_monoid.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `full-idempotent-monoid`: ND (type t) fails. -/
def Models.full_idempotent_monoid.distinctness_necessary_t : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).HoldsAx Classicism.P.NecessityOfDistinctnessT.schemaIn

/-- `full-idempotent-monoid`: Independence (signature Σ) fails. -/
def Models.full_idempotent_monoid.independence_signature_r : Prop :=
  (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem)).Admitted ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem)).IsModel ∧ ¬ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem)).HoldsAx (Classicism.Meta.AxiomSet.independence _)

/-- `full-idempotent-monoid`: No Contingency (signature Σ) holds. -/
def Models.full_idempotent_monoid.no_contingency_signature_r : Prop :=
  (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem)).Admitted ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem)).IsModel ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem)).HoldsAx (Classicism.Meta.AxiomSet.noContingency _)

/-- `full-idempotent-monoid-sigma-true-atom`: .3 holds. -/
def Models.full_idempotent_monoid_sigma_true_atom.modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).HoldsAx Classicism.P.DotThree.schemaIn

/-- `full-idempotent-monoid-sigma-true-atom`: □.3 holds. -/
def Models.full_idempotent_monoid_sigma_true_atom.necessary_modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).HoldsAx Classicism.P.NecDotThree.schemaIn

/-- `full-idempotent-monoid-sigma-true-atom`: McKinsey holds. -/
def Models.full_idempotent_monoid_sigma_true_atom.mckinsey : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).HoldsAx Classicism.P.McKinsey.schemaIn

/-- `full-idempotent-monoid-sigma-true-atom`: □McKinsey holds. -/
def Models.full_idempotent_monoid_sigma_true_atom.necessary_mckinsey : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).HoldsAx Classicism.P.NecMcKinsey.schemaIn

/-- `full-idempotent-monoid-sigma-true-atom`: .2 holds. -/
def Models.full_idempotent_monoid_sigma_true_atom.modal_dot_two : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).HoldsAx Classicism.P.DotTwo.schemaIn

/-- `full-idempotent-monoid-sigma-true-atom`: □.2 holds. -/
def Models.full_idempotent_monoid_sigma_true_atom.necessary_modal_dot_two : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).HoldsAx Classicism.P.NecDotTwo.schemaIn

/-- `full-idempotent-monoid-sigma-true-atom`: Possible Infinity (type t) fails. -/
def Models.full_idempotent_monoid_sigma_true_atom.possible_infinity_t : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).HoldsAx Classicism.P.PossibleInfinityT.schemaIn

/-- `full-idempotent-monoid-sigma-true-atom`: Infinity Schema (type t) fails. -/
def Models.full_idempotent_monoid_sigma_true_atom.infinity_t : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `full-idempotent-monoid-sigma-true-atom`: Axiom of Infinity (type t) fails. -/
def Models.full_idempotent_monoid_sigma_true_atom.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `full-idempotent-monoid-sigma-true-atom`: □Atomicity holds. -/
def Models.full_idempotent_monoid_sigma_true_atom.necessary_atomicity_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).HoldsAx Classicism.P.NecAtomicity.schemaIn

/-- `full-idempotent-monoid-sigma-true-atom`: □Rigid Comprehension holds. -/
def Models.full_idempotent_monoid_sigma_true_atom.necessary_rigid_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).HoldsAx Classicism.P.NecRigidComprehension.schemaIn

/-- `full-idempotent-monoid-sigma-true-atom`: □Intensional Choice holds. -/
def Models.full_idempotent_monoid_sigma_true_atom.necessary_intensional_choice_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).HoldsAx Classicism.P.NecIntensionalChoice.schemaIn

/-- `full-idempotent-monoid-sigma-true-atom`: Truths are ND-necessary holds. -/
def Models.full_idempotent_monoid_sigma_true_atom.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `full-idempotent-monoid-sigma-true-atom`: □Relational Choice holds. -/
def Models.full_idempotent_monoid_sigma_true_atom.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `full-idempotent-monoid-sigma-true-atom`: □Transversal Choice holds. -/
def Models.full_idempotent_monoid_sigma_true_atom.necessary_transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).HoldsAx Classicism.P.NecTransversalChoice.schemaIn

/-- `full-idempotent-monoid-sigma-true-atom`: No Pure Contingency holds. -/
def Models.full_idempotent_monoid_sigma_true_atom.no_pure_contingency_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.noContingency)

/-- `full-idempotent-monoid-sigma-true-atom`: Strong Atomicity (type t) fails. -/
def Models.full_idempotent_monoid_sigma_true_atom.strong_atomicity_t : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).HoldsAx Classicism.P.StrongAtomicityT.schemaIn

/-- `full-idempotent-monoid-sigma-true-atom`: Fregean Axiom fails. -/
def Models.full_idempotent_monoid_sigma_true_atom.fregean_axiom : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).HoldsAx Classicism.P.FregeanAxiom.schemaIn

/-- `full-idempotent-monoid-sigma-true-atom`: Infinity Schema (type e) fails. -/
def Models.full_idempotent_monoid_sigma_true_atom.infinity_e : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- `full-idempotent-monoid-sigma-true-atom`: Axiom of Infinity (type e) fails. -/
def Models.full_idempotent_monoid_sigma_true_atom.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `full-idempotent-monoid-sigma-true-atom`: Possible Infinity (type e) fails. -/
def Models.full_idempotent_monoid_sigma_true_atom.possible_infinity_e : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).HoldsAx Classicism.P.PossibleInfinityE.schemaIn

/-- `full-idempotent-monoid-sigma-true-atom`: Potential Infinity (type e) fails. -/
def Models.full_idempotent_monoid_sigma_true_atom.potential_infinity_e : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).HoldsAx Classicism.P.PotentialInfinityE.schemaIn

/-- `full-idempotent-monoid-sigma-true-atom`: Relational Choice holds. -/
def Models.full_idempotent_monoid_sigma_true_atom.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `full-idempotent-monoid-sigma-true-atom`: Rigid Power holds. -/
def Models.full_idempotent_monoid_sigma_true_atom.rigid_power_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).HoldsAx Classicism.P.RigidPower.schemaIn

/-- `full-idempotent-monoid-sigma-true-atom`: □Rigid Power holds. -/
def Models.full_idempotent_monoid_sigma_true_atom.necessary_rigid_power_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).HoldsAx Classicism.P.NecRigidPower.schemaIn

/-- `full-idempotent-monoid-sigma-true-atom`: Transversal Choice holds. -/
def Models.full_idempotent_monoid_sigma_true_atom.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `full-idempotent-monoid-sigma-true-atom`: ND (type t) fails. -/
def Models.full_idempotent_monoid_sigma_true_atom.distinctness_necessary_t : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem).HoldsAx Classicism.P.NecessityOfDistinctnessT.schemaIn

/-- `full-involution-group`: Gallin Extensional Comprehension holds. -/
def Models.full_involution_group.gallin_extensional_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).HoldsAx Classicism.P.GallinExtensionalComprehension.schemaIn

/-- `full-involution-group`: Possible Infinity (type t) fails. -/
def Models.full_involution_group.possible_infinity_t : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).HoldsAx Classicism.P.PossibleInfinityT.schemaIn

/-- `full-involution-group`: Infinity Schema (type t) fails. -/
def Models.full_involution_group.infinity_t : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `full-involution-group`: Axiom of Infinity (type t) fails. -/
def Models.full_involution_group.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `full-involution-group`: □Atomicity holds. -/
def Models.full_involution_group.necessary_atomicity_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).HoldsAx Classicism.P.NecAtomicity.schemaIn

/-- `full-involution-group`: □BF holds. -/
def Models.full_involution_group.necessary_barcan_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).HoldsAx Classicism.P.NecBarcan.schemaIn

/-- `full-involution-group`: □Rigid Comprehension holds. -/
def Models.full_involution_group.necessary_rigid_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).HoldsAx Classicism.P.NecRigidComprehension.schemaIn

/-- `full-involution-group`: □Intensional Choice holds. -/
def Models.full_involution_group.necessary_intensional_choice_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).HoldsAx Classicism.P.NecIntensionalChoice.schemaIn

/-- `full-involution-group`: □ND holds. -/
def Models.full_involution_group.necessary_distinctness_necessary_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).HoldsAx Classicism.P.NecNecessityOfDistinctness.schemaIn

/-- `full-involution-group`: Truths are ND-necessary fails. -/
def Models.full_involution_group.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `full-involution-group`: □Relational Choice holds. -/
def Models.full_involution_group.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `full-involution-group`: □Transversal Choice holds. -/
def Models.full_involution_group.necessary_transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).HoldsAx Classicism.P.NecTransversalChoice.schemaIn

/-- `full-involution-group`: No Pure Contingency holds. -/
def Models.full_involution_group.no_pure_contingency_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.noContingency)

/-- `full-involution-group`: Fregean Axiom fails. -/
def Models.full_involution_group.fregean_axiom : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).HoldsAx Classicism.P.FregeanAxiom.schemaIn

/-- `full-involution-group`: Infinity Schema (type e) fails. -/
def Models.full_involution_group.infinity_e : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- `full-involution-group`: Axiom of Infinity (type e) fails. -/
def Models.full_involution_group.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `full-involution-group`: Possible Infinity (type e) fails. -/
def Models.full_involution_group.possible_infinity_e : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).HoldsAx Classicism.P.PossibleInfinityE.schemaIn

/-- `full-involution-group`: Potential Infinity (type e) fails. -/
def Models.full_involution_group.potential_infinity_e : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).HoldsAx Classicism.P.PotentialInfinityE.schemaIn

/-- `full-involution-group`: Relational Choice holds. -/
def Models.full_involution_group.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `full-involution-group`: Rigid Power holds. -/
def Models.full_involution_group.rigid_power_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).HoldsAx Classicism.P.RigidPower.schemaIn

/-- `full-involution-group`: □Rigid Power holds. -/
def Models.full_involution_group.necessary_rigid_power_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).HoldsAx Classicism.P.NecRigidPower.schemaIn

/-- `full-involution-group`: Transversal Choice holds. -/
def Models.full_involution_group.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `full-involution-group`: Independence (signature Σ) fails. -/
def Models.full_involution_group.independence_signature_r : Prop :=
  (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol)).Admitted ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol)).IsModel ∧ ¬ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol)).HoldsAx (Classicism.Meta.AxiomSet.independence _)

/-- `full-involution-group`: No Contingency (signature Σ) holds. -/
def Models.full_involution_group.no_contingency_signature_r : Prop :=
  (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol)).Admitted ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol)).IsModel ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol)).HoldsAx (Classicism.Meta.AxiomSet.noContingency _)

/-- `full-involution-group-sigma-true-atom`: Gallin Extensional Comprehension holds. -/
def Models.full_involution_group_sigma_true_atom.gallin_extensional_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).HoldsAx Classicism.P.GallinExtensionalComprehension.schemaIn

/-- `full-involution-group-sigma-true-atom`: Possible Infinity (type t) fails. -/
def Models.full_involution_group_sigma_true_atom.possible_infinity_t : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).HoldsAx Classicism.P.PossibleInfinityT.schemaIn

/-- `full-involution-group-sigma-true-atom`: Infinity Schema (type t) fails. -/
def Models.full_involution_group_sigma_true_atom.infinity_t : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `full-involution-group-sigma-true-atom`: Axiom of Infinity (type t) fails. -/
def Models.full_involution_group_sigma_true_atom.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `full-involution-group-sigma-true-atom`: □Atomicity holds. -/
def Models.full_involution_group_sigma_true_atom.necessary_atomicity_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).HoldsAx Classicism.P.NecAtomicity.schemaIn

/-- `full-involution-group-sigma-true-atom`: □BF holds. -/
def Models.full_involution_group_sigma_true_atom.necessary_barcan_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).HoldsAx Classicism.P.NecBarcan.schemaIn

/-- `full-involution-group-sigma-true-atom`: □Rigid Comprehension holds. -/
def Models.full_involution_group_sigma_true_atom.necessary_rigid_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).HoldsAx Classicism.P.NecRigidComprehension.schemaIn

/-- `full-involution-group-sigma-true-atom`: □Intensional Choice holds. -/
def Models.full_involution_group_sigma_true_atom.necessary_intensional_choice_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).HoldsAx Classicism.P.NecIntensionalChoice.schemaIn

/-- `full-involution-group-sigma-true-atom`: □ND holds. -/
def Models.full_involution_group_sigma_true_atom.necessary_distinctness_necessary_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).HoldsAx Classicism.P.NecNecessityOfDistinctness.schemaIn

/-- `full-involution-group-sigma-true-atom`: Truths are ND-necessary fails. -/
def Models.full_involution_group_sigma_true_atom.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `full-involution-group-sigma-true-atom`: □Relational Choice holds. -/
def Models.full_involution_group_sigma_true_atom.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `full-involution-group-sigma-true-atom`: □Transversal Choice holds. -/
def Models.full_involution_group_sigma_true_atom.necessary_transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).HoldsAx Classicism.P.NecTransversalChoice.schemaIn

/-- `full-involution-group-sigma-true-atom`: No Pure Contingency holds. -/
def Models.full_involution_group_sigma_true_atom.no_pure_contingency_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.noContingency)

/-- `full-involution-group-sigma-true-atom`: Fregean Axiom fails. -/
def Models.full_involution_group_sigma_true_atom.fregean_axiom : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).HoldsAx Classicism.P.FregeanAxiom.schemaIn

/-- `full-involution-group-sigma-true-atom`: Infinity Schema (type e) fails. -/
def Models.full_involution_group_sigma_true_atom.infinity_e : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- `full-involution-group-sigma-true-atom`: Axiom of Infinity (type e) fails. -/
def Models.full_involution_group_sigma_true_atom.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `full-involution-group-sigma-true-atom`: Possible Infinity (type e) fails. -/
def Models.full_involution_group_sigma_true_atom.possible_infinity_e : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).HoldsAx Classicism.P.PossibleInfinityE.schemaIn

/-- `full-involution-group-sigma-true-atom`: Potential Infinity (type e) fails. -/
def Models.full_involution_group_sigma_true_atom.potential_infinity_e : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).HoldsAx Classicism.P.PotentialInfinityE.schemaIn

/-- `full-involution-group-sigma-true-atom`: Relational Choice holds. -/
def Models.full_involution_group_sigma_true_atom.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `full-involution-group-sigma-true-atom`: Rigid Power holds. -/
def Models.full_involution_group_sigma_true_atom.rigid_power_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).HoldsAx Classicism.P.RigidPower.schemaIn

/-- `full-involution-group-sigma-true-atom`: □Rigid Power holds. -/
def Models.full_involution_group_sigma_true_atom.necessary_rigid_power_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).HoldsAx Classicism.P.NecRigidPower.schemaIn

/-- `full-involution-group-sigma-true-atom`: Transversal Choice holds. -/
def Models.full_involution_group_sigma_true_atom.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `full-involution-group-sigma-opposite-singletons`: Gallin Extensional Comprehension holds. -/
def Models.full_involution_group_sigma_opposite_singletons.gallin_extensional_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).HoldsAx Classicism.P.GallinExtensionalComprehension.schemaIn

/-- `full-involution-group-sigma-opposite-singletons`: Possible Infinity (type t) fails. -/
def Models.full_involution_group_sigma_opposite_singletons.possible_infinity_t : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).HoldsAx Classicism.P.PossibleInfinityT.schemaIn

/-- `full-involution-group-sigma-opposite-singletons`: Infinity Schema (type t) fails. -/
def Models.full_involution_group_sigma_opposite_singletons.infinity_t : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `full-involution-group-sigma-opposite-singletons`: Axiom of Infinity (type t) fails. -/
def Models.full_involution_group_sigma_opposite_singletons.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `full-involution-group-sigma-opposite-singletons`: □Atomicity holds. -/
def Models.full_involution_group_sigma_opposite_singletons.necessary_atomicity_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).HoldsAx Classicism.P.NecAtomicity.schemaIn

/-- `full-involution-group-sigma-opposite-singletons`: □BF holds. -/
def Models.full_involution_group_sigma_opposite_singletons.necessary_barcan_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).HoldsAx Classicism.P.NecBarcan.schemaIn

/-- `full-involution-group-sigma-opposite-singletons`: □Rigid Comprehension holds. -/
def Models.full_involution_group_sigma_opposite_singletons.necessary_rigid_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).HoldsAx Classicism.P.NecRigidComprehension.schemaIn

/-- `full-involution-group-sigma-opposite-singletons`: □Intensional Choice holds. -/
def Models.full_involution_group_sigma_opposite_singletons.necessary_intensional_choice_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).HoldsAx Classicism.P.NecIntensionalChoice.schemaIn

/-- `full-involution-group-sigma-opposite-singletons`: □ND holds. -/
def Models.full_involution_group_sigma_opposite_singletons.necessary_distinctness_necessary_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).HoldsAx Classicism.P.NecNecessityOfDistinctness.schemaIn

/-- `full-involution-group-sigma-opposite-singletons`: Truths are ND-necessary fails. -/
def Models.full_involution_group_sigma_opposite_singletons.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `full-involution-group-sigma-opposite-singletons`: □Relational Choice holds. -/
def Models.full_involution_group_sigma_opposite_singletons.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `full-involution-group-sigma-opposite-singletons`: □Transversal Choice holds. -/
def Models.full_involution_group_sigma_opposite_singletons.necessary_transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).HoldsAx Classicism.P.NecTransversalChoice.schemaIn

/-- `full-involution-group-sigma-opposite-singletons`: No Pure Contingency holds. -/
def Models.full_involution_group_sigma_opposite_singletons.no_pure_contingency_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.noContingency)

/-- `full-involution-group-sigma-opposite-singletons`: Fregean Axiom fails. -/
def Models.full_involution_group_sigma_opposite_singletons.fregean_axiom : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).HoldsAx Classicism.P.FregeanAxiom.schemaIn

/-- `full-involution-group-sigma-opposite-singletons`: Infinity Schema (type e) fails. -/
def Models.full_involution_group_sigma_opposite_singletons.infinity_e : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- `full-involution-group-sigma-opposite-singletons`: Axiom of Infinity (type e) fails. -/
def Models.full_involution_group_sigma_opposite_singletons.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `full-involution-group-sigma-opposite-singletons`: Possible Infinity (type e) fails. -/
def Models.full_involution_group_sigma_opposite_singletons.possible_infinity_e : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).HoldsAx Classicism.P.PossibleInfinityE.schemaIn

/-- `full-involution-group-sigma-opposite-singletons`: Potential Infinity (type e) fails. -/
def Models.full_involution_group_sigma_opposite_singletons.potential_infinity_e : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).HoldsAx Classicism.P.PotentialInfinityE.schemaIn

/-- `full-involution-group-sigma-opposite-singletons`: Relational Choice holds. -/
def Models.full_involution_group_sigma_opposite_singletons.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `full-involution-group-sigma-opposite-singletons`: Rigid Power holds. -/
def Models.full_involution_group_sigma_opposite_singletons.rigid_power_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).HoldsAx Classicism.P.RigidPower.schemaIn

/-- `full-involution-group-sigma-opposite-singletons`: □Rigid Power holds. -/
def Models.full_involution_group_sigma_opposite_singletons.necessary_rigid_power_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).HoldsAx Classicism.P.NecRigidPower.schemaIn

/-- `full-involution-group-sigma-opposite-singletons`: Transversal Choice holds. -/
def Models.full_involution_group_sigma_opposite_singletons.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `full-permutation-group-infinite-set`: Gallin Extensional Comprehension holds. -/
def Models.full_permutation_group_infinite_set.gallin_extensional_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).IsModel ∧ (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).HoldsAx Classicism.P.GallinExtensionalComprehension.schemaIn

/-- `full-permutation-group-infinite-set`: □Atomicity holds. -/
def Models.full_permutation_group_infinite_set.necessary_atomicity_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).IsModel ∧ (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).HoldsAx Classicism.P.NecAtomicity.schemaIn

/-- `full-permutation-group-infinite-set`: □BF holds. -/
def Models.full_permutation_group_infinite_set.necessary_barcan_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).IsModel ∧ (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).HoldsAx Classicism.P.NecBarcan.schemaIn

/-- `full-permutation-group-infinite-set`: □Rigid Comprehension holds. -/
def Models.full_permutation_group_infinite_set.necessary_rigid_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).IsModel ∧ (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).HoldsAx Classicism.P.NecRigidComprehension.schemaIn

/-- `full-permutation-group-infinite-set`: Axiom of Infinity (type t) holds. -/
def Models.full_permutation_group_infinite_set.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).IsModel ∧ (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `full-permutation-group-infinite-set`: Infinity Schema (type t) holds. -/
def Models.full_permutation_group_infinite_set.infinity_t : Prop :=
  (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).IsModel ∧ (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `full-permutation-group-infinite-set`: □Intensional Choice holds. -/
def Models.full_permutation_group_infinite_set.necessary_intensional_choice_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).IsModel ∧ (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).HoldsAx Classicism.P.NecIntensionalChoice.schemaIn

/-- `full-permutation-group-infinite-set`: □ND holds. -/
def Models.full_permutation_group_infinite_set.necessary_distinctness_necessary_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).IsModel ∧ (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).HoldsAx Classicism.P.NecNecessityOfDistinctness.schemaIn

/-- `full-permutation-group-infinite-set`: Truths are ND-necessary fails. -/
def Models.full_permutation_group_infinite_set.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `full-permutation-group-infinite-set`: □Axiom of Infinity (type t) holds. -/
def Models.full_permutation_group_infinite_set.necessary_axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).IsModel ∧ (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).HoldsAx Classicism.P.NecAxiomOfInfinityT.schemaIn

/-- `full-permutation-group-infinite-set`: □Relational Choice holds. -/
def Models.full_permutation_group_infinite_set.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).IsModel ∧ (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `full-permutation-group-infinite-set`: □Transversal Choice holds. -/
def Models.full_permutation_group_infinite_set.necessary_transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).IsModel ∧ (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).HoldsAx Classicism.P.NecTransversalChoice.schemaIn

/-- `full-permutation-group-infinite-set`: No Pure Contingency holds. -/
def Models.full_permutation_group_infinite_set.no_pure_contingency_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).IsModel ∧ (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.noContingency)

/-- `full-permutation-group-infinite-set`: Fregean Axiom fails. -/
def Models.full_permutation_group_infinite_set.fregean_axiom : Prop :=
  (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).HoldsAx Classicism.P.FregeanAxiom.schemaIn

/-- `full-permutation-group-infinite-set`: Infinity Schema (type e) fails. -/
def Models.full_permutation_group_infinite_set.infinity_e : Prop :=
  (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- `full-permutation-group-infinite-set`: Axiom of Infinity (type e) fails. -/
def Models.full_permutation_group_infinite_set.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `full-permutation-group-infinite-set`: Possible Infinity (type e) fails. -/
def Models.full_permutation_group_infinite_set.possible_infinity_e : Prop :=
  (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).HoldsAx Classicism.P.PossibleInfinityE.schemaIn

/-- `full-permutation-group-infinite-set`: Potential Infinity (type e) fails. -/
def Models.full_permutation_group_infinite_set.potential_infinity_e : Prop :=
  (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).HoldsAx Classicism.P.PotentialInfinityE.schemaIn

/-- `full-permutation-group-infinite-set`: Relational Choice holds. -/
def Models.full_permutation_group_infinite_set.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).IsModel ∧ (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `full-permutation-group-infinite-set`: Rigid Power holds. -/
def Models.full_permutation_group_infinite_set.rigid_power_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).IsModel ∧ (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).HoldsAx Classicism.P.RigidPower.schemaIn

/-- `full-permutation-group-infinite-set`: □Rigid Power holds. -/
def Models.full_permutation_group_infinite_set.necessary_rigid_power_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).IsModel ∧ (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).HoldsAx Classicism.P.NecRigidPower.schemaIn

/-- `full-permutation-group-infinite-set`: Transversal Choice holds. -/
def Models.full_permutation_group_infinite_set.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).IsModel ∧ (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `full-permutation-group-infinite-set`: Independence (signature Σ) fails. -/
def Models.full_permutation_group_infinite_set.independence_signature_r : Prop :=
  (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ))).Admitted ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ))).IsModel ∧ ¬ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ))).HoldsAx (Classicism.Meta.AxiomSet.independence _)

/-- `full-permutation-group-infinite-set`: No Contingency (signature Σ) holds. -/
def Models.full_permutation_group_infinite_set.no_contingency_signature_r : Prop :=
  (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ))).Admitted ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ))).IsModel ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ))).HoldsAx (Classicism.Meta.AxiomSet.noContingency _)

/-- `full-permutation-group-infinite-set-sigma-true-atom`: Gallin Extensional Comprehension holds. -/
def Models.full_permutation_group_infinite_set_sigma_true_atom.gallin_extensional_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).IsModel ∧ (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).HoldsAx Classicism.P.GallinExtensionalComprehension.schemaIn

/-- `full-permutation-group-infinite-set-sigma-true-atom`: □Atomicity holds. -/
def Models.full_permutation_group_infinite_set_sigma_true_atom.necessary_atomicity_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).IsModel ∧ (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).HoldsAx Classicism.P.NecAtomicity.schemaIn

/-- `full-permutation-group-infinite-set-sigma-true-atom`: □BF holds. -/
def Models.full_permutation_group_infinite_set_sigma_true_atom.necessary_barcan_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).IsModel ∧ (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).HoldsAx Classicism.P.NecBarcan.schemaIn

/-- `full-permutation-group-infinite-set-sigma-true-atom`: □Rigid Comprehension holds. -/
def Models.full_permutation_group_infinite_set_sigma_true_atom.necessary_rigid_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).IsModel ∧ (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).HoldsAx Classicism.P.NecRigidComprehension.schemaIn

/-- `full-permutation-group-infinite-set-sigma-true-atom`: Axiom of Infinity (type t) holds. -/
def Models.full_permutation_group_infinite_set_sigma_true_atom.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).IsModel ∧ (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `full-permutation-group-infinite-set-sigma-true-atom`: Infinity Schema (type t) holds. -/
def Models.full_permutation_group_infinite_set_sigma_true_atom.infinity_t : Prop :=
  (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).IsModel ∧ (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `full-permutation-group-infinite-set-sigma-true-atom`: □Intensional Choice holds. -/
def Models.full_permutation_group_infinite_set_sigma_true_atom.necessary_intensional_choice_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).IsModel ∧ (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).HoldsAx Classicism.P.NecIntensionalChoice.schemaIn

/-- `full-permutation-group-infinite-set-sigma-true-atom`: □ND holds. -/
def Models.full_permutation_group_infinite_set_sigma_true_atom.necessary_distinctness_necessary_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).IsModel ∧ (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).HoldsAx Classicism.P.NecNecessityOfDistinctness.schemaIn

/-- `full-permutation-group-infinite-set-sigma-true-atom`: Truths are ND-necessary fails. -/
def Models.full_permutation_group_infinite_set_sigma_true_atom.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `full-permutation-group-infinite-set-sigma-true-atom`: □Axiom of Infinity (type t) holds. -/
def Models.full_permutation_group_infinite_set_sigma_true_atom.necessary_axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).IsModel ∧ (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).HoldsAx Classicism.P.NecAxiomOfInfinityT.schemaIn

/-- `full-permutation-group-infinite-set-sigma-true-atom`: □Relational Choice holds. -/
def Models.full_permutation_group_infinite_set_sigma_true_atom.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).IsModel ∧ (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `full-permutation-group-infinite-set-sigma-true-atom`: □Transversal Choice holds. -/
def Models.full_permutation_group_infinite_set_sigma_true_atom.necessary_transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).IsModel ∧ (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).HoldsAx Classicism.P.NecTransversalChoice.schemaIn

/-- `full-permutation-group-infinite-set-sigma-true-atom`: No Pure Contingency holds. -/
def Models.full_permutation_group_infinite_set_sigma_true_atom.no_pure_contingency_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).IsModel ∧ (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.noContingency)

/-- `full-permutation-group-infinite-set-sigma-true-atom`: Fregean Axiom fails. -/
def Models.full_permutation_group_infinite_set_sigma_true_atom.fregean_axiom : Prop :=
  (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).HoldsAx Classicism.P.FregeanAxiom.schemaIn

/-- `full-permutation-group-infinite-set-sigma-true-atom`: Infinity Schema (type e) fails. -/
def Models.full_permutation_group_infinite_set_sigma_true_atom.infinity_e : Prop :=
  (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- `full-permutation-group-infinite-set-sigma-true-atom`: Axiom of Infinity (type e) fails. -/
def Models.full_permutation_group_infinite_set_sigma_true_atom.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `full-permutation-group-infinite-set-sigma-true-atom`: Possible Infinity (type e) fails. -/
def Models.full_permutation_group_infinite_set_sigma_true_atom.possible_infinity_e : Prop :=
  (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).HoldsAx Classicism.P.PossibleInfinityE.schemaIn

/-- `full-permutation-group-infinite-set-sigma-true-atom`: Potential Infinity (type e) fails. -/
def Models.full_permutation_group_infinite_set_sigma_true_atom.potential_infinity_e : Prop :=
  (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).HoldsAx Classicism.P.PotentialInfinityE.schemaIn

/-- `full-permutation-group-infinite-set-sigma-true-atom`: Relational Choice holds. -/
def Models.full_permutation_group_infinite_set_sigma_true_atom.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).IsModel ∧ (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `full-permutation-group-infinite-set-sigma-true-atom`: Rigid Power holds. -/
def Models.full_permutation_group_infinite_set_sigma_true_atom.rigid_power_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).IsModel ∧ (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).HoldsAx Classicism.P.RigidPower.schemaIn

/-- `full-permutation-group-infinite-set-sigma-true-atom`: □Rigid Power holds. -/
def Models.full_permutation_group_infinite_set_sigma_true_atom.necessary_rigid_power_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).IsModel ∧ (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).HoldsAx Classicism.P.NecRigidPower.schemaIn

/-- `full-permutation-group-infinite-set-sigma-true-atom`: Transversal Choice holds. -/
def Models.full_permutation_group_infinite_set_sigma_true_atom.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).IsModel ∧ (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `full-permutation-group-infinite-set-sigma-independent-pair`: Gallin Extensional Comprehension holds. -/
def Models.full_permutation_group_infinite_set_sigma_independent_pair.gallin_extensional_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).IsModel ∧ (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).HoldsAx Classicism.P.GallinExtensionalComprehension.schemaIn

/-- `full-permutation-group-infinite-set-sigma-independent-pair`: □Atomicity holds. -/
def Models.full_permutation_group_infinite_set_sigma_independent_pair.necessary_atomicity_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).IsModel ∧ (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).HoldsAx Classicism.P.NecAtomicity.schemaIn

/-- `full-permutation-group-infinite-set-sigma-independent-pair`: □BF holds. -/
def Models.full_permutation_group_infinite_set_sigma_independent_pair.necessary_barcan_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).IsModel ∧ (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).HoldsAx Classicism.P.NecBarcan.schemaIn

/-- `full-permutation-group-infinite-set-sigma-independent-pair`: □Rigid Comprehension holds. -/
def Models.full_permutation_group_infinite_set_sigma_independent_pair.necessary_rigid_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).IsModel ∧ (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).HoldsAx Classicism.P.NecRigidComprehension.schemaIn

/-- `full-permutation-group-infinite-set-sigma-independent-pair`: Axiom of Infinity (type t) holds. -/
def Models.full_permutation_group_infinite_set_sigma_independent_pair.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).IsModel ∧ (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `full-permutation-group-infinite-set-sigma-independent-pair`: Infinity Schema (type t) holds. -/
def Models.full_permutation_group_infinite_set_sigma_independent_pair.infinity_t : Prop :=
  (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).IsModel ∧ (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `full-permutation-group-infinite-set-sigma-independent-pair`: □Intensional Choice holds. -/
def Models.full_permutation_group_infinite_set_sigma_independent_pair.necessary_intensional_choice_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).IsModel ∧ (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).HoldsAx Classicism.P.NecIntensionalChoice.schemaIn

/-- `full-permutation-group-infinite-set-sigma-independent-pair`: □ND holds. -/
def Models.full_permutation_group_infinite_set_sigma_independent_pair.necessary_distinctness_necessary_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).IsModel ∧ (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).HoldsAx Classicism.P.NecNecessityOfDistinctness.schemaIn

/-- `full-permutation-group-infinite-set-sigma-independent-pair`: Truths are ND-necessary fails. -/
def Models.full_permutation_group_infinite_set_sigma_independent_pair.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `full-permutation-group-infinite-set-sigma-independent-pair`: □Axiom of Infinity (type t) holds. -/
def Models.full_permutation_group_infinite_set_sigma_independent_pair.necessary_axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).IsModel ∧ (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).HoldsAx Classicism.P.NecAxiomOfInfinityT.schemaIn

/-- `full-permutation-group-infinite-set-sigma-independent-pair`: □Relational Choice holds. -/
def Models.full_permutation_group_infinite_set_sigma_independent_pair.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).IsModel ∧ (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `full-permutation-group-infinite-set-sigma-independent-pair`: □Transversal Choice holds. -/
def Models.full_permutation_group_infinite_set_sigma_independent_pair.necessary_transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).IsModel ∧ (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).HoldsAx Classicism.P.NecTransversalChoice.schemaIn

/-- `full-permutation-group-infinite-set-sigma-independent-pair`: No Pure Contingency holds. -/
def Models.full_permutation_group_infinite_set_sigma_independent_pair.no_pure_contingency_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).IsModel ∧ (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.noContingency)

/-- `full-permutation-group-infinite-set-sigma-independent-pair`: Fregean Axiom fails. -/
def Models.full_permutation_group_infinite_set_sigma_independent_pair.fregean_axiom : Prop :=
  (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).HoldsAx Classicism.P.FregeanAxiom.schemaIn

/-- `full-permutation-group-infinite-set-sigma-independent-pair`: Infinity Schema (type e) fails. -/
def Models.full_permutation_group_infinite_set_sigma_independent_pair.infinity_e : Prop :=
  (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- `full-permutation-group-infinite-set-sigma-independent-pair`: Axiom of Infinity (type e) fails. -/
def Models.full_permutation_group_infinite_set_sigma_independent_pair.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `full-permutation-group-infinite-set-sigma-independent-pair`: Possible Infinity (type e) fails. -/
def Models.full_permutation_group_infinite_set_sigma_independent_pair.possible_infinity_e : Prop :=
  (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).HoldsAx Classicism.P.PossibleInfinityE.schemaIn

/-- `full-permutation-group-infinite-set-sigma-independent-pair`: Potential Infinity (type e) fails. -/
def Models.full_permutation_group_infinite_set_sigma_independent_pair.potential_infinity_e : Prop :=
  (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).HoldsAx Classicism.P.PotentialInfinityE.schemaIn

/-- `full-permutation-group-infinite-set-sigma-independent-pair`: Relational Choice holds. -/
def Models.full_permutation_group_infinite_set_sigma_independent_pair.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).IsModel ∧ (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `full-permutation-group-infinite-set-sigma-independent-pair`: Rigid Power holds. -/
def Models.full_permutation_group_infinite_set_sigma_independent_pair.rigid_power_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).IsModel ∧ (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).HoldsAx Classicism.P.RigidPower.schemaIn

/-- `full-permutation-group-infinite-set-sigma-independent-pair`: □Rigid Power holds. -/
def Models.full_permutation_group_infinite_set_sigma_independent_pair.necessary_rigid_power_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).IsModel ∧ (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).HoldsAx Classicism.P.NecRigidPower.schemaIn

/-- `full-permutation-group-infinite-set-sigma-independent-pair`: Transversal Choice holds. -/
def Models.full_permutation_group_infinite_set_sigma_independent_pair.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).IsModel ∧ (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `full-surjection-monoid`: □Atomicity holds. -/
def Models.full_surjection_monoid.necessary_atomicity_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).HoldsAx Classicism.P.NecAtomicity.schemaIn

/-- `full-surjection-monoid`: □BF holds. -/
def Models.full_surjection_monoid.necessary_barcan_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).HoldsAx Classicism.P.NecBarcan.schemaIn

/-- `full-surjection-monoid`: □Rigid Comprehension holds. -/
def Models.full_surjection_monoid.necessary_rigid_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).HoldsAx Classicism.P.NecRigidComprehension.schemaIn

/-- `full-surjection-monoid`: Axiom of Infinity (type t) holds. -/
def Models.full_surjection_monoid.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `full-surjection-monoid`: Infinity Schema (type t) holds. -/
def Models.full_surjection_monoid.infinity_t : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `full-surjection-monoid`: □Intensional Choice holds. -/
def Models.full_surjection_monoid.necessary_intensional_choice_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).HoldsAx Classicism.P.NecIntensionalChoice.schemaIn

/-- `full-surjection-monoid`: Truths are ND-necessary fails. -/
def Models.full_surjection_monoid.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `full-surjection-monoid`: □Axiom of Infinity (type t) holds. -/
def Models.full_surjection_monoid.necessary_axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).HoldsAx Classicism.P.NecAxiomOfInfinityT.schemaIn

/-- `full-surjection-monoid`: □Relational Choice holds. -/
def Models.full_surjection_monoid.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `full-surjection-monoid`: □Transversal Choice holds. -/
def Models.full_surjection_monoid.necessary_transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).HoldsAx Classicism.P.NecTransversalChoice.schemaIn

/-- `full-surjection-monoid`: No Pure Contingency holds. -/
def Models.full_surjection_monoid.no_pure_contingency_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.noContingency)

/-- `full-surjection-monoid`: Fregean Axiom fails. -/
def Models.full_surjection_monoid.fregean_axiom : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).HoldsAx Classicism.P.FregeanAxiom.schemaIn

/-- `full-surjection-monoid`: Infinity Schema (type e) fails. -/
def Models.full_surjection_monoid.infinity_e : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- `full-surjection-monoid`: Axiom of Infinity (type e) fails. -/
def Models.full_surjection_monoid.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `full-surjection-monoid`: Possible Infinity (type e) fails. -/
def Models.full_surjection_monoid.possible_infinity_e : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).HoldsAx Classicism.P.PossibleInfinityE.schemaIn

/-- `full-surjection-monoid`: Potential Infinity (type e) fails. -/
def Models.full_surjection_monoid.potential_infinity_e : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).HoldsAx Classicism.P.PotentialInfinityE.schemaIn

/-- `full-surjection-monoid`: Relational Choice holds. -/
def Models.full_surjection_monoid.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `full-surjection-monoid`: Rigid Power holds. -/
def Models.full_surjection_monoid.rigid_power_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).HoldsAx Classicism.P.RigidPower.schemaIn

/-- `full-surjection-monoid`: □Rigid Power holds. -/
def Models.full_surjection_monoid.necessary_rigid_power_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).HoldsAx Classicism.P.NecRigidPower.schemaIn

/-- `full-surjection-monoid`: Transversal Choice holds. -/
def Models.full_surjection_monoid.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `full-surjection-monoid`: .2 fails. -/
def Models.full_surjection_monoid.modal_dot_two : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).HoldsAx Classicism.P.DotTwo.schemaIn

/-- `full-surjection-monoid`: ND (type t) fails. -/
def Models.full_surjection_monoid.distinctness_necessary_t : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).HoldsAx Classicism.P.NecessityOfDistinctnessT.schemaIn

/-- `full-surjection-monoid`: Independence (signature Σ) fails. -/
def Models.full_surjection_monoid.independence_signature_r : Prop :=
  (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj)).Admitted ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj)).IsModel ∧ ¬ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj)).HoldsAx (Classicism.Meta.AxiomSet.independence _)

/-- `full-surjection-monoid`: No Contingency (signature Σ) holds. -/
def Models.full_surjection_monoid.no_contingency_signature_r : Prop :=
  (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj)).Admitted ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj)).IsModel ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj)).HoldsAx (Classicism.Meta.AxiomSet.noContingency _)

/-- `full-surjection-monoid-sigma-true-atom`: □Atomicity holds. -/
def Models.full_surjection_monoid_sigma_true_atom.necessary_atomicity_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).HoldsAx Classicism.P.NecAtomicity.schemaIn

/-- `full-surjection-monoid-sigma-true-atom`: □BF holds. -/
def Models.full_surjection_monoid_sigma_true_atom.necessary_barcan_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).HoldsAx Classicism.P.NecBarcan.schemaIn

/-- `full-surjection-monoid-sigma-true-atom`: □Rigid Comprehension holds. -/
def Models.full_surjection_monoid_sigma_true_atom.necessary_rigid_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).HoldsAx Classicism.P.NecRigidComprehension.schemaIn

/-- `full-surjection-monoid-sigma-true-atom`: Axiom of Infinity (type t) holds. -/
def Models.full_surjection_monoid_sigma_true_atom.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `full-surjection-monoid-sigma-true-atom`: Infinity Schema (type t) holds. -/
def Models.full_surjection_monoid_sigma_true_atom.infinity_t : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `full-surjection-monoid-sigma-true-atom`: □Intensional Choice holds. -/
def Models.full_surjection_monoid_sigma_true_atom.necessary_intensional_choice_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).HoldsAx Classicism.P.NecIntensionalChoice.schemaIn

/-- `full-surjection-monoid-sigma-true-atom`: Truths are ND-necessary fails. -/
def Models.full_surjection_monoid_sigma_true_atom.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `full-surjection-monoid-sigma-true-atom`: □Axiom of Infinity (type t) holds. -/
def Models.full_surjection_monoid_sigma_true_atom.necessary_axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).HoldsAx Classicism.P.NecAxiomOfInfinityT.schemaIn

/-- `full-surjection-monoid-sigma-true-atom`: □Relational Choice holds. -/
def Models.full_surjection_monoid_sigma_true_atom.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `full-surjection-monoid-sigma-true-atom`: □Transversal Choice holds. -/
def Models.full_surjection_monoid_sigma_true_atom.necessary_transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).HoldsAx Classicism.P.NecTransversalChoice.schemaIn

/-- `full-surjection-monoid-sigma-true-atom`: No Pure Contingency holds. -/
def Models.full_surjection_monoid_sigma_true_atom.no_pure_contingency_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.noContingency)

/-- `full-surjection-monoid-sigma-true-atom`: Fregean Axiom fails. -/
def Models.full_surjection_monoid_sigma_true_atom.fregean_axiom : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).HoldsAx Classicism.P.FregeanAxiom.schemaIn

/-- `full-surjection-monoid-sigma-true-atom`: Infinity Schema (type e) fails. -/
def Models.full_surjection_monoid_sigma_true_atom.infinity_e : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- `full-surjection-monoid-sigma-true-atom`: Axiom of Infinity (type e) fails. -/
def Models.full_surjection_monoid_sigma_true_atom.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `full-surjection-monoid-sigma-true-atom`: Possible Infinity (type e) fails. -/
def Models.full_surjection_monoid_sigma_true_atom.possible_infinity_e : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).HoldsAx Classicism.P.PossibleInfinityE.schemaIn

/-- `full-surjection-monoid-sigma-true-atom`: Potential Infinity (type e) fails. -/
def Models.full_surjection_monoid_sigma_true_atom.potential_infinity_e : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).HoldsAx Classicism.P.PotentialInfinityE.schemaIn

/-- `full-surjection-monoid-sigma-true-atom`: Relational Choice holds. -/
def Models.full_surjection_monoid_sigma_true_atom.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `full-surjection-monoid-sigma-true-atom`: Rigid Power holds. -/
def Models.full_surjection_monoid_sigma_true_atom.rigid_power_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).HoldsAx Classicism.P.RigidPower.schemaIn

/-- `full-surjection-monoid-sigma-true-atom`: □Rigid Power holds. -/
def Models.full_surjection_monoid_sigma_true_atom.necessary_rigid_power_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).HoldsAx Classicism.P.NecRigidPower.schemaIn

/-- `full-surjection-monoid-sigma-true-atom`: Transversal Choice holds. -/
def Models.full_surjection_monoid_sigma_true_atom.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `full-surjection-monoid-sigma-true-atom`: .2 fails. -/
def Models.full_surjection_monoid_sigma_true_atom.modal_dot_two : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).HoldsAx Classicism.P.DotTwo.schemaIn

/-- `full-surjection-monoid-sigma-true-atom`: ND (type t) fails. -/
def Models.full_surjection_monoid_sigma_true_atom.distinctness_necessary_t : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).HoldsAx Classicism.P.NecessityOfDistinctnessT.schemaIn

/-- `full-surjection-monoid-sigma-independent-pair`: □Atomicity holds. -/
def Models.full_surjection_monoid_sigma_independent_pair.necessary_atomicity_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).HoldsAx Classicism.P.NecAtomicity.schemaIn

/-- `full-surjection-monoid-sigma-independent-pair`: □BF holds. -/
def Models.full_surjection_monoid_sigma_independent_pair.necessary_barcan_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).HoldsAx Classicism.P.NecBarcan.schemaIn

/-- `full-surjection-monoid-sigma-independent-pair`: □Rigid Comprehension holds. -/
def Models.full_surjection_monoid_sigma_independent_pair.necessary_rigid_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).HoldsAx Classicism.P.NecRigidComprehension.schemaIn

/-- `full-surjection-monoid-sigma-independent-pair`: Axiom of Infinity (type t) holds. -/
def Models.full_surjection_monoid_sigma_independent_pair.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `full-surjection-monoid-sigma-independent-pair`: Infinity Schema (type t) holds. -/
def Models.full_surjection_monoid_sigma_independent_pair.infinity_t : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `full-surjection-monoid-sigma-independent-pair`: □Intensional Choice holds. -/
def Models.full_surjection_monoid_sigma_independent_pair.necessary_intensional_choice_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).HoldsAx Classicism.P.NecIntensionalChoice.schemaIn

/-- `full-surjection-monoid-sigma-independent-pair`: Truths are ND-necessary fails. -/
def Models.full_surjection_monoid_sigma_independent_pair.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `full-surjection-monoid-sigma-independent-pair`: □Axiom of Infinity (type t) holds. -/
def Models.full_surjection_monoid_sigma_independent_pair.necessary_axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).HoldsAx Classicism.P.NecAxiomOfInfinityT.schemaIn

/-- `full-surjection-monoid-sigma-independent-pair`: □Relational Choice holds. -/
def Models.full_surjection_monoid_sigma_independent_pair.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `full-surjection-monoid-sigma-independent-pair`: □Transversal Choice holds. -/
def Models.full_surjection_monoid_sigma_independent_pair.necessary_transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).HoldsAx Classicism.P.NecTransversalChoice.schemaIn

/-- `full-surjection-monoid-sigma-independent-pair`: No Pure Contingency holds. -/
def Models.full_surjection_monoid_sigma_independent_pair.no_pure_contingency_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.noContingency)

/-- `full-surjection-monoid-sigma-independent-pair`: Fregean Axiom fails. -/
def Models.full_surjection_monoid_sigma_independent_pair.fregean_axiom : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).HoldsAx Classicism.P.FregeanAxiom.schemaIn

/-- `full-surjection-monoid-sigma-independent-pair`: Infinity Schema (type e) fails. -/
def Models.full_surjection_monoid_sigma_independent_pair.infinity_e : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- `full-surjection-monoid-sigma-independent-pair`: Axiom of Infinity (type e) fails. -/
def Models.full_surjection_monoid_sigma_independent_pair.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `full-surjection-monoid-sigma-independent-pair`: Possible Infinity (type e) fails. -/
def Models.full_surjection_monoid_sigma_independent_pair.possible_infinity_e : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).HoldsAx Classicism.P.PossibleInfinityE.schemaIn

/-- `full-surjection-monoid-sigma-independent-pair`: Potential Infinity (type e) fails. -/
def Models.full_surjection_monoid_sigma_independent_pair.potential_infinity_e : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).HoldsAx Classicism.P.PotentialInfinityE.schemaIn

/-- `full-surjection-monoid-sigma-independent-pair`: Relational Choice holds. -/
def Models.full_surjection_monoid_sigma_independent_pair.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `full-surjection-monoid-sigma-independent-pair`: Rigid Power holds. -/
def Models.full_surjection_monoid_sigma_independent_pair.rigid_power_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).HoldsAx Classicism.P.RigidPower.schemaIn

/-- `full-surjection-monoid-sigma-independent-pair`: □Rigid Power holds. -/
def Models.full_surjection_monoid_sigma_independent_pair.necessary_rigid_power_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).HoldsAx Classicism.P.NecRigidPower.schemaIn

/-- `full-surjection-monoid-sigma-independent-pair`: Transversal Choice holds. -/
def Models.full_surjection_monoid_sigma_independent_pair.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `full-surjection-monoid-sigma-independent-pair`: .2 fails. -/
def Models.full_surjection_monoid_sigma_independent_pair.modal_dot_two : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).HoldsAx Classicism.P.DotTwo.schemaIn

/-- `full-surjection-monoid-sigma-independent-pair`: ND (type t) fails. -/
def Models.full_surjection_monoid_sigma_independent_pair.distinctness_necessary_t : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj).HoldsAx Classicism.P.NecessityOfDistinctnessT.schemaIn

/-- `full-two-object-chain`: .3 holds. -/
def Models.full_two_object_chain.modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.chain).IsModel ∧ (Classicism.Meta.Intensional.FullActionModels.chain).HoldsAx Classicism.P.DotThree.schemaIn

/-- `full-two-object-chain`: □.3 holds. -/
def Models.full_two_object_chain.necessary_modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.chain).IsModel ∧ (Classicism.Meta.Intensional.FullActionModels.chain).HoldsAx Classicism.P.NecDotThree.schemaIn

/-- `full-two-object-chain`: McKinsey holds. -/
def Models.full_two_object_chain.mckinsey : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.chain).IsModel ∧ (Classicism.Meta.Intensional.FullActionModels.chain).HoldsAx Classicism.P.McKinsey.schemaIn

/-- `full-two-object-chain`: □McKinsey holds. -/
def Models.full_two_object_chain.necessary_mckinsey : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.chain).IsModel ∧ (Classicism.Meta.Intensional.FullActionModels.chain).HoldsAx Classicism.P.NecMcKinsey.schemaIn

/-- `full-two-object-chain`: .2 holds. -/
def Models.full_two_object_chain.modal_dot_two : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.chain).IsModel ∧ (Classicism.Meta.Intensional.FullActionModels.chain).HoldsAx Classicism.P.DotTwo.schemaIn

/-- `full-two-object-chain`: □.2 holds. -/
def Models.full_two_object_chain.necessary_modal_dot_two : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.chain).IsModel ∧ (Classicism.Meta.Intensional.FullActionModels.chain).HoldsAx Classicism.P.NecDotTwo.schemaIn

/-- `full-two-object-chain`: B for pure sentences fails. -/
def Models.full_two_object_chain.pure_b_r : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.chain).IsModel ∧ ¬ (Classicism.Meta.Intensional.FullActionModels.chain).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.signatureB)

/-- `full-two-object-chain`: Possible Infinity (type t) fails. -/
def Models.full_two_object_chain.possible_infinity_t : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.chain).IsModel ∧ ¬ (Classicism.Meta.Intensional.FullActionModels.chain).HoldsAx Classicism.P.PossibleInfinityT.schemaIn

/-- `full-two-object-chain`: Infinity Schema (type t) fails. -/
def Models.full_two_object_chain.infinity_t : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.chain).IsModel ∧ ¬ (Classicism.Meta.Intensional.FullActionModels.chain).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `full-two-object-chain`: Axiom of Infinity (type t) fails. -/
def Models.full_two_object_chain.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.chain).IsModel ∧ ¬ (Classicism.Meta.Intensional.FullActionModels.chain).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `full-two-object-chain`: □Atomicity holds. -/
def Models.full_two_object_chain.necessary_atomicity_r : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.chain).IsModel ∧ (Classicism.Meta.Intensional.FullActionModels.chain).HoldsAx Classicism.P.NecAtomicity.schemaIn

/-- `full-two-object-chain`: □BF holds. -/
def Models.full_two_object_chain.necessary_barcan_r : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.chain).IsModel ∧ (Classicism.Meta.Intensional.FullActionModels.chain).HoldsAx Classicism.P.NecBarcan.schemaIn

/-- `full-two-object-chain`: □Rigid Comprehension holds. -/
def Models.full_two_object_chain.necessary_rigid_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.chain).IsModel ∧ (Classicism.Meta.Intensional.FullActionModels.chain).HoldsAx Classicism.P.NecRigidComprehension.schemaIn

/-- `full-two-object-chain`: □Intensional Choice holds. -/
def Models.full_two_object_chain.necessary_intensional_choice_r : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.chain).IsModel ∧ (Classicism.Meta.Intensional.FullActionModels.chain).HoldsAx Classicism.P.NecIntensionalChoice.schemaIn

/-- `full-two-object-chain`: Truths are ND-necessary holds. -/
def Models.full_two_object_chain.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.chain).IsModel ∧ (Classicism.Meta.Intensional.FullActionModels.chain).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `full-two-object-chain`: □Relational Choice holds. -/
def Models.full_two_object_chain.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.chain).IsModel ∧ (Classicism.Meta.Intensional.FullActionModels.chain).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `full-two-object-chain`: □Transversal Choice holds. -/
def Models.full_two_object_chain.necessary_transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.chain).IsModel ∧ (Classicism.Meta.Intensional.FullActionModels.chain).HoldsAx Classicism.P.NecTransversalChoice.schemaIn

/-- `full-two-object-chain`: Fregean Axiom fails. -/
def Models.full_two_object_chain.fregean_axiom : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.chain).IsModel ∧ ¬ (Classicism.Meta.Intensional.FullActionModels.chain).HoldsAx Classicism.P.FregeanAxiom.schemaIn

/-- `full-two-object-chain`: Infinity Schema (type e) fails. -/
def Models.full_two_object_chain.infinity_e : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.chain).IsModel ∧ ¬ (Classicism.Meta.Intensional.FullActionModels.chain).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- `full-two-object-chain`: Axiom of Infinity (type e) fails. -/
def Models.full_two_object_chain.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.chain).IsModel ∧ ¬ (Classicism.Meta.Intensional.FullActionModels.chain).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `full-two-object-chain`: Possible Infinity (type e) fails. -/
def Models.full_two_object_chain.possible_infinity_e : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.chain).IsModel ∧ ¬ (Classicism.Meta.Intensional.FullActionModels.chain).HoldsAx Classicism.P.PossibleInfinityE.schemaIn

/-- `full-two-object-chain`: Potential Infinity (type e) fails. -/
def Models.full_two_object_chain.potential_infinity_e : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.chain).IsModel ∧ ¬ (Classicism.Meta.Intensional.FullActionModels.chain).HoldsAx Classicism.P.PotentialInfinityE.schemaIn

/-- `full-two-object-chain`: Relational Choice holds. -/
def Models.full_two_object_chain.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.chain).IsModel ∧ (Classicism.Meta.Intensional.FullActionModels.chain).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `full-two-object-chain`: Rigid Power holds. -/
def Models.full_two_object_chain.rigid_power_r : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.chain).IsModel ∧ (Classicism.Meta.Intensional.FullActionModels.chain).HoldsAx Classicism.P.RigidPower.schemaIn

/-- `full-two-object-chain`: □Rigid Power holds. -/
def Models.full_two_object_chain.necessary_rigid_power_r : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.chain).IsModel ∧ (Classicism.Meta.Intensional.FullActionModels.chain).HoldsAx Classicism.P.NecRigidPower.schemaIn

/-- `full-two-object-chain`: Transversal Choice holds. -/
def Models.full_two_object_chain.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.chain).IsModel ∧ (Classicism.Meta.Intensional.FullActionModels.chain).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `full-two-object-chain`: ND (type t) fails. -/
def Models.full_two_object_chain.distinctness_necessary_t : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.chain).IsModel ∧ ¬ (Classicism.Meta.Intensional.FullActionModels.chain).HoldsAx Classicism.P.NecessityOfDistinctnessT.schemaIn

/-- `full-two-object-chain`: Independence (signature Σ) fails. -/
def Models.full_two_object_chain.independence_signature_r : Prop :=
  (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.FullActionModels.chain) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _)).Admitted ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.FullActionModels.chain) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _)).IsModel ∧ ¬ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.FullActionModels.chain) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _)).HoldsAx (Classicism.Meta.AxiomSet.independence _)

/-- `full-two-object-chain-sigma-true-atom`: .3 holds. -/
def Models.full_two_object_chain_sigma_true_atom.modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.chain).IsModel ∧ (Classicism.Meta.Intensional.FullActionModels.chain).HoldsAx Classicism.P.DotThree.schemaIn

/-- `full-two-object-chain-sigma-true-atom`: □.3 holds. -/
def Models.full_two_object_chain_sigma_true_atom.necessary_modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.chain).IsModel ∧ (Classicism.Meta.Intensional.FullActionModels.chain).HoldsAx Classicism.P.NecDotThree.schemaIn

/-- `full-two-object-chain-sigma-true-atom`: McKinsey holds. -/
def Models.full_two_object_chain_sigma_true_atom.mckinsey : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.chain).IsModel ∧ (Classicism.Meta.Intensional.FullActionModels.chain).HoldsAx Classicism.P.McKinsey.schemaIn

/-- `full-two-object-chain-sigma-true-atom`: □McKinsey holds. -/
def Models.full_two_object_chain_sigma_true_atom.necessary_mckinsey : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.chain).IsModel ∧ (Classicism.Meta.Intensional.FullActionModels.chain).HoldsAx Classicism.P.NecMcKinsey.schemaIn

/-- `full-two-object-chain-sigma-true-atom`: .2 holds. -/
def Models.full_two_object_chain_sigma_true_atom.modal_dot_two : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.chain).IsModel ∧ (Classicism.Meta.Intensional.FullActionModels.chain).HoldsAx Classicism.P.DotTwo.schemaIn

/-- `full-two-object-chain-sigma-true-atom`: □.2 holds. -/
def Models.full_two_object_chain_sigma_true_atom.necessary_modal_dot_two : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.chain).IsModel ∧ (Classicism.Meta.Intensional.FullActionModels.chain).HoldsAx Classicism.P.NecDotTwo.schemaIn

/-- `full-two-object-chain-sigma-true-atom`: B for pure sentences fails. -/
def Models.full_two_object_chain_sigma_true_atom.pure_b_r : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.chain).IsModel ∧ ¬ (Classicism.Meta.Intensional.FullActionModels.chain).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.signatureB)

/-- `full-two-object-chain-sigma-true-atom`: Possible Infinity (type t) fails. -/
def Models.full_two_object_chain_sigma_true_atom.possible_infinity_t : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.chain).IsModel ∧ ¬ (Classicism.Meta.Intensional.FullActionModels.chain).HoldsAx Classicism.P.PossibleInfinityT.schemaIn

/-- `full-two-object-chain-sigma-true-atom`: Infinity Schema (type t) fails. -/
def Models.full_two_object_chain_sigma_true_atom.infinity_t : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.chain).IsModel ∧ ¬ (Classicism.Meta.Intensional.FullActionModels.chain).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `full-two-object-chain-sigma-true-atom`: Axiom of Infinity (type t) fails. -/
def Models.full_two_object_chain_sigma_true_atom.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.chain).IsModel ∧ ¬ (Classicism.Meta.Intensional.FullActionModels.chain).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `full-two-object-chain-sigma-true-atom`: □Atomicity holds. -/
def Models.full_two_object_chain_sigma_true_atom.necessary_atomicity_r : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.chain).IsModel ∧ (Classicism.Meta.Intensional.FullActionModels.chain).HoldsAx Classicism.P.NecAtomicity.schemaIn

/-- `full-two-object-chain-sigma-true-atom`: □BF holds. -/
def Models.full_two_object_chain_sigma_true_atom.necessary_barcan_r : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.chain).IsModel ∧ (Classicism.Meta.Intensional.FullActionModels.chain).HoldsAx Classicism.P.NecBarcan.schemaIn

/-- `full-two-object-chain-sigma-true-atom`: □Rigid Comprehension holds. -/
def Models.full_two_object_chain_sigma_true_atom.necessary_rigid_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.chain).IsModel ∧ (Classicism.Meta.Intensional.FullActionModels.chain).HoldsAx Classicism.P.NecRigidComprehension.schemaIn

/-- `full-two-object-chain-sigma-true-atom`: □Intensional Choice holds. -/
def Models.full_two_object_chain_sigma_true_atom.necessary_intensional_choice_r : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.chain).IsModel ∧ (Classicism.Meta.Intensional.FullActionModels.chain).HoldsAx Classicism.P.NecIntensionalChoice.schemaIn

/-- `full-two-object-chain-sigma-true-atom`: Truths are ND-necessary holds. -/
def Models.full_two_object_chain_sigma_true_atom.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.chain).IsModel ∧ (Classicism.Meta.Intensional.FullActionModels.chain).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `full-two-object-chain-sigma-true-atom`: □Relational Choice holds. -/
def Models.full_two_object_chain_sigma_true_atom.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.chain).IsModel ∧ (Classicism.Meta.Intensional.FullActionModels.chain).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `full-two-object-chain-sigma-true-atom`: □Transversal Choice holds. -/
def Models.full_two_object_chain_sigma_true_atom.necessary_transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.chain).IsModel ∧ (Classicism.Meta.Intensional.FullActionModels.chain).HoldsAx Classicism.P.NecTransversalChoice.schemaIn

/-- `full-two-object-chain-sigma-true-atom`: Fregean Axiom fails. -/
def Models.full_two_object_chain_sigma_true_atom.fregean_axiom : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.chain).IsModel ∧ ¬ (Classicism.Meta.Intensional.FullActionModels.chain).HoldsAx Classicism.P.FregeanAxiom.schemaIn

/-- `full-two-object-chain-sigma-true-atom`: Infinity Schema (type e) fails. -/
def Models.full_two_object_chain_sigma_true_atom.infinity_e : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.chain).IsModel ∧ ¬ (Classicism.Meta.Intensional.FullActionModels.chain).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- `full-two-object-chain-sigma-true-atom`: Axiom of Infinity (type e) fails. -/
def Models.full_two_object_chain_sigma_true_atom.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.chain).IsModel ∧ ¬ (Classicism.Meta.Intensional.FullActionModels.chain).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `full-two-object-chain-sigma-true-atom`: Possible Infinity (type e) fails. -/
def Models.full_two_object_chain_sigma_true_atom.possible_infinity_e : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.chain).IsModel ∧ ¬ (Classicism.Meta.Intensional.FullActionModels.chain).HoldsAx Classicism.P.PossibleInfinityE.schemaIn

/-- `full-two-object-chain-sigma-true-atom`: Potential Infinity (type e) fails. -/
def Models.full_two_object_chain_sigma_true_atom.potential_infinity_e : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.chain).IsModel ∧ ¬ (Classicism.Meta.Intensional.FullActionModels.chain).HoldsAx Classicism.P.PotentialInfinityE.schemaIn

/-- `full-two-object-chain-sigma-true-atom`: Relational Choice holds. -/
def Models.full_two_object_chain_sigma_true_atom.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.chain).IsModel ∧ (Classicism.Meta.Intensional.FullActionModels.chain).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `full-two-object-chain-sigma-true-atom`: Rigid Power holds. -/
def Models.full_two_object_chain_sigma_true_atom.rigid_power_r : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.chain).IsModel ∧ (Classicism.Meta.Intensional.FullActionModels.chain).HoldsAx Classicism.P.RigidPower.schemaIn

/-- `full-two-object-chain-sigma-true-atom`: □Rigid Power holds. -/
def Models.full_two_object_chain_sigma_true_atom.necessary_rigid_power_r : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.chain).IsModel ∧ (Classicism.Meta.Intensional.FullActionModels.chain).HoldsAx Classicism.P.NecRigidPower.schemaIn

/-- `full-two-object-chain-sigma-true-atom`: Transversal Choice holds. -/
def Models.full_two_object_chain_sigma_true_atom.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.chain).IsModel ∧ (Classicism.Meta.Intensional.FullActionModels.chain).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `full-two-object-chain-sigma-true-atom`: ND (type t) fails. -/
def Models.full_two_object_chain_sigma_true_atom.distinctness_necessary_t : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.chain).IsModel ∧ ¬ (Classicism.Meta.Intensional.FullActionModels.chain).HoldsAx Classicism.P.NecessityOfDistinctnessT.schemaIn

/-- `full-two-object-retract`: Gallin Extensional Comprehension holds. -/
def Models.full_two_object_retract.gallin_extensional_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.retract).IsModel ∧ (Classicism.Meta.Intensional.FullActionModels.retract).HoldsAx Classicism.P.GallinExtensionalComprehension.schemaIn

/-- `full-two-object-retract`: .3 holds. -/
def Models.full_two_object_retract.modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.retract).IsModel ∧ (Classicism.Meta.Intensional.FullActionModels.retract).HoldsAx Classicism.P.DotThree.schemaIn

/-- `full-two-object-retract`: □.3 holds. -/
def Models.full_two_object_retract.necessary_modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.retract).IsModel ∧ (Classicism.Meta.Intensional.FullActionModels.retract).HoldsAx Classicism.P.NecDotThree.schemaIn

/-- `full-two-object-retract`: .2 holds. -/
def Models.full_two_object_retract.modal_dot_two : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.retract).IsModel ∧ (Classicism.Meta.Intensional.FullActionModels.retract).HoldsAx Classicism.P.DotTwo.schemaIn

/-- `full-two-object-retract`: □.2 holds. -/
def Models.full_two_object_retract.necessary_modal_dot_two : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.retract).IsModel ∧ (Classicism.Meta.Intensional.FullActionModels.retract).HoldsAx Classicism.P.NecDotTwo.schemaIn

/-- `full-two-object-retract`: Possible Infinity (type t) fails. -/
def Models.full_two_object_retract.possible_infinity_t : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.retract).IsModel ∧ ¬ (Classicism.Meta.Intensional.FullActionModels.retract).HoldsAx Classicism.P.PossibleInfinityT.schemaIn

/-- `full-two-object-retract`: Infinity Schema (type t) fails. -/
def Models.full_two_object_retract.infinity_t : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.retract).IsModel ∧ ¬ (Classicism.Meta.Intensional.FullActionModels.retract).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `full-two-object-retract`: Axiom of Infinity (type t) fails. -/
def Models.full_two_object_retract.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.retract).IsModel ∧ ¬ (Classicism.Meta.Intensional.FullActionModels.retract).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `full-two-object-retract`: □Atomicity holds. -/
def Models.full_two_object_retract.necessary_atomicity_r : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.retract).IsModel ∧ (Classicism.Meta.Intensional.FullActionModels.retract).HoldsAx Classicism.P.NecAtomicity.schemaIn

/-- `full-two-object-retract`: □Rigid Comprehension holds. -/
def Models.full_two_object_retract.necessary_rigid_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.retract).IsModel ∧ (Classicism.Meta.Intensional.FullActionModels.retract).HoldsAx Classicism.P.NecRigidComprehension.schemaIn

/-- `full-two-object-retract`: □Intensional Choice holds. -/
def Models.full_two_object_retract.necessary_intensional_choice_r : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.retract).IsModel ∧ (Classicism.Meta.Intensional.FullActionModels.retract).HoldsAx Classicism.P.NecIntensionalChoice.schemaIn

/-- `full-two-object-retract`: Truths are ND-necessary fails. -/
def Models.full_two_object_retract.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.retract).IsModel ∧ ¬ (Classicism.Meta.Intensional.FullActionModels.retract).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `full-two-object-retract`: □Relational Choice holds. -/
def Models.full_two_object_retract.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.retract).IsModel ∧ (Classicism.Meta.Intensional.FullActionModels.retract).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `full-two-object-retract`: □Transversal Choice holds. -/
def Models.full_two_object_retract.necessary_transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.retract).IsModel ∧ (Classicism.Meta.Intensional.FullActionModels.retract).HoldsAx Classicism.P.NecTransversalChoice.schemaIn

/-- `full-two-object-retract`: Strong Atomicity (type t) fails. -/
def Models.full_two_object_retract.strong_atomicity_t : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.retract).IsModel ∧ ¬ (Classicism.Meta.Intensional.FullActionModels.retract).HoldsAx Classicism.P.StrongAtomicityT.schemaIn

/-- `full-two-object-retract`: Fregean Axiom fails. -/
def Models.full_two_object_retract.fregean_axiom : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.retract).IsModel ∧ ¬ (Classicism.Meta.Intensional.FullActionModels.retract).HoldsAx Classicism.P.FregeanAxiom.schemaIn

/-- `full-two-object-retract`: Infinity Schema (type e) fails. -/
def Models.full_two_object_retract.infinity_e : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.retract).IsModel ∧ ¬ (Classicism.Meta.Intensional.FullActionModels.retract).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- `full-two-object-retract`: Axiom of Infinity (type e) fails. -/
def Models.full_two_object_retract.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.retract).IsModel ∧ ¬ (Classicism.Meta.Intensional.FullActionModels.retract).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `full-two-object-retract`: Possible Infinity (type e) fails. -/
def Models.full_two_object_retract.possible_infinity_e : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.retract).IsModel ∧ ¬ (Classicism.Meta.Intensional.FullActionModels.retract).HoldsAx Classicism.P.PossibleInfinityE.schemaIn

/-- `full-two-object-retract`: Potential Infinity (type e) fails. -/
def Models.full_two_object_retract.potential_infinity_e : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.retract).IsModel ∧ ¬ (Classicism.Meta.Intensional.FullActionModels.retract).HoldsAx Classicism.P.PotentialInfinityE.schemaIn

/-- `full-two-object-retract`: Relational Choice holds. -/
def Models.full_two_object_retract.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.retract).IsModel ∧ (Classicism.Meta.Intensional.FullActionModels.retract).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `full-two-object-retract`: ND holds. -/
def Models.full_two_object_retract.distinctness_necessary_r : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.retract).IsModel ∧ (Classicism.Meta.Intensional.FullActionModels.retract).HoldsAx Classicism.P.NecessityOfDistinctness.schemaIn

/-- `full-two-object-retract`: McKinsey fails. -/
def Models.full_two_object_retract.mckinsey : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.retract).IsModel ∧ ¬ (Classicism.Meta.Intensional.FullActionModels.retract).HoldsAx Classicism.P.McKinsey.schemaIn

/-- `full-two-object-retract`: Rigid Power holds. -/
def Models.full_two_object_retract.rigid_power_r : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.retract).IsModel ∧ (Classicism.Meta.Intensional.FullActionModels.retract).HoldsAx Classicism.P.RigidPower.schemaIn

/-- `full-two-object-retract`: □Rigid Power holds. -/
def Models.full_two_object_retract.necessary_rigid_power_r : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.retract).IsModel ∧ (Classicism.Meta.Intensional.FullActionModels.retract).HoldsAx Classicism.P.NecRigidPower.schemaIn

/-- `full-two-object-retract`: Strong Actuality holds. -/
def Models.full_two_object_retract.strong_actuality : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.retract).IsModel ∧ (Classicism.Meta.Intensional.FullActionModels.retract).HoldsAx Classicism.P.StrongActuality.schemaIn

/-- `full-two-object-retract`: □Strong Actuality holds. -/
def Models.full_two_object_retract.necessary_strong_actuality : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.retract).IsModel ∧ (Classicism.Meta.Intensional.FullActionModels.retract).HoldsAx Classicism.P.NecStrongActuality.schemaIn

/-- `full-two-object-retract`: Transversal Choice holds. -/
def Models.full_two_object_retract.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.retract).IsModel ∧ (Classicism.Meta.Intensional.FullActionModels.retract).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `full-two-object-retract`: Independence (signature Σ) fails. -/
def Models.full_two_object_retract.independence_signature_r : Prop :=
  (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.FullActionModels.retract) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _)).Admitted ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.FullActionModels.retract) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _)).IsModel ∧ ¬ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.FullActionModels.retract) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _)).HoldsAx (Classicism.Meta.AxiomSet.independence _)

/-- `full-two-object-retract-sigma-true-atom`: Gallin Extensional Comprehension holds. -/
def Models.full_two_object_retract_sigma_true_atom.gallin_extensional_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.retract).IsModel ∧ (Classicism.Meta.Intensional.FullActionModels.retract).HoldsAx Classicism.P.GallinExtensionalComprehension.schemaIn

/-- `full-two-object-retract-sigma-true-atom`: .3 holds. -/
def Models.full_two_object_retract_sigma_true_atom.modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.retract).IsModel ∧ (Classicism.Meta.Intensional.FullActionModels.retract).HoldsAx Classicism.P.DotThree.schemaIn

/-- `full-two-object-retract-sigma-true-atom`: □.3 holds. -/
def Models.full_two_object_retract_sigma_true_atom.necessary_modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.retract).IsModel ∧ (Classicism.Meta.Intensional.FullActionModels.retract).HoldsAx Classicism.P.NecDotThree.schemaIn

/-- `full-two-object-retract-sigma-true-atom`: .2 holds. -/
def Models.full_two_object_retract_sigma_true_atom.modal_dot_two : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.retract).IsModel ∧ (Classicism.Meta.Intensional.FullActionModels.retract).HoldsAx Classicism.P.DotTwo.schemaIn

/-- `full-two-object-retract-sigma-true-atom`: □.2 holds. -/
def Models.full_two_object_retract_sigma_true_atom.necessary_modal_dot_two : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.retract).IsModel ∧ (Classicism.Meta.Intensional.FullActionModels.retract).HoldsAx Classicism.P.NecDotTwo.schemaIn

/-- `full-two-object-retract-sigma-true-atom`: Possible Infinity (type t) fails. -/
def Models.full_two_object_retract_sigma_true_atom.possible_infinity_t : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.retract).IsModel ∧ ¬ (Classicism.Meta.Intensional.FullActionModels.retract).HoldsAx Classicism.P.PossibleInfinityT.schemaIn

/-- `full-two-object-retract-sigma-true-atom`: Infinity Schema (type t) fails. -/
def Models.full_two_object_retract_sigma_true_atom.infinity_t : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.retract).IsModel ∧ ¬ (Classicism.Meta.Intensional.FullActionModels.retract).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `full-two-object-retract-sigma-true-atom`: Axiom of Infinity (type t) fails. -/
def Models.full_two_object_retract_sigma_true_atom.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.retract).IsModel ∧ ¬ (Classicism.Meta.Intensional.FullActionModels.retract).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `full-two-object-retract-sigma-true-atom`: □Atomicity holds. -/
def Models.full_two_object_retract_sigma_true_atom.necessary_atomicity_r : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.retract).IsModel ∧ (Classicism.Meta.Intensional.FullActionModels.retract).HoldsAx Classicism.P.NecAtomicity.schemaIn

/-- `full-two-object-retract-sigma-true-atom`: □Rigid Comprehension holds. -/
def Models.full_two_object_retract_sigma_true_atom.necessary_rigid_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.retract).IsModel ∧ (Classicism.Meta.Intensional.FullActionModels.retract).HoldsAx Classicism.P.NecRigidComprehension.schemaIn

/-- `full-two-object-retract-sigma-true-atom`: □Intensional Choice holds. -/
def Models.full_two_object_retract_sigma_true_atom.necessary_intensional_choice_r : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.retract).IsModel ∧ (Classicism.Meta.Intensional.FullActionModels.retract).HoldsAx Classicism.P.NecIntensionalChoice.schemaIn

/-- `full-two-object-retract-sigma-true-atom`: Truths are ND-necessary fails. -/
def Models.full_two_object_retract_sigma_true_atom.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.retract).IsModel ∧ ¬ (Classicism.Meta.Intensional.FullActionModels.retract).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `full-two-object-retract-sigma-true-atom`: □Relational Choice holds. -/
def Models.full_two_object_retract_sigma_true_atom.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.retract).IsModel ∧ (Classicism.Meta.Intensional.FullActionModels.retract).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `full-two-object-retract-sigma-true-atom`: □Transversal Choice holds. -/
def Models.full_two_object_retract_sigma_true_atom.necessary_transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.retract).IsModel ∧ (Classicism.Meta.Intensional.FullActionModels.retract).HoldsAx Classicism.P.NecTransversalChoice.schemaIn

/-- `full-two-object-retract-sigma-true-atom`: Strong Atomicity (type t) fails. -/
def Models.full_two_object_retract_sigma_true_atom.strong_atomicity_t : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.retract).IsModel ∧ ¬ (Classicism.Meta.Intensional.FullActionModels.retract).HoldsAx Classicism.P.StrongAtomicityT.schemaIn

/-- `full-two-object-retract-sigma-true-atom`: Fregean Axiom fails. -/
def Models.full_two_object_retract_sigma_true_atom.fregean_axiom : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.retract).IsModel ∧ ¬ (Classicism.Meta.Intensional.FullActionModels.retract).HoldsAx Classicism.P.FregeanAxiom.schemaIn

/-- `full-two-object-retract-sigma-true-atom`: Infinity Schema (type e) fails. -/
def Models.full_two_object_retract_sigma_true_atom.infinity_e : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.retract).IsModel ∧ ¬ (Classicism.Meta.Intensional.FullActionModels.retract).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- `full-two-object-retract-sigma-true-atom`: Axiom of Infinity (type e) fails. -/
def Models.full_two_object_retract_sigma_true_atom.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.retract).IsModel ∧ ¬ (Classicism.Meta.Intensional.FullActionModels.retract).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `full-two-object-retract-sigma-true-atom`: Possible Infinity (type e) fails. -/
def Models.full_two_object_retract_sigma_true_atom.possible_infinity_e : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.retract).IsModel ∧ ¬ (Classicism.Meta.Intensional.FullActionModels.retract).HoldsAx Classicism.P.PossibleInfinityE.schemaIn

/-- `full-two-object-retract-sigma-true-atom`: Potential Infinity (type e) fails. -/
def Models.full_two_object_retract_sigma_true_atom.potential_infinity_e : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.retract).IsModel ∧ ¬ (Classicism.Meta.Intensional.FullActionModels.retract).HoldsAx Classicism.P.PotentialInfinityE.schemaIn

/-- `full-two-object-retract-sigma-true-atom`: Relational Choice holds. -/
def Models.full_two_object_retract_sigma_true_atom.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.retract).IsModel ∧ (Classicism.Meta.Intensional.FullActionModels.retract).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `full-two-object-retract-sigma-true-atom`: ND holds. -/
def Models.full_two_object_retract_sigma_true_atom.distinctness_necessary_r : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.retract).IsModel ∧ (Classicism.Meta.Intensional.FullActionModels.retract).HoldsAx Classicism.P.NecessityOfDistinctness.schemaIn

/-- `full-two-object-retract-sigma-true-atom`: McKinsey fails. -/
def Models.full_two_object_retract_sigma_true_atom.mckinsey : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.retract).IsModel ∧ ¬ (Classicism.Meta.Intensional.FullActionModels.retract).HoldsAx Classicism.P.McKinsey.schemaIn

/-- `full-two-object-retract-sigma-true-atom`: Rigid Power holds. -/
def Models.full_two_object_retract_sigma_true_atom.rigid_power_r : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.retract).IsModel ∧ (Classicism.Meta.Intensional.FullActionModels.retract).HoldsAx Classicism.P.RigidPower.schemaIn

/-- `full-two-object-retract-sigma-true-atom`: □Rigid Power holds. -/
def Models.full_two_object_retract_sigma_true_atom.necessary_rigid_power_r : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.retract).IsModel ∧ (Classicism.Meta.Intensional.FullActionModels.retract).HoldsAx Classicism.P.NecRigidPower.schemaIn

/-- `full-two-object-retract-sigma-true-atom`: Strong Actuality holds. -/
def Models.full_two_object_retract_sigma_true_atom.strong_actuality : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.retract).IsModel ∧ (Classicism.Meta.Intensional.FullActionModels.retract).HoldsAx Classicism.P.StrongActuality.schemaIn

/-- `full-two-object-retract-sigma-true-atom`: □Strong Actuality holds. -/
def Models.full_two_object_retract_sigma_true_atom.necessary_strong_actuality : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.retract).IsModel ∧ (Classicism.Meta.Intensional.FullActionModels.retract).HoldsAx Classicism.P.NecStrongActuality.schemaIn

/-- `full-two-object-retract-sigma-true-atom`: Transversal Choice holds. -/
def Models.full_two_object_retract_sigma_true_atom.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.retract).IsModel ∧ (Classicism.Meta.Intensional.FullActionModels.retract).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `full-infinite-s5`: Gallin Extensional Comprehension holds. -/
def Models.full_infinite_s5.gallin_extensional_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.s5Model).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.s5Model).HoldsAx Classicism.P.GallinExtensionalComprehension.schemaIn

/-- `full-infinite-s5`: □Atomicity holds. -/
def Models.full_infinite_s5.necessary_atomicity_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.s5Model).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.s5Model).HoldsAx Classicism.P.NecAtomicity.schemaIn

/-- `full-infinite-s5`: □BF holds. -/
def Models.full_infinite_s5.necessary_barcan_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.s5Model).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.s5Model).HoldsAx Classicism.P.NecBarcan.schemaIn

/-- `full-infinite-s5`: □Rigid Comprehension holds. -/
def Models.full_infinite_s5.necessary_rigid_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.s5Model).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.s5Model).HoldsAx Classicism.P.NecRigidComprehension.schemaIn

/-- `full-infinite-s5`: Axiom of Infinity (type t) holds. -/
def Models.full_infinite_s5.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.s5Model).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.s5Model).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `full-infinite-s5`: Infinity Schema (type t) holds. -/
def Models.full_infinite_s5.infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.s5Model).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.s5Model).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `full-infinite-s5`: □ND holds. -/
def Models.full_infinite_s5.necessary_distinctness_necessary_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.s5Model).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.s5Model).HoldsAx Classicism.P.NecNecessityOfDistinctness.schemaIn

/-- `full-infinite-s5`: Truths are ND-necessary fails. -/
def Models.full_infinite_s5.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Intensional.SmallFull.s5Model).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.s5Model).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `full-infinite-s5`: Fregean Axiom fails. -/
def Models.full_infinite_s5.fregean_axiom : Prop :=
  (Classicism.Meta.Intensional.SmallFull.s5Model).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.s5Model).HoldsAx Classicism.P.FregeanAxiom.schemaIn

/-- `full-infinite-s5`: Infinity Schema (type e) fails. -/
def Models.full_infinite_s5.infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.s5Model).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.s5Model).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- `full-infinite-s5`: Axiom of Infinity (type e) fails. -/
def Models.full_infinite_s5.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.s5Model).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.s5Model).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `full-infinite-s5`: Possible Infinity (type e) fails. -/
def Models.full_infinite_s5.possible_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.s5Model).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.s5Model).HoldsAx Classicism.P.PossibleInfinityE.schemaIn

/-- `full-infinite-s5`: Potential Infinity (type e) fails. -/
def Models.full_infinite_s5.potential_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.s5Model).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.s5Model).HoldsAx Classicism.P.PotentialInfinityE.schemaIn

/-- `full-infinite-s5`: □Relational Choice holds. -/
def Models.full_infinite_s5.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.s5Model).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.s5Model).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `full-infinite-s5`: Relational Choice holds. -/
def Models.full_infinite_s5.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.s5Model).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.s5Model).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `full-infinite-s5`: ND holds. -/
def Models.full_infinite_s5.distinctness_necessary_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.s5Model).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.s5Model).HoldsAx Classicism.P.NecessityOfDistinctness.schemaIn

/-- `full-infinite-s5`: McKinsey fails. -/
def Models.full_infinite_s5.mckinsey : Prop :=
  (Classicism.Meta.Intensional.SmallFull.s5Model).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.s5Model).HoldsAx Classicism.P.McKinsey.schemaIn

/-- `full-infinite-s5`: Strong Actuality holds. -/
def Models.full_infinite_s5.strong_actuality : Prop :=
  (Classicism.Meta.Intensional.SmallFull.s5Model).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.s5Model).HoldsAx Classicism.P.StrongActuality.schemaIn

/-- `full-infinite-s5`: □Strong Actuality holds. -/
def Models.full_infinite_s5.necessary_strong_actuality : Prop :=
  (Classicism.Meta.Intensional.SmallFull.s5Model).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.s5Model).HoldsAx Classicism.P.NecStrongActuality.schemaIn

/-- `full-infinite-s5`: Transversal Choice holds. -/
def Models.full_infinite_s5.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.s5Model).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.s5Model).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `full-infinite-s5`: Independence (signature Σ) fails. -/
def Models.full_infinite_s5.independence_signature_r : Prop :=
  (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SmallFull.s5Model) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _)).Admitted ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SmallFull.s5Model) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _)).IsModel ∧ ¬ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SmallFull.s5Model) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _)).HoldsAx (Classicism.Meta.AxiomSet.independence _)

/-- `full-infinite-s5-sigma-true-atom`: Gallin Extensional Comprehension holds. -/
def Models.full_infinite_s5_sigma_true_atom.gallin_extensional_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.s5Model).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.s5Model).HoldsAx Classicism.P.GallinExtensionalComprehension.schemaIn

/-- `full-infinite-s5-sigma-true-atom`: □Atomicity holds. -/
def Models.full_infinite_s5_sigma_true_atom.necessary_atomicity_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.s5Model).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.s5Model).HoldsAx Classicism.P.NecAtomicity.schemaIn

/-- `full-infinite-s5-sigma-true-atom`: □BF holds. -/
def Models.full_infinite_s5_sigma_true_atom.necessary_barcan_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.s5Model).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.s5Model).HoldsAx Classicism.P.NecBarcan.schemaIn

/-- `full-infinite-s5-sigma-true-atom`: □Rigid Comprehension holds. -/
def Models.full_infinite_s5_sigma_true_atom.necessary_rigid_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.s5Model).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.s5Model).HoldsAx Classicism.P.NecRigidComprehension.schemaIn

/-- `full-infinite-s5-sigma-true-atom`: Axiom of Infinity (type t) holds. -/
def Models.full_infinite_s5_sigma_true_atom.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.s5Model).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.s5Model).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `full-infinite-s5-sigma-true-atom`: Infinity Schema (type t) holds. -/
def Models.full_infinite_s5_sigma_true_atom.infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.s5Model).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.s5Model).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `full-infinite-s5-sigma-true-atom`: □ND holds. -/
def Models.full_infinite_s5_sigma_true_atom.necessary_distinctness_necessary_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.s5Model).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.s5Model).HoldsAx Classicism.P.NecNecessityOfDistinctness.schemaIn

/-- `full-infinite-s5-sigma-true-atom`: Truths are ND-necessary fails. -/
def Models.full_infinite_s5_sigma_true_atom.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Intensional.SmallFull.s5Model).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.s5Model).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `full-infinite-s5-sigma-true-atom`: Fregean Axiom fails. -/
def Models.full_infinite_s5_sigma_true_atom.fregean_axiom : Prop :=
  (Classicism.Meta.Intensional.SmallFull.s5Model).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.s5Model).HoldsAx Classicism.P.FregeanAxiom.schemaIn

/-- `full-infinite-s5-sigma-true-atom`: Infinity Schema (type e) fails. -/
def Models.full_infinite_s5_sigma_true_atom.infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.s5Model).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.s5Model).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- `full-infinite-s5-sigma-true-atom`: Axiom of Infinity (type e) fails. -/
def Models.full_infinite_s5_sigma_true_atom.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.s5Model).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.s5Model).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `full-infinite-s5-sigma-true-atom`: Possible Infinity (type e) fails. -/
def Models.full_infinite_s5_sigma_true_atom.possible_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.s5Model).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.s5Model).HoldsAx Classicism.P.PossibleInfinityE.schemaIn

/-- `full-infinite-s5-sigma-true-atom`: Potential Infinity (type e) fails. -/
def Models.full_infinite_s5_sigma_true_atom.potential_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.s5Model).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.s5Model).HoldsAx Classicism.P.PotentialInfinityE.schemaIn

/-- `full-infinite-s5-sigma-true-atom`: □Relational Choice holds. -/
def Models.full_infinite_s5_sigma_true_atom.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.s5Model).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.s5Model).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `full-infinite-s5-sigma-true-atom`: Relational Choice holds. -/
def Models.full_infinite_s5_sigma_true_atom.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.s5Model).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.s5Model).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `full-infinite-s5-sigma-true-atom`: ND holds. -/
def Models.full_infinite_s5_sigma_true_atom.distinctness_necessary_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.s5Model).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.s5Model).HoldsAx Classicism.P.NecessityOfDistinctness.schemaIn

/-- `full-infinite-s5-sigma-true-atom`: McKinsey fails. -/
def Models.full_infinite_s5_sigma_true_atom.mckinsey : Prop :=
  (Classicism.Meta.Intensional.SmallFull.s5Model).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.s5Model).HoldsAx Classicism.P.McKinsey.schemaIn

/-- `full-infinite-s5-sigma-true-atom`: Strong Actuality holds. -/
def Models.full_infinite_s5_sigma_true_atom.strong_actuality : Prop :=
  (Classicism.Meta.Intensional.SmallFull.s5Model).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.s5Model).HoldsAx Classicism.P.StrongActuality.schemaIn

/-- `full-infinite-s5-sigma-true-atom`: □Strong Actuality holds. -/
def Models.full_infinite_s5_sigma_true_atom.necessary_strong_actuality : Prop :=
  (Classicism.Meta.Intensional.SmallFull.s5Model).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.s5Model).HoldsAx Classicism.P.NecStrongActuality.schemaIn

/-- `full-infinite-s5-sigma-true-atom`: Transversal Choice holds. -/
def Models.full_infinite_s5_sigma_true_atom.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.s5Model).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.s5Model).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `full-infinite-s5-individuals-fixed-infinite`: Gallin Extensional Comprehension holds. -/
def Models.full_infinite_s5_individuals_fixed_infinite.gallin_extensional_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.s5NatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.s5NatModel).HoldsAx Classicism.P.GallinExtensionalComprehension.schemaIn

/-- `full-infinite-s5-individuals-fixed-infinite`: □Atomicity holds. -/
def Models.full_infinite_s5_individuals_fixed_infinite.necessary_atomicity_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.s5NatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.s5NatModel).HoldsAx Classicism.P.NecAtomicity.schemaIn

/-- `full-infinite-s5-individuals-fixed-infinite`: □BF holds. -/
def Models.full_infinite_s5_individuals_fixed_infinite.necessary_barcan_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.s5NatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.s5NatModel).HoldsAx Classicism.P.NecBarcan.schemaIn

/-- `full-infinite-s5-individuals-fixed-infinite`: □Rigid Comprehension holds. -/
def Models.full_infinite_s5_individuals_fixed_infinite.necessary_rigid_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.s5NatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.s5NatModel).HoldsAx Classicism.P.NecRigidComprehension.schemaIn

/-- `full-infinite-s5-individuals-fixed-infinite`: Axiom of Infinity (type e) holds. -/
def Models.full_infinite_s5_individuals_fixed_infinite.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.s5NatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.s5NatModel).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `full-infinite-s5-individuals-fixed-infinite`: Infinity Schema (type e) holds. -/
def Models.full_infinite_s5_individuals_fixed_infinite.infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.s5NatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.s5NatModel).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- `full-infinite-s5-individuals-fixed-infinite`: Axiom of Infinity (type t) holds. -/
def Models.full_infinite_s5_individuals_fixed_infinite.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.s5NatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.s5NatModel).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `full-infinite-s5-individuals-fixed-infinite`: Infinity Schema (type t) holds. -/
def Models.full_infinite_s5_individuals_fixed_infinite.infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.s5NatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.s5NatModel).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `full-infinite-s5-individuals-fixed-infinite`: □ND holds. -/
def Models.full_infinite_s5_individuals_fixed_infinite.necessary_distinctness_necessary_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.s5NatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.s5NatModel).HoldsAx Classicism.P.NecNecessityOfDistinctness.schemaIn

/-- `full-infinite-s5-individuals-fixed-infinite`: Truths are ND-necessary fails. -/
def Models.full_infinite_s5_individuals_fixed_infinite.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Intensional.SmallFull.s5NatModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.s5NatModel).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `full-infinite-s5-individuals-fixed-infinite`: Fregean Axiom fails. -/
def Models.full_infinite_s5_individuals_fixed_infinite.fregean_axiom : Prop :=
  (Classicism.Meta.Intensional.SmallFull.s5NatModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.s5NatModel).HoldsAx Classicism.P.FregeanAxiom.schemaIn

/-- `full-infinite-s5-individuals-fixed-infinite`: □Relational Choice holds. -/
def Models.full_infinite_s5_individuals_fixed_infinite.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.s5NatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.s5NatModel).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `full-infinite-s5-individuals-fixed-infinite`: Relational Choice holds. -/
def Models.full_infinite_s5_individuals_fixed_infinite.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.s5NatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.s5NatModel).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `full-infinite-s5-individuals-fixed-infinite`: ND holds. -/
def Models.full_infinite_s5_individuals_fixed_infinite.distinctness_necessary_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.s5NatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.s5NatModel).HoldsAx Classicism.P.NecessityOfDistinctness.schemaIn

/-- `full-infinite-s5-individuals-fixed-infinite`: McKinsey fails. -/
def Models.full_infinite_s5_individuals_fixed_infinite.mckinsey : Prop :=
  (Classicism.Meta.Intensional.SmallFull.s5NatModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.s5NatModel).HoldsAx Classicism.P.McKinsey.schemaIn

/-- `full-infinite-s5-individuals-fixed-infinite`: Strong Actuality holds. -/
def Models.full_infinite_s5_individuals_fixed_infinite.strong_actuality : Prop :=
  (Classicism.Meta.Intensional.SmallFull.s5NatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.s5NatModel).HoldsAx Classicism.P.StrongActuality.schemaIn

/-- `full-infinite-s5-individuals-fixed-infinite`: □Strong Actuality holds. -/
def Models.full_infinite_s5_individuals_fixed_infinite.necessary_strong_actuality : Prop :=
  (Classicism.Meta.Intensional.SmallFull.s5NatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.s5NatModel).HoldsAx Classicism.P.NecStrongActuality.schemaIn

/-- `full-infinite-s5-individuals-fixed-infinite`: Transversal Choice holds. -/
def Models.full_infinite_s5_individuals_fixed_infinite.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.s5NatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.s5NatModel).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `full-infinite-s5-individuals-fixed-infinite`: Independence (signature Σ) fails. -/
def Models.full_infinite_s5_individuals_fixed_infinite.independence_signature_r : Prop :=
  (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SmallFull.s5NatModel) (Classicism.Meta.Intensional.SmallFull.fullModel_isModel _ _ _)).Admitted ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SmallFull.s5NatModel) (Classicism.Meta.Intensional.SmallFull.fullModel_isModel _ _ _)).IsModel ∧ ¬ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SmallFull.s5NatModel) (Classicism.Meta.Intensional.SmallFull.fullModel_isModel _ _ _)).HoldsAx (Classicism.Meta.AxiomSet.independence _)

/-- `full-infinite-s5-individuals-fixed-infinite-sigma-true-atom`: Gallin Extensional Comprehension holds. -/
def Models.full_infinite_s5_individuals_fixed_infinite_sigma_true_atom.gallin_extensional_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.s5NatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.s5NatModel).HoldsAx Classicism.P.GallinExtensionalComprehension.schemaIn

/-- `full-infinite-s5-individuals-fixed-infinite-sigma-true-atom`: □Atomicity holds. -/
def Models.full_infinite_s5_individuals_fixed_infinite_sigma_true_atom.necessary_atomicity_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.s5NatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.s5NatModel).HoldsAx Classicism.P.NecAtomicity.schemaIn

/-- `full-infinite-s5-individuals-fixed-infinite-sigma-true-atom`: □BF holds. -/
def Models.full_infinite_s5_individuals_fixed_infinite_sigma_true_atom.necessary_barcan_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.s5NatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.s5NatModel).HoldsAx Classicism.P.NecBarcan.schemaIn

/-- `full-infinite-s5-individuals-fixed-infinite-sigma-true-atom`: □Rigid Comprehension holds. -/
def Models.full_infinite_s5_individuals_fixed_infinite_sigma_true_atom.necessary_rigid_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.s5NatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.s5NatModel).HoldsAx Classicism.P.NecRigidComprehension.schemaIn

/-- `full-infinite-s5-individuals-fixed-infinite-sigma-true-atom`: Axiom of Infinity (type e) holds. -/
def Models.full_infinite_s5_individuals_fixed_infinite_sigma_true_atom.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.s5NatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.s5NatModel).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `full-infinite-s5-individuals-fixed-infinite-sigma-true-atom`: Infinity Schema (type e) holds. -/
def Models.full_infinite_s5_individuals_fixed_infinite_sigma_true_atom.infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.s5NatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.s5NatModel).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- `full-infinite-s5-individuals-fixed-infinite-sigma-true-atom`: Axiom of Infinity (type t) holds. -/
def Models.full_infinite_s5_individuals_fixed_infinite_sigma_true_atom.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.s5NatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.s5NatModel).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `full-infinite-s5-individuals-fixed-infinite-sigma-true-atom`: Infinity Schema (type t) holds. -/
def Models.full_infinite_s5_individuals_fixed_infinite_sigma_true_atom.infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.s5NatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.s5NatModel).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `full-infinite-s5-individuals-fixed-infinite-sigma-true-atom`: □ND holds. -/
def Models.full_infinite_s5_individuals_fixed_infinite_sigma_true_atom.necessary_distinctness_necessary_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.s5NatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.s5NatModel).HoldsAx Classicism.P.NecNecessityOfDistinctness.schemaIn

/-- `full-infinite-s5-individuals-fixed-infinite-sigma-true-atom`: Truths are ND-necessary fails. -/
def Models.full_infinite_s5_individuals_fixed_infinite_sigma_true_atom.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Intensional.SmallFull.s5NatModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.s5NatModel).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `full-infinite-s5-individuals-fixed-infinite-sigma-true-atom`: Fregean Axiom fails. -/
def Models.full_infinite_s5_individuals_fixed_infinite_sigma_true_atom.fregean_axiom : Prop :=
  (Classicism.Meta.Intensional.SmallFull.s5NatModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.s5NatModel).HoldsAx Classicism.P.FregeanAxiom.schemaIn

/-- `full-infinite-s5-individuals-fixed-infinite-sigma-true-atom`: □Relational Choice holds. -/
def Models.full_infinite_s5_individuals_fixed_infinite_sigma_true_atom.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.s5NatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.s5NatModel).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `full-infinite-s5-individuals-fixed-infinite-sigma-true-atom`: Relational Choice holds. -/
def Models.full_infinite_s5_individuals_fixed_infinite_sigma_true_atom.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.s5NatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.s5NatModel).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `full-infinite-s5-individuals-fixed-infinite-sigma-true-atom`: ND holds. -/
def Models.full_infinite_s5_individuals_fixed_infinite_sigma_true_atom.distinctness_necessary_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.s5NatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.s5NatModel).HoldsAx Classicism.P.NecessityOfDistinctness.schemaIn

/-- `full-infinite-s5-individuals-fixed-infinite-sigma-true-atom`: McKinsey fails. -/
def Models.full_infinite_s5_individuals_fixed_infinite_sigma_true_atom.mckinsey : Prop :=
  (Classicism.Meta.Intensional.SmallFull.s5NatModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.s5NatModel).HoldsAx Classicism.P.McKinsey.schemaIn

/-- `full-infinite-s5-individuals-fixed-infinite-sigma-true-atom`: Strong Actuality holds. -/
def Models.full_infinite_s5_individuals_fixed_infinite_sigma_true_atom.strong_actuality : Prop :=
  (Classicism.Meta.Intensional.SmallFull.s5NatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.s5NatModel).HoldsAx Classicism.P.StrongActuality.schemaIn

/-- `full-infinite-s5-individuals-fixed-infinite-sigma-true-atom`: □Strong Actuality holds. -/
def Models.full_infinite_s5_individuals_fixed_infinite_sigma_true_atom.necessary_strong_actuality : Prop :=
  (Classicism.Meta.Intensional.SmallFull.s5NatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.s5NatModel).HoldsAx Classicism.P.NecStrongActuality.schemaIn

/-- `full-infinite-s5-individuals-fixed-infinite-sigma-true-atom`: Transversal Choice holds. -/
def Models.full_infinite_s5_individuals_fixed_infinite_sigma_true_atom.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.s5NatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.s5NatModel).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `full-two-object-chain-free-loop`: Infinity Schema (type t) fails. -/
def Models.full_two_object_chain_free_loop.infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.chainLoopModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.chainLoopModel).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `full-two-object-chain-free-loop`: Axiom of Infinity (type t) fails. -/
def Models.full_two_object_chain_free_loop.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.chainLoopModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.chainLoopModel).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `full-two-object-chain-free-loop`: □Atomicity holds. -/
def Models.full_two_object_chain_free_loop.necessary_atomicity_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.chainLoopModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.chainLoopModel).HoldsAx Classicism.P.NecAtomicity.schemaIn

/-- `full-two-object-chain-free-loop`: □Rigid Comprehension holds. -/
def Models.full_two_object_chain_free_loop.necessary_rigid_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.chainLoopModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.chainLoopModel).HoldsAx Classicism.P.NecRigidComprehension.schemaIn

/-- `full-two-object-chain-free-loop`: Truths are ND-necessary holds. -/
def Models.full_two_object_chain_free_loop.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Intensional.SmallFull.chainLoopModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.chainLoopModel).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `full-two-object-chain-free-loop`: Strong Atomicity (type t) fails. -/
def Models.full_two_object_chain_free_loop.strong_atomicity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.chainLoopModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.chainLoopModel).HoldsAx Classicism.P.StrongAtomicityT.schemaIn

/-- `full-two-object-chain-free-loop`: Fregean Axiom fails. -/
def Models.full_two_object_chain_free_loop.fregean_axiom : Prop :=
  (Classicism.Meta.Intensional.SmallFull.chainLoopModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.chainLoopModel).HoldsAx Classicism.P.FregeanAxiom.schemaIn

/-- `full-two-object-chain-free-loop`: Infinity Schema (type e) fails. -/
def Models.full_two_object_chain_free_loop.infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.chainLoopModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.chainLoopModel).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- `full-two-object-chain-free-loop`: Axiom of Infinity (type e) fails. -/
def Models.full_two_object_chain_free_loop.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.chainLoopModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.chainLoopModel).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `full-two-object-chain-free-loop`: Possible Infinity (type e) fails. -/
def Models.full_two_object_chain_free_loop.possible_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.chainLoopModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.chainLoopModel).HoldsAx Classicism.P.PossibleInfinityE.schemaIn

/-- `full-two-object-chain-free-loop`: Potential Infinity (type e) fails. -/
def Models.full_two_object_chain_free_loop.potential_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.chainLoopModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.chainLoopModel).HoldsAx Classicism.P.PotentialInfinityE.schemaIn

/-- `full-two-object-chain-free-loop`: □Relational Choice holds. -/
def Models.full_two_object_chain_free_loop.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.chainLoopModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.chainLoopModel).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `full-two-object-chain-free-loop`: Relational Choice holds. -/
def Models.full_two_object_chain_free_loop.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.chainLoopModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.chainLoopModel).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `full-two-object-chain-free-loop`: Transversal Choice holds. -/
def Models.full_two_object_chain_free_loop.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.chainLoopModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.chainLoopModel).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `full-two-object-chain-free-loop`: ND (type t) fails. -/
def Models.full_two_object_chain_free_loop.distinctness_necessary_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.chainLoopModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.chainLoopModel).HoldsAx Classicism.P.NecessityOfDistinctnessT.schemaIn

/-- `full-two-object-chain-free-loop`: Independence (signature Σ) fails. -/
def Models.full_two_object_chain_free_loop.independence_signature_r : Prop :=
  (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SmallFull.chainLoopModel) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _)).Admitted ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SmallFull.chainLoopModel) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _)).IsModel ∧ ¬ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SmallFull.chainLoopModel) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _)).HoldsAx (Classicism.Meta.AxiomSet.independence _)

/-- `full-two-object-chain-free-loop-sigma-true-atom`: Infinity Schema (type t) fails. -/
def Models.full_two_object_chain_free_loop_sigma_true_atom.infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.chainLoopModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.chainLoopModel).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `full-two-object-chain-free-loop-sigma-true-atom`: Axiom of Infinity (type t) fails. -/
def Models.full_two_object_chain_free_loop_sigma_true_atom.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.chainLoopModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.chainLoopModel).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `full-two-object-chain-free-loop-sigma-true-atom`: □Atomicity holds. -/
def Models.full_two_object_chain_free_loop_sigma_true_atom.necessary_atomicity_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.chainLoopModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.chainLoopModel).HoldsAx Classicism.P.NecAtomicity.schemaIn

/-- `full-two-object-chain-free-loop-sigma-true-atom`: □Rigid Comprehension holds. -/
def Models.full_two_object_chain_free_loop_sigma_true_atom.necessary_rigid_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.chainLoopModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.chainLoopModel).HoldsAx Classicism.P.NecRigidComprehension.schemaIn

/-- `full-two-object-chain-free-loop-sigma-true-atom`: Truths are ND-necessary holds. -/
def Models.full_two_object_chain_free_loop_sigma_true_atom.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Intensional.SmallFull.chainLoopModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.chainLoopModel).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `full-two-object-chain-free-loop-sigma-true-atom`: Strong Atomicity (type t) fails. -/
def Models.full_two_object_chain_free_loop_sigma_true_atom.strong_atomicity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.chainLoopModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.chainLoopModel).HoldsAx Classicism.P.StrongAtomicityT.schemaIn

/-- `full-two-object-chain-free-loop-sigma-true-atom`: Fregean Axiom fails. -/
def Models.full_two_object_chain_free_loop_sigma_true_atom.fregean_axiom : Prop :=
  (Classicism.Meta.Intensional.SmallFull.chainLoopModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.chainLoopModel).HoldsAx Classicism.P.FregeanAxiom.schemaIn

/-- `full-two-object-chain-free-loop-sigma-true-atom`: Infinity Schema (type e) fails. -/
def Models.full_two_object_chain_free_loop_sigma_true_atom.infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.chainLoopModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.chainLoopModel).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- `full-two-object-chain-free-loop-sigma-true-atom`: Axiom of Infinity (type e) fails. -/
def Models.full_two_object_chain_free_loop_sigma_true_atom.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.chainLoopModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.chainLoopModel).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `full-two-object-chain-free-loop-sigma-true-atom`: Possible Infinity (type e) fails. -/
def Models.full_two_object_chain_free_loop_sigma_true_atom.possible_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.chainLoopModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.chainLoopModel).HoldsAx Classicism.P.PossibleInfinityE.schemaIn

/-- `full-two-object-chain-free-loop-sigma-true-atom`: Potential Infinity (type e) fails. -/
def Models.full_two_object_chain_free_loop_sigma_true_atom.potential_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.chainLoopModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.chainLoopModel).HoldsAx Classicism.P.PotentialInfinityE.schemaIn

/-- `full-two-object-chain-free-loop-sigma-true-atom`: □Relational Choice holds. -/
def Models.full_two_object_chain_free_loop_sigma_true_atom.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.chainLoopModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.chainLoopModel).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `full-two-object-chain-free-loop-sigma-true-atom`: Relational Choice holds. -/
def Models.full_two_object_chain_free_loop_sigma_true_atom.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.chainLoopModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.chainLoopModel).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `full-two-object-chain-free-loop-sigma-true-atom`: Transversal Choice holds. -/
def Models.full_two_object_chain_free_loop_sigma_true_atom.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.chainLoopModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.chainLoopModel).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `full-two-object-chain-free-loop-sigma-true-atom`: ND (type t) fails. -/
def Models.full_two_object_chain_free_loop_sigma_true_atom.distinctness_necessary_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.chainLoopModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.chainLoopModel).HoldsAx Classicism.P.NecessityOfDistinctnessT.schemaIn

/-- `full-two-object-chain-free-loop-individuals-fixed-infinite`: Infinity Schema (type t) fails. -/
def Models.full_two_object_chain_free_loop_individuals_fixed_infinite.infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.chainLoopNatModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.chainLoopNatModel).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `full-two-object-chain-free-loop-individuals-fixed-infinite`: Axiom of Infinity (type t) fails. -/
def Models.full_two_object_chain_free_loop_individuals_fixed_infinite.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.chainLoopNatModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.chainLoopNatModel).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `full-two-object-chain-free-loop-individuals-fixed-infinite`: □Atomicity holds. -/
def Models.full_two_object_chain_free_loop_individuals_fixed_infinite.necessary_atomicity_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.chainLoopNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.chainLoopNatModel).HoldsAx Classicism.P.NecAtomicity.schemaIn

/-- `full-two-object-chain-free-loop-individuals-fixed-infinite`: □Rigid Comprehension holds. -/
def Models.full_two_object_chain_free_loop_individuals_fixed_infinite.necessary_rigid_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.chainLoopNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.chainLoopNatModel).HoldsAx Classicism.P.NecRigidComprehension.schemaIn

/-- `full-two-object-chain-free-loop-individuals-fixed-infinite`: Axiom of Infinity (type e) holds. -/
def Models.full_two_object_chain_free_loop_individuals_fixed_infinite.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.chainLoopNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.chainLoopNatModel).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `full-two-object-chain-free-loop-individuals-fixed-infinite`: Infinity Schema (type e) holds. -/
def Models.full_two_object_chain_free_loop_individuals_fixed_infinite.infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.chainLoopNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.chainLoopNatModel).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- `full-two-object-chain-free-loop-individuals-fixed-infinite`: Truths are ND-necessary holds. -/
def Models.full_two_object_chain_free_loop_individuals_fixed_infinite.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Intensional.SmallFull.chainLoopNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.chainLoopNatModel).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `full-two-object-chain-free-loop-individuals-fixed-infinite`: Strong Atomicity (type t) fails. -/
def Models.full_two_object_chain_free_loop_individuals_fixed_infinite.strong_atomicity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.chainLoopNatModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.chainLoopNatModel).HoldsAx Classicism.P.StrongAtomicityT.schemaIn

/-- `full-two-object-chain-free-loop-individuals-fixed-infinite`: Fregean Axiom fails. -/
def Models.full_two_object_chain_free_loop_individuals_fixed_infinite.fregean_axiom : Prop :=
  (Classicism.Meta.Intensional.SmallFull.chainLoopNatModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.chainLoopNatModel).HoldsAx Classicism.P.FregeanAxiom.schemaIn

/-- `full-two-object-chain-free-loop-individuals-fixed-infinite`: □Relational Choice holds. -/
def Models.full_two_object_chain_free_loop_individuals_fixed_infinite.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.chainLoopNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.chainLoopNatModel).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `full-two-object-chain-free-loop-individuals-fixed-infinite`: Relational Choice holds. -/
def Models.full_two_object_chain_free_loop_individuals_fixed_infinite.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.chainLoopNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.chainLoopNatModel).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `full-two-object-chain-free-loop-individuals-fixed-infinite`: Transversal Choice holds. -/
def Models.full_two_object_chain_free_loop_individuals_fixed_infinite.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.chainLoopNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.chainLoopNatModel).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `full-two-object-chain-free-loop-individuals-fixed-infinite`: ND (type t) fails. -/
def Models.full_two_object_chain_free_loop_individuals_fixed_infinite.distinctness_necessary_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.chainLoopNatModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.chainLoopNatModel).HoldsAx Classicism.P.NecessityOfDistinctnessT.schemaIn

/-- `full-two-object-chain-free-loop-individuals-fixed-infinite`: Independence (signature Σ) fails. -/
def Models.full_two_object_chain_free_loop_individuals_fixed_infinite.independence_signature_r : Prop :=
  (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SmallFull.chainLoopNatModel) (Classicism.Meta.Intensional.SmallFull.fullModel_isModel _ _ _)).Admitted ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SmallFull.chainLoopNatModel) (Classicism.Meta.Intensional.SmallFull.fullModel_isModel _ _ _)).IsModel ∧ ¬ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SmallFull.chainLoopNatModel) (Classicism.Meta.Intensional.SmallFull.fullModel_isModel _ _ _)).HoldsAx (Classicism.Meta.AxiomSet.independence _)

/-- `full-two-object-chain-free-loop-individuals-fixed-infinite-sigma-true-atom`: Infinity Schema (type t) fails. -/
def Models.full_two_object_chain_free_loop_individuals_fixed_infinite_sigma_true_atom.infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.chainLoopNatModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.chainLoopNatModel).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `full-two-object-chain-free-loop-individuals-fixed-infinite-sigma-true-atom`: Axiom of Infinity (type t) fails. -/
def Models.full_two_object_chain_free_loop_individuals_fixed_infinite_sigma_true_atom.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.chainLoopNatModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.chainLoopNatModel).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `full-two-object-chain-free-loop-individuals-fixed-infinite-sigma-true-atom`: □Atomicity holds. -/
def Models.full_two_object_chain_free_loop_individuals_fixed_infinite_sigma_true_atom.necessary_atomicity_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.chainLoopNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.chainLoopNatModel).HoldsAx Classicism.P.NecAtomicity.schemaIn

/-- `full-two-object-chain-free-loop-individuals-fixed-infinite-sigma-true-atom`: □Rigid Comprehension holds. -/
def Models.full_two_object_chain_free_loop_individuals_fixed_infinite_sigma_true_atom.necessary_rigid_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.chainLoopNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.chainLoopNatModel).HoldsAx Classicism.P.NecRigidComprehension.schemaIn

/-- `full-two-object-chain-free-loop-individuals-fixed-infinite-sigma-true-atom`: Axiom of Infinity (type e) holds. -/
def Models.full_two_object_chain_free_loop_individuals_fixed_infinite_sigma_true_atom.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.chainLoopNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.chainLoopNatModel).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `full-two-object-chain-free-loop-individuals-fixed-infinite-sigma-true-atom`: Infinity Schema (type e) holds. -/
def Models.full_two_object_chain_free_loop_individuals_fixed_infinite_sigma_true_atom.infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.chainLoopNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.chainLoopNatModel).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- `full-two-object-chain-free-loop-individuals-fixed-infinite-sigma-true-atom`: Truths are ND-necessary holds. -/
def Models.full_two_object_chain_free_loop_individuals_fixed_infinite_sigma_true_atom.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Intensional.SmallFull.chainLoopNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.chainLoopNatModel).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `full-two-object-chain-free-loop-individuals-fixed-infinite-sigma-true-atom`: Strong Atomicity (type t) fails. -/
def Models.full_two_object_chain_free_loop_individuals_fixed_infinite_sigma_true_atom.strong_atomicity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.chainLoopNatModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.chainLoopNatModel).HoldsAx Classicism.P.StrongAtomicityT.schemaIn

/-- `full-two-object-chain-free-loop-individuals-fixed-infinite-sigma-true-atom`: Fregean Axiom fails. -/
def Models.full_two_object_chain_free_loop_individuals_fixed_infinite_sigma_true_atom.fregean_axiom : Prop :=
  (Classicism.Meta.Intensional.SmallFull.chainLoopNatModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.chainLoopNatModel).HoldsAx Classicism.P.FregeanAxiom.schemaIn

/-- `full-two-object-chain-free-loop-individuals-fixed-infinite-sigma-true-atom`: □Relational Choice holds. -/
def Models.full_two_object_chain_free_loop_individuals_fixed_infinite_sigma_true_atom.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.chainLoopNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.chainLoopNatModel).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `full-two-object-chain-free-loop-individuals-fixed-infinite-sigma-true-atom`: Relational Choice holds. -/
def Models.full_two_object_chain_free_loop_individuals_fixed_infinite_sigma_true_atom.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.chainLoopNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.chainLoopNatModel).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `full-two-object-chain-free-loop-individuals-fixed-infinite-sigma-true-atom`: Transversal Choice holds. -/
def Models.full_two_object_chain_free_loop_individuals_fixed_infinite_sigma_true_atom.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.chainLoopNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.chainLoopNatModel).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `full-two-object-chain-free-loop-individuals-fixed-infinite-sigma-true-atom`: ND (type t) fails. -/
def Models.full_two_object_chain_free_loop_individuals_fixed_infinite_sigma_true_atom.distinctness_necessary_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.chainLoopNatModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.chainLoopNatModel).HoldsAx Classicism.P.NecessityOfDistinctnessT.schemaIn

/-- `full-two-object-double-retraction`: .2 holds. -/
def Models.full_two_object_double_retraction.modal_dot_two : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).IsModel ∧ (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).HoldsAx Classicism.P.DotTwo.schemaIn

/-- `full-two-object-double-retraction`: Possible Infinity (type t) fails. -/
def Models.full_two_object_double_retraction.possible_infinity_t : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).IsModel ∧ ¬ (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).HoldsAx Classicism.P.PossibleInfinityT.schemaIn

/-- `full-two-object-double-retraction`: Infinity Schema (type t) fails. -/
def Models.full_two_object_double_retraction.infinity_t : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).IsModel ∧ ¬ (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `full-two-object-double-retraction`: Axiom of Infinity (type t) fails. -/
def Models.full_two_object_double_retraction.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).IsModel ∧ ¬ (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `full-two-object-double-retraction`: □Atomicity holds. -/
def Models.full_two_object_double_retraction.necessary_atomicity_r : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).IsModel ∧ (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).HoldsAx Classicism.P.NecAtomicity.schemaIn

/-- `full-two-object-double-retraction`: □Rigid Comprehension holds. -/
def Models.full_two_object_double_retraction.necessary_rigid_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).IsModel ∧ (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).HoldsAx Classicism.P.NecRigidComprehension.schemaIn

/-- `full-two-object-double-retraction`: □Intensional Choice holds. -/
def Models.full_two_object_double_retraction.necessary_intensional_choice_r : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).IsModel ∧ (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).HoldsAx Classicism.P.NecIntensionalChoice.schemaIn

/-- `full-two-object-double-retraction`: Truths are ND-necessary fails. -/
def Models.full_two_object_double_retraction.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).IsModel ∧ ¬ (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `full-two-object-double-retraction`: □Relational Choice holds. -/
def Models.full_two_object_double_retraction.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).IsModel ∧ (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `full-two-object-double-retraction`: □Transversal Choice holds. -/
def Models.full_two_object_double_retraction.necessary_transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).IsModel ∧ (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).HoldsAx Classicism.P.NecTransversalChoice.schemaIn

/-- `full-two-object-double-retraction`: Strong Atomicity (type t) fails. -/
def Models.full_two_object_double_retraction.strong_atomicity_t : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).IsModel ∧ ¬ (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).HoldsAx Classicism.P.StrongAtomicityT.schemaIn

/-- `full-two-object-double-retraction`: Fregean Axiom fails. -/
def Models.full_two_object_double_retraction.fregean_axiom : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).IsModel ∧ ¬ (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).HoldsAx Classicism.P.FregeanAxiom.schemaIn

/-- `full-two-object-double-retraction`: Infinity Schema (type e) fails. -/
def Models.full_two_object_double_retraction.infinity_e : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).IsModel ∧ ¬ (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- `full-two-object-double-retraction`: Axiom of Infinity (type e) fails. -/
def Models.full_two_object_double_retraction.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).IsModel ∧ ¬ (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `full-two-object-double-retraction`: Possible Infinity (type e) fails. -/
def Models.full_two_object_double_retraction.possible_infinity_e : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).IsModel ∧ ¬ (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).HoldsAx Classicism.P.PossibleInfinityE.schemaIn

/-- `full-two-object-double-retraction`: Potential Infinity (type e) fails. -/
def Models.full_two_object_double_retraction.potential_infinity_e : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).IsModel ∧ ¬ (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).HoldsAx Classicism.P.PotentialInfinityE.schemaIn

/-- `full-two-object-double-retraction`: Relational Choice holds. -/
def Models.full_two_object_double_retraction.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).IsModel ∧ (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `full-two-object-double-retraction`: ND holds. -/
def Models.full_two_object_double_retraction.distinctness_necessary_r : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).IsModel ∧ (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).HoldsAx Classicism.P.NecessityOfDistinctness.schemaIn

/-- `full-two-object-double-retraction`: McKinsey fails. -/
def Models.full_two_object_double_retraction.mckinsey : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).IsModel ∧ ¬ (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).HoldsAx Classicism.P.McKinsey.schemaIn

/-- `full-two-object-double-retraction`: Rigid Power holds. -/
def Models.full_two_object_double_retraction.rigid_power_r : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).IsModel ∧ (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).HoldsAx Classicism.P.RigidPower.schemaIn

/-- `full-two-object-double-retraction`: □Rigid Power holds. -/
def Models.full_two_object_double_retraction.necessary_rigid_power_r : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).IsModel ∧ (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).HoldsAx Classicism.P.NecRigidPower.schemaIn

/-- `full-two-object-double-retraction`: Strong Actuality fails. -/
def Models.full_two_object_double_retraction.strong_actuality : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).IsModel ∧ ¬ (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).HoldsAx Classicism.P.StrongActuality.schemaIn

/-- `full-two-object-double-retraction`: Transversal Choice holds. -/
def Models.full_two_object_double_retraction.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).IsModel ∧ (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `full-two-object-double-retraction`: □.2 fails. -/
def Models.full_two_object_double_retraction.necessary_modal_dot_two : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).IsModel ∧ ¬ (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).HoldsAx Classicism.P.NecDotTwo.schemaIn

/-- `full-two-object-double-retraction`: Independence (signature Σ) fails. -/
def Models.full_two_object_double_retraction.independence_signature_r : Prop :=
  (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.FullActionModels.doubleRetraction) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _)).Admitted ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.FullActionModels.doubleRetraction) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _)).IsModel ∧ ¬ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.FullActionModels.doubleRetraction) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _)).HoldsAx (Classicism.Meta.AxiomSet.independence _)

/-- `full-two-object-double-retraction-sigma-true-atom`: .2 holds. -/
def Models.full_two_object_double_retraction_sigma_true_atom.modal_dot_two : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).IsModel ∧ (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).HoldsAx Classicism.P.DotTwo.schemaIn

/-- `full-two-object-double-retraction-sigma-true-atom`: Possible Infinity (type t) fails. -/
def Models.full_two_object_double_retraction_sigma_true_atom.possible_infinity_t : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).IsModel ∧ ¬ (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).HoldsAx Classicism.P.PossibleInfinityT.schemaIn

/-- `full-two-object-double-retraction-sigma-true-atom`: Infinity Schema (type t) fails. -/
def Models.full_two_object_double_retraction_sigma_true_atom.infinity_t : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).IsModel ∧ ¬ (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `full-two-object-double-retraction-sigma-true-atom`: Axiom of Infinity (type t) fails. -/
def Models.full_two_object_double_retraction_sigma_true_atom.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).IsModel ∧ ¬ (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `full-two-object-double-retraction-sigma-true-atom`: □Atomicity holds. -/
def Models.full_two_object_double_retraction_sigma_true_atom.necessary_atomicity_r : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).IsModel ∧ (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).HoldsAx Classicism.P.NecAtomicity.schemaIn

/-- `full-two-object-double-retraction-sigma-true-atom`: □Rigid Comprehension holds. -/
def Models.full_two_object_double_retraction_sigma_true_atom.necessary_rigid_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).IsModel ∧ (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).HoldsAx Classicism.P.NecRigidComprehension.schemaIn

/-- `full-two-object-double-retraction-sigma-true-atom`: □Intensional Choice holds. -/
def Models.full_two_object_double_retraction_sigma_true_atom.necessary_intensional_choice_r : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).IsModel ∧ (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).HoldsAx Classicism.P.NecIntensionalChoice.schemaIn

/-- `full-two-object-double-retraction-sigma-true-atom`: Truths are ND-necessary fails. -/
def Models.full_two_object_double_retraction_sigma_true_atom.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).IsModel ∧ ¬ (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `full-two-object-double-retraction-sigma-true-atom`: □Relational Choice holds. -/
def Models.full_two_object_double_retraction_sigma_true_atom.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).IsModel ∧ (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `full-two-object-double-retraction-sigma-true-atom`: □Transversal Choice holds. -/
def Models.full_two_object_double_retraction_sigma_true_atom.necessary_transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).IsModel ∧ (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).HoldsAx Classicism.P.NecTransversalChoice.schemaIn

/-- `full-two-object-double-retraction-sigma-true-atom`: Strong Atomicity (type t) fails. -/
def Models.full_two_object_double_retraction_sigma_true_atom.strong_atomicity_t : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).IsModel ∧ ¬ (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).HoldsAx Classicism.P.StrongAtomicityT.schemaIn

/-- `full-two-object-double-retraction-sigma-true-atom`: Fregean Axiom fails. -/
def Models.full_two_object_double_retraction_sigma_true_atom.fregean_axiom : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).IsModel ∧ ¬ (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).HoldsAx Classicism.P.FregeanAxiom.schemaIn

/-- `full-two-object-double-retraction-sigma-true-atom`: Infinity Schema (type e) fails. -/
def Models.full_two_object_double_retraction_sigma_true_atom.infinity_e : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).IsModel ∧ ¬ (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- `full-two-object-double-retraction-sigma-true-atom`: Axiom of Infinity (type e) fails. -/
def Models.full_two_object_double_retraction_sigma_true_atom.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).IsModel ∧ ¬ (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `full-two-object-double-retraction-sigma-true-atom`: Possible Infinity (type e) fails. -/
def Models.full_two_object_double_retraction_sigma_true_atom.possible_infinity_e : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).IsModel ∧ ¬ (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).HoldsAx Classicism.P.PossibleInfinityE.schemaIn

/-- `full-two-object-double-retraction-sigma-true-atom`: Potential Infinity (type e) fails. -/
def Models.full_two_object_double_retraction_sigma_true_atom.potential_infinity_e : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).IsModel ∧ ¬ (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).HoldsAx Classicism.P.PotentialInfinityE.schemaIn

/-- `full-two-object-double-retraction-sigma-true-atom`: Relational Choice holds. -/
def Models.full_two_object_double_retraction_sigma_true_atom.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).IsModel ∧ (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `full-two-object-double-retraction-sigma-true-atom`: ND holds. -/
def Models.full_two_object_double_retraction_sigma_true_atom.distinctness_necessary_r : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).IsModel ∧ (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).HoldsAx Classicism.P.NecessityOfDistinctness.schemaIn

/-- `full-two-object-double-retraction-sigma-true-atom`: McKinsey fails. -/
def Models.full_two_object_double_retraction_sigma_true_atom.mckinsey : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).IsModel ∧ ¬ (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).HoldsAx Classicism.P.McKinsey.schemaIn

/-- `full-two-object-double-retraction-sigma-true-atom`: Rigid Power holds. -/
def Models.full_two_object_double_retraction_sigma_true_atom.rigid_power_r : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).IsModel ∧ (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).HoldsAx Classicism.P.RigidPower.schemaIn

/-- `full-two-object-double-retraction-sigma-true-atom`: □Rigid Power holds. -/
def Models.full_two_object_double_retraction_sigma_true_atom.necessary_rigid_power_r : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).IsModel ∧ (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).HoldsAx Classicism.P.NecRigidPower.schemaIn

/-- `full-two-object-double-retraction-sigma-true-atom`: Strong Actuality fails. -/
def Models.full_two_object_double_retraction_sigma_true_atom.strong_actuality : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).IsModel ∧ ¬ (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).HoldsAx Classicism.P.StrongActuality.schemaIn

/-- `full-two-object-double-retraction-sigma-true-atom`: Transversal Choice holds. -/
def Models.full_two_object_double_retraction_sigma_true_atom.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).IsModel ∧ (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `full-two-object-double-retraction-sigma-true-atom`: □.2 fails. -/
def Models.full_two_object_double_retraction_sigma_true_atom.necessary_modal_dot_two : Prop :=
  (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).IsModel ∧ ¬ (Classicism.Meta.Intensional.FullActionModels.doubleRetraction).HoldsAx Classicism.P.NecDotTwo.schemaIn

/-- `full-three-object-fork`: Possible Infinity (type t) fails. -/
def Models.full_three_object_fork.possible_infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.forkModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.forkModel).HoldsAx Classicism.P.PossibleInfinityT.schemaIn

/-- `full-three-object-fork`: Infinity Schema (type t) fails. -/
def Models.full_three_object_fork.infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.forkModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.forkModel).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `full-three-object-fork`: Axiom of Infinity (type t) fails. -/
def Models.full_three_object_fork.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.forkModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.forkModel).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `full-three-object-fork`: □Atomicity holds. -/
def Models.full_three_object_fork.necessary_atomicity_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.forkModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.forkModel).HoldsAx Classicism.P.NecAtomicity.schemaIn

/-- `full-three-object-fork`: □Rigid Comprehension holds. -/
def Models.full_three_object_fork.necessary_rigid_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.forkModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.forkModel).HoldsAx Classicism.P.NecRigidComprehension.schemaIn

/-- `full-three-object-fork`: Truths are ND-necessary holds. -/
def Models.full_three_object_fork.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Intensional.SmallFull.forkModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.forkModel).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `full-three-object-fork`: Strong Atomicity (type t) fails. -/
def Models.full_three_object_fork.strong_atomicity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.forkModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.forkModel).HoldsAx Classicism.P.StrongAtomicityT.schemaIn

/-- `full-three-object-fork`: Fregean Axiom fails. -/
def Models.full_three_object_fork.fregean_axiom : Prop :=
  (Classicism.Meta.Intensional.SmallFull.forkModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.forkModel).HoldsAx Classicism.P.FregeanAxiom.schemaIn

/-- `full-three-object-fork`: Infinity Schema (type e) fails. -/
def Models.full_three_object_fork.infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.forkModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.forkModel).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- `full-three-object-fork`: Axiom of Infinity (type e) fails. -/
def Models.full_three_object_fork.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.forkModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.forkModel).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `full-three-object-fork`: Possible Infinity (type e) fails. -/
def Models.full_three_object_fork.possible_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.forkModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.forkModel).HoldsAx Classicism.P.PossibleInfinityE.schemaIn

/-- `full-three-object-fork`: Potential Infinity (type e) fails. -/
def Models.full_three_object_fork.potential_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.forkModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.forkModel).HoldsAx Classicism.P.PotentialInfinityE.schemaIn

/-- `full-three-object-fork`: □Relational Choice holds. -/
def Models.full_three_object_fork.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.forkModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.forkModel).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `full-three-object-fork`: Relational Choice holds. -/
def Models.full_three_object_fork.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.forkModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.forkModel).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `full-three-object-fork`: Strong Actuality holds. -/
def Models.full_three_object_fork.strong_actuality : Prop :=
  (Classicism.Meta.Intensional.SmallFull.forkModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.forkModel).HoldsAx Classicism.P.StrongActuality.schemaIn

/-- `full-three-object-fork`: □Strong Actuality holds. -/
def Models.full_three_object_fork.necessary_strong_actuality : Prop :=
  (Classicism.Meta.Intensional.SmallFull.forkModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.forkModel).HoldsAx Classicism.P.NecStrongActuality.schemaIn

/-- `full-three-object-fork`: Transversal Choice holds. -/
def Models.full_three_object_fork.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.forkModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.forkModel).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `full-three-object-fork`: ND (type t) fails. -/
def Models.full_three_object_fork.distinctness_necessary_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.forkModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.forkModel).HoldsAx Classicism.P.NecessityOfDistinctnessT.schemaIn

/-- `full-three-object-fork`: Independence (signature Σ) fails. -/
def Models.full_three_object_fork.independence_signature_r : Prop :=
  (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SmallFull.forkModel) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _)).Admitted ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SmallFull.forkModel) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _)).IsModel ∧ ¬ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SmallFull.forkModel) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _)).HoldsAx (Classicism.Meta.AxiomSet.independence _)

/-- `full-three-object-fork-sigma-true-atom`: Possible Infinity (type t) fails. -/
def Models.full_three_object_fork_sigma_true_atom.possible_infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.forkModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.forkModel).HoldsAx Classicism.P.PossibleInfinityT.schemaIn

/-- `full-three-object-fork-sigma-true-atom`: Infinity Schema (type t) fails. -/
def Models.full_three_object_fork_sigma_true_atom.infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.forkModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.forkModel).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `full-three-object-fork-sigma-true-atom`: Axiom of Infinity (type t) fails. -/
def Models.full_three_object_fork_sigma_true_atom.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.forkModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.forkModel).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `full-three-object-fork-sigma-true-atom`: □Atomicity holds. -/
def Models.full_three_object_fork_sigma_true_atom.necessary_atomicity_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.forkModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.forkModel).HoldsAx Classicism.P.NecAtomicity.schemaIn

/-- `full-three-object-fork-sigma-true-atom`: □Rigid Comprehension holds. -/
def Models.full_three_object_fork_sigma_true_atom.necessary_rigid_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.forkModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.forkModel).HoldsAx Classicism.P.NecRigidComprehension.schemaIn

/-- `full-three-object-fork-sigma-true-atom`: Truths are ND-necessary holds. -/
def Models.full_three_object_fork_sigma_true_atom.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Intensional.SmallFull.forkModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.forkModel).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `full-three-object-fork-sigma-true-atom`: Strong Atomicity (type t) fails. -/
def Models.full_three_object_fork_sigma_true_atom.strong_atomicity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.forkModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.forkModel).HoldsAx Classicism.P.StrongAtomicityT.schemaIn

/-- `full-three-object-fork-sigma-true-atom`: Fregean Axiom fails. -/
def Models.full_three_object_fork_sigma_true_atom.fregean_axiom : Prop :=
  (Classicism.Meta.Intensional.SmallFull.forkModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.forkModel).HoldsAx Classicism.P.FregeanAxiom.schemaIn

/-- `full-three-object-fork-sigma-true-atom`: Infinity Schema (type e) fails. -/
def Models.full_three_object_fork_sigma_true_atom.infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.forkModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.forkModel).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- `full-three-object-fork-sigma-true-atom`: Axiom of Infinity (type e) fails. -/
def Models.full_three_object_fork_sigma_true_atom.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.forkModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.forkModel).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `full-three-object-fork-sigma-true-atom`: Possible Infinity (type e) fails. -/
def Models.full_three_object_fork_sigma_true_atom.possible_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.forkModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.forkModel).HoldsAx Classicism.P.PossibleInfinityE.schemaIn

/-- `full-three-object-fork-sigma-true-atom`: Potential Infinity (type e) fails. -/
def Models.full_three_object_fork_sigma_true_atom.potential_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.forkModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.forkModel).HoldsAx Classicism.P.PotentialInfinityE.schemaIn

/-- `full-three-object-fork-sigma-true-atom`: □Relational Choice holds. -/
def Models.full_three_object_fork_sigma_true_atom.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.forkModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.forkModel).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `full-three-object-fork-sigma-true-atom`: Relational Choice holds. -/
def Models.full_three_object_fork_sigma_true_atom.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.forkModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.forkModel).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `full-three-object-fork-sigma-true-atom`: Strong Actuality holds. -/
def Models.full_three_object_fork_sigma_true_atom.strong_actuality : Prop :=
  (Classicism.Meta.Intensional.SmallFull.forkModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.forkModel).HoldsAx Classicism.P.StrongActuality.schemaIn

/-- `full-three-object-fork-sigma-true-atom`: □Strong Actuality holds. -/
def Models.full_three_object_fork_sigma_true_atom.necessary_strong_actuality : Prop :=
  (Classicism.Meta.Intensional.SmallFull.forkModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.forkModel).HoldsAx Classicism.P.NecStrongActuality.schemaIn

/-- `full-three-object-fork-sigma-true-atom`: Transversal Choice holds. -/
def Models.full_three_object_fork_sigma_true_atom.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.forkModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.forkModel).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `full-three-object-fork-sigma-true-atom`: ND (type t) fails. -/
def Models.full_three_object_fork_sigma_true_atom.distinctness_necessary_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.forkModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.forkModel).HoldsAx Classicism.P.NecessityOfDistinctnessT.schemaIn

/-- `full-three-object-fork-individuals-fixed-infinite`: Possible Infinity (type t) fails. -/
def Models.full_three_object_fork_individuals_fixed_infinite.possible_infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.forkNatModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.forkNatModel).HoldsAx Classicism.P.PossibleInfinityT.schemaIn

/-- `full-three-object-fork-individuals-fixed-infinite`: Infinity Schema (type t) fails. -/
def Models.full_three_object_fork_individuals_fixed_infinite.infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.forkNatModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.forkNatModel).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `full-three-object-fork-individuals-fixed-infinite`: Axiom of Infinity (type t) fails. -/
def Models.full_three_object_fork_individuals_fixed_infinite.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.forkNatModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.forkNatModel).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `full-three-object-fork-individuals-fixed-infinite`: □Atomicity holds. -/
def Models.full_three_object_fork_individuals_fixed_infinite.necessary_atomicity_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.forkNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.forkNatModel).HoldsAx Classicism.P.NecAtomicity.schemaIn

/-- `full-three-object-fork-individuals-fixed-infinite`: □Rigid Comprehension holds. -/
def Models.full_three_object_fork_individuals_fixed_infinite.necessary_rigid_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.forkNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.forkNatModel).HoldsAx Classicism.P.NecRigidComprehension.schemaIn

/-- `full-three-object-fork-individuals-fixed-infinite`: Axiom of Infinity (type e) holds. -/
def Models.full_three_object_fork_individuals_fixed_infinite.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.forkNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.forkNatModel).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `full-three-object-fork-individuals-fixed-infinite`: Infinity Schema (type e) holds. -/
def Models.full_three_object_fork_individuals_fixed_infinite.infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.forkNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.forkNatModel).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- `full-three-object-fork-individuals-fixed-infinite`: Truths are ND-necessary holds. -/
def Models.full_three_object_fork_individuals_fixed_infinite.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Intensional.SmallFull.forkNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.forkNatModel).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `full-three-object-fork-individuals-fixed-infinite`: Strong Atomicity (type t) fails. -/
def Models.full_three_object_fork_individuals_fixed_infinite.strong_atomicity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.forkNatModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.forkNatModel).HoldsAx Classicism.P.StrongAtomicityT.schemaIn

/-- `full-three-object-fork-individuals-fixed-infinite`: Fregean Axiom fails. -/
def Models.full_three_object_fork_individuals_fixed_infinite.fregean_axiom : Prop :=
  (Classicism.Meta.Intensional.SmallFull.forkNatModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.forkNatModel).HoldsAx Classicism.P.FregeanAxiom.schemaIn

/-- `full-three-object-fork-individuals-fixed-infinite`: □Relational Choice holds. -/
def Models.full_three_object_fork_individuals_fixed_infinite.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.forkNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.forkNatModel).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `full-three-object-fork-individuals-fixed-infinite`: Relational Choice holds. -/
def Models.full_three_object_fork_individuals_fixed_infinite.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.forkNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.forkNatModel).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `full-three-object-fork-individuals-fixed-infinite`: Strong Actuality holds. -/
def Models.full_three_object_fork_individuals_fixed_infinite.strong_actuality : Prop :=
  (Classicism.Meta.Intensional.SmallFull.forkNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.forkNatModel).HoldsAx Classicism.P.StrongActuality.schemaIn

/-- `full-three-object-fork-individuals-fixed-infinite`: □Strong Actuality holds. -/
def Models.full_three_object_fork_individuals_fixed_infinite.necessary_strong_actuality : Prop :=
  (Classicism.Meta.Intensional.SmallFull.forkNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.forkNatModel).HoldsAx Classicism.P.NecStrongActuality.schemaIn

/-- `full-three-object-fork-individuals-fixed-infinite`: Transversal Choice holds. -/
def Models.full_three_object_fork_individuals_fixed_infinite.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.forkNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.forkNatModel).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `full-three-object-fork-individuals-fixed-infinite`: ND (type t) fails. -/
def Models.full_three_object_fork_individuals_fixed_infinite.distinctness_necessary_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.forkNatModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.forkNatModel).HoldsAx Classicism.P.NecessityOfDistinctnessT.schemaIn

/-- `full-three-object-fork-individuals-fixed-infinite`: Independence (signature Σ) fails. -/
def Models.full_three_object_fork_individuals_fixed_infinite.independence_signature_r : Prop :=
  (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SmallFull.forkNatModel) (Classicism.Meta.Intensional.SmallFull.fullModel_isModel _ _ _)).Admitted ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SmallFull.forkNatModel) (Classicism.Meta.Intensional.SmallFull.fullModel_isModel _ _ _)).IsModel ∧ ¬ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SmallFull.forkNatModel) (Classicism.Meta.Intensional.SmallFull.fullModel_isModel _ _ _)).HoldsAx (Classicism.Meta.AxiomSet.independence _)

/-- `full-three-object-fork-individuals-fixed-infinite-sigma-true-atom`: Possible Infinity (type t) fails. -/
def Models.full_three_object_fork_individuals_fixed_infinite_sigma_true_atom.possible_infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.forkNatModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.forkNatModel).HoldsAx Classicism.P.PossibleInfinityT.schemaIn

/-- `full-three-object-fork-individuals-fixed-infinite-sigma-true-atom`: Infinity Schema (type t) fails. -/
def Models.full_three_object_fork_individuals_fixed_infinite_sigma_true_atom.infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.forkNatModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.forkNatModel).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `full-three-object-fork-individuals-fixed-infinite-sigma-true-atom`: Axiom of Infinity (type t) fails. -/
def Models.full_three_object_fork_individuals_fixed_infinite_sigma_true_atom.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.forkNatModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.forkNatModel).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `full-three-object-fork-individuals-fixed-infinite-sigma-true-atom`: □Atomicity holds. -/
def Models.full_three_object_fork_individuals_fixed_infinite_sigma_true_atom.necessary_atomicity_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.forkNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.forkNatModel).HoldsAx Classicism.P.NecAtomicity.schemaIn

/-- `full-three-object-fork-individuals-fixed-infinite-sigma-true-atom`: □Rigid Comprehension holds. -/
def Models.full_three_object_fork_individuals_fixed_infinite_sigma_true_atom.necessary_rigid_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.forkNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.forkNatModel).HoldsAx Classicism.P.NecRigidComprehension.schemaIn

/-- `full-three-object-fork-individuals-fixed-infinite-sigma-true-atom`: Axiom of Infinity (type e) holds. -/
def Models.full_three_object_fork_individuals_fixed_infinite_sigma_true_atom.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.forkNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.forkNatModel).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `full-three-object-fork-individuals-fixed-infinite-sigma-true-atom`: Infinity Schema (type e) holds. -/
def Models.full_three_object_fork_individuals_fixed_infinite_sigma_true_atom.infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.forkNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.forkNatModel).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- `full-three-object-fork-individuals-fixed-infinite-sigma-true-atom`: Truths are ND-necessary holds. -/
def Models.full_three_object_fork_individuals_fixed_infinite_sigma_true_atom.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Intensional.SmallFull.forkNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.forkNatModel).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `full-three-object-fork-individuals-fixed-infinite-sigma-true-atom`: Strong Atomicity (type t) fails. -/
def Models.full_three_object_fork_individuals_fixed_infinite_sigma_true_atom.strong_atomicity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.forkNatModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.forkNatModel).HoldsAx Classicism.P.StrongAtomicityT.schemaIn

/-- `full-three-object-fork-individuals-fixed-infinite-sigma-true-atom`: Fregean Axiom fails. -/
def Models.full_three_object_fork_individuals_fixed_infinite_sigma_true_atom.fregean_axiom : Prop :=
  (Classicism.Meta.Intensional.SmallFull.forkNatModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.forkNatModel).HoldsAx Classicism.P.FregeanAxiom.schemaIn

/-- `full-three-object-fork-individuals-fixed-infinite-sigma-true-atom`: □Relational Choice holds. -/
def Models.full_three_object_fork_individuals_fixed_infinite_sigma_true_atom.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.forkNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.forkNatModel).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `full-three-object-fork-individuals-fixed-infinite-sigma-true-atom`: Relational Choice holds. -/
def Models.full_three_object_fork_individuals_fixed_infinite_sigma_true_atom.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.forkNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.forkNatModel).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `full-three-object-fork-individuals-fixed-infinite-sigma-true-atom`: Strong Actuality holds. -/
def Models.full_three_object_fork_individuals_fixed_infinite_sigma_true_atom.strong_actuality : Prop :=
  (Classicism.Meta.Intensional.SmallFull.forkNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.forkNatModel).HoldsAx Classicism.P.StrongActuality.schemaIn

/-- `full-three-object-fork-individuals-fixed-infinite-sigma-true-atom`: □Strong Actuality holds. -/
def Models.full_three_object_fork_individuals_fixed_infinite_sigma_true_atom.necessary_strong_actuality : Prop :=
  (Classicism.Meta.Intensional.SmallFull.forkNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.forkNatModel).HoldsAx Classicism.P.NecStrongActuality.schemaIn

/-- `full-three-object-fork-individuals-fixed-infinite-sigma-true-atom`: Transversal Choice holds. -/
def Models.full_three_object_fork_individuals_fixed_infinite_sigma_true_atom.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.forkNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.forkNatModel).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `full-three-object-fork-individuals-fixed-infinite-sigma-true-atom`: ND (type t) fails. -/
def Models.full_three_object_fork_individuals_fixed_infinite_sigma_true_atom.distinctness_necessary_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.forkNatModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.forkNatModel).HoldsAx Classicism.P.NecessityOfDistinctnessT.schemaIn

/-- `full-monoid-ac-equals-bc`: □Atomicity holds. -/
def Models.full_monoid_ac_equals_bc.necessary_atomicity_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).HoldsAx Classicism.P.NecAtomicity.schemaIn

/-- `full-monoid-ac-equals-bc`: □Rigid Comprehension holds. -/
def Models.full_monoid_ac_equals_bc.necessary_rigid_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).HoldsAx Classicism.P.NecRigidComprehension.schemaIn

/-- `full-monoid-ac-equals-bc`: Axiom of Infinity (type t) holds. -/
def Models.full_monoid_ac_equals_bc.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `full-monoid-ac-equals-bc`: Infinity Schema (type t) holds. -/
def Models.full_monoid_ac_equals_bc.infinity_t : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `full-monoid-ac-equals-bc`: Truths are ND-necessary holds. -/
def Models.full_monoid_ac_equals_bc.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `full-monoid-ac-equals-bc`: No Pure Contingency holds. -/
def Models.full_monoid_ac_equals_bc.no_pure_contingency_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.noContingency)

/-- `full-monoid-ac-equals-bc`: Strong Atomicity (type t) fails. -/
def Models.full_monoid_ac_equals_bc.strong_atomicity_t : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).HoldsAx Classicism.P.StrongAtomicityT.schemaIn

/-- `full-monoid-ac-equals-bc`: Fregean Axiom fails. -/
def Models.full_monoid_ac_equals_bc.fregean_axiom : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).HoldsAx Classicism.P.FregeanAxiom.schemaIn

/-- `full-monoid-ac-equals-bc`: Infinity Schema (type e) fails. -/
def Models.full_monoid_ac_equals_bc.infinity_e : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- `full-monoid-ac-equals-bc`: Axiom of Infinity (type e) fails. -/
def Models.full_monoid_ac_equals_bc.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `full-monoid-ac-equals-bc`: Possible Infinity (type e) fails. -/
def Models.full_monoid_ac_equals_bc.possible_infinity_e : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).HoldsAx Classicism.P.PossibleInfinityE.schemaIn

/-- `full-monoid-ac-equals-bc`: Potential Infinity (type e) fails. -/
def Models.full_monoid_ac_equals_bc.potential_infinity_e : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).HoldsAx Classicism.P.PotentialInfinityE.schemaIn

/-- `full-monoid-ac-equals-bc`: □Relational Choice holds. -/
def Models.full_monoid_ac_equals_bc.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `full-monoid-ac-equals-bc`: Relational Choice holds. -/
def Models.full_monoid_ac_equals_bc.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `full-monoid-ac-equals-bc`: Strong Actuality holds. -/
def Models.full_monoid_ac_equals_bc.strong_actuality : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).HoldsAx Classicism.P.StrongActuality.schemaIn

/-- `full-monoid-ac-equals-bc`: □Strong Actuality holds. -/
def Models.full_monoid_ac_equals_bc.necessary_strong_actuality : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).HoldsAx Classicism.P.NecStrongActuality.schemaIn

/-- `full-monoid-ac-equals-bc`: Transversal Choice holds. -/
def Models.full_monoid_ac_equals_bc.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `full-monoid-ac-equals-bc`: ND (type t) fails. -/
def Models.full_monoid_ac_equals_bc.distinctness_necessary_t : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).HoldsAx Classicism.P.NecessityOfDistinctnessT.schemaIn

/-- `full-monoid-ac-equals-bc`: Independence (signature Σ) fails. -/
def Models.full_monoid_ac_equals_bc.independence_signature_r : Prop :=
  (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.SmallFull.ACBC)).Admitted ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.SmallFull.ACBC)).IsModel ∧ ¬ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.SmallFull.ACBC)).HoldsAx (Classicism.Meta.AxiomSet.independence _)

/-- `full-monoid-ac-equals-bc`: No Contingency (signature Σ) holds. -/
def Models.full_monoid_ac_equals_bc.no_contingency_signature_r : Prop :=
  (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.SmallFull.ACBC)).Admitted ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.SmallFull.ACBC)).IsModel ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.SmallFull.ACBC)).HoldsAx (Classicism.Meta.AxiomSet.noContingency _)

/-- `full-monoid-ac-equals-bc-sigma-true-atom`: □Atomicity holds. -/
def Models.full_monoid_ac_equals_bc_sigma_true_atom.necessary_atomicity_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).HoldsAx Classicism.P.NecAtomicity.schemaIn

/-- `full-monoid-ac-equals-bc-sigma-true-atom`: □Rigid Comprehension holds. -/
def Models.full_monoid_ac_equals_bc_sigma_true_atom.necessary_rigid_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).HoldsAx Classicism.P.NecRigidComprehension.schemaIn

/-- `full-monoid-ac-equals-bc-sigma-true-atom`: Axiom of Infinity (type t) holds. -/
def Models.full_monoid_ac_equals_bc_sigma_true_atom.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `full-monoid-ac-equals-bc-sigma-true-atom`: Infinity Schema (type t) holds. -/
def Models.full_monoid_ac_equals_bc_sigma_true_atom.infinity_t : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `full-monoid-ac-equals-bc-sigma-true-atom`: Truths are ND-necessary holds. -/
def Models.full_monoid_ac_equals_bc_sigma_true_atom.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `full-monoid-ac-equals-bc-sigma-true-atom`: No Pure Contingency holds. -/
def Models.full_monoid_ac_equals_bc_sigma_true_atom.no_pure_contingency_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.noContingency)

/-- `full-monoid-ac-equals-bc-sigma-true-atom`: Strong Atomicity (type t) fails. -/
def Models.full_monoid_ac_equals_bc_sigma_true_atom.strong_atomicity_t : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).HoldsAx Classicism.P.StrongAtomicityT.schemaIn

/-- `full-monoid-ac-equals-bc-sigma-true-atom`: Fregean Axiom fails. -/
def Models.full_monoid_ac_equals_bc_sigma_true_atom.fregean_axiom : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).HoldsAx Classicism.P.FregeanAxiom.schemaIn

/-- `full-monoid-ac-equals-bc-sigma-true-atom`: Infinity Schema (type e) fails. -/
def Models.full_monoid_ac_equals_bc_sigma_true_atom.infinity_e : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- `full-monoid-ac-equals-bc-sigma-true-atom`: Axiom of Infinity (type e) fails. -/
def Models.full_monoid_ac_equals_bc_sigma_true_atom.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `full-monoid-ac-equals-bc-sigma-true-atom`: Possible Infinity (type e) fails. -/
def Models.full_monoid_ac_equals_bc_sigma_true_atom.possible_infinity_e : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).HoldsAx Classicism.P.PossibleInfinityE.schemaIn

/-- `full-monoid-ac-equals-bc-sigma-true-atom`: Potential Infinity (type e) fails. -/
def Models.full_monoid_ac_equals_bc_sigma_true_atom.potential_infinity_e : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).HoldsAx Classicism.P.PotentialInfinityE.schemaIn

/-- `full-monoid-ac-equals-bc-sigma-true-atom`: □Relational Choice holds. -/
def Models.full_monoid_ac_equals_bc_sigma_true_atom.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `full-monoid-ac-equals-bc-sigma-true-atom`: Relational Choice holds. -/
def Models.full_monoid_ac_equals_bc_sigma_true_atom.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `full-monoid-ac-equals-bc-sigma-true-atom`: Strong Actuality holds. -/
def Models.full_monoid_ac_equals_bc_sigma_true_atom.strong_actuality : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).HoldsAx Classicism.P.StrongActuality.schemaIn

/-- `full-monoid-ac-equals-bc-sigma-true-atom`: □Strong Actuality holds. -/
def Models.full_monoid_ac_equals_bc_sigma_true_atom.necessary_strong_actuality : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).HoldsAx Classicism.P.NecStrongActuality.schemaIn

/-- `full-monoid-ac-equals-bc-sigma-true-atom`: Transversal Choice holds. -/
def Models.full_monoid_ac_equals_bc_sigma_true_atom.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `full-monoid-ac-equals-bc-sigma-true-atom`: ND (type t) fails. -/
def Models.full_monoid_ac_equals_bc_sigma_true_atom.distinctness_necessary_t : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).HoldsAx Classicism.P.NecessityOfDistinctnessT.schemaIn

/-- `full-monoid-ac-equals-bc-sigma-independent-pair`: □Atomicity holds. -/
def Models.full_monoid_ac_equals_bc_sigma_independent_pair.necessary_atomicity_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).HoldsAx Classicism.P.NecAtomicity.schemaIn

/-- `full-monoid-ac-equals-bc-sigma-independent-pair`: □Rigid Comprehension holds. -/
def Models.full_monoid_ac_equals_bc_sigma_independent_pair.necessary_rigid_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).HoldsAx Classicism.P.NecRigidComprehension.schemaIn

/-- `full-monoid-ac-equals-bc-sigma-independent-pair`: Axiom of Infinity (type t) holds. -/
def Models.full_monoid_ac_equals_bc_sigma_independent_pair.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `full-monoid-ac-equals-bc-sigma-independent-pair`: Infinity Schema (type t) holds. -/
def Models.full_monoid_ac_equals_bc_sigma_independent_pair.infinity_t : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `full-monoid-ac-equals-bc-sigma-independent-pair`: Truths are ND-necessary holds. -/
def Models.full_monoid_ac_equals_bc_sigma_independent_pair.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `full-monoid-ac-equals-bc-sigma-independent-pair`: No Pure Contingency holds. -/
def Models.full_monoid_ac_equals_bc_sigma_independent_pair.no_pure_contingency_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.noContingency)

/-- `full-monoid-ac-equals-bc-sigma-independent-pair`: Strong Atomicity (type t) fails. -/
def Models.full_monoid_ac_equals_bc_sigma_independent_pair.strong_atomicity_t : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).HoldsAx Classicism.P.StrongAtomicityT.schemaIn

/-- `full-monoid-ac-equals-bc-sigma-independent-pair`: Fregean Axiom fails. -/
def Models.full_monoid_ac_equals_bc_sigma_independent_pair.fregean_axiom : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).HoldsAx Classicism.P.FregeanAxiom.schemaIn

/-- `full-monoid-ac-equals-bc-sigma-independent-pair`: Infinity Schema (type e) fails. -/
def Models.full_monoid_ac_equals_bc_sigma_independent_pair.infinity_e : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- `full-monoid-ac-equals-bc-sigma-independent-pair`: Axiom of Infinity (type e) fails. -/
def Models.full_monoid_ac_equals_bc_sigma_independent_pair.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `full-monoid-ac-equals-bc-sigma-independent-pair`: Possible Infinity (type e) fails. -/
def Models.full_monoid_ac_equals_bc_sigma_independent_pair.possible_infinity_e : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).HoldsAx Classicism.P.PossibleInfinityE.schemaIn

/-- `full-monoid-ac-equals-bc-sigma-independent-pair`: Potential Infinity (type e) fails. -/
def Models.full_monoid_ac_equals_bc_sigma_independent_pair.potential_infinity_e : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).HoldsAx Classicism.P.PotentialInfinityE.schemaIn

/-- `full-monoid-ac-equals-bc-sigma-independent-pair`: □Relational Choice holds. -/
def Models.full_monoid_ac_equals_bc_sigma_independent_pair.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `full-monoid-ac-equals-bc-sigma-independent-pair`: Relational Choice holds. -/
def Models.full_monoid_ac_equals_bc_sigma_independent_pair.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `full-monoid-ac-equals-bc-sigma-independent-pair`: Strong Actuality holds. -/
def Models.full_monoid_ac_equals_bc_sigma_independent_pair.strong_actuality : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).HoldsAx Classicism.P.StrongActuality.schemaIn

/-- `full-monoid-ac-equals-bc-sigma-independent-pair`: □Strong Actuality holds. -/
def Models.full_monoid_ac_equals_bc_sigma_independent_pair.necessary_strong_actuality : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).HoldsAx Classicism.P.NecStrongActuality.schemaIn

/-- `full-monoid-ac-equals-bc-sigma-independent-pair`: Transversal Choice holds. -/
def Models.full_monoid_ac_equals_bc_sigma_independent_pair.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).IsModel ∧ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `full-monoid-ac-equals-bc-sigma-independent-pair`: ND (type t) fails. -/
def Models.full_monoid_ac_equals_bc_sigma_independent_pair.distinctness_necessary_t : Prop :=
  (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).IsModel ∧ ¬ (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.SmallFull.ACBC).HoldsAx Classicism.P.NecessityOfDistinctnessT.schemaIn

/-- `full-monoid-ac-equals-bc-individuals-fixed-infinite`: □Atomicity holds. -/
def Models.full_monoid_ac_equals_bc_individuals_fixed_infinite.necessary_atomicity_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.acbcNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.acbcNatModel).HoldsAx Classicism.P.NecAtomicity.schemaIn

/-- `full-monoid-ac-equals-bc-individuals-fixed-infinite`: □Rigid Comprehension holds. -/
def Models.full_monoid_ac_equals_bc_individuals_fixed_infinite.necessary_rigid_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.acbcNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.acbcNatModel).HoldsAx Classicism.P.NecRigidComprehension.schemaIn

/-- `full-monoid-ac-equals-bc-individuals-fixed-infinite`: Axiom of Infinity (type e) holds. -/
def Models.full_monoid_ac_equals_bc_individuals_fixed_infinite.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.acbcNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.acbcNatModel).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `full-monoid-ac-equals-bc-individuals-fixed-infinite`: Infinity Schema (type e) holds. -/
def Models.full_monoid_ac_equals_bc_individuals_fixed_infinite.infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.acbcNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.acbcNatModel).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- `full-monoid-ac-equals-bc-individuals-fixed-infinite`: Axiom of Infinity (type t) holds. -/
def Models.full_monoid_ac_equals_bc_individuals_fixed_infinite.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.acbcNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.acbcNatModel).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `full-monoid-ac-equals-bc-individuals-fixed-infinite`: Infinity Schema (type t) holds. -/
def Models.full_monoid_ac_equals_bc_individuals_fixed_infinite.infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.acbcNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.acbcNatModel).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `full-monoid-ac-equals-bc-individuals-fixed-infinite`: Truths are ND-necessary holds. -/
def Models.full_monoid_ac_equals_bc_individuals_fixed_infinite.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Intensional.SmallFull.acbcNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.acbcNatModel).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `full-monoid-ac-equals-bc-individuals-fixed-infinite`: No Pure Contingency holds. -/
def Models.full_monoid_ac_equals_bc_individuals_fixed_infinite.no_pure_contingency_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.acbcNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.acbcNatModel).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.noContingency)

/-- `full-monoid-ac-equals-bc-individuals-fixed-infinite`: Strong Atomicity (type t) fails. -/
def Models.full_monoid_ac_equals_bc_individuals_fixed_infinite.strong_atomicity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.acbcNatModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.acbcNatModel).HoldsAx Classicism.P.StrongAtomicityT.schemaIn

/-- `full-monoid-ac-equals-bc-individuals-fixed-infinite`: Fregean Axiom fails. -/
def Models.full_monoid_ac_equals_bc_individuals_fixed_infinite.fregean_axiom : Prop :=
  (Classicism.Meta.Intensional.SmallFull.acbcNatModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.acbcNatModel).HoldsAx Classicism.P.FregeanAxiom.schemaIn

/-- `full-monoid-ac-equals-bc-individuals-fixed-infinite`: □Relational Choice holds. -/
def Models.full_monoid_ac_equals_bc_individuals_fixed_infinite.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.acbcNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.acbcNatModel).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `full-monoid-ac-equals-bc-individuals-fixed-infinite`: Relational Choice holds. -/
def Models.full_monoid_ac_equals_bc_individuals_fixed_infinite.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.acbcNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.acbcNatModel).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `full-monoid-ac-equals-bc-individuals-fixed-infinite`: Strong Actuality holds. -/
def Models.full_monoid_ac_equals_bc_individuals_fixed_infinite.strong_actuality : Prop :=
  (Classicism.Meta.Intensional.SmallFull.acbcNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.acbcNatModel).HoldsAx Classicism.P.StrongActuality.schemaIn

/-- `full-monoid-ac-equals-bc-individuals-fixed-infinite`: □Strong Actuality holds. -/
def Models.full_monoid_ac_equals_bc_individuals_fixed_infinite.necessary_strong_actuality : Prop :=
  (Classicism.Meta.Intensional.SmallFull.acbcNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.acbcNatModel).HoldsAx Classicism.P.NecStrongActuality.schemaIn

/-- `full-monoid-ac-equals-bc-individuals-fixed-infinite`: Transversal Choice holds. -/
def Models.full_monoid_ac_equals_bc_individuals_fixed_infinite.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.acbcNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.acbcNatModel).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `full-monoid-ac-equals-bc-individuals-fixed-infinite`: ND (type t) fails. -/
def Models.full_monoid_ac_equals_bc_individuals_fixed_infinite.distinctness_necessary_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.acbcNatModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.acbcNatModel).HoldsAx Classicism.P.NecessityOfDistinctnessT.schemaIn

/-- `full-monoid-ac-equals-bc-individuals-fixed-infinite`: Independence (signature Σ) fails. -/
def Models.full_monoid_ac_equals_bc_individuals_fixed_infinite.independence_signature_r : Prop :=
  (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SmallFull.acbcNatModel) (Classicism.Meta.Intensional.SmallFull.fullModel_isModel _ _ _)).Admitted ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SmallFull.acbcNatModel) (Classicism.Meta.Intensional.SmallFull.fullModel_isModel _ _ _)).IsModel ∧ ¬ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SmallFull.acbcNatModel) (Classicism.Meta.Intensional.SmallFull.fullModel_isModel _ _ _)).HoldsAx (Classicism.Meta.AxiomSet.independence _)

/-- `full-monoid-ac-equals-bc-individuals-fixed-infinite`: No Contingency (signature Σ) holds. -/
def Models.full_monoid_ac_equals_bc_individuals_fixed_infinite.no_contingency_signature_r : Prop :=
  (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SmallFull.acbcNatModel) (Classicism.Meta.Intensional.SmallFull.fullModel_isModel _ _ _)).Admitted ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SmallFull.acbcNatModel) (Classicism.Meta.Intensional.SmallFull.fullModel_isModel _ _ _)).IsModel ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SmallFull.acbcNatModel) (Classicism.Meta.Intensional.SmallFull.fullModel_isModel _ _ _)).HoldsAx (Classicism.Meta.AxiomSet.noContingency _)

/-- `full-monoid-ac-equals-bc-individuals-fixed-infinite-sigma-true-atom`: □Atomicity holds. -/
def Models.full_monoid_ac_equals_bc_individuals_fixed_infinite_sigma_true_atom.necessary_atomicity_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.acbcNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.acbcNatModel).HoldsAx Classicism.P.NecAtomicity.schemaIn

/-- `full-monoid-ac-equals-bc-individuals-fixed-infinite-sigma-true-atom`: □Rigid Comprehension holds. -/
def Models.full_monoid_ac_equals_bc_individuals_fixed_infinite_sigma_true_atom.necessary_rigid_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.acbcNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.acbcNatModel).HoldsAx Classicism.P.NecRigidComprehension.schemaIn

/-- `full-monoid-ac-equals-bc-individuals-fixed-infinite-sigma-true-atom`: Axiom of Infinity (type e) holds. -/
def Models.full_monoid_ac_equals_bc_individuals_fixed_infinite_sigma_true_atom.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.acbcNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.acbcNatModel).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `full-monoid-ac-equals-bc-individuals-fixed-infinite-sigma-true-atom`: Infinity Schema (type e) holds. -/
def Models.full_monoid_ac_equals_bc_individuals_fixed_infinite_sigma_true_atom.infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.acbcNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.acbcNatModel).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- `full-monoid-ac-equals-bc-individuals-fixed-infinite-sigma-true-atom`: Axiom of Infinity (type t) holds. -/
def Models.full_monoid_ac_equals_bc_individuals_fixed_infinite_sigma_true_atom.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.acbcNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.acbcNatModel).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `full-monoid-ac-equals-bc-individuals-fixed-infinite-sigma-true-atom`: Infinity Schema (type t) holds. -/
def Models.full_monoid_ac_equals_bc_individuals_fixed_infinite_sigma_true_atom.infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.acbcNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.acbcNatModel).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `full-monoid-ac-equals-bc-individuals-fixed-infinite-sigma-true-atom`: Truths are ND-necessary holds. -/
def Models.full_monoid_ac_equals_bc_individuals_fixed_infinite_sigma_true_atom.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Intensional.SmallFull.acbcNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.acbcNatModel).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `full-monoid-ac-equals-bc-individuals-fixed-infinite-sigma-true-atom`: No Pure Contingency holds. -/
def Models.full_monoid_ac_equals_bc_individuals_fixed_infinite_sigma_true_atom.no_pure_contingency_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.acbcNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.acbcNatModel).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.noContingency)

/-- `full-monoid-ac-equals-bc-individuals-fixed-infinite-sigma-true-atom`: Strong Atomicity (type t) fails. -/
def Models.full_monoid_ac_equals_bc_individuals_fixed_infinite_sigma_true_atom.strong_atomicity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.acbcNatModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.acbcNatModel).HoldsAx Classicism.P.StrongAtomicityT.schemaIn

/-- `full-monoid-ac-equals-bc-individuals-fixed-infinite-sigma-true-atom`: Fregean Axiom fails. -/
def Models.full_monoid_ac_equals_bc_individuals_fixed_infinite_sigma_true_atom.fregean_axiom : Prop :=
  (Classicism.Meta.Intensional.SmallFull.acbcNatModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.acbcNatModel).HoldsAx Classicism.P.FregeanAxiom.schemaIn

/-- `full-monoid-ac-equals-bc-individuals-fixed-infinite-sigma-true-atom`: □Relational Choice holds. -/
def Models.full_monoid_ac_equals_bc_individuals_fixed_infinite_sigma_true_atom.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.acbcNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.acbcNatModel).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `full-monoid-ac-equals-bc-individuals-fixed-infinite-sigma-true-atom`: Relational Choice holds. -/
def Models.full_monoid_ac_equals_bc_individuals_fixed_infinite_sigma_true_atom.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.acbcNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.acbcNatModel).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `full-monoid-ac-equals-bc-individuals-fixed-infinite-sigma-true-atom`: Strong Actuality holds. -/
def Models.full_monoid_ac_equals_bc_individuals_fixed_infinite_sigma_true_atom.strong_actuality : Prop :=
  (Classicism.Meta.Intensional.SmallFull.acbcNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.acbcNatModel).HoldsAx Classicism.P.StrongActuality.schemaIn

/-- `full-monoid-ac-equals-bc-individuals-fixed-infinite-sigma-true-atom`: □Strong Actuality holds. -/
def Models.full_monoid_ac_equals_bc_individuals_fixed_infinite_sigma_true_atom.necessary_strong_actuality : Prop :=
  (Classicism.Meta.Intensional.SmallFull.acbcNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.acbcNatModel).HoldsAx Classicism.P.NecStrongActuality.schemaIn

/-- `full-monoid-ac-equals-bc-individuals-fixed-infinite-sigma-true-atom`: Transversal Choice holds. -/
def Models.full_monoid_ac_equals_bc_individuals_fixed_infinite_sigma_true_atom.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.acbcNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.acbcNatModel).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `full-monoid-ac-equals-bc-individuals-fixed-infinite-sigma-true-atom`: ND (type t) fails. -/
def Models.full_monoid_ac_equals_bc_individuals_fixed_infinite_sigma_true_atom.distinctness_necessary_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.acbcNatModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.acbcNatModel).HoldsAx Classicism.P.NecessityOfDistinctnessT.schemaIn

/-- `full-monoid-ac-equals-bc-individuals-fixed-infinite-sigma-independent-pair`: □Atomicity holds. -/
def Models.full_monoid_ac_equals_bc_individuals_fixed_infinite_sigma_independent_pair.necessary_atomicity_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.acbcNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.acbcNatModel).HoldsAx Classicism.P.NecAtomicity.schemaIn

/-- `full-monoid-ac-equals-bc-individuals-fixed-infinite-sigma-independent-pair`: □Rigid Comprehension holds. -/
def Models.full_monoid_ac_equals_bc_individuals_fixed_infinite_sigma_independent_pair.necessary_rigid_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.acbcNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.acbcNatModel).HoldsAx Classicism.P.NecRigidComprehension.schemaIn

/-- `full-monoid-ac-equals-bc-individuals-fixed-infinite-sigma-independent-pair`: Axiom of Infinity (type e) holds. -/
def Models.full_monoid_ac_equals_bc_individuals_fixed_infinite_sigma_independent_pair.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.acbcNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.acbcNatModel).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `full-monoid-ac-equals-bc-individuals-fixed-infinite-sigma-independent-pair`: Infinity Schema (type e) holds. -/
def Models.full_monoid_ac_equals_bc_individuals_fixed_infinite_sigma_independent_pair.infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.acbcNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.acbcNatModel).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- `full-monoid-ac-equals-bc-individuals-fixed-infinite-sigma-independent-pair`: Axiom of Infinity (type t) holds. -/
def Models.full_monoid_ac_equals_bc_individuals_fixed_infinite_sigma_independent_pair.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.acbcNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.acbcNatModel).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `full-monoid-ac-equals-bc-individuals-fixed-infinite-sigma-independent-pair`: Infinity Schema (type t) holds. -/
def Models.full_monoid_ac_equals_bc_individuals_fixed_infinite_sigma_independent_pair.infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.acbcNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.acbcNatModel).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `full-monoid-ac-equals-bc-individuals-fixed-infinite-sigma-independent-pair`: Truths are ND-necessary holds. -/
def Models.full_monoid_ac_equals_bc_individuals_fixed_infinite_sigma_independent_pair.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Intensional.SmallFull.acbcNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.acbcNatModel).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `full-monoid-ac-equals-bc-individuals-fixed-infinite-sigma-independent-pair`: No Pure Contingency holds. -/
def Models.full_monoid_ac_equals_bc_individuals_fixed_infinite_sigma_independent_pair.no_pure_contingency_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.acbcNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.acbcNatModel).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.noContingency)

/-- `full-monoid-ac-equals-bc-individuals-fixed-infinite-sigma-independent-pair`: Strong Atomicity (type t) fails. -/
def Models.full_monoid_ac_equals_bc_individuals_fixed_infinite_sigma_independent_pair.strong_atomicity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.acbcNatModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.acbcNatModel).HoldsAx Classicism.P.StrongAtomicityT.schemaIn

/-- `full-monoid-ac-equals-bc-individuals-fixed-infinite-sigma-independent-pair`: Fregean Axiom fails. -/
def Models.full_monoid_ac_equals_bc_individuals_fixed_infinite_sigma_independent_pair.fregean_axiom : Prop :=
  (Classicism.Meta.Intensional.SmallFull.acbcNatModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.acbcNatModel).HoldsAx Classicism.P.FregeanAxiom.schemaIn

/-- `full-monoid-ac-equals-bc-individuals-fixed-infinite-sigma-independent-pair`: □Relational Choice holds. -/
def Models.full_monoid_ac_equals_bc_individuals_fixed_infinite_sigma_independent_pair.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.acbcNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.acbcNatModel).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `full-monoid-ac-equals-bc-individuals-fixed-infinite-sigma-independent-pair`: Relational Choice holds. -/
def Models.full_monoid_ac_equals_bc_individuals_fixed_infinite_sigma_independent_pair.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.acbcNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.acbcNatModel).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `full-monoid-ac-equals-bc-individuals-fixed-infinite-sigma-independent-pair`: Strong Actuality holds. -/
def Models.full_monoid_ac_equals_bc_individuals_fixed_infinite_sigma_independent_pair.strong_actuality : Prop :=
  (Classicism.Meta.Intensional.SmallFull.acbcNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.acbcNatModel).HoldsAx Classicism.P.StrongActuality.schemaIn

/-- `full-monoid-ac-equals-bc-individuals-fixed-infinite-sigma-independent-pair`: □Strong Actuality holds. -/
def Models.full_monoid_ac_equals_bc_individuals_fixed_infinite_sigma_independent_pair.necessary_strong_actuality : Prop :=
  (Classicism.Meta.Intensional.SmallFull.acbcNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.acbcNatModel).HoldsAx Classicism.P.NecStrongActuality.schemaIn

/-- `full-monoid-ac-equals-bc-individuals-fixed-infinite-sigma-independent-pair`: Transversal Choice holds. -/
def Models.full_monoid_ac_equals_bc_individuals_fixed_infinite_sigma_independent_pair.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.acbcNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.acbcNatModel).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `full-monoid-ac-equals-bc-individuals-fixed-infinite-sigma-independent-pair`: ND (type t) fails. -/
def Models.full_monoid_ac_equals_bc_individuals_fixed_infinite_sigma_independent_pair.distinctness_necessary_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.acbcNatModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.acbcNatModel).HoldsAx Classicism.P.NecessityOfDistinctnessT.schemaIn

/-- `full-two-object-chain-new-individual`: B for pure sentences fails. -/
def Models.full_two_object_chain_new_individual.pure_b_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.chainNewModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.chainNewModel).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.signatureB)

/-- `full-two-object-chain-new-individual`: Possible Infinity (type t) fails. -/
def Models.full_two_object_chain_new_individual.possible_infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.chainNewModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.chainNewModel).HoldsAx Classicism.P.PossibleInfinityT.schemaIn

/-- `full-two-object-chain-new-individual`: Infinity Schema (type t) fails. -/
def Models.full_two_object_chain_new_individual.infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.chainNewModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.chainNewModel).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `full-two-object-chain-new-individual`: Axiom of Infinity (type t) fails. -/
def Models.full_two_object_chain_new_individual.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.chainNewModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.chainNewModel).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `full-two-object-chain-new-individual`: □Atomicity holds. -/
def Models.full_two_object_chain_new_individual.necessary_atomicity_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.chainNewModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.chainNewModel).HoldsAx Classicism.P.NecAtomicity.schemaIn

/-- `full-two-object-chain-new-individual`: □Rigid Comprehension holds. -/
def Models.full_two_object_chain_new_individual.necessary_rigid_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.chainNewModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.chainNewModel).HoldsAx Classicism.P.NecRigidComprehension.schemaIn

/-- `full-two-object-chain-new-individual`: Truths are ND-necessary holds. -/
def Models.full_two_object_chain_new_individual.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Intensional.SmallFull.chainNewModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.chainNewModel).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `full-two-object-chain-new-individual`: Fregean Axiom fails. -/
def Models.full_two_object_chain_new_individual.fregean_axiom : Prop :=
  (Classicism.Meta.Intensional.SmallFull.chainNewModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.chainNewModel).HoldsAx Classicism.P.FregeanAxiom.schemaIn

/-- `full-two-object-chain-new-individual`: □Relational Choice holds. -/
def Models.full_two_object_chain_new_individual.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.chainNewModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.chainNewModel).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `full-two-object-chain-new-individual`: Relational Choice holds. -/
def Models.full_two_object_chain_new_individual.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.chainNewModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.chainNewModel).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `full-two-object-chain-new-individual`: Transversal Choice holds. -/
def Models.full_two_object_chain_new_individual.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.chainNewModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.chainNewModel).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `full-two-object-chain-new-individual`: ND (type t) fails. -/
def Models.full_two_object_chain_new_individual.distinctness_necessary_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.chainNewModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.chainNewModel).HoldsAx Classicism.P.NecessityOfDistinctnessT.schemaIn

/-- `full-two-object-chain-new-individual`: Independence (signature Σ) fails. -/
def Models.full_two_object_chain_new_individual.independence_signature_r : Prop :=
  (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SmallFull.chainNewModel) (Classicism.Meta.Intensional.SmallFull.chainNew_isModel)).Admitted ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SmallFull.chainNewModel) (Classicism.Meta.Intensional.SmallFull.chainNew_isModel)).IsModel ∧ ¬ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SmallFull.chainNewModel) (Classicism.Meta.Intensional.SmallFull.chainNew_isModel)).HoldsAx (Classicism.Meta.AxiomSet.independence _)

/-- `full-two-object-chain-new-individual-sigma-true-atom`: B for pure sentences fails. -/
def Models.full_two_object_chain_new_individual_sigma_true_atom.pure_b_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.chainNewModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.chainNewModel).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.signatureB)

/-- `full-two-object-chain-new-individual-sigma-true-atom`: Possible Infinity (type t) fails. -/
def Models.full_two_object_chain_new_individual_sigma_true_atom.possible_infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.chainNewModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.chainNewModel).HoldsAx Classicism.P.PossibleInfinityT.schemaIn

/-- `full-two-object-chain-new-individual-sigma-true-atom`: Infinity Schema (type t) fails. -/
def Models.full_two_object_chain_new_individual_sigma_true_atom.infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.chainNewModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.chainNewModel).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `full-two-object-chain-new-individual-sigma-true-atom`: Axiom of Infinity (type t) fails. -/
def Models.full_two_object_chain_new_individual_sigma_true_atom.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.chainNewModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.chainNewModel).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `full-two-object-chain-new-individual-sigma-true-atom`: □Atomicity holds. -/
def Models.full_two_object_chain_new_individual_sigma_true_atom.necessary_atomicity_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.chainNewModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.chainNewModel).HoldsAx Classicism.P.NecAtomicity.schemaIn

/-- `full-two-object-chain-new-individual-sigma-true-atom`: □Rigid Comprehension holds. -/
def Models.full_two_object_chain_new_individual_sigma_true_atom.necessary_rigid_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.chainNewModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.chainNewModel).HoldsAx Classicism.P.NecRigidComprehension.schemaIn

/-- `full-two-object-chain-new-individual-sigma-true-atom`: Truths are ND-necessary holds. -/
def Models.full_two_object_chain_new_individual_sigma_true_atom.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Intensional.SmallFull.chainNewModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.chainNewModel).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `full-two-object-chain-new-individual-sigma-true-atom`: Fregean Axiom fails. -/
def Models.full_two_object_chain_new_individual_sigma_true_atom.fregean_axiom : Prop :=
  (Classicism.Meta.Intensional.SmallFull.chainNewModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.chainNewModel).HoldsAx Classicism.P.FregeanAxiom.schemaIn

/-- `full-two-object-chain-new-individual-sigma-true-atom`: □Relational Choice holds. -/
def Models.full_two_object_chain_new_individual_sigma_true_atom.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.chainNewModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.chainNewModel).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `full-two-object-chain-new-individual-sigma-true-atom`: Relational Choice holds. -/
def Models.full_two_object_chain_new_individual_sigma_true_atom.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.chainNewModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.chainNewModel).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `full-two-object-chain-new-individual-sigma-true-atom`: Transversal Choice holds. -/
def Models.full_two_object_chain_new_individual_sigma_true_atom.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.chainNewModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.chainNewModel).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `full-two-object-chain-new-individual-sigma-true-atom`: ND (type t) fails. -/
def Models.full_two_object_chain_new_individual_sigma_true_atom.distinctness_necessary_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.chainNewModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.chainNewModel).HoldsAx Classicism.P.NecessityOfDistinctnessT.schemaIn

/-- `full-omega-chain-new-individuals`: □Atomicity holds. -/
def Models.full_omega_chain_new_individuals.necessary_atomicity_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.omegaModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.omegaModel).HoldsAx Classicism.P.NecAtomicity.schemaIn

/-- `full-omega-chain-new-individuals`: □Rigid Comprehension holds. -/
def Models.full_omega_chain_new_individuals.necessary_rigid_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.omegaModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.omegaModel).HoldsAx Classicism.P.NecRigidComprehension.schemaIn

/-- `full-omega-chain-new-individuals`: Axiom of Infinity (type t) holds. -/
def Models.full_omega_chain_new_individuals.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.omegaModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.omegaModel).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `full-omega-chain-new-individuals`: Infinity Schema (type t) holds. -/
def Models.full_omega_chain_new_individuals.infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.omegaModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.omegaModel).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `full-omega-chain-new-individuals`: Truths are ND-necessary holds. -/
def Models.full_omega_chain_new_individuals.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Intensional.SmallFull.omegaModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.omegaModel).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `full-omega-chain-new-individuals`: Fregean Axiom fails. -/
def Models.full_omega_chain_new_individuals.fregean_axiom : Prop :=
  (Classicism.Meta.Intensional.SmallFull.omegaModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.omegaModel).HoldsAx Classicism.P.FregeanAxiom.schemaIn

/-- `full-omega-chain-new-individuals`: □Relational Choice holds. -/
def Models.full_omega_chain_new_individuals.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.omegaModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.omegaModel).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `full-omega-chain-new-individuals`: Relational Choice holds. -/
def Models.full_omega_chain_new_individuals.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.omegaModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.omegaModel).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `full-omega-chain-new-individuals`: Strong Actuality holds. -/
def Models.full_omega_chain_new_individuals.strong_actuality : Prop :=
  (Classicism.Meta.Intensional.SmallFull.omegaModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.omegaModel).HoldsAx Classicism.P.StrongActuality.schemaIn

/-- `full-omega-chain-new-individuals`: □Strong Actuality holds. -/
def Models.full_omega_chain_new_individuals.necessary_strong_actuality : Prop :=
  (Classicism.Meta.Intensional.SmallFull.omegaModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.omegaModel).HoldsAx Classicism.P.NecStrongActuality.schemaIn

/-- `full-omega-chain-new-individuals`: Transversal Choice holds. -/
def Models.full_omega_chain_new_individuals.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.omegaModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.omegaModel).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `full-omega-chain-new-individuals`: ND (type t) fails. -/
def Models.full_omega_chain_new_individuals.distinctness_necessary_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.omegaModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.omegaModel).HoldsAx Classicism.P.NecessityOfDistinctnessT.schemaIn

/-- `full-omega-chain-new-individuals`: Independence (signature Σ) fails. -/
def Models.full_omega_chain_new_individuals.independence_signature_r : Prop :=
  (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SmallFull.omegaModel) (Classicism.Meta.Intensional.SmallFull.omega_isModel)).Admitted ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SmallFull.omegaModel) (Classicism.Meta.Intensional.SmallFull.omega_isModel)).IsModel ∧ ¬ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SmallFull.omegaModel) (Classicism.Meta.Intensional.SmallFull.omega_isModel)).HoldsAx (Classicism.Meta.AxiomSet.independence _)

/-- `full-omega-chain-new-individuals-sigma-true-atom`: □Atomicity holds. -/
def Models.full_omega_chain_new_individuals_sigma_true_atom.necessary_atomicity_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.omegaModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.omegaModel).HoldsAx Classicism.P.NecAtomicity.schemaIn

/-- `full-omega-chain-new-individuals-sigma-true-atom`: □Rigid Comprehension holds. -/
def Models.full_omega_chain_new_individuals_sigma_true_atom.necessary_rigid_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.omegaModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.omegaModel).HoldsAx Classicism.P.NecRigidComprehension.schemaIn

/-- `full-omega-chain-new-individuals-sigma-true-atom`: Axiom of Infinity (type t) holds. -/
def Models.full_omega_chain_new_individuals_sigma_true_atom.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.omegaModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.omegaModel).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `full-omega-chain-new-individuals-sigma-true-atom`: Infinity Schema (type t) holds. -/
def Models.full_omega_chain_new_individuals_sigma_true_atom.infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.omegaModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.omegaModel).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `full-omega-chain-new-individuals-sigma-true-atom`: Truths are ND-necessary holds. -/
def Models.full_omega_chain_new_individuals_sigma_true_atom.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Intensional.SmallFull.omegaModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.omegaModel).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `full-omega-chain-new-individuals-sigma-true-atom`: Fregean Axiom fails. -/
def Models.full_omega_chain_new_individuals_sigma_true_atom.fregean_axiom : Prop :=
  (Classicism.Meta.Intensional.SmallFull.omegaModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.omegaModel).HoldsAx Classicism.P.FregeanAxiom.schemaIn

/-- `full-omega-chain-new-individuals-sigma-true-atom`: □Relational Choice holds. -/
def Models.full_omega_chain_new_individuals_sigma_true_atom.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.omegaModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.omegaModel).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `full-omega-chain-new-individuals-sigma-true-atom`: Relational Choice holds. -/
def Models.full_omega_chain_new_individuals_sigma_true_atom.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.omegaModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.omegaModel).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `full-omega-chain-new-individuals-sigma-true-atom`: Strong Actuality holds. -/
def Models.full_omega_chain_new_individuals_sigma_true_atom.strong_actuality : Prop :=
  (Classicism.Meta.Intensional.SmallFull.omegaModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.omegaModel).HoldsAx Classicism.P.StrongActuality.schemaIn

/-- `full-omega-chain-new-individuals-sigma-true-atom`: □Strong Actuality holds. -/
def Models.full_omega_chain_new_individuals_sigma_true_atom.necessary_strong_actuality : Prop :=
  (Classicism.Meta.Intensional.SmallFull.omegaModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.omegaModel).HoldsAx Classicism.P.NecStrongActuality.schemaIn

/-- `full-omega-chain-new-individuals-sigma-true-atom`: Transversal Choice holds. -/
def Models.full_omega_chain_new_individuals_sigma_true_atom.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.omegaModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.omegaModel).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `full-omega-chain-new-individuals-sigma-true-atom`: ND (type t) fails. -/
def Models.full_omega_chain_new_individuals_sigma_true_atom.distinctness_necessary_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.omegaModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.omegaModel).HoldsAx Classicism.P.NecessityOfDistinctnessT.schemaIn

/-- `countable-terminal-fan-new-individual`: □Atomicity holds. -/
def Models.countable_terminal_fan_new_individual.necessary_atomicity_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.fanModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.fanModel).HoldsAx Classicism.P.NecAtomicity.schemaIn

/-- `countable-terminal-fan-new-individual`: □Rigid Comprehension holds. -/
def Models.countable_terminal_fan_new_individual.necessary_rigid_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.fanModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.fanModel).HoldsAx Classicism.P.NecRigidComprehension.schemaIn

/-- `countable-terminal-fan-new-individual`: Axiom of Infinity (type t) holds. -/
def Models.countable_terminal_fan_new_individual.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.fanModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.fanModel).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `countable-terminal-fan-new-individual`: Infinity Schema (type t) holds. -/
def Models.countable_terminal_fan_new_individual.infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.fanModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.fanModel).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `countable-terminal-fan-new-individual`: □Relational Choice holds. -/
def Models.countable_terminal_fan_new_individual.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.fanModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.fanModel).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `countable-terminal-fan-new-individual`: Relational Choice holds. -/
def Models.countable_terminal_fan_new_individual.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.fanModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.fanModel).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `countable-terminal-fan-new-individual`: Transversal Choice holds. -/
def Models.countable_terminal_fan_new_individual.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.fanModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.fanModel).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `countable-terminal-fan-new-individual`: Independence (signature Σ) fails. -/
def Models.countable_terminal_fan_new_individual.independence_signature_r : Prop :=
  (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SmallFull.fanModel) (Classicism.Meta.Intensional.SmallFull.fan_isModel)).Admitted ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SmallFull.fanModel) (Classicism.Meta.Intensional.SmallFull.fan_isModel)).IsModel ∧ ¬ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SmallFull.fanModel) (Classicism.Meta.Intensional.SmallFull.fan_isModel)).HoldsAx (Classicism.Meta.AxiomSet.independence _)

/-- `countable-terminal-fan-new-individual-sigma-true-atom`: □Atomicity holds. -/
def Models.countable_terminal_fan_new_individual_sigma_true_atom.necessary_atomicity_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.fanModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.fanModel).HoldsAx Classicism.P.NecAtomicity.schemaIn

/-- `countable-terminal-fan-new-individual-sigma-true-atom`: □Rigid Comprehension holds. -/
def Models.countable_terminal_fan_new_individual_sigma_true_atom.necessary_rigid_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.fanModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.fanModel).HoldsAx Classicism.P.NecRigidComprehension.schemaIn

/-- `countable-terminal-fan-new-individual-sigma-true-atom`: Axiom of Infinity (type t) holds. -/
def Models.countable_terminal_fan_new_individual_sigma_true_atom.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.fanModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.fanModel).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `countable-terminal-fan-new-individual-sigma-true-atom`: Infinity Schema (type t) holds. -/
def Models.countable_terminal_fan_new_individual_sigma_true_atom.infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.fanModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.fanModel).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `countable-terminal-fan-new-individual-sigma-true-atom`: □Relational Choice holds. -/
def Models.countable_terminal_fan_new_individual_sigma_true_atom.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.fanModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.fanModel).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `countable-terminal-fan-new-individual-sigma-true-atom`: Relational Choice holds. -/
def Models.countable_terminal_fan_new_individual_sigma_true_atom.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.fanModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.fanModel).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `countable-terminal-fan-new-individual-sigma-true-atom`: Transversal Choice holds. -/
def Models.countable_terminal_fan_new_individual_sigma_true_atom.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.fanModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.fanModel).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `countably-many-sections`: Gallin Extensional Comprehension holds. -/
def Models.countably_many_sections.gallin_extensional_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.sectionsModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.sectionsModel).HoldsAx Classicism.P.GallinExtensionalComprehension.schemaIn

/-- `countably-many-sections`: □Atomicity holds. -/
def Models.countably_many_sections.necessary_atomicity_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.sectionsModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.sectionsModel).HoldsAx Classicism.P.NecAtomicity.schemaIn

/-- `countably-many-sections`: □Rigid Comprehension holds. -/
def Models.countably_many_sections.necessary_rigid_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.sectionsModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.sectionsModel).HoldsAx Classicism.P.NecRigidComprehension.schemaIn

/-- `countably-many-sections`: Axiom of Infinity (type t) holds. -/
def Models.countably_many_sections.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.sectionsModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.sectionsModel).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `countably-many-sections`: Infinity Schema (type t) holds. -/
def Models.countably_many_sections.infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.sectionsModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.sectionsModel).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `countably-many-sections`: Truths are ND-necessary fails. -/
def Models.countably_many_sections.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Intensional.SmallFull.sectionsModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.sectionsModel).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `countably-many-sections`: Strong Atomicity (type t) fails. -/
def Models.countably_many_sections.strong_atomicity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.sectionsModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.sectionsModel).HoldsAx Classicism.P.StrongAtomicityT.schemaIn

/-- `countably-many-sections`: Fregean Axiom fails. -/
def Models.countably_many_sections.fregean_axiom : Prop :=
  (Classicism.Meta.Intensional.SmallFull.sectionsModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.sectionsModel).HoldsAx Classicism.P.FregeanAxiom.schemaIn

/-- `countably-many-sections`: □Relational Choice holds. -/
def Models.countably_many_sections.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.sectionsModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.sectionsModel).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `countably-many-sections`: Relational Choice holds. -/
def Models.countably_many_sections.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.sectionsModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.sectionsModel).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `countably-many-sections`: ND holds. -/
def Models.countably_many_sections.distinctness_necessary_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.sectionsModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.sectionsModel).HoldsAx Classicism.P.NecessityOfDistinctness.schemaIn

/-- `countably-many-sections`: McKinsey fails. -/
def Models.countably_many_sections.mckinsey : Prop :=
  (Classicism.Meta.Intensional.SmallFull.sectionsModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.sectionsModel).HoldsAx Classicism.P.McKinsey.schemaIn

/-- `countably-many-sections`: Strong Actuality holds. -/
def Models.countably_many_sections.strong_actuality : Prop :=
  (Classicism.Meta.Intensional.SmallFull.sectionsModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.sectionsModel).HoldsAx Classicism.P.StrongActuality.schemaIn

/-- `countably-many-sections`: □Strong Actuality holds. -/
def Models.countably_many_sections.necessary_strong_actuality : Prop :=
  (Classicism.Meta.Intensional.SmallFull.sectionsModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.sectionsModel).HoldsAx Classicism.P.NecStrongActuality.schemaIn

/-- `countably-many-sections`: Transversal Choice holds. -/
def Models.countably_many_sections.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.sectionsModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.sectionsModel).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `countably-many-sections-sigma-top`: Gallin Extensional Comprehension holds. -/
def Models.countably_many_sections_sigma_top.gallin_extensional_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.sectionsModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.sectionsModel).HoldsAx Classicism.P.GallinExtensionalComprehension.schemaIn

/-- `countably-many-sections-sigma-top`: □Atomicity holds. -/
def Models.countably_many_sections_sigma_top.necessary_atomicity_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.sectionsModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.sectionsModel).HoldsAx Classicism.P.NecAtomicity.schemaIn

/-- `countably-many-sections-sigma-top`: □Rigid Comprehension holds. -/
def Models.countably_many_sections_sigma_top.necessary_rigid_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.sectionsModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.sectionsModel).HoldsAx Classicism.P.NecRigidComprehension.schemaIn

/-- `countably-many-sections-sigma-top`: Axiom of Infinity (type t) holds. -/
def Models.countably_many_sections_sigma_top.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.sectionsModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.sectionsModel).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `countably-many-sections-sigma-top`: Infinity Schema (type t) holds. -/
def Models.countably_many_sections_sigma_top.infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.sectionsModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.sectionsModel).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `countably-many-sections-sigma-top`: Truths are ND-necessary fails. -/
def Models.countably_many_sections_sigma_top.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Intensional.SmallFull.sectionsModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.sectionsModel).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `countably-many-sections-sigma-top`: Strong Atomicity (type t) fails. -/
def Models.countably_many_sections_sigma_top.strong_atomicity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.sectionsModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.sectionsModel).HoldsAx Classicism.P.StrongAtomicityT.schemaIn

/-- `countably-many-sections-sigma-top`: Fregean Axiom fails. -/
def Models.countably_many_sections_sigma_top.fregean_axiom : Prop :=
  (Classicism.Meta.Intensional.SmallFull.sectionsModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.sectionsModel).HoldsAx Classicism.P.FregeanAxiom.schemaIn

/-- `countably-many-sections-sigma-top`: □Relational Choice holds. -/
def Models.countably_many_sections_sigma_top.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.sectionsModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.sectionsModel).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `countably-many-sections-sigma-top`: Relational Choice holds. -/
def Models.countably_many_sections_sigma_top.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.sectionsModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.sectionsModel).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `countably-many-sections-sigma-top`: ND holds. -/
def Models.countably_many_sections_sigma_top.distinctness_necessary_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.sectionsModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.sectionsModel).HoldsAx Classicism.P.NecessityOfDistinctness.schemaIn

/-- `countably-many-sections-sigma-top`: McKinsey fails. -/
def Models.countably_many_sections_sigma_top.mckinsey : Prop :=
  (Classicism.Meta.Intensional.SmallFull.sectionsModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.sectionsModel).HoldsAx Classicism.P.McKinsey.schemaIn

/-- `countably-many-sections-sigma-top`: Strong Actuality holds. -/
def Models.countably_many_sections_sigma_top.strong_actuality : Prop :=
  (Classicism.Meta.Intensional.SmallFull.sectionsModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.sectionsModel).HoldsAx Classicism.P.StrongActuality.schemaIn

/-- `countably-many-sections-sigma-top`: □Strong Actuality holds. -/
def Models.countably_many_sections_sigma_top.necessary_strong_actuality : Prop :=
  (Classicism.Meta.Intensional.SmallFull.sectionsModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.sectionsModel).HoldsAx Classicism.P.NecStrongActuality.schemaIn

/-- `countably-many-sections-sigma-top`: Transversal Choice holds. -/
def Models.countably_many_sections_sigma_top.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.sectionsModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.sectionsModel).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `countably-many-sections-sigma-top`: Independence (signature Σ) fails. -/
def Models.countably_many_sections_sigma_top.independence_signature_r : Prop :=
  (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SmallFull.sectionsModel) (Classicism.Meta.Intensional.SmallFull.sections_isModel)).Admitted ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SmallFull.sectionsModel) (Classicism.Meta.Intensional.SmallFull.sections_isModel)).IsModel ∧ ¬ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SmallFull.sectionsModel) (Classicism.Meta.Intensional.SmallFull.sections_isModel)).HoldsAx (Classicism.Meta.AxiomSet.independence _)

/-- `countably-many-sections-sigma-true-atom`: Gallin Extensional Comprehension holds. -/
def Models.countably_many_sections_sigma_true_atom.gallin_extensional_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.sectionsModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.sectionsModel).HoldsAx Classicism.P.GallinExtensionalComprehension.schemaIn

/-- `countably-many-sections-sigma-true-atom`: □Atomicity holds. -/
def Models.countably_many_sections_sigma_true_atom.necessary_atomicity_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.sectionsModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.sectionsModel).HoldsAx Classicism.P.NecAtomicity.schemaIn

/-- `countably-many-sections-sigma-true-atom`: □Rigid Comprehension holds. -/
def Models.countably_many_sections_sigma_true_atom.necessary_rigid_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.sectionsModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.sectionsModel).HoldsAx Classicism.P.NecRigidComprehension.schemaIn

/-- `countably-many-sections-sigma-true-atom`: Axiom of Infinity (type t) holds. -/
def Models.countably_many_sections_sigma_true_atom.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.sectionsModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.sectionsModel).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `countably-many-sections-sigma-true-atom`: Infinity Schema (type t) holds. -/
def Models.countably_many_sections_sigma_true_atom.infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.sectionsModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.sectionsModel).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `countably-many-sections-sigma-true-atom`: Truths are ND-necessary fails. -/
def Models.countably_many_sections_sigma_true_atom.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Intensional.SmallFull.sectionsModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.sectionsModel).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `countably-many-sections-sigma-true-atom`: Strong Atomicity (type t) fails. -/
def Models.countably_many_sections_sigma_true_atom.strong_atomicity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.sectionsModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.sectionsModel).HoldsAx Classicism.P.StrongAtomicityT.schemaIn

/-- `countably-many-sections-sigma-true-atom`: Fregean Axiom fails. -/
def Models.countably_many_sections_sigma_true_atom.fregean_axiom : Prop :=
  (Classicism.Meta.Intensional.SmallFull.sectionsModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.sectionsModel).HoldsAx Classicism.P.FregeanAxiom.schemaIn

/-- `countably-many-sections-sigma-true-atom`: □Relational Choice holds. -/
def Models.countably_many_sections_sigma_true_atom.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.sectionsModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.sectionsModel).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `countably-many-sections-sigma-true-atom`: Relational Choice holds. -/
def Models.countably_many_sections_sigma_true_atom.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.sectionsModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.sectionsModel).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `countably-many-sections-sigma-true-atom`: ND holds. -/
def Models.countably_many_sections_sigma_true_atom.distinctness_necessary_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.sectionsModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.sectionsModel).HoldsAx Classicism.P.NecessityOfDistinctness.schemaIn

/-- `countably-many-sections-sigma-true-atom`: McKinsey fails. -/
def Models.countably_many_sections_sigma_true_atom.mckinsey : Prop :=
  (Classicism.Meta.Intensional.SmallFull.sectionsModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.sectionsModel).HoldsAx Classicism.P.McKinsey.schemaIn

/-- `countably-many-sections-sigma-true-atom`: Strong Actuality holds. -/
def Models.countably_many_sections_sigma_true_atom.strong_actuality : Prop :=
  (Classicism.Meta.Intensional.SmallFull.sectionsModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.sectionsModel).HoldsAx Classicism.P.StrongActuality.schemaIn

/-- `countably-many-sections-sigma-true-atom`: □Strong Actuality holds. -/
def Models.countably_many_sections_sigma_true_atom.necessary_strong_actuality : Prop :=
  (Classicism.Meta.Intensional.SmallFull.sectionsModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.sectionsModel).HoldsAx Classicism.P.NecStrongActuality.schemaIn

/-- `countably-many-sections-sigma-true-atom`: Transversal Choice holds. -/
def Models.countably_many_sections_sigma_true_atom.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.sectionsModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.sectionsModel).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `countably-many-sections-sigma-independent-pair`: Gallin Extensional Comprehension holds. -/
def Models.countably_many_sections_sigma_independent_pair.gallin_extensional_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.sectionsModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.sectionsModel).HoldsAx Classicism.P.GallinExtensionalComprehension.schemaIn

/-- `countably-many-sections-sigma-independent-pair`: □Atomicity holds. -/
def Models.countably_many_sections_sigma_independent_pair.necessary_atomicity_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.sectionsModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.sectionsModel).HoldsAx Classicism.P.NecAtomicity.schemaIn

/-- `countably-many-sections-sigma-independent-pair`: □Rigid Comprehension holds. -/
def Models.countably_many_sections_sigma_independent_pair.necessary_rigid_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.sectionsModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.sectionsModel).HoldsAx Classicism.P.NecRigidComprehension.schemaIn

/-- `countably-many-sections-sigma-independent-pair`: Axiom of Infinity (type t) holds. -/
def Models.countably_many_sections_sigma_independent_pair.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.sectionsModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.sectionsModel).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `countably-many-sections-sigma-independent-pair`: Infinity Schema (type t) holds. -/
def Models.countably_many_sections_sigma_independent_pair.infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.sectionsModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.sectionsModel).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `countably-many-sections-sigma-independent-pair`: Truths are ND-necessary fails. -/
def Models.countably_many_sections_sigma_independent_pair.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Intensional.SmallFull.sectionsModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.sectionsModel).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `countably-many-sections-sigma-independent-pair`: Strong Atomicity (type t) fails. -/
def Models.countably_many_sections_sigma_independent_pair.strong_atomicity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.sectionsModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.sectionsModel).HoldsAx Classicism.P.StrongAtomicityT.schemaIn

/-- `countably-many-sections-sigma-independent-pair`: Fregean Axiom fails. -/
def Models.countably_many_sections_sigma_independent_pair.fregean_axiom : Prop :=
  (Classicism.Meta.Intensional.SmallFull.sectionsModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.sectionsModel).HoldsAx Classicism.P.FregeanAxiom.schemaIn

/-- `countably-many-sections-sigma-independent-pair`: □Relational Choice holds. -/
def Models.countably_many_sections_sigma_independent_pair.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.sectionsModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.sectionsModel).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `countably-many-sections-sigma-independent-pair`: Relational Choice holds. -/
def Models.countably_many_sections_sigma_independent_pair.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.sectionsModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.sectionsModel).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `countably-many-sections-sigma-independent-pair`: ND holds. -/
def Models.countably_many_sections_sigma_independent_pair.distinctness_necessary_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.sectionsModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.sectionsModel).HoldsAx Classicism.P.NecessityOfDistinctness.schemaIn

/-- `countably-many-sections-sigma-independent-pair`: McKinsey fails. -/
def Models.countably_many_sections_sigma_independent_pair.mckinsey : Prop :=
  (Classicism.Meta.Intensional.SmallFull.sectionsModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.sectionsModel).HoldsAx Classicism.P.McKinsey.schemaIn

/-- `countably-many-sections-sigma-independent-pair`: Strong Actuality holds. -/
def Models.countably_many_sections_sigma_independent_pair.strong_actuality : Prop :=
  (Classicism.Meta.Intensional.SmallFull.sectionsModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.sectionsModel).HoldsAx Classicism.P.StrongActuality.schemaIn

/-- `countably-many-sections-sigma-independent-pair`: □Strong Actuality holds. -/
def Models.countably_many_sections_sigma_independent_pair.necessary_strong_actuality : Prop :=
  (Classicism.Meta.Intensional.SmallFull.sectionsModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.sectionsModel).HoldsAx Classicism.P.NecStrongActuality.schemaIn

/-- `countably-many-sections-sigma-independent-pair`: Transversal Choice holds. -/
def Models.countably_many_sections_sigma_independent_pair.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.sectionsModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.sectionsModel).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `full-diamond`: Possible Infinity (type t) fails. -/
def Models.full_diamond.possible_infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.diamondModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.diamondModel).HoldsAx Classicism.P.PossibleInfinityT.schemaIn

/-- `full-diamond`: Infinity Schema (type t) fails. -/
def Models.full_diamond.infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.diamondModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.diamondModel).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `full-diamond`: Axiom of Infinity (type t) fails. -/
def Models.full_diamond.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.diamondModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.diamondModel).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `full-diamond`: □Atomicity holds. -/
def Models.full_diamond.necessary_atomicity_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.diamondModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.diamondModel).HoldsAx Classicism.P.NecAtomicity.schemaIn

/-- `full-diamond`: □Rigid Comprehension holds. -/
def Models.full_diamond.necessary_rigid_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.diamondModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.diamondModel).HoldsAx Classicism.P.NecRigidComprehension.schemaIn

/-- `full-diamond`: Truths are ND-necessary holds. -/
def Models.full_diamond.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Intensional.SmallFull.diamondModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.diamondModel).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `full-diamond`: Fregean Axiom fails. -/
def Models.full_diamond.fregean_axiom : Prop :=
  (Classicism.Meta.Intensional.SmallFull.diamondModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.diamondModel).HoldsAx Classicism.P.FregeanAxiom.schemaIn

/-- `full-diamond`: Infinity Schema (type e) fails. -/
def Models.full_diamond.infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.diamondModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.diamondModel).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- `full-diamond`: Axiom of Infinity (type e) fails. -/
def Models.full_diamond.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.diamondModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.diamondModel).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `full-diamond`: Possible Infinity (type e) fails. -/
def Models.full_diamond.possible_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.diamondModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.diamondModel).HoldsAx Classicism.P.PossibleInfinityE.schemaIn

/-- `full-diamond`: Potential Infinity (type e) fails. -/
def Models.full_diamond.potential_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.diamondModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.diamondModel).HoldsAx Classicism.P.PotentialInfinityE.schemaIn

/-- `full-diamond`: □Relational Choice holds. -/
def Models.full_diamond.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.diamondModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.diamondModel).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `full-diamond`: Relational Choice holds. -/
def Models.full_diamond.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.diamondModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.diamondModel).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `full-diamond`: Transversal Choice holds. -/
def Models.full_diamond.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.diamondModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.diamondModel).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `full-diamond`: ND (type t) fails. -/
def Models.full_diamond.distinctness_necessary_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.diamondModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.diamondModel).HoldsAx Classicism.P.NecessityOfDistinctnessT.schemaIn

/-- `full-diamond`: Independence (signature Σ) fails. -/
def Models.full_diamond.independence_signature_r : Prop :=
  (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SmallFull.diamondModel) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _)).Admitted ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SmallFull.diamondModel) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _)).IsModel ∧ ¬ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SmallFull.diamondModel) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _)).HoldsAx (Classicism.Meta.AxiomSet.independence _)

/-- `full-diamond-sigma-true-atom`: Possible Infinity (type t) fails. -/
def Models.full_diamond_sigma_true_atom.possible_infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.diamondModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.diamondModel).HoldsAx Classicism.P.PossibleInfinityT.schemaIn

/-- `full-diamond-sigma-true-atom`: Infinity Schema (type t) fails. -/
def Models.full_diamond_sigma_true_atom.infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.diamondModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.diamondModel).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `full-diamond-sigma-true-atom`: Axiom of Infinity (type t) fails. -/
def Models.full_diamond_sigma_true_atom.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.diamondModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.diamondModel).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `full-diamond-sigma-true-atom`: □Atomicity holds. -/
def Models.full_diamond_sigma_true_atom.necessary_atomicity_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.diamondModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.diamondModel).HoldsAx Classicism.P.NecAtomicity.schemaIn

/-- `full-diamond-sigma-true-atom`: □Rigid Comprehension holds. -/
def Models.full_diamond_sigma_true_atom.necessary_rigid_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.diamondModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.diamondModel).HoldsAx Classicism.P.NecRigidComprehension.schemaIn

/-- `full-diamond-sigma-true-atom`: Truths are ND-necessary holds. -/
def Models.full_diamond_sigma_true_atom.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Intensional.SmallFull.diamondModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.diamondModel).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `full-diamond-sigma-true-atom`: Fregean Axiom fails. -/
def Models.full_diamond_sigma_true_atom.fregean_axiom : Prop :=
  (Classicism.Meta.Intensional.SmallFull.diamondModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.diamondModel).HoldsAx Classicism.P.FregeanAxiom.schemaIn

/-- `full-diamond-sigma-true-atom`: Infinity Schema (type e) fails. -/
def Models.full_diamond_sigma_true_atom.infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.diamondModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.diamondModel).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- `full-diamond-sigma-true-atom`: Axiom of Infinity (type e) fails. -/
def Models.full_diamond_sigma_true_atom.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.diamondModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.diamondModel).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `full-diamond-sigma-true-atom`: Possible Infinity (type e) fails. -/
def Models.full_diamond_sigma_true_atom.possible_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.diamondModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.diamondModel).HoldsAx Classicism.P.PossibleInfinityE.schemaIn

/-- `full-diamond-sigma-true-atom`: Potential Infinity (type e) fails. -/
def Models.full_diamond_sigma_true_atom.potential_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.diamondModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.diamondModel).HoldsAx Classicism.P.PotentialInfinityE.schemaIn

/-- `full-diamond-sigma-true-atom`: □Relational Choice holds. -/
def Models.full_diamond_sigma_true_atom.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.diamondModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.diamondModel).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `full-diamond-sigma-true-atom`: Relational Choice holds. -/
def Models.full_diamond_sigma_true_atom.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.diamondModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.diamondModel).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `full-diamond-sigma-true-atom`: Transversal Choice holds. -/
def Models.full_diamond_sigma_true_atom.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.diamondModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.diamondModel).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `full-diamond-sigma-true-atom`: ND (type t) fails. -/
def Models.full_diamond_sigma_true_atom.distinctness_necessary_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.diamondModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.diamondModel).HoldsAx Classicism.P.NecessityOfDistinctnessT.schemaIn

/-- `full-diamond-individuals-fixed-infinite`: Possible Infinity (type t) fails. -/
def Models.full_diamond_individuals_fixed_infinite.possible_infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.diamondNatModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.diamondNatModel).HoldsAx Classicism.P.PossibleInfinityT.schemaIn

/-- `full-diamond-individuals-fixed-infinite`: Infinity Schema (type t) fails. -/
def Models.full_diamond_individuals_fixed_infinite.infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.diamondNatModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.diamondNatModel).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `full-diamond-individuals-fixed-infinite`: Axiom of Infinity (type t) fails. -/
def Models.full_diamond_individuals_fixed_infinite.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.diamondNatModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.diamondNatModel).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `full-diamond-individuals-fixed-infinite`: □Atomicity holds. -/
def Models.full_diamond_individuals_fixed_infinite.necessary_atomicity_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.diamondNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.diamondNatModel).HoldsAx Classicism.P.NecAtomicity.schemaIn

/-- `full-diamond-individuals-fixed-infinite`: □Rigid Comprehension holds. -/
def Models.full_diamond_individuals_fixed_infinite.necessary_rigid_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.diamondNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.diamondNatModel).HoldsAx Classicism.P.NecRigidComprehension.schemaIn

/-- `full-diamond-individuals-fixed-infinite`: Axiom of Infinity (type e) holds. -/
def Models.full_diamond_individuals_fixed_infinite.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.diamondNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.diamondNatModel).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `full-diamond-individuals-fixed-infinite`: Infinity Schema (type e) holds. -/
def Models.full_diamond_individuals_fixed_infinite.infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.diamondNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.diamondNatModel).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- `full-diamond-individuals-fixed-infinite`: Truths are ND-necessary holds. -/
def Models.full_diamond_individuals_fixed_infinite.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Intensional.SmallFull.diamondNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.diamondNatModel).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `full-diamond-individuals-fixed-infinite`: Fregean Axiom fails. -/
def Models.full_diamond_individuals_fixed_infinite.fregean_axiom : Prop :=
  (Classicism.Meta.Intensional.SmallFull.diamondNatModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.diamondNatModel).HoldsAx Classicism.P.FregeanAxiom.schemaIn

/-- `full-diamond-individuals-fixed-infinite`: □Relational Choice holds. -/
def Models.full_diamond_individuals_fixed_infinite.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.diamondNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.diamondNatModel).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `full-diamond-individuals-fixed-infinite`: Relational Choice holds. -/
def Models.full_diamond_individuals_fixed_infinite.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.diamondNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.diamondNatModel).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `full-diamond-individuals-fixed-infinite`: Transversal Choice holds. -/
def Models.full_diamond_individuals_fixed_infinite.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.diamondNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.diamondNatModel).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `full-diamond-individuals-fixed-infinite`: ND (type t) fails. -/
def Models.full_diamond_individuals_fixed_infinite.distinctness_necessary_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.diamondNatModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.diamondNatModel).HoldsAx Classicism.P.NecessityOfDistinctnessT.schemaIn

/-- `full-diamond-individuals-fixed-infinite`: Independence (signature Σ) fails. -/
def Models.full_diamond_individuals_fixed_infinite.independence_signature_r : Prop :=
  (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SmallFull.diamondNatModel) (Classicism.Meta.Intensional.SmallFull.fullModel_isModel _ _ _)).Admitted ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SmallFull.diamondNatModel) (Classicism.Meta.Intensional.SmallFull.fullModel_isModel _ _ _)).IsModel ∧ ¬ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SmallFull.diamondNatModel) (Classicism.Meta.Intensional.SmallFull.fullModel_isModel _ _ _)).HoldsAx (Classicism.Meta.AxiomSet.independence _)

/-- `full-diamond-individuals-fixed-infinite-sigma-true-atom`: Possible Infinity (type t) fails. -/
def Models.full_diamond_individuals_fixed_infinite_sigma_true_atom.possible_infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.diamondNatModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.diamondNatModel).HoldsAx Classicism.P.PossibleInfinityT.schemaIn

/-- `full-diamond-individuals-fixed-infinite-sigma-true-atom`: Infinity Schema (type t) fails. -/
def Models.full_diamond_individuals_fixed_infinite_sigma_true_atom.infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.diamondNatModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.diamondNatModel).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `full-diamond-individuals-fixed-infinite-sigma-true-atom`: Axiom of Infinity (type t) fails. -/
def Models.full_diamond_individuals_fixed_infinite_sigma_true_atom.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.diamondNatModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.diamondNatModel).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `full-diamond-individuals-fixed-infinite-sigma-true-atom`: □Atomicity holds. -/
def Models.full_diamond_individuals_fixed_infinite_sigma_true_atom.necessary_atomicity_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.diamondNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.diamondNatModel).HoldsAx Classicism.P.NecAtomicity.schemaIn

/-- `full-diamond-individuals-fixed-infinite-sigma-true-atom`: □Rigid Comprehension holds. -/
def Models.full_diamond_individuals_fixed_infinite_sigma_true_atom.necessary_rigid_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.diamondNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.diamondNatModel).HoldsAx Classicism.P.NecRigidComprehension.schemaIn

/-- `full-diamond-individuals-fixed-infinite-sigma-true-atom`: Axiom of Infinity (type e) holds. -/
def Models.full_diamond_individuals_fixed_infinite_sigma_true_atom.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.diamondNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.diamondNatModel).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `full-diamond-individuals-fixed-infinite-sigma-true-atom`: Infinity Schema (type e) holds. -/
def Models.full_diamond_individuals_fixed_infinite_sigma_true_atom.infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.diamondNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.diamondNatModel).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- `full-diamond-individuals-fixed-infinite-sigma-true-atom`: Truths are ND-necessary holds. -/
def Models.full_diamond_individuals_fixed_infinite_sigma_true_atom.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Intensional.SmallFull.diamondNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.diamondNatModel).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `full-diamond-individuals-fixed-infinite-sigma-true-atom`: Fregean Axiom fails. -/
def Models.full_diamond_individuals_fixed_infinite_sigma_true_atom.fregean_axiom : Prop :=
  (Classicism.Meta.Intensional.SmallFull.diamondNatModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.diamondNatModel).HoldsAx Classicism.P.FregeanAxiom.schemaIn

/-- `full-diamond-individuals-fixed-infinite-sigma-true-atom`: □Relational Choice holds. -/
def Models.full_diamond_individuals_fixed_infinite_sigma_true_atom.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.diamondNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.diamondNatModel).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `full-diamond-individuals-fixed-infinite-sigma-true-atom`: Relational Choice holds. -/
def Models.full_diamond_individuals_fixed_infinite_sigma_true_atom.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.diamondNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.diamondNatModel).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `full-diamond-individuals-fixed-infinite-sigma-true-atom`: Transversal Choice holds. -/
def Models.full_diamond_individuals_fixed_infinite_sigma_true_atom.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.diamondNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.diamondNatModel).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `full-diamond-individuals-fixed-infinite-sigma-true-atom`: ND (type t) fails. -/
def Models.full_diamond_individuals_fixed_infinite_sigma_true_atom.distinctness_necessary_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.diamondNatModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.diamondNatModel).HoldsAx Classicism.P.NecessityOfDistinctnessT.schemaIn

/-- `full-folded-involution`: Possible Infinity (type t) fails. -/
def Models.full_folded_involution.possible_infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.foldedModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.foldedModel).HoldsAx Classicism.P.PossibleInfinityT.schemaIn

/-- `full-folded-involution`: Infinity Schema (type t) fails. -/
def Models.full_folded_involution.infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.foldedModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.foldedModel).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `full-folded-involution`: Axiom of Infinity (type t) fails. -/
def Models.full_folded_involution.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.foldedModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.foldedModel).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `full-folded-involution`: □Atomicity holds. -/
def Models.full_folded_involution.necessary_atomicity_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.foldedModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.foldedModel).HoldsAx Classicism.P.NecAtomicity.schemaIn

/-- `full-folded-involution`: □Rigid Comprehension holds. -/
def Models.full_folded_involution.necessary_rigid_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.foldedModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.foldedModel).HoldsAx Classicism.P.NecRigidComprehension.schemaIn

/-- `full-folded-involution`: Truths are ND-necessary holds. -/
def Models.full_folded_involution.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Intensional.SmallFull.foldedModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.foldedModel).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `full-folded-involution`: Strong Atomicity (type t) fails. -/
def Models.full_folded_involution.strong_atomicity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.foldedModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.foldedModel).HoldsAx Classicism.P.StrongAtomicityT.schemaIn

/-- `full-folded-involution`: Fregean Axiom fails. -/
def Models.full_folded_involution.fregean_axiom : Prop :=
  (Classicism.Meta.Intensional.SmallFull.foldedModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.foldedModel).HoldsAx Classicism.P.FregeanAxiom.schemaIn

/-- `full-folded-involution`: Infinity Schema (type e) fails. -/
def Models.full_folded_involution.infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.foldedModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.foldedModel).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- `full-folded-involution`: Axiom of Infinity (type e) fails. -/
def Models.full_folded_involution.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.foldedModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.foldedModel).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `full-folded-involution`: Possible Infinity (type e) fails. -/
def Models.full_folded_involution.possible_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.foldedModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.foldedModel).HoldsAx Classicism.P.PossibleInfinityE.schemaIn

/-- `full-folded-involution`: Potential Infinity (type e) fails. -/
def Models.full_folded_involution.potential_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.foldedModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.foldedModel).HoldsAx Classicism.P.PotentialInfinityE.schemaIn

/-- `full-folded-involution`: □Relational Choice holds. -/
def Models.full_folded_involution.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.foldedModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.foldedModel).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `full-folded-involution`: Relational Choice holds. -/
def Models.full_folded_involution.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.foldedModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.foldedModel).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `full-folded-involution`: Strong Actuality holds. -/
def Models.full_folded_involution.strong_actuality : Prop :=
  (Classicism.Meta.Intensional.SmallFull.foldedModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.foldedModel).HoldsAx Classicism.P.StrongActuality.schemaIn

/-- `full-folded-involution`: □Strong Actuality holds. -/
def Models.full_folded_involution.necessary_strong_actuality : Prop :=
  (Classicism.Meta.Intensional.SmallFull.foldedModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.foldedModel).HoldsAx Classicism.P.NecStrongActuality.schemaIn

/-- `full-folded-involution`: Transversal Choice holds. -/
def Models.full_folded_involution.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.foldedModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.foldedModel).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `full-folded-involution`: ND (type t) fails. -/
def Models.full_folded_involution.distinctness_necessary_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.foldedModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.foldedModel).HoldsAx Classicism.P.NecessityOfDistinctnessT.schemaIn

/-- `full-folded-involution`: Independence (signature Σ) fails. -/
def Models.full_folded_involution.independence_signature_r : Prop :=
  (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SmallFull.foldedModel) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _)).Admitted ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SmallFull.foldedModel) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _)).IsModel ∧ ¬ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SmallFull.foldedModel) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _)).HoldsAx (Classicism.Meta.AxiomSet.independence _)

/-- `full-folded-involution-sigma-true-atom`: Possible Infinity (type t) fails. -/
def Models.full_folded_involution_sigma_true_atom.possible_infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.foldedModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.foldedModel).HoldsAx Classicism.P.PossibleInfinityT.schemaIn

/-- `full-folded-involution-sigma-true-atom`: Infinity Schema (type t) fails. -/
def Models.full_folded_involution_sigma_true_atom.infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.foldedModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.foldedModel).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `full-folded-involution-sigma-true-atom`: Axiom of Infinity (type t) fails. -/
def Models.full_folded_involution_sigma_true_atom.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.foldedModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.foldedModel).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `full-folded-involution-sigma-true-atom`: □Atomicity holds. -/
def Models.full_folded_involution_sigma_true_atom.necessary_atomicity_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.foldedModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.foldedModel).HoldsAx Classicism.P.NecAtomicity.schemaIn

/-- `full-folded-involution-sigma-true-atom`: □Rigid Comprehension holds. -/
def Models.full_folded_involution_sigma_true_atom.necessary_rigid_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.foldedModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.foldedModel).HoldsAx Classicism.P.NecRigidComprehension.schemaIn

/-- `full-folded-involution-sigma-true-atom`: Truths are ND-necessary holds. -/
def Models.full_folded_involution_sigma_true_atom.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Intensional.SmallFull.foldedModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.foldedModel).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `full-folded-involution-sigma-true-atom`: Strong Atomicity (type t) fails. -/
def Models.full_folded_involution_sigma_true_atom.strong_atomicity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.foldedModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.foldedModel).HoldsAx Classicism.P.StrongAtomicityT.schemaIn

/-- `full-folded-involution-sigma-true-atom`: Fregean Axiom fails. -/
def Models.full_folded_involution_sigma_true_atom.fregean_axiom : Prop :=
  (Classicism.Meta.Intensional.SmallFull.foldedModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.foldedModel).HoldsAx Classicism.P.FregeanAxiom.schemaIn

/-- `full-folded-involution-sigma-true-atom`: Infinity Schema (type e) fails. -/
def Models.full_folded_involution_sigma_true_atom.infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.foldedModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.foldedModel).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- `full-folded-involution-sigma-true-atom`: Axiom of Infinity (type e) fails. -/
def Models.full_folded_involution_sigma_true_atom.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.foldedModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.foldedModel).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `full-folded-involution-sigma-true-atom`: Possible Infinity (type e) fails. -/
def Models.full_folded_involution_sigma_true_atom.possible_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.foldedModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.foldedModel).HoldsAx Classicism.P.PossibleInfinityE.schemaIn

/-- `full-folded-involution-sigma-true-atom`: Potential Infinity (type e) fails. -/
def Models.full_folded_involution_sigma_true_atom.potential_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.foldedModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.foldedModel).HoldsAx Classicism.P.PotentialInfinityE.schemaIn

/-- `full-folded-involution-sigma-true-atom`: □Relational Choice holds. -/
def Models.full_folded_involution_sigma_true_atom.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.foldedModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.foldedModel).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `full-folded-involution-sigma-true-atom`: Relational Choice holds. -/
def Models.full_folded_involution_sigma_true_atom.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.foldedModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.foldedModel).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `full-folded-involution-sigma-true-atom`: Strong Actuality holds. -/
def Models.full_folded_involution_sigma_true_atom.strong_actuality : Prop :=
  (Classicism.Meta.Intensional.SmallFull.foldedModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.foldedModel).HoldsAx Classicism.P.StrongActuality.schemaIn

/-- `full-folded-involution-sigma-true-atom`: □Strong Actuality holds. -/
def Models.full_folded_involution_sigma_true_atom.necessary_strong_actuality : Prop :=
  (Classicism.Meta.Intensional.SmallFull.foldedModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.foldedModel).HoldsAx Classicism.P.NecStrongActuality.schemaIn

/-- `full-folded-involution-sigma-true-atom`: Transversal Choice holds. -/
def Models.full_folded_involution_sigma_true_atom.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.foldedModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.foldedModel).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `full-folded-involution-sigma-true-atom`: ND (type t) fails. -/
def Models.full_folded_involution_sigma_true_atom.distinctness_necessary_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.foldedModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.foldedModel).HoldsAx Classicism.P.NecessityOfDistinctnessT.schemaIn

/-- `full-folded-involution-individuals-fixed-infinite`: Possible Infinity (type t) fails. -/
def Models.full_folded_involution_individuals_fixed_infinite.possible_infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.foldedNatModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.foldedNatModel).HoldsAx Classicism.P.PossibleInfinityT.schemaIn

/-- `full-folded-involution-individuals-fixed-infinite`: Infinity Schema (type t) fails. -/
def Models.full_folded_involution_individuals_fixed_infinite.infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.foldedNatModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.foldedNatModel).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `full-folded-involution-individuals-fixed-infinite`: Axiom of Infinity (type t) fails. -/
def Models.full_folded_involution_individuals_fixed_infinite.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.foldedNatModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.foldedNatModel).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `full-folded-involution-individuals-fixed-infinite`: □Atomicity holds. -/
def Models.full_folded_involution_individuals_fixed_infinite.necessary_atomicity_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.foldedNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.foldedNatModel).HoldsAx Classicism.P.NecAtomicity.schemaIn

/-- `full-folded-involution-individuals-fixed-infinite`: □Rigid Comprehension holds. -/
def Models.full_folded_involution_individuals_fixed_infinite.necessary_rigid_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.foldedNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.foldedNatModel).HoldsAx Classicism.P.NecRigidComprehension.schemaIn

/-- `full-folded-involution-individuals-fixed-infinite`: Axiom of Infinity (type e) holds. -/
def Models.full_folded_involution_individuals_fixed_infinite.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.foldedNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.foldedNatModel).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `full-folded-involution-individuals-fixed-infinite`: Infinity Schema (type e) holds. -/
def Models.full_folded_involution_individuals_fixed_infinite.infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.foldedNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.foldedNatModel).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- `full-folded-involution-individuals-fixed-infinite`: Truths are ND-necessary holds. -/
def Models.full_folded_involution_individuals_fixed_infinite.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Intensional.SmallFull.foldedNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.foldedNatModel).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `full-folded-involution-individuals-fixed-infinite`: Strong Atomicity (type t) fails. -/
def Models.full_folded_involution_individuals_fixed_infinite.strong_atomicity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.foldedNatModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.foldedNatModel).HoldsAx Classicism.P.StrongAtomicityT.schemaIn

/-- `full-folded-involution-individuals-fixed-infinite`: Fregean Axiom fails. -/
def Models.full_folded_involution_individuals_fixed_infinite.fregean_axiom : Prop :=
  (Classicism.Meta.Intensional.SmallFull.foldedNatModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.foldedNatModel).HoldsAx Classicism.P.FregeanAxiom.schemaIn

/-- `full-folded-involution-individuals-fixed-infinite`: □Relational Choice holds. -/
def Models.full_folded_involution_individuals_fixed_infinite.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.foldedNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.foldedNatModel).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `full-folded-involution-individuals-fixed-infinite`: Relational Choice holds. -/
def Models.full_folded_involution_individuals_fixed_infinite.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.foldedNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.foldedNatModel).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `full-folded-involution-individuals-fixed-infinite`: Strong Actuality holds. -/
def Models.full_folded_involution_individuals_fixed_infinite.strong_actuality : Prop :=
  (Classicism.Meta.Intensional.SmallFull.foldedNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.foldedNatModel).HoldsAx Classicism.P.StrongActuality.schemaIn

/-- `full-folded-involution-individuals-fixed-infinite`: □Strong Actuality holds. -/
def Models.full_folded_involution_individuals_fixed_infinite.necessary_strong_actuality : Prop :=
  (Classicism.Meta.Intensional.SmallFull.foldedNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.foldedNatModel).HoldsAx Classicism.P.NecStrongActuality.schemaIn

/-- `full-folded-involution-individuals-fixed-infinite`: Transversal Choice holds. -/
def Models.full_folded_involution_individuals_fixed_infinite.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.foldedNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.foldedNatModel).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `full-folded-involution-individuals-fixed-infinite`: ND (type t) fails. -/
def Models.full_folded_involution_individuals_fixed_infinite.distinctness_necessary_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.foldedNatModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.foldedNatModel).HoldsAx Classicism.P.NecessityOfDistinctnessT.schemaIn

/-- `full-folded-involution-individuals-fixed-infinite`: Independence (signature Σ) fails. -/
def Models.full_folded_involution_individuals_fixed_infinite.independence_signature_r : Prop :=
  (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SmallFull.foldedNatModel) (Classicism.Meta.Intensional.SmallFull.fullModel_isModel _ _ _)).Admitted ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SmallFull.foldedNatModel) (Classicism.Meta.Intensional.SmallFull.fullModel_isModel _ _ _)).IsModel ∧ ¬ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SmallFull.foldedNatModel) (Classicism.Meta.Intensional.SmallFull.fullModel_isModel _ _ _)).HoldsAx (Classicism.Meta.AxiomSet.independence _)

/-- `full-folded-involution-individuals-fixed-infinite-sigma-true-atom`: Possible Infinity (type t) fails. -/
def Models.full_folded_involution_individuals_fixed_infinite_sigma_true_atom.possible_infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.foldedNatModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.foldedNatModel).HoldsAx Classicism.P.PossibleInfinityT.schemaIn

/-- `full-folded-involution-individuals-fixed-infinite-sigma-true-atom`: Infinity Schema (type t) fails. -/
def Models.full_folded_involution_individuals_fixed_infinite_sigma_true_atom.infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.foldedNatModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.foldedNatModel).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `full-folded-involution-individuals-fixed-infinite-sigma-true-atom`: Axiom of Infinity (type t) fails. -/
def Models.full_folded_involution_individuals_fixed_infinite_sigma_true_atom.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.foldedNatModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.foldedNatModel).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `full-folded-involution-individuals-fixed-infinite-sigma-true-atom`: □Atomicity holds. -/
def Models.full_folded_involution_individuals_fixed_infinite_sigma_true_atom.necessary_atomicity_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.foldedNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.foldedNatModel).HoldsAx Classicism.P.NecAtomicity.schemaIn

/-- `full-folded-involution-individuals-fixed-infinite-sigma-true-atom`: □Rigid Comprehension holds. -/
def Models.full_folded_involution_individuals_fixed_infinite_sigma_true_atom.necessary_rigid_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.foldedNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.foldedNatModel).HoldsAx Classicism.P.NecRigidComprehension.schemaIn

/-- `full-folded-involution-individuals-fixed-infinite-sigma-true-atom`: Axiom of Infinity (type e) holds. -/
def Models.full_folded_involution_individuals_fixed_infinite_sigma_true_atom.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.foldedNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.foldedNatModel).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `full-folded-involution-individuals-fixed-infinite-sigma-true-atom`: Infinity Schema (type e) holds. -/
def Models.full_folded_involution_individuals_fixed_infinite_sigma_true_atom.infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.foldedNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.foldedNatModel).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- `full-folded-involution-individuals-fixed-infinite-sigma-true-atom`: Truths are ND-necessary holds. -/
def Models.full_folded_involution_individuals_fixed_infinite_sigma_true_atom.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Intensional.SmallFull.foldedNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.foldedNatModel).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `full-folded-involution-individuals-fixed-infinite-sigma-true-atom`: Strong Atomicity (type t) fails. -/
def Models.full_folded_involution_individuals_fixed_infinite_sigma_true_atom.strong_atomicity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.foldedNatModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.foldedNatModel).HoldsAx Classicism.P.StrongAtomicityT.schemaIn

/-- `full-folded-involution-individuals-fixed-infinite-sigma-true-atom`: Fregean Axiom fails. -/
def Models.full_folded_involution_individuals_fixed_infinite_sigma_true_atom.fregean_axiom : Prop :=
  (Classicism.Meta.Intensional.SmallFull.foldedNatModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.foldedNatModel).HoldsAx Classicism.P.FregeanAxiom.schemaIn

/-- `full-folded-involution-individuals-fixed-infinite-sigma-true-atom`: □Relational Choice holds. -/
def Models.full_folded_involution_individuals_fixed_infinite_sigma_true_atom.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.foldedNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.foldedNatModel).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `full-folded-involution-individuals-fixed-infinite-sigma-true-atom`: Relational Choice holds. -/
def Models.full_folded_involution_individuals_fixed_infinite_sigma_true_atom.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.foldedNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.foldedNatModel).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `full-folded-involution-individuals-fixed-infinite-sigma-true-atom`: Strong Actuality holds. -/
def Models.full_folded_involution_individuals_fixed_infinite_sigma_true_atom.strong_actuality : Prop :=
  (Classicism.Meta.Intensional.SmallFull.foldedNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.foldedNatModel).HoldsAx Classicism.P.StrongActuality.schemaIn

/-- `full-folded-involution-individuals-fixed-infinite-sigma-true-atom`: □Strong Actuality holds. -/
def Models.full_folded_involution_individuals_fixed_infinite_sigma_true_atom.necessary_strong_actuality : Prop :=
  (Classicism.Meta.Intensional.SmallFull.foldedNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.foldedNatModel).HoldsAx Classicism.P.NecStrongActuality.schemaIn

/-- `full-folded-involution-individuals-fixed-infinite-sigma-true-atom`: Transversal Choice holds. -/
def Models.full_folded_involution_individuals_fixed_infinite_sigma_true_atom.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.foldedNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.foldedNatModel).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `full-folded-involution-individuals-fixed-infinite-sigma-true-atom`: ND (type t) fails. -/
def Models.full_folded_involution_individuals_fixed_infinite_sigma_true_atom.distinctness_necessary_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.foldedNatModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.foldedNatModel).HoldsAx Classicism.P.NecessityOfDistinctnessT.schemaIn

/-- `full-free-loop-with-exit`: □Atomicity holds. -/
def Models.full_free_loop_with_exit.necessary_atomicity_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.loopExitModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.loopExitModel).HoldsAx Classicism.P.NecAtomicity.schemaIn

/-- `full-free-loop-with-exit`: □Rigid Comprehension holds. -/
def Models.full_free_loop_with_exit.necessary_rigid_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.loopExitModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.loopExitModel).HoldsAx Classicism.P.NecRigidComprehension.schemaIn

/-- `full-free-loop-with-exit`: Axiom of Infinity (type t) holds. -/
def Models.full_free_loop_with_exit.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.loopExitModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.loopExitModel).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `full-free-loop-with-exit`: Infinity Schema (type t) holds. -/
def Models.full_free_loop_with_exit.infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.loopExitModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.loopExitModel).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `full-free-loop-with-exit`: Truths are ND-necessary holds. -/
def Models.full_free_loop_with_exit.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Intensional.SmallFull.loopExitModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.loopExitModel).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `full-free-loop-with-exit`: Fregean Axiom fails. -/
def Models.full_free_loop_with_exit.fregean_axiom : Prop :=
  (Classicism.Meta.Intensional.SmallFull.loopExitModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.loopExitModel).HoldsAx Classicism.P.FregeanAxiom.schemaIn

/-- `full-free-loop-with-exit`: Infinity Schema (type e) fails. -/
def Models.full_free_loop_with_exit.infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.loopExitModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.loopExitModel).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- `full-free-loop-with-exit`: Axiom of Infinity (type e) fails. -/
def Models.full_free_loop_with_exit.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.loopExitModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.loopExitModel).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `full-free-loop-with-exit`: Possible Infinity (type e) fails. -/
def Models.full_free_loop_with_exit.possible_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.loopExitModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.loopExitModel).HoldsAx Classicism.P.PossibleInfinityE.schemaIn

/-- `full-free-loop-with-exit`: Potential Infinity (type e) fails. -/
def Models.full_free_loop_with_exit.potential_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.loopExitModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.loopExitModel).HoldsAx Classicism.P.PotentialInfinityE.schemaIn

/-- `full-free-loop-with-exit`: □Relational Choice holds. -/
def Models.full_free_loop_with_exit.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.loopExitModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.loopExitModel).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `full-free-loop-with-exit`: Relational Choice holds. -/
def Models.full_free_loop_with_exit.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.loopExitModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.loopExitModel).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `full-free-loop-with-exit`: Strong Actuality holds. -/
def Models.full_free_loop_with_exit.strong_actuality : Prop :=
  (Classicism.Meta.Intensional.SmallFull.loopExitModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.loopExitModel).HoldsAx Classicism.P.StrongActuality.schemaIn

/-- `full-free-loop-with-exit`: □Strong Actuality holds. -/
def Models.full_free_loop_with_exit.necessary_strong_actuality : Prop :=
  (Classicism.Meta.Intensional.SmallFull.loopExitModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.loopExitModel).HoldsAx Classicism.P.NecStrongActuality.schemaIn

/-- `full-free-loop-with-exit`: Transversal Choice holds. -/
def Models.full_free_loop_with_exit.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.loopExitModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.loopExitModel).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `full-free-loop-with-exit`: ND (type t) fails. -/
def Models.full_free_loop_with_exit.distinctness_necessary_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.loopExitModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.loopExitModel).HoldsAx Classicism.P.NecessityOfDistinctnessT.schemaIn

/-- `full-free-loop-with-exit`: Independence (signature Σ) fails. -/
def Models.full_free_loop_with_exit.independence_signature_r : Prop :=
  (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SmallFull.loopExitModel) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _)).Admitted ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SmallFull.loopExitModel) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _)).IsModel ∧ ¬ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SmallFull.loopExitModel) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _)).HoldsAx (Classicism.Meta.AxiomSet.independence _)

/-- `full-free-loop-with-exit-sigma-true-atom`: □Atomicity holds. -/
def Models.full_free_loop_with_exit_sigma_true_atom.necessary_atomicity_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.loopExitModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.loopExitModel).HoldsAx Classicism.P.NecAtomicity.schemaIn

/-- `full-free-loop-with-exit-sigma-true-atom`: □Rigid Comprehension holds. -/
def Models.full_free_loop_with_exit_sigma_true_atom.necessary_rigid_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.loopExitModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.loopExitModel).HoldsAx Classicism.P.NecRigidComprehension.schemaIn

/-- `full-free-loop-with-exit-sigma-true-atom`: Axiom of Infinity (type t) holds. -/
def Models.full_free_loop_with_exit_sigma_true_atom.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.loopExitModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.loopExitModel).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `full-free-loop-with-exit-sigma-true-atom`: Infinity Schema (type t) holds. -/
def Models.full_free_loop_with_exit_sigma_true_atom.infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.loopExitModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.loopExitModel).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `full-free-loop-with-exit-sigma-true-atom`: Truths are ND-necessary holds. -/
def Models.full_free_loop_with_exit_sigma_true_atom.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Intensional.SmallFull.loopExitModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.loopExitModel).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `full-free-loop-with-exit-sigma-true-atom`: Fregean Axiom fails. -/
def Models.full_free_loop_with_exit_sigma_true_atom.fregean_axiom : Prop :=
  (Classicism.Meta.Intensional.SmallFull.loopExitModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.loopExitModel).HoldsAx Classicism.P.FregeanAxiom.schemaIn

/-- `full-free-loop-with-exit-sigma-true-atom`: Infinity Schema (type e) fails. -/
def Models.full_free_loop_with_exit_sigma_true_atom.infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.loopExitModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.loopExitModel).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- `full-free-loop-with-exit-sigma-true-atom`: Axiom of Infinity (type e) fails. -/
def Models.full_free_loop_with_exit_sigma_true_atom.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.loopExitModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.loopExitModel).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `full-free-loop-with-exit-sigma-true-atom`: Possible Infinity (type e) fails. -/
def Models.full_free_loop_with_exit_sigma_true_atom.possible_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.loopExitModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.loopExitModel).HoldsAx Classicism.P.PossibleInfinityE.schemaIn

/-- `full-free-loop-with-exit-sigma-true-atom`: Potential Infinity (type e) fails. -/
def Models.full_free_loop_with_exit_sigma_true_atom.potential_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.loopExitModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.loopExitModel).HoldsAx Classicism.P.PotentialInfinityE.schemaIn

/-- `full-free-loop-with-exit-sigma-true-atom`: □Relational Choice holds. -/
def Models.full_free_loop_with_exit_sigma_true_atom.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.loopExitModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.loopExitModel).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `full-free-loop-with-exit-sigma-true-atom`: Relational Choice holds. -/
def Models.full_free_loop_with_exit_sigma_true_atom.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.loopExitModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.loopExitModel).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `full-free-loop-with-exit-sigma-true-atom`: Strong Actuality holds. -/
def Models.full_free_loop_with_exit_sigma_true_atom.strong_actuality : Prop :=
  (Classicism.Meta.Intensional.SmallFull.loopExitModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.loopExitModel).HoldsAx Classicism.P.StrongActuality.schemaIn

/-- `full-free-loop-with-exit-sigma-true-atom`: □Strong Actuality holds. -/
def Models.full_free_loop_with_exit_sigma_true_atom.necessary_strong_actuality : Prop :=
  (Classicism.Meta.Intensional.SmallFull.loopExitModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.loopExitModel).HoldsAx Classicism.P.NecStrongActuality.schemaIn

/-- `full-free-loop-with-exit-sigma-true-atom`: Transversal Choice holds. -/
def Models.full_free_loop_with_exit_sigma_true_atom.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.loopExitModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.loopExitModel).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `full-free-loop-with-exit-sigma-true-atom`: ND (type t) fails. -/
def Models.full_free_loop_with_exit_sigma_true_atom.distinctness_necessary_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.loopExitModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.loopExitModel).HoldsAx Classicism.P.NecessityOfDistinctnessT.schemaIn

/-- `full-free-loop-with-exit-individuals-fixed-infinite`: □Atomicity holds. -/
def Models.full_free_loop_with_exit_individuals_fixed_infinite.necessary_atomicity_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.loopExitNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.loopExitNatModel).HoldsAx Classicism.P.NecAtomicity.schemaIn

/-- `full-free-loop-with-exit-individuals-fixed-infinite`: □Rigid Comprehension holds. -/
def Models.full_free_loop_with_exit_individuals_fixed_infinite.necessary_rigid_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.loopExitNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.loopExitNatModel).HoldsAx Classicism.P.NecRigidComprehension.schemaIn

/-- `full-free-loop-with-exit-individuals-fixed-infinite`: Axiom of Infinity (type e) holds. -/
def Models.full_free_loop_with_exit_individuals_fixed_infinite.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.loopExitNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.loopExitNatModel).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `full-free-loop-with-exit-individuals-fixed-infinite`: Infinity Schema (type e) holds. -/
def Models.full_free_loop_with_exit_individuals_fixed_infinite.infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.loopExitNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.loopExitNatModel).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- `full-free-loop-with-exit-individuals-fixed-infinite`: Axiom of Infinity (type t) holds. -/
def Models.full_free_loop_with_exit_individuals_fixed_infinite.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.loopExitNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.loopExitNatModel).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `full-free-loop-with-exit-individuals-fixed-infinite`: Infinity Schema (type t) holds. -/
def Models.full_free_loop_with_exit_individuals_fixed_infinite.infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.loopExitNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.loopExitNatModel).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `full-free-loop-with-exit-individuals-fixed-infinite`: Truths are ND-necessary holds. -/
def Models.full_free_loop_with_exit_individuals_fixed_infinite.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Intensional.SmallFull.loopExitNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.loopExitNatModel).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `full-free-loop-with-exit-individuals-fixed-infinite`: Fregean Axiom fails. -/
def Models.full_free_loop_with_exit_individuals_fixed_infinite.fregean_axiom : Prop :=
  (Classicism.Meta.Intensional.SmallFull.loopExitNatModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.loopExitNatModel).HoldsAx Classicism.P.FregeanAxiom.schemaIn

/-- `full-free-loop-with-exit-individuals-fixed-infinite`: □Relational Choice holds. -/
def Models.full_free_loop_with_exit_individuals_fixed_infinite.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.loopExitNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.loopExitNatModel).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `full-free-loop-with-exit-individuals-fixed-infinite`: Relational Choice holds. -/
def Models.full_free_loop_with_exit_individuals_fixed_infinite.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.loopExitNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.loopExitNatModel).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `full-free-loop-with-exit-individuals-fixed-infinite`: Strong Actuality holds. -/
def Models.full_free_loop_with_exit_individuals_fixed_infinite.strong_actuality : Prop :=
  (Classicism.Meta.Intensional.SmallFull.loopExitNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.loopExitNatModel).HoldsAx Classicism.P.StrongActuality.schemaIn

/-- `full-free-loop-with-exit-individuals-fixed-infinite`: □Strong Actuality holds. -/
def Models.full_free_loop_with_exit_individuals_fixed_infinite.necessary_strong_actuality : Prop :=
  (Classicism.Meta.Intensional.SmallFull.loopExitNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.loopExitNatModel).HoldsAx Classicism.P.NecStrongActuality.schemaIn

/-- `full-free-loop-with-exit-individuals-fixed-infinite`: Transversal Choice holds. -/
def Models.full_free_loop_with_exit_individuals_fixed_infinite.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.loopExitNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.loopExitNatModel).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `full-free-loop-with-exit-individuals-fixed-infinite`: ND (type t) fails. -/
def Models.full_free_loop_with_exit_individuals_fixed_infinite.distinctness_necessary_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.loopExitNatModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.loopExitNatModel).HoldsAx Classicism.P.NecessityOfDistinctnessT.schemaIn

/-- `full-free-loop-with-exit-individuals-fixed-infinite`: Independence (signature Σ) fails. -/
def Models.full_free_loop_with_exit_individuals_fixed_infinite.independence_signature_r : Prop :=
  (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SmallFull.loopExitNatModel) (Classicism.Meta.Intensional.SmallFull.fullModel_isModel _ _ _)).Admitted ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SmallFull.loopExitNatModel) (Classicism.Meta.Intensional.SmallFull.fullModel_isModel _ _ _)).IsModel ∧ ¬ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SmallFull.loopExitNatModel) (Classicism.Meta.Intensional.SmallFull.fullModel_isModel _ _ _)).HoldsAx (Classicism.Meta.AxiomSet.independence _)

/-- `full-free-loop-with-exit-individuals-fixed-infinite-sigma-true-atom`: □Atomicity holds. -/
def Models.full_free_loop_with_exit_individuals_fixed_infinite_sigma_true_atom.necessary_atomicity_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.loopExitNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.loopExitNatModel).HoldsAx Classicism.P.NecAtomicity.schemaIn

/-- `full-free-loop-with-exit-individuals-fixed-infinite-sigma-true-atom`: □Rigid Comprehension holds. -/
def Models.full_free_loop_with_exit_individuals_fixed_infinite_sigma_true_atom.necessary_rigid_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.loopExitNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.loopExitNatModel).HoldsAx Classicism.P.NecRigidComprehension.schemaIn

/-- `full-free-loop-with-exit-individuals-fixed-infinite-sigma-true-atom`: Axiom of Infinity (type e) holds. -/
def Models.full_free_loop_with_exit_individuals_fixed_infinite_sigma_true_atom.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.loopExitNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.loopExitNatModel).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `full-free-loop-with-exit-individuals-fixed-infinite-sigma-true-atom`: Infinity Schema (type e) holds. -/
def Models.full_free_loop_with_exit_individuals_fixed_infinite_sigma_true_atom.infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.loopExitNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.loopExitNatModel).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- `full-free-loop-with-exit-individuals-fixed-infinite-sigma-true-atom`: Axiom of Infinity (type t) holds. -/
def Models.full_free_loop_with_exit_individuals_fixed_infinite_sigma_true_atom.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.loopExitNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.loopExitNatModel).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `full-free-loop-with-exit-individuals-fixed-infinite-sigma-true-atom`: Infinity Schema (type t) holds. -/
def Models.full_free_loop_with_exit_individuals_fixed_infinite_sigma_true_atom.infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.loopExitNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.loopExitNatModel).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `full-free-loop-with-exit-individuals-fixed-infinite-sigma-true-atom`: Truths are ND-necessary holds. -/
def Models.full_free_loop_with_exit_individuals_fixed_infinite_sigma_true_atom.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Intensional.SmallFull.loopExitNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.loopExitNatModel).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `full-free-loop-with-exit-individuals-fixed-infinite-sigma-true-atom`: Fregean Axiom fails. -/
def Models.full_free_loop_with_exit_individuals_fixed_infinite_sigma_true_atom.fregean_axiom : Prop :=
  (Classicism.Meta.Intensional.SmallFull.loopExitNatModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.loopExitNatModel).HoldsAx Classicism.P.FregeanAxiom.schemaIn

/-- `full-free-loop-with-exit-individuals-fixed-infinite-sigma-true-atom`: □Relational Choice holds. -/
def Models.full_free_loop_with_exit_individuals_fixed_infinite_sigma_true_atom.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.loopExitNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.loopExitNatModel).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `full-free-loop-with-exit-individuals-fixed-infinite-sigma-true-atom`: Relational Choice holds. -/
def Models.full_free_loop_with_exit_individuals_fixed_infinite_sigma_true_atom.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.loopExitNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.loopExitNatModel).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `full-free-loop-with-exit-individuals-fixed-infinite-sigma-true-atom`: Strong Actuality holds. -/
def Models.full_free_loop_with_exit_individuals_fixed_infinite_sigma_true_atom.strong_actuality : Prop :=
  (Classicism.Meta.Intensional.SmallFull.loopExitNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.loopExitNatModel).HoldsAx Classicism.P.StrongActuality.schemaIn

/-- `full-free-loop-with-exit-individuals-fixed-infinite-sigma-true-atom`: □Strong Actuality holds. -/
def Models.full_free_loop_with_exit_individuals_fixed_infinite_sigma_true_atom.necessary_strong_actuality : Prop :=
  (Classicism.Meta.Intensional.SmallFull.loopExitNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.loopExitNatModel).HoldsAx Classicism.P.NecStrongActuality.schemaIn

/-- `full-free-loop-with-exit-individuals-fixed-infinite-sigma-true-atom`: Transversal Choice holds. -/
def Models.full_free_loop_with_exit_individuals_fixed_infinite_sigma_true_atom.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.loopExitNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.loopExitNatModel).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `full-free-loop-with-exit-individuals-fixed-infinite-sigma-true-atom`: ND (type t) fails. -/
def Models.full_free_loop_with_exit_individuals_fixed_infinite_sigma_true_atom.distinctness_necessary_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.loopExitNatModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.loopExitNatModel).HoldsAx Classicism.P.NecessityOfDistinctnessT.schemaIn

/-- `full-involution-with-exit`: Possible Infinity (type t) fails. -/
def Models.full_involution_with_exit.possible_infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.invExitModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.invExitModel).HoldsAx Classicism.P.PossibleInfinityT.schemaIn

/-- `full-involution-with-exit`: Infinity Schema (type t) fails. -/
def Models.full_involution_with_exit.infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.invExitModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.invExitModel).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `full-involution-with-exit`: Axiom of Infinity (type t) fails. -/
def Models.full_involution_with_exit.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.invExitModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.invExitModel).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `full-involution-with-exit`: □Atomicity holds. -/
def Models.full_involution_with_exit.necessary_atomicity_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.invExitModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.invExitModel).HoldsAx Classicism.P.NecAtomicity.schemaIn

/-- `full-involution-with-exit`: □Rigid Comprehension holds. -/
def Models.full_involution_with_exit.necessary_rigid_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.invExitModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.invExitModel).HoldsAx Classicism.P.NecRigidComprehension.schemaIn

/-- `full-involution-with-exit`: Truths are ND-necessary fails. -/
def Models.full_involution_with_exit.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Intensional.SmallFull.invExitModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.invExitModel).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `full-involution-with-exit`: Fregean Axiom fails. -/
def Models.full_involution_with_exit.fregean_axiom : Prop :=
  (Classicism.Meta.Intensional.SmallFull.invExitModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.invExitModel).HoldsAx Classicism.P.FregeanAxiom.schemaIn

/-- `full-involution-with-exit`: Infinity Schema (type e) fails. -/
def Models.full_involution_with_exit.infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.invExitModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.invExitModel).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- `full-involution-with-exit`: Axiom of Infinity (type e) fails. -/
def Models.full_involution_with_exit.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.invExitModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.invExitModel).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `full-involution-with-exit`: Possible Infinity (type e) fails. -/
def Models.full_involution_with_exit.possible_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.invExitModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.invExitModel).HoldsAx Classicism.P.PossibleInfinityE.schemaIn

/-- `full-involution-with-exit`: Potential Infinity (type e) fails. -/
def Models.full_involution_with_exit.potential_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.invExitModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.invExitModel).HoldsAx Classicism.P.PotentialInfinityE.schemaIn

/-- `full-involution-with-exit`: □Relational Choice holds. -/
def Models.full_involution_with_exit.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.invExitModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.invExitModel).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `full-involution-with-exit`: Relational Choice holds. -/
def Models.full_involution_with_exit.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.invExitModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.invExitModel).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `full-involution-with-exit`: Strong Actuality holds. -/
def Models.full_involution_with_exit.strong_actuality : Prop :=
  (Classicism.Meta.Intensional.SmallFull.invExitModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.invExitModel).HoldsAx Classicism.P.StrongActuality.schemaIn

/-- `full-involution-with-exit`: □Strong Actuality holds. -/
def Models.full_involution_with_exit.necessary_strong_actuality : Prop :=
  (Classicism.Meta.Intensional.SmallFull.invExitModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.invExitModel).HoldsAx Classicism.P.NecStrongActuality.schemaIn

/-- `full-involution-with-exit`: Transversal Choice holds. -/
def Models.full_involution_with_exit.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.invExitModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.invExitModel).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `full-involution-with-exit`: ND (type t) fails. -/
def Models.full_involution_with_exit.distinctness_necessary_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.invExitModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.invExitModel).HoldsAx Classicism.P.NecessityOfDistinctnessT.schemaIn

/-- `full-involution-with-exit`: Independence (signature Σ) fails. -/
def Models.full_involution_with_exit.independence_signature_r : Prop :=
  (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SmallFull.invExitModel) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _)).Admitted ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SmallFull.invExitModel) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _)).IsModel ∧ ¬ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SmallFull.invExitModel) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _)).HoldsAx (Classicism.Meta.AxiomSet.independence _)

/-- `full-involution-with-exit-sigma-true-atom`: Possible Infinity (type t) fails. -/
def Models.full_involution_with_exit_sigma_true_atom.possible_infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.invExitModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.invExitModel).HoldsAx Classicism.P.PossibleInfinityT.schemaIn

/-- `full-involution-with-exit-sigma-true-atom`: Infinity Schema (type t) fails. -/
def Models.full_involution_with_exit_sigma_true_atom.infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.invExitModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.invExitModel).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `full-involution-with-exit-sigma-true-atom`: Axiom of Infinity (type t) fails. -/
def Models.full_involution_with_exit_sigma_true_atom.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.invExitModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.invExitModel).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `full-involution-with-exit-sigma-true-atom`: □Atomicity holds. -/
def Models.full_involution_with_exit_sigma_true_atom.necessary_atomicity_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.invExitModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.invExitModel).HoldsAx Classicism.P.NecAtomicity.schemaIn

/-- `full-involution-with-exit-sigma-true-atom`: □Rigid Comprehension holds. -/
def Models.full_involution_with_exit_sigma_true_atom.necessary_rigid_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.invExitModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.invExitModel).HoldsAx Classicism.P.NecRigidComprehension.schemaIn

/-- `full-involution-with-exit-sigma-true-atom`: Truths are ND-necessary fails. -/
def Models.full_involution_with_exit_sigma_true_atom.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Intensional.SmallFull.invExitModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.invExitModel).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `full-involution-with-exit-sigma-true-atom`: Fregean Axiom fails. -/
def Models.full_involution_with_exit_sigma_true_atom.fregean_axiom : Prop :=
  (Classicism.Meta.Intensional.SmallFull.invExitModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.invExitModel).HoldsAx Classicism.P.FregeanAxiom.schemaIn

/-- `full-involution-with-exit-sigma-true-atom`: Infinity Schema (type e) fails. -/
def Models.full_involution_with_exit_sigma_true_atom.infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.invExitModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.invExitModel).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- `full-involution-with-exit-sigma-true-atom`: Axiom of Infinity (type e) fails. -/
def Models.full_involution_with_exit_sigma_true_atom.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.invExitModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.invExitModel).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `full-involution-with-exit-sigma-true-atom`: Possible Infinity (type e) fails. -/
def Models.full_involution_with_exit_sigma_true_atom.possible_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.invExitModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.invExitModel).HoldsAx Classicism.P.PossibleInfinityE.schemaIn

/-- `full-involution-with-exit-sigma-true-atom`: Potential Infinity (type e) fails. -/
def Models.full_involution_with_exit_sigma_true_atom.potential_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.invExitModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.invExitModel).HoldsAx Classicism.P.PotentialInfinityE.schemaIn

/-- `full-involution-with-exit-sigma-true-atom`: □Relational Choice holds. -/
def Models.full_involution_with_exit_sigma_true_atom.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.invExitModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.invExitModel).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `full-involution-with-exit-sigma-true-atom`: Relational Choice holds. -/
def Models.full_involution_with_exit_sigma_true_atom.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.invExitModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.invExitModel).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `full-involution-with-exit-sigma-true-atom`: Strong Actuality holds. -/
def Models.full_involution_with_exit_sigma_true_atom.strong_actuality : Prop :=
  (Classicism.Meta.Intensional.SmallFull.invExitModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.invExitModel).HoldsAx Classicism.P.StrongActuality.schemaIn

/-- `full-involution-with-exit-sigma-true-atom`: □Strong Actuality holds. -/
def Models.full_involution_with_exit_sigma_true_atom.necessary_strong_actuality : Prop :=
  (Classicism.Meta.Intensional.SmallFull.invExitModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.invExitModel).HoldsAx Classicism.P.NecStrongActuality.schemaIn

/-- `full-involution-with-exit-sigma-true-atom`: Transversal Choice holds. -/
def Models.full_involution_with_exit_sigma_true_atom.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.invExitModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.invExitModel).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `full-involution-with-exit-sigma-true-atom`: ND (type t) fails. -/
def Models.full_involution_with_exit_sigma_true_atom.distinctness_necessary_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.invExitModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.invExitModel).HoldsAx Classicism.P.NecessityOfDistinctnessT.schemaIn

/-- `full-involution-with-exit-individuals-fixed-infinite`: Possible Infinity (type t) fails. -/
def Models.full_involution_with_exit_individuals_fixed_infinite.possible_infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.invExitNatModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.invExitNatModel).HoldsAx Classicism.P.PossibleInfinityT.schemaIn

/-- `full-involution-with-exit-individuals-fixed-infinite`: Infinity Schema (type t) fails. -/
def Models.full_involution_with_exit_individuals_fixed_infinite.infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.invExitNatModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.invExitNatModel).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `full-involution-with-exit-individuals-fixed-infinite`: Axiom of Infinity (type t) fails. -/
def Models.full_involution_with_exit_individuals_fixed_infinite.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.invExitNatModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.invExitNatModel).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `full-involution-with-exit-individuals-fixed-infinite`: □Atomicity holds. -/
def Models.full_involution_with_exit_individuals_fixed_infinite.necessary_atomicity_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.invExitNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.invExitNatModel).HoldsAx Classicism.P.NecAtomicity.schemaIn

/-- `full-involution-with-exit-individuals-fixed-infinite`: □Rigid Comprehension holds. -/
def Models.full_involution_with_exit_individuals_fixed_infinite.necessary_rigid_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.invExitNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.invExitNatModel).HoldsAx Classicism.P.NecRigidComprehension.schemaIn

/-- `full-involution-with-exit-individuals-fixed-infinite`: Axiom of Infinity (type e) holds. -/
def Models.full_involution_with_exit_individuals_fixed_infinite.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.invExitNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.invExitNatModel).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `full-involution-with-exit-individuals-fixed-infinite`: Infinity Schema (type e) holds. -/
def Models.full_involution_with_exit_individuals_fixed_infinite.infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.invExitNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.invExitNatModel).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- `full-involution-with-exit-individuals-fixed-infinite`: Truths are ND-necessary fails. -/
def Models.full_involution_with_exit_individuals_fixed_infinite.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Intensional.SmallFull.invExitNatModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.invExitNatModel).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `full-involution-with-exit-individuals-fixed-infinite`: Fregean Axiom fails. -/
def Models.full_involution_with_exit_individuals_fixed_infinite.fregean_axiom : Prop :=
  (Classicism.Meta.Intensional.SmallFull.invExitNatModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.invExitNatModel).HoldsAx Classicism.P.FregeanAxiom.schemaIn

/-- `full-involution-with-exit-individuals-fixed-infinite`: □Relational Choice holds. -/
def Models.full_involution_with_exit_individuals_fixed_infinite.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.invExitNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.invExitNatModel).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `full-involution-with-exit-individuals-fixed-infinite`: Relational Choice holds. -/
def Models.full_involution_with_exit_individuals_fixed_infinite.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.invExitNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.invExitNatModel).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `full-involution-with-exit-individuals-fixed-infinite`: Strong Actuality holds. -/
def Models.full_involution_with_exit_individuals_fixed_infinite.strong_actuality : Prop :=
  (Classicism.Meta.Intensional.SmallFull.invExitNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.invExitNatModel).HoldsAx Classicism.P.StrongActuality.schemaIn

/-- `full-involution-with-exit-individuals-fixed-infinite`: □Strong Actuality holds. -/
def Models.full_involution_with_exit_individuals_fixed_infinite.necessary_strong_actuality : Prop :=
  (Classicism.Meta.Intensional.SmallFull.invExitNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.invExitNatModel).HoldsAx Classicism.P.NecStrongActuality.schemaIn

/-- `full-involution-with-exit-individuals-fixed-infinite`: Transversal Choice holds. -/
def Models.full_involution_with_exit_individuals_fixed_infinite.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.invExitNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.invExitNatModel).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `full-involution-with-exit-individuals-fixed-infinite`: ND (type t) fails. -/
def Models.full_involution_with_exit_individuals_fixed_infinite.distinctness_necessary_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.invExitNatModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.invExitNatModel).HoldsAx Classicism.P.NecessityOfDistinctnessT.schemaIn

/-- `full-involution-with-exit-individuals-fixed-infinite`: Independence (signature Σ) fails. -/
def Models.full_involution_with_exit_individuals_fixed_infinite.independence_signature_r : Prop :=
  (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SmallFull.invExitNatModel) (Classicism.Meta.Intensional.SmallFull.fullModel_isModel _ _ _)).Admitted ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SmallFull.invExitNatModel) (Classicism.Meta.Intensional.SmallFull.fullModel_isModel _ _ _)).IsModel ∧ ¬ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SmallFull.invExitNatModel) (Classicism.Meta.Intensional.SmallFull.fullModel_isModel _ _ _)).HoldsAx (Classicism.Meta.AxiomSet.independence _)

/-- `full-involution-with-exit-individuals-fixed-infinite-sigma-true-atom`: Possible Infinity (type t) fails. -/
def Models.full_involution_with_exit_individuals_fixed_infinite_sigma_true_atom.possible_infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.invExitNatModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.invExitNatModel).HoldsAx Classicism.P.PossibleInfinityT.schemaIn

/-- `full-involution-with-exit-individuals-fixed-infinite-sigma-true-atom`: Infinity Schema (type t) fails. -/
def Models.full_involution_with_exit_individuals_fixed_infinite_sigma_true_atom.infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.invExitNatModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.invExitNatModel).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `full-involution-with-exit-individuals-fixed-infinite-sigma-true-atom`: Axiom of Infinity (type t) fails. -/
def Models.full_involution_with_exit_individuals_fixed_infinite_sigma_true_atom.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.invExitNatModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.invExitNatModel).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `full-involution-with-exit-individuals-fixed-infinite-sigma-true-atom`: □Atomicity holds. -/
def Models.full_involution_with_exit_individuals_fixed_infinite_sigma_true_atom.necessary_atomicity_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.invExitNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.invExitNatModel).HoldsAx Classicism.P.NecAtomicity.schemaIn

/-- `full-involution-with-exit-individuals-fixed-infinite-sigma-true-atom`: □Rigid Comprehension holds. -/
def Models.full_involution_with_exit_individuals_fixed_infinite_sigma_true_atom.necessary_rigid_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.invExitNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.invExitNatModel).HoldsAx Classicism.P.NecRigidComprehension.schemaIn

/-- `full-involution-with-exit-individuals-fixed-infinite-sigma-true-atom`: Axiom of Infinity (type e) holds. -/
def Models.full_involution_with_exit_individuals_fixed_infinite_sigma_true_atom.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.invExitNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.invExitNatModel).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `full-involution-with-exit-individuals-fixed-infinite-sigma-true-atom`: Infinity Schema (type e) holds. -/
def Models.full_involution_with_exit_individuals_fixed_infinite_sigma_true_atom.infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.invExitNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.invExitNatModel).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- `full-involution-with-exit-individuals-fixed-infinite-sigma-true-atom`: Truths are ND-necessary fails. -/
def Models.full_involution_with_exit_individuals_fixed_infinite_sigma_true_atom.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Intensional.SmallFull.invExitNatModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.invExitNatModel).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `full-involution-with-exit-individuals-fixed-infinite-sigma-true-atom`: Fregean Axiom fails. -/
def Models.full_involution_with_exit_individuals_fixed_infinite_sigma_true_atom.fregean_axiom : Prop :=
  (Classicism.Meta.Intensional.SmallFull.invExitNatModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.invExitNatModel).HoldsAx Classicism.P.FregeanAxiom.schemaIn

/-- `full-involution-with-exit-individuals-fixed-infinite-sigma-true-atom`: □Relational Choice holds. -/
def Models.full_involution_with_exit_individuals_fixed_infinite_sigma_true_atom.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.invExitNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.invExitNatModel).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `full-involution-with-exit-individuals-fixed-infinite-sigma-true-atom`: Relational Choice holds. -/
def Models.full_involution_with_exit_individuals_fixed_infinite_sigma_true_atom.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.invExitNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.invExitNatModel).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `full-involution-with-exit-individuals-fixed-infinite-sigma-true-atom`: Strong Actuality holds. -/
def Models.full_involution_with_exit_individuals_fixed_infinite_sigma_true_atom.strong_actuality : Prop :=
  (Classicism.Meta.Intensional.SmallFull.invExitNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.invExitNatModel).HoldsAx Classicism.P.StrongActuality.schemaIn

/-- `full-involution-with-exit-individuals-fixed-infinite-sigma-true-atom`: □Strong Actuality holds. -/
def Models.full_involution_with_exit_individuals_fixed_infinite_sigma_true_atom.necessary_strong_actuality : Prop :=
  (Classicism.Meta.Intensional.SmallFull.invExitNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.invExitNatModel).HoldsAx Classicism.P.NecStrongActuality.schemaIn

/-- `full-involution-with-exit-individuals-fixed-infinite-sigma-true-atom`: Transversal Choice holds. -/
def Models.full_involution_with_exit_individuals_fixed_infinite_sigma_true_atom.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.invExitNatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.invExitNatModel).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `full-involution-with-exit-individuals-fixed-infinite-sigma-true-atom`: ND (type t) fails. -/
def Models.full_involution_with_exit_individuals_fixed_infinite_sigma_true_atom.distinctness_necessary_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.invExitNatModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.invExitNatModel).HoldsAx Classicism.P.NecessityOfDistinctnessT.schemaIn

/-- `full-two-object-retract-at-w1`: Possible Infinity (type t) fails. -/
def Models.full_two_object_retract_at_w1.possible_infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.retractW1Model).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.retractW1Model).HoldsAx Classicism.P.PossibleInfinityT.schemaIn

/-- `full-two-object-retract-at-w1`: Infinity Schema (type t) fails. -/
def Models.full_two_object_retract_at_w1.infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.retractW1Model).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.retractW1Model).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `full-two-object-retract-at-w1`: Axiom of Infinity (type t) fails. -/
def Models.full_two_object_retract_at_w1.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.retractW1Model).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.retractW1Model).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `full-two-object-retract-at-w1`: □Atomicity holds. -/
def Models.full_two_object_retract_at_w1.necessary_atomicity_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.retractW1Model).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.retractW1Model).HoldsAx Classicism.P.NecAtomicity.schemaIn

/-- `full-two-object-retract-at-w1`: □Rigid Comprehension holds. -/
def Models.full_two_object_retract_at_w1.necessary_rigid_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.retractW1Model).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.retractW1Model).HoldsAx Classicism.P.NecRigidComprehension.schemaIn

/-- `full-two-object-retract-at-w1`: Truths are ND-necessary holds. -/
def Models.full_two_object_retract_at_w1.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Intensional.SmallFull.retractW1Model).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.retractW1Model).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `full-two-object-retract-at-w1`: Strong Atomicity (type t) fails. -/
def Models.full_two_object_retract_at_w1.strong_atomicity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.retractW1Model).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.retractW1Model).HoldsAx Classicism.P.StrongAtomicityT.schemaIn

/-- `full-two-object-retract-at-w1`: Fregean Axiom fails. -/
def Models.full_two_object_retract_at_w1.fregean_axiom : Prop :=
  (Classicism.Meta.Intensional.SmallFull.retractW1Model).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.retractW1Model).HoldsAx Classicism.P.FregeanAxiom.schemaIn

/-- `full-two-object-retract-at-w1`: Infinity Schema (type e) fails. -/
def Models.full_two_object_retract_at_w1.infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.retractW1Model).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.retractW1Model).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- `full-two-object-retract-at-w1`: Axiom of Infinity (type e) fails. -/
def Models.full_two_object_retract_at_w1.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.retractW1Model).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.retractW1Model).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `full-two-object-retract-at-w1`: Possible Infinity (type e) fails. -/
def Models.full_two_object_retract_at_w1.possible_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.retractW1Model).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.retractW1Model).HoldsAx Classicism.P.PossibleInfinityE.schemaIn

/-- `full-two-object-retract-at-w1`: Potential Infinity (type e) fails. -/
def Models.full_two_object_retract_at_w1.potential_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.retractW1Model).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.retractW1Model).HoldsAx Classicism.P.PotentialInfinityE.schemaIn

/-- `full-two-object-retract-at-w1`: □Relational Choice holds. -/
def Models.full_two_object_retract_at_w1.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.retractW1Model).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.retractW1Model).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `full-two-object-retract-at-w1`: Relational Choice holds. -/
def Models.full_two_object_retract_at_w1.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.retractW1Model).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.retractW1Model).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `full-two-object-retract-at-w1`: Strong Actuality holds. -/
def Models.full_two_object_retract_at_w1.strong_actuality : Prop :=
  (Classicism.Meta.Intensional.SmallFull.retractW1Model).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.retractW1Model).HoldsAx Classicism.P.StrongActuality.schemaIn

/-- `full-two-object-retract-at-w1`: □Strong Actuality holds. -/
def Models.full_two_object_retract_at_w1.necessary_strong_actuality : Prop :=
  (Classicism.Meta.Intensional.SmallFull.retractW1Model).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.retractW1Model).HoldsAx Classicism.P.NecStrongActuality.schemaIn

/-- `full-two-object-retract-at-w1`: Transversal Choice holds. -/
def Models.full_two_object_retract_at_w1.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.retractW1Model).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.retractW1Model).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `full-two-object-retract-at-w1`: ND (type t) fails. -/
def Models.full_two_object_retract_at_w1.distinctness_necessary_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.retractW1Model).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.retractW1Model).HoldsAx Classicism.P.NecessityOfDistinctnessT.schemaIn

/-- `full-two-object-retract-at-w1`: Independence (signature Σ) fails. -/
def Models.full_two_object_retract_at_w1.independence_signature_r : Prop :=
  (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SmallFull.retractW1Model) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _)).Admitted ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SmallFull.retractW1Model) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _)).IsModel ∧ ¬ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SmallFull.retractW1Model) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _)).HoldsAx (Classicism.Meta.AxiomSet.independence _)

/-- `full-two-object-retract-at-w1-sigma-true-atom`: Possible Infinity (type t) fails. -/
def Models.full_two_object_retract_at_w1_sigma_true_atom.possible_infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.retractW1Model).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.retractW1Model).HoldsAx Classicism.P.PossibleInfinityT.schemaIn

/-- `full-two-object-retract-at-w1-sigma-true-atom`: Infinity Schema (type t) fails. -/
def Models.full_two_object_retract_at_w1_sigma_true_atom.infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.retractW1Model).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.retractW1Model).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `full-two-object-retract-at-w1-sigma-true-atom`: Axiom of Infinity (type t) fails. -/
def Models.full_two_object_retract_at_w1_sigma_true_atom.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.retractW1Model).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.retractW1Model).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `full-two-object-retract-at-w1-sigma-true-atom`: □Atomicity holds. -/
def Models.full_two_object_retract_at_w1_sigma_true_atom.necessary_atomicity_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.retractW1Model).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.retractW1Model).HoldsAx Classicism.P.NecAtomicity.schemaIn

/-- `full-two-object-retract-at-w1-sigma-true-atom`: □Rigid Comprehension holds. -/
def Models.full_two_object_retract_at_w1_sigma_true_atom.necessary_rigid_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.retractW1Model).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.retractW1Model).HoldsAx Classicism.P.NecRigidComprehension.schemaIn

/-- `full-two-object-retract-at-w1-sigma-true-atom`: Truths are ND-necessary holds. -/
def Models.full_two_object_retract_at_w1_sigma_true_atom.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Intensional.SmallFull.retractW1Model).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.retractW1Model).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `full-two-object-retract-at-w1-sigma-true-atom`: Strong Atomicity (type t) fails. -/
def Models.full_two_object_retract_at_w1_sigma_true_atom.strong_atomicity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.retractW1Model).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.retractW1Model).HoldsAx Classicism.P.StrongAtomicityT.schemaIn

/-- `full-two-object-retract-at-w1-sigma-true-atom`: Fregean Axiom fails. -/
def Models.full_two_object_retract_at_w1_sigma_true_atom.fregean_axiom : Prop :=
  (Classicism.Meta.Intensional.SmallFull.retractW1Model).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.retractW1Model).HoldsAx Classicism.P.FregeanAxiom.schemaIn

/-- `full-two-object-retract-at-w1-sigma-true-atom`: Infinity Schema (type e) fails. -/
def Models.full_two_object_retract_at_w1_sigma_true_atom.infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.retractW1Model).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.retractW1Model).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- `full-two-object-retract-at-w1-sigma-true-atom`: Axiom of Infinity (type e) fails. -/
def Models.full_two_object_retract_at_w1_sigma_true_atom.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.retractW1Model).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.retractW1Model).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `full-two-object-retract-at-w1-sigma-true-atom`: Possible Infinity (type e) fails. -/
def Models.full_two_object_retract_at_w1_sigma_true_atom.possible_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.retractW1Model).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.retractW1Model).HoldsAx Classicism.P.PossibleInfinityE.schemaIn

/-- `full-two-object-retract-at-w1-sigma-true-atom`: Potential Infinity (type e) fails. -/
def Models.full_two_object_retract_at_w1_sigma_true_atom.potential_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.retractW1Model).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.retractW1Model).HoldsAx Classicism.P.PotentialInfinityE.schemaIn

/-- `full-two-object-retract-at-w1-sigma-true-atom`: □Relational Choice holds. -/
def Models.full_two_object_retract_at_w1_sigma_true_atom.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.retractW1Model).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.retractW1Model).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `full-two-object-retract-at-w1-sigma-true-atom`: Relational Choice holds. -/
def Models.full_two_object_retract_at_w1_sigma_true_atom.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.retractW1Model).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.retractW1Model).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `full-two-object-retract-at-w1-sigma-true-atom`: Strong Actuality holds. -/
def Models.full_two_object_retract_at_w1_sigma_true_atom.strong_actuality : Prop :=
  (Classicism.Meta.Intensional.SmallFull.retractW1Model).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.retractW1Model).HoldsAx Classicism.P.StrongActuality.schemaIn

/-- `full-two-object-retract-at-w1-sigma-true-atom`: □Strong Actuality holds. -/
def Models.full_two_object_retract_at_w1_sigma_true_atom.necessary_strong_actuality : Prop :=
  (Classicism.Meta.Intensional.SmallFull.retractW1Model).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.retractW1Model).HoldsAx Classicism.P.NecStrongActuality.schemaIn

/-- `full-two-object-retract-at-w1-sigma-true-atom`: Transversal Choice holds. -/
def Models.full_two_object_retract_at_w1_sigma_true_atom.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.retractW1Model).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.retractW1Model).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `full-two-object-retract-at-w1-sigma-true-atom`: ND (type t) fails. -/
def Models.full_two_object_retract_at_w1_sigma_true_atom.distinctness_necessary_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.retractW1Model).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.retractW1Model).HoldsAx Classicism.P.NecessityOfDistinctnessT.schemaIn

/-- `full-two-object-retract-at-w1-individuals-fixed-infinite`: Possible Infinity (type t) fails. -/
def Models.full_two_object_retract_at_w1_individuals_fixed_infinite.possible_infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.retractW1NatModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.retractW1NatModel).HoldsAx Classicism.P.PossibleInfinityT.schemaIn

/-- `full-two-object-retract-at-w1-individuals-fixed-infinite`: Infinity Schema (type t) fails. -/
def Models.full_two_object_retract_at_w1_individuals_fixed_infinite.infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.retractW1NatModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.retractW1NatModel).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `full-two-object-retract-at-w1-individuals-fixed-infinite`: Axiom of Infinity (type t) fails. -/
def Models.full_two_object_retract_at_w1_individuals_fixed_infinite.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.retractW1NatModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.retractW1NatModel).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `full-two-object-retract-at-w1-individuals-fixed-infinite`: □Atomicity holds. -/
def Models.full_two_object_retract_at_w1_individuals_fixed_infinite.necessary_atomicity_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.retractW1NatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.retractW1NatModel).HoldsAx Classicism.P.NecAtomicity.schemaIn

/-- `full-two-object-retract-at-w1-individuals-fixed-infinite`: □Rigid Comprehension holds. -/
def Models.full_two_object_retract_at_w1_individuals_fixed_infinite.necessary_rigid_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.retractW1NatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.retractW1NatModel).HoldsAx Classicism.P.NecRigidComprehension.schemaIn

/-- `full-two-object-retract-at-w1-individuals-fixed-infinite`: Axiom of Infinity (type e) holds. -/
def Models.full_two_object_retract_at_w1_individuals_fixed_infinite.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.retractW1NatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.retractW1NatModel).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `full-two-object-retract-at-w1-individuals-fixed-infinite`: Infinity Schema (type e) holds. -/
def Models.full_two_object_retract_at_w1_individuals_fixed_infinite.infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.retractW1NatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.retractW1NatModel).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- `full-two-object-retract-at-w1-individuals-fixed-infinite`: Truths are ND-necessary holds. -/
def Models.full_two_object_retract_at_w1_individuals_fixed_infinite.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Intensional.SmallFull.retractW1NatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.retractW1NatModel).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `full-two-object-retract-at-w1-individuals-fixed-infinite`: Strong Atomicity (type t) fails. -/
def Models.full_two_object_retract_at_w1_individuals_fixed_infinite.strong_atomicity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.retractW1NatModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.retractW1NatModel).HoldsAx Classicism.P.StrongAtomicityT.schemaIn

/-- `full-two-object-retract-at-w1-individuals-fixed-infinite`: Fregean Axiom fails. -/
def Models.full_two_object_retract_at_w1_individuals_fixed_infinite.fregean_axiom : Prop :=
  (Classicism.Meta.Intensional.SmallFull.retractW1NatModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.retractW1NatModel).HoldsAx Classicism.P.FregeanAxiom.schemaIn

/-- `full-two-object-retract-at-w1-individuals-fixed-infinite`: □Relational Choice holds. -/
def Models.full_two_object_retract_at_w1_individuals_fixed_infinite.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.retractW1NatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.retractW1NatModel).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `full-two-object-retract-at-w1-individuals-fixed-infinite`: Relational Choice holds. -/
def Models.full_two_object_retract_at_w1_individuals_fixed_infinite.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.retractW1NatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.retractW1NatModel).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `full-two-object-retract-at-w1-individuals-fixed-infinite`: Strong Actuality holds. -/
def Models.full_two_object_retract_at_w1_individuals_fixed_infinite.strong_actuality : Prop :=
  (Classicism.Meta.Intensional.SmallFull.retractW1NatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.retractW1NatModel).HoldsAx Classicism.P.StrongActuality.schemaIn

/-- `full-two-object-retract-at-w1-individuals-fixed-infinite`: □Strong Actuality holds. -/
def Models.full_two_object_retract_at_w1_individuals_fixed_infinite.necessary_strong_actuality : Prop :=
  (Classicism.Meta.Intensional.SmallFull.retractW1NatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.retractW1NatModel).HoldsAx Classicism.P.NecStrongActuality.schemaIn

/-- `full-two-object-retract-at-w1-individuals-fixed-infinite`: Transversal Choice holds. -/
def Models.full_two_object_retract_at_w1_individuals_fixed_infinite.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.retractW1NatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.retractW1NatModel).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `full-two-object-retract-at-w1-individuals-fixed-infinite`: ND (type t) fails. -/
def Models.full_two_object_retract_at_w1_individuals_fixed_infinite.distinctness_necessary_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.retractW1NatModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.retractW1NatModel).HoldsAx Classicism.P.NecessityOfDistinctnessT.schemaIn

/-- `full-two-object-retract-at-w1-individuals-fixed-infinite`: Independence (signature Σ) fails. -/
def Models.full_two_object_retract_at_w1_individuals_fixed_infinite.independence_signature_r : Prop :=
  (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SmallFull.retractW1NatModel) (Classicism.Meta.Intensional.SmallFull.fullModel_isModel _ _ _)).Admitted ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SmallFull.retractW1NatModel) (Classicism.Meta.Intensional.SmallFull.fullModel_isModel _ _ _)).IsModel ∧ ¬ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SmallFull.retractW1NatModel) (Classicism.Meta.Intensional.SmallFull.fullModel_isModel _ _ _)).HoldsAx (Classicism.Meta.AxiomSet.independence _)

/-- `full-two-object-retract-at-w1-individuals-fixed-infinite-sigma-true-atom`: Possible Infinity (type t) fails. -/
def Models.full_two_object_retract_at_w1_individuals_fixed_infinite_sigma_true_atom.possible_infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.retractW1NatModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.retractW1NatModel).HoldsAx Classicism.P.PossibleInfinityT.schemaIn

/-- `full-two-object-retract-at-w1-individuals-fixed-infinite-sigma-true-atom`: Infinity Schema (type t) fails. -/
def Models.full_two_object_retract_at_w1_individuals_fixed_infinite_sigma_true_atom.infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.retractW1NatModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.retractW1NatModel).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `full-two-object-retract-at-w1-individuals-fixed-infinite-sigma-true-atom`: Axiom of Infinity (type t) fails. -/
def Models.full_two_object_retract_at_w1_individuals_fixed_infinite_sigma_true_atom.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.retractW1NatModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.retractW1NatModel).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `full-two-object-retract-at-w1-individuals-fixed-infinite-sigma-true-atom`: □Atomicity holds. -/
def Models.full_two_object_retract_at_w1_individuals_fixed_infinite_sigma_true_atom.necessary_atomicity_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.retractW1NatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.retractW1NatModel).HoldsAx Classicism.P.NecAtomicity.schemaIn

/-- `full-two-object-retract-at-w1-individuals-fixed-infinite-sigma-true-atom`: □Rigid Comprehension holds. -/
def Models.full_two_object_retract_at_w1_individuals_fixed_infinite_sigma_true_atom.necessary_rigid_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.retractW1NatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.retractW1NatModel).HoldsAx Classicism.P.NecRigidComprehension.schemaIn

/-- `full-two-object-retract-at-w1-individuals-fixed-infinite-sigma-true-atom`: Axiom of Infinity (type e) holds. -/
def Models.full_two_object_retract_at_w1_individuals_fixed_infinite_sigma_true_atom.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.retractW1NatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.retractW1NatModel).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `full-two-object-retract-at-w1-individuals-fixed-infinite-sigma-true-atom`: Infinity Schema (type e) holds. -/
def Models.full_two_object_retract_at_w1_individuals_fixed_infinite_sigma_true_atom.infinity_e : Prop :=
  (Classicism.Meta.Intensional.SmallFull.retractW1NatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.retractW1NatModel).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- `full-two-object-retract-at-w1-individuals-fixed-infinite-sigma-true-atom`: Truths are ND-necessary holds. -/
def Models.full_two_object_retract_at_w1_individuals_fixed_infinite_sigma_true_atom.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Intensional.SmallFull.retractW1NatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.retractW1NatModel).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `full-two-object-retract-at-w1-individuals-fixed-infinite-sigma-true-atom`: Strong Atomicity (type t) fails. -/
def Models.full_two_object_retract_at_w1_individuals_fixed_infinite_sigma_true_atom.strong_atomicity_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.retractW1NatModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.retractW1NatModel).HoldsAx Classicism.P.StrongAtomicityT.schemaIn

/-- `full-two-object-retract-at-w1-individuals-fixed-infinite-sigma-true-atom`: Fregean Axiom fails. -/
def Models.full_two_object_retract_at_w1_individuals_fixed_infinite_sigma_true_atom.fregean_axiom : Prop :=
  (Classicism.Meta.Intensional.SmallFull.retractW1NatModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.retractW1NatModel).HoldsAx Classicism.P.FregeanAxiom.schemaIn

/-- `full-two-object-retract-at-w1-individuals-fixed-infinite-sigma-true-atom`: □Relational Choice holds. -/
def Models.full_two_object_retract_at_w1_individuals_fixed_infinite_sigma_true_atom.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.retractW1NatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.retractW1NatModel).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `full-two-object-retract-at-w1-individuals-fixed-infinite-sigma-true-atom`: Relational Choice holds. -/
def Models.full_two_object_retract_at_w1_individuals_fixed_infinite_sigma_true_atom.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.retractW1NatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.retractW1NatModel).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `full-two-object-retract-at-w1-individuals-fixed-infinite-sigma-true-atom`: Strong Actuality holds. -/
def Models.full_two_object_retract_at_w1_individuals_fixed_infinite_sigma_true_atom.strong_actuality : Prop :=
  (Classicism.Meta.Intensional.SmallFull.retractW1NatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.retractW1NatModel).HoldsAx Classicism.P.StrongActuality.schemaIn

/-- `full-two-object-retract-at-w1-individuals-fixed-infinite-sigma-true-atom`: □Strong Actuality holds. -/
def Models.full_two_object_retract_at_w1_individuals_fixed_infinite_sigma_true_atom.necessary_strong_actuality : Prop :=
  (Classicism.Meta.Intensional.SmallFull.retractW1NatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.retractW1NatModel).HoldsAx Classicism.P.NecStrongActuality.schemaIn

/-- `full-two-object-retract-at-w1-individuals-fixed-infinite-sigma-true-atom`: Transversal Choice holds. -/
def Models.full_two_object_retract_at_w1_individuals_fixed_infinite_sigma_true_atom.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.SmallFull.retractW1NatModel).IsModel ∧ (Classicism.Meta.Intensional.SmallFull.retractW1NatModel).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `full-two-object-retract-at-w1-individuals-fixed-infinite-sigma-true-atom`: ND (type t) fails. -/
def Models.full_two_object_retract_at_w1_individuals_fixed_infinite_sigma_true_atom.distinctness_necessary_t : Prop :=
  (Classicism.Meta.Intensional.SmallFull.retractW1NatModel).IsModel ∧ ¬ (Classicism.Meta.Intensional.SmallFull.retractW1NatModel).HoldsAx Classicism.P.NecessityOfDistinctnessT.schemaIn

/-- `full-free-monoid-glued-constants`: □Atomicity holds. -/
def Models.full_free_monoid_glued_constants.necessary_atomicity_r : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidThread)).IsModel ∧ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidThread)).HoldsAx Classicism.P.NecAtomicity.schemaIn

/-- `full-free-monoid-glued-constants`: □Rigid Comprehension holds. -/
def Models.full_free_monoid_glued_constants.necessary_rigid_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidThread)).IsModel ∧ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidThread)).HoldsAx Classicism.P.NecRigidComprehension.schemaIn

/-- `full-free-monoid-glued-constants`: .3 fails. -/
def Models.full_free_monoid_glued_constants.modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidThread)).IsModel ∧ ¬ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidThread)).HoldsAx Classicism.P.DotThree.schemaIn

/-- `full-free-monoid-glued-constants`: □.3 fails. -/
def Models.full_free_monoid_glued_constants.necessary_modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidThread)).IsModel ∧ ¬ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidThread)).HoldsAx Classicism.P.NecDotThree.schemaIn

/-- `full-free-monoid-glued-constants`: Axiom of Infinity (type t) holds. -/
def Models.full_free_monoid_glued_constants.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidThread)).IsModel ∧ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidThread)).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `full-free-monoid-glued-constants`: Infinity Schema (type t) holds. -/
def Models.full_free_monoid_glued_constants.infinity_t : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidThread)).IsModel ∧ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidThread)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `full-free-monoid-glued-constants`: □Intensional Choice holds. -/
def Models.full_free_monoid_glued_constants.necessary_intensional_choice_r : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidThread)).IsModel ∧ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidThread)).HoldsAx Classicism.P.NecIntensionalChoice.schemaIn

/-- `full-free-monoid-glued-constants`: Truths are ND-necessary holds. -/
def Models.full_free_monoid_glued_constants.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidThread)).IsModel ∧ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidThread)).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `full-free-monoid-glued-constants`: □Axiom of Infinity (type e) holds. -/
def Models.full_free_monoid_glued_constants.necessary_axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidThread)).IsModel ∧ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidThread)).HoldsAx Classicism.P.NecAxiomOfInfinityE.schemaIn

/-- `full-free-monoid-glued-constants`: □Axiom of Infinity (type t) holds. -/
def Models.full_free_monoid_glued_constants.necessary_axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidThread)).IsModel ∧ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidThread)).HoldsAx Classicism.P.NecAxiomOfInfinityT.schemaIn

/-- `full-free-monoid-glued-constants`: □Relational Choice holds. -/
def Models.full_free_monoid_glued_constants.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidThread)).IsModel ∧ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidThread)).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `full-free-monoid-glued-constants`: □Transversal Choice holds. -/
def Models.full_free_monoid_glued_constants.necessary_transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidThread)).IsModel ∧ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidThread)).HoldsAx Classicism.P.NecTransversalChoice.schemaIn

/-- `full-free-monoid-glued-constants`: No Pure Contingency holds. -/
def Models.full_free_monoid_glued_constants.no_pure_contingency_r : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidThread)).IsModel ∧ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidThread)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.noContingency)

/-- `full-free-monoid-glued-constants`: Grz fails. -/
def Models.full_free_monoid_glued_constants.grz : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidThread)).IsModel ∧ ¬ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidThread)).HoldsAx Classicism.P.Grz.schemaIn

/-- `full-free-monoid-glued-constants`: Relational Choice holds. -/
def Models.full_free_monoid_glued_constants.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidThread)).IsModel ∧ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidThread)).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `full-free-monoid-glued-constants`: McKinsey fails. -/
def Models.full_free_monoid_glued_constants.mckinsey : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidThread)).IsModel ∧ ¬ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidThread)).HoldsAx Classicism.P.McKinsey.schemaIn

/-- `full-free-monoid-glued-constants`: □McKinsey fails. -/
def Models.full_free_monoid_glued_constants.necessary_mckinsey : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidThread)).IsModel ∧ ¬ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidThread)).HoldsAx Classicism.P.NecMcKinsey.schemaIn

/-- `full-free-monoid-glued-constants`: Transversal Choice holds. -/
def Models.full_free_monoid_glued_constants.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidThread)).IsModel ∧ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidThread)).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `full-free-monoid-glued-constants`: .2 fails. -/
def Models.full_free_monoid_glued_constants.modal_dot_two : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidThread)).IsModel ∧ ¬ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidThread)).HoldsAx Classicism.P.DotTwo.schemaIn

/-- `full-free-monoid-glued-constants`: □.2 fails. -/
def Models.full_free_monoid_glued_constants.necessary_modal_dot_two : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidThread)).IsModel ∧ ¬ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidThread)).HoldsAx Classicism.P.NecDotTwo.schemaIn

/-- `full-free-monoid-glued-constants`: ND (type t) fails. -/
def Models.full_free_monoid_glued_constants.distinctness_necessary_t : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidThread)).IsModel ∧ ¬ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidThread)).HoldsAx Classicism.P.NecessityOfDistinctnessT.schemaIn

/-- `full-free-monoid-glued-constants-singleton`: □Atomicity holds. -/
def Models.full_free_monoid_glued_constants_singleton.necessary_atomicity_r : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidSingleton)).IsModel ∧ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidSingleton)).HoldsAx Classicism.P.NecAtomicity.schemaIn

/-- `full-free-monoid-glued-constants-singleton`: □Rigid Comprehension holds. -/
def Models.full_free_monoid_glued_constants_singleton.necessary_rigid_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidSingleton)).IsModel ∧ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidSingleton)).HoldsAx Classicism.P.NecRigidComprehension.schemaIn

/-- `full-free-monoid-glued-constants-singleton`: .3 fails. -/
def Models.full_free_monoid_glued_constants_singleton.modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidSingleton)).IsModel ∧ ¬ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidSingleton)).HoldsAx Classicism.P.DotThree.schemaIn

/-- `full-free-monoid-glued-constants-singleton`: □.3 fails. -/
def Models.full_free_monoid_glued_constants_singleton.necessary_modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidSingleton)).IsModel ∧ ¬ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidSingleton)).HoldsAx Classicism.P.NecDotThree.schemaIn

/-- `full-free-monoid-glued-constants-singleton`: Axiom of Infinity (type t) holds. -/
def Models.full_free_monoid_glued_constants_singleton.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidSingleton)).IsModel ∧ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidSingleton)).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `full-free-monoid-glued-constants-singleton`: Infinity Schema (type t) holds. -/
def Models.full_free_monoid_glued_constants_singleton.infinity_t : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidSingleton)).IsModel ∧ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidSingleton)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `full-free-monoid-glued-constants-singleton`: □Intensional Choice holds. -/
def Models.full_free_monoid_glued_constants_singleton.necessary_intensional_choice_r : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidSingleton)).IsModel ∧ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidSingleton)).HoldsAx Classicism.P.NecIntensionalChoice.schemaIn

/-- `full-free-monoid-glued-constants-singleton`: Truths are ND-necessary holds. -/
def Models.full_free_monoid_glued_constants_singleton.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidSingleton)).IsModel ∧ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidSingleton)).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `full-free-monoid-glued-constants-singleton`: □Axiom of Infinity (type t) holds. -/
def Models.full_free_monoid_glued_constants_singleton.necessary_axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidSingleton)).IsModel ∧ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidSingleton)).HoldsAx Classicism.P.NecAxiomOfInfinityT.schemaIn

/-- `full-free-monoid-glued-constants-singleton`: □Relational Choice holds. -/
def Models.full_free_monoid_glued_constants_singleton.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidSingleton)).IsModel ∧ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidSingleton)).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `full-free-monoid-glued-constants-singleton`: □Transversal Choice holds. -/
def Models.full_free_monoid_glued_constants_singleton.necessary_transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidSingleton)).IsModel ∧ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidSingleton)).HoldsAx Classicism.P.NecTransversalChoice.schemaIn

/-- `full-free-monoid-glued-constants-singleton`: No Pure Contingency holds. -/
def Models.full_free_monoid_glued_constants_singleton.no_pure_contingency_r : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidSingleton)).IsModel ∧ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidSingleton)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.noContingency)

/-- `full-free-monoid-glued-constants-singleton`: Infinity Schema (type e) fails. -/
def Models.full_free_monoid_glued_constants_singleton.infinity_e : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidSingleton)).IsModel ∧ ¬ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidSingleton)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- `full-free-monoid-glued-constants-singleton`: Axiom of Infinity (type e) fails. -/
def Models.full_free_monoid_glued_constants_singleton.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidSingleton)).IsModel ∧ ¬ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidSingleton)).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `full-free-monoid-glued-constants-singleton`: Possible Infinity (type e) fails. -/
def Models.full_free_monoid_glued_constants_singleton.possible_infinity_e : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidSingleton)).IsModel ∧ ¬ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidSingleton)).HoldsAx Classicism.P.PossibleInfinityE.schemaIn

/-- `full-free-monoid-glued-constants-singleton`: Potential Infinity (type e) fails. -/
def Models.full_free_monoid_glued_constants_singleton.potential_infinity_e : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidSingleton)).IsModel ∧ ¬ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidSingleton)).HoldsAx Classicism.P.PotentialInfinityE.schemaIn

/-- `full-free-monoid-glued-constants-singleton`: Grz fails. -/
def Models.full_free_monoid_glued_constants_singleton.grz : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidSingleton)).IsModel ∧ ¬ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidSingleton)).HoldsAx Classicism.P.Grz.schemaIn

/-- `full-free-monoid-glued-constants-singleton`: Relational Choice holds. -/
def Models.full_free_monoid_glued_constants_singleton.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidSingleton)).IsModel ∧ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidSingleton)).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `full-free-monoid-glued-constants-singleton`: McKinsey fails. -/
def Models.full_free_monoid_glued_constants_singleton.mckinsey : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidSingleton)).IsModel ∧ ¬ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidSingleton)).HoldsAx Classicism.P.McKinsey.schemaIn

/-- `full-free-monoid-glued-constants-singleton`: □McKinsey fails. -/
def Models.full_free_monoid_glued_constants_singleton.necessary_mckinsey : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidSingleton)).IsModel ∧ ¬ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidSingleton)).HoldsAx Classicism.P.NecMcKinsey.schemaIn

/-- `full-free-monoid-glued-constants-singleton`: Transversal Choice holds. -/
def Models.full_free_monoid_glued_constants_singleton.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidSingleton)).IsModel ∧ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidSingleton)).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `full-free-monoid-glued-constants-singleton`: .2 fails. -/
def Models.full_free_monoid_glued_constants_singleton.modal_dot_two : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidSingleton)).IsModel ∧ ¬ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidSingleton)).HoldsAx Classicism.P.DotTwo.schemaIn

/-- `full-free-monoid-glued-constants-singleton`: □.2 fails. -/
def Models.full_free_monoid_glued_constants_singleton.necessary_modal_dot_two : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidSingleton)).IsModel ∧ ¬ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidSingleton)).HoldsAx Classicism.P.NecDotTwo.schemaIn

/-- `full-free-monoid-glued-constants-singleton`: ND (type t) fails. -/
def Models.full_free_monoid_glued_constants_singleton.distinctness_necessary_t : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidSingleton)).IsModel ∧ ¬ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidSingleton)).HoldsAx Classicism.P.NecessityOfDistinctnessT.schemaIn

/-- `full-double-retraction-glued-constants`: □Atomicity holds. -/
def Models.full_double_retraction_glued_constants.necessary_atomicity_r : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.doubleRetractionSites)).IsModel ∧ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.doubleRetractionSites)).HoldsAx Classicism.P.NecAtomicity.schemaIn

/-- `full-double-retraction-glued-constants`: □Rigid Comprehension holds. -/
def Models.full_double_retraction_glued_constants.necessary_rigid_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.doubleRetractionSites)).IsModel ∧ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.doubleRetractionSites)).HoldsAx Classicism.P.NecRigidComprehension.schemaIn

/-- `full-double-retraction-glued-constants`: .3 fails. -/
def Models.full_double_retraction_glued_constants.modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.doubleRetractionSites)).IsModel ∧ ¬ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.doubleRetractionSites)).HoldsAx Classicism.P.DotThree.schemaIn

/-- `full-double-retraction-glued-constants`: □.3 fails. -/
def Models.full_double_retraction_glued_constants.necessary_modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.doubleRetractionSites)).IsModel ∧ ¬ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.doubleRetractionSites)).HoldsAx Classicism.P.NecDotThree.schemaIn

/-- `full-double-retraction-glued-constants`: Axiom of Infinity (type t) holds. -/
def Models.full_double_retraction_glued_constants.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.doubleRetractionSites)).IsModel ∧ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.doubleRetractionSites)).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `full-double-retraction-glued-constants`: Infinity Schema (type t) holds. -/
def Models.full_double_retraction_glued_constants.infinity_t : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.doubleRetractionSites)).IsModel ∧ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.doubleRetractionSites)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `full-double-retraction-glued-constants`: □Intensional Choice holds. -/
def Models.full_double_retraction_glued_constants.necessary_intensional_choice_r : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.doubleRetractionSites)).IsModel ∧ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.doubleRetractionSites)).HoldsAx Classicism.P.NecIntensionalChoice.schemaIn

/-- `full-double-retraction-glued-constants`: Truths are ND-necessary fails. -/
def Models.full_double_retraction_glued_constants.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.doubleRetractionSites)).IsModel ∧ ¬ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.doubleRetractionSites)).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `full-double-retraction-glued-constants`: □Relational Choice holds. -/
def Models.full_double_retraction_glued_constants.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.doubleRetractionSites)).IsModel ∧ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.doubleRetractionSites)).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `full-double-retraction-glued-constants`: □Transversal Choice holds. -/
def Models.full_double_retraction_glued_constants.necessary_transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.doubleRetractionSites)).IsModel ∧ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.doubleRetractionSites)).HoldsAx Classicism.P.NecTransversalChoice.schemaIn

/-- `full-double-retraction-glued-constants`: Strong Atomicity (type t) fails. -/
def Models.full_double_retraction_glued_constants.strong_atomicity_t : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.doubleRetractionSites)).IsModel ∧ ¬ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.doubleRetractionSites)).HoldsAx Classicism.P.StrongAtomicityT.schemaIn

/-- `full-double-retraction-glued-constants`: Fregean Axiom fails. -/
def Models.full_double_retraction_glued_constants.fregean_axiom : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.doubleRetractionSites)).IsModel ∧ ¬ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.doubleRetractionSites)).HoldsAx Classicism.P.FregeanAxiom.schemaIn

/-- `full-double-retraction-glued-constants`: Infinity Schema (type e) fails. -/
def Models.full_double_retraction_glued_constants.infinity_e : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.doubleRetractionSites)).IsModel ∧ ¬ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.doubleRetractionSites)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- `full-double-retraction-glued-constants`: Axiom of Infinity (type e) fails. -/
def Models.full_double_retraction_glued_constants.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.doubleRetractionSites)).IsModel ∧ ¬ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.doubleRetractionSites)).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `full-double-retraction-glued-constants`: Possible Infinity (type e) fails. -/
def Models.full_double_retraction_glued_constants.possible_infinity_e : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.doubleRetractionSites)).IsModel ∧ ¬ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.doubleRetractionSites)).HoldsAx Classicism.P.PossibleInfinityE.schemaIn

/-- `full-double-retraction-glued-constants`: Potential Infinity (type e) fails. -/
def Models.full_double_retraction_glued_constants.potential_infinity_e : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.doubleRetractionSites)).IsModel ∧ ¬ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.doubleRetractionSites)).HoldsAx Classicism.P.PotentialInfinityE.schemaIn

/-- `full-double-retraction-glued-constants`: Relational Choice holds. -/
def Models.full_double_retraction_glued_constants.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.doubleRetractionSites)).IsModel ∧ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.doubleRetractionSites)).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `full-double-retraction-glued-constants`: Rigid Power holds. -/
def Models.full_double_retraction_glued_constants.rigid_power_r : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.doubleRetractionSites)).IsModel ∧ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.doubleRetractionSites)).HoldsAx Classicism.P.RigidPower.schemaIn

/-- `full-double-retraction-glued-constants`: □Rigid Power holds. -/
def Models.full_double_retraction_glued_constants.necessary_rigid_power_r : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.doubleRetractionSites)).IsModel ∧ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.doubleRetractionSites)).HoldsAx Classicism.P.NecRigidPower.schemaIn

/-- `full-double-retraction-glued-constants`: Strong Actuality fails. -/
def Models.full_double_retraction_glued_constants.strong_actuality : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.doubleRetractionSites)).IsModel ∧ ¬ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.doubleRetractionSites)).HoldsAx Classicism.P.StrongActuality.schemaIn

/-- `full-double-retraction-glued-constants`: McKinsey fails. -/
def Models.full_double_retraction_glued_constants.mckinsey : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.doubleRetractionSites)).IsModel ∧ ¬ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.doubleRetractionSites)).HoldsAx Classicism.P.McKinsey.schemaIn

/-- `full-double-retraction-glued-constants`: □McKinsey fails. -/
def Models.full_double_retraction_glued_constants.necessary_mckinsey : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.doubleRetractionSites)).IsModel ∧ ¬ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.doubleRetractionSites)).HoldsAx Classicism.P.NecMcKinsey.schemaIn

/-- `full-double-retraction-glued-constants`: Transversal Choice holds. -/
def Models.full_double_retraction_glued_constants.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.doubleRetractionSites)).IsModel ∧ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.doubleRetractionSites)).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `full-double-retraction-glued-constants`: .2 fails. -/
def Models.full_double_retraction_glued_constants.modal_dot_two : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.doubleRetractionSites)).IsModel ∧ ¬ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.doubleRetractionSites)).HoldsAx Classicism.P.DotTwo.schemaIn

/-- `full-double-retraction-glued-constants`: □.2 fails. -/
def Models.full_double_retraction_glued_constants.necessary_modal_dot_two : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.doubleRetractionSites)).IsModel ∧ ¬ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.doubleRetractionSites)).HoldsAx Classicism.P.NecDotTwo.schemaIn

/-- `full-double-retraction-glued-constants`: ND (type t) fails. -/
def Models.full_double_retraction_glued_constants.distinctness_necessary_t : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.doubleRetractionSites)).IsModel ∧ ¬ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.doubleRetractionSites)).HoldsAx Classicism.P.NecessityOfDistinctnessT.schemaIn

/-- `full-free-product-glued-constants`: □Atomicity holds. -/
def Models.full_free_product_glued_constants.necessary_atomicity_r : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeProductSites)).IsModel ∧ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeProductSites)).HoldsAx Classicism.P.NecAtomicity.schemaIn

/-- `full-free-product-glued-constants`: □Rigid Comprehension holds. -/
def Models.full_free_product_glued_constants.necessary_rigid_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeProductSites)).IsModel ∧ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeProductSites)).HoldsAx Classicism.P.NecRigidComprehension.schemaIn

/-- `full-free-product-glued-constants`: Axiom of Infinity (type t) holds. -/
def Models.full_free_product_glued_constants.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeProductSites)).IsModel ∧ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeProductSites)).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `full-free-product-glued-constants`: Infinity Schema (type t) holds. -/
def Models.full_free_product_glued_constants.infinity_t : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeProductSites)).IsModel ∧ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeProductSites)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `full-free-product-glued-constants`: □Intensional Choice holds. -/
def Models.full_free_product_glued_constants.necessary_intensional_choice_r : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeProductSites)).IsModel ∧ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeProductSites)).HoldsAx Classicism.P.NecIntensionalChoice.schemaIn

/-- `full-free-product-glued-constants`: Truths are ND-necessary fails. -/
def Models.full_free_product_glued_constants.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeProductSites)).IsModel ∧ ¬ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeProductSites)).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `full-free-product-glued-constants`: □Relational Choice holds. -/
def Models.full_free_product_glued_constants.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeProductSites)).IsModel ∧ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeProductSites)).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `full-free-product-glued-constants`: □Transversal Choice holds. -/
def Models.full_free_product_glued_constants.necessary_transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeProductSites)).IsModel ∧ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeProductSites)).HoldsAx Classicism.P.NecTransversalChoice.schemaIn

/-- `full-free-product-glued-constants`: No Pure Contingency holds. -/
def Models.full_free_product_glued_constants.no_pure_contingency_r : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeProductSites)).IsModel ∧ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeProductSites)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.noContingency)

/-- `full-free-product-glued-constants`: Strong Atomicity (type t) fails. -/
def Models.full_free_product_glued_constants.strong_atomicity_t : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeProductSites)).IsModel ∧ ¬ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeProductSites)).HoldsAx Classicism.P.StrongAtomicityT.schemaIn

/-- `full-free-product-glued-constants`: Fregean Axiom fails. -/
def Models.full_free_product_glued_constants.fregean_axiom : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeProductSites)).IsModel ∧ ¬ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeProductSites)).HoldsAx Classicism.P.FregeanAxiom.schemaIn

/-- `full-free-product-glued-constants`: Infinity Schema (type e) fails. -/
def Models.full_free_product_glued_constants.infinity_e : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeProductSites)).IsModel ∧ ¬ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeProductSites)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- `full-free-product-glued-constants`: Axiom of Infinity (type e) fails. -/
def Models.full_free_product_glued_constants.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeProductSites)).IsModel ∧ ¬ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeProductSites)).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `full-free-product-glued-constants`: Possible Infinity (type e) fails. -/
def Models.full_free_product_glued_constants.possible_infinity_e : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeProductSites)).IsModel ∧ ¬ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeProductSites)).HoldsAx Classicism.P.PossibleInfinityE.schemaIn

/-- `full-free-product-glued-constants`: Potential Infinity (type e) fails. -/
def Models.full_free_product_glued_constants.potential_infinity_e : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeProductSites)).IsModel ∧ ¬ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeProductSites)).HoldsAx Classicism.P.PotentialInfinityE.schemaIn

/-- `full-free-product-glued-constants`: Relational Choice holds. -/
def Models.full_free_product_glued_constants.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeProductSites)).IsModel ∧ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeProductSites)).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `full-free-product-glued-constants`: Rigid Power holds. -/
def Models.full_free_product_glued_constants.rigid_power_r : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeProductSites)).IsModel ∧ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeProductSites)).HoldsAx Classicism.P.RigidPower.schemaIn

/-- `full-free-product-glued-constants`: □Rigid Power holds. -/
def Models.full_free_product_glued_constants.necessary_rigid_power_r : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeProductSites)).IsModel ∧ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeProductSites)).HoldsAx Classicism.P.NecRigidPower.schemaIn

/-- `full-free-product-glued-constants`: Transversal Choice holds. -/
def Models.full_free_product_glued_constants.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeProductSites)).IsModel ∧ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeProductSites)).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `full-free-product-glued-constants`: ND (type t) fails. -/
def Models.full_free_product_glued_constants.distinctness_necessary_t : Prop :=
  (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeProductSites)).IsModel ∧ ¬ (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeProductSites)).HoldsAx Classicism.P.NecessityOfDistinctnessT.schemaIn

/-- `finite-support-permutations`: Axiom of Infinity (type e) holds. -/
def Models.finite_support_permutations.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.Perms.model).IsModel ∧ (Classicism.Meta.Intensional.Perms.model).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `finite-support-permutations`: Boolean Completeness (type t) fails. -/
def Models.finite_support_permutations.boolean_completeness_t : Prop :=
  (Classicism.Meta.Intensional.Perms.model).IsModel ∧ ¬ (Classicism.Meta.Intensional.Perms.model).HoldsAx Classicism.P.BooleanCompletenessT.schemaIn

/-- `finite-support-permutations`: Weakly Inextensible Comprehension fails. -/
def Models.finite_support_permutations.weakly_inextensible_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.Perms.model).IsModel ∧ ¬ (Classicism.Meta.Intensional.Perms.model).HoldsAx Classicism.P.WeaklyInextensibleComprehension.schemaIn

/-- `finite-support-permutations`: Infinity Schema (type e) holds. -/
def Models.finite_support_permutations.infinity_e : Prop :=
  (Classicism.Meta.Intensional.Perms.model).IsModel ∧ (Classicism.Meta.Intensional.Perms.model).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- `finite-support-permutations`: Axiom of Infinity (type t) holds. -/
def Models.finite_support_permutations.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.Perms.model).IsModel ∧ (Classicism.Meta.Intensional.Perms.model).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `finite-support-permutations`: Infinity Schema (type t) holds. -/
def Models.finite_support_permutations.infinity_t : Prop :=
  (Classicism.Meta.Intensional.Perms.model).IsModel ∧ (Classicism.Meta.Intensional.Perms.model).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `finite-support-permutations`: □Intensional Choice holds. -/
def Models.finite_support_permutations.necessary_intensional_choice_r : Prop :=
  (Classicism.Meta.Intensional.Perms.model).IsModel ∧ (Classicism.Meta.Intensional.Perms.model).HoldsAx Classicism.P.NecIntensionalChoice.schemaIn

/-- `finite-support-permutations`: □Axiom of Infinity (type e) holds. -/
def Models.finite_support_permutations.necessary_axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.Perms.model).IsModel ∧ (Classicism.Meta.Intensional.Perms.model).HoldsAx Classicism.P.NecAxiomOfInfinityE.schemaIn

/-- `finite-support-permutations`: □Axiom of Infinity (type t) holds. -/
def Models.finite_support_permutations.necessary_axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.Perms.model).IsModel ∧ (Classicism.Meta.Intensional.Perms.model).HoldsAx Classicism.P.NecAxiomOfInfinityT.schemaIn

/-- `finite-support-permutations`: □Relational Choice holds. -/
def Models.finite_support_permutations.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.Perms.model).IsModel ∧ (Classicism.Meta.Intensional.Perms.model).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `finite-support-permutations`: □Transversal Choice holds. -/
def Models.finite_support_permutations.necessary_transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.Perms.model).IsModel ∧ (Classicism.Meta.Intensional.Perms.model).HoldsAx Classicism.P.NecTransversalChoice.schemaIn

/-- `finite-support-permutations`: No Pure Contingency holds. -/
def Models.finite_support_permutations.no_pure_contingency_r : Prop :=
  (Classicism.Meta.Intensional.Perms.model).IsModel ∧ (Classicism.Meta.Intensional.Perms.model).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.noContingency)

/-- `finite-support-permutations`: McKinsey fails. -/
def Models.finite_support_permutations.mckinsey : Prop :=
  (Classicism.Meta.Intensional.Perms.model).IsModel ∧ ¬ (Classicism.Meta.Intensional.Perms.model).HoldsAx Classicism.P.McKinsey.schemaIn

/-- `finite-support-permutations`: Transversal Choice holds. -/
def Models.finite_support_permutations.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.Perms.model).IsModel ∧ (Classicism.Meta.Intensional.Perms.model).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `finite-support-permutations`: Independence (signature Σ) fails. -/
def Models.finite_support_permutations.independence_signature_r : Prop :=
  (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.Perms.model) (Classicism.Meta.Intensional.Perms.model_isModel)).Admitted ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.Perms.model) (Classicism.Meta.Intensional.Perms.model_isModel)).IsModel ∧ ¬ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.Perms.model) (Classicism.Meta.Intensional.Perms.model_isModel)).HoldsAx (Classicism.Meta.AxiomSet.independence _)

/-- `finite-support-permutations`: No Contingency (signature Σ) holds. -/
def Models.finite_support_permutations.no_contingency_signature_r : Prop :=
  (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.Perms.model) (Classicism.Meta.Intensional.Perms.model_isModel)).Admitted ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.Perms.model) (Classicism.Meta.Intensional.Perms.model_isModel)).IsModel ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.Perms.model) (Classicism.Meta.Intensional.Perms.model_isModel)).HoldsAx (Classicism.Meta.AxiomSet.noContingency _)

/-- `finite-support-permutations-sigma-independent-pair`: ND holds. -/
def Models.finite_support_permutations_sigma_independent_pair.distinctness_necessary_r : Prop :=
  (Classicism.Meta.Intensional.Perms.model).IsModel ∧ (Classicism.Meta.Intensional.Perms.model).HoldsAx Classicism.P.NecessityOfDistinctness.schemaIn

/-- `finite-support-permutations-sigma-independent-pair`: Atomlessness holds. -/
def Models.finite_support_permutations_sigma_independent_pair.atomlessness : Prop :=
  (Classicism.Meta.Intensional.Perms.model).IsModel ∧ (Classicism.Meta.Intensional.Perms.model).HoldsAx Classicism.P.Atomlessness.schemaIn

/-- `finite-support-permutations-sigma-independent-pair`: Boolean Completeness fails. -/
def Models.finite_support_permutations_sigma_independent_pair.boolean_completeness_r : Prop :=
  (Classicism.Meta.Intensional.Perms.model).IsModel ∧ ¬ (Classicism.Meta.Intensional.Perms.model).HoldsAx Classicism.P.BooleanCompleteness.schemaIn

/-- `finite-support-permutations-sigma-independent-pair`: Axiom of Infinity (type e) holds. -/
def Models.finite_support_permutations_sigma_independent_pair.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.Perms.model).IsModel ∧ (Classicism.Meta.Intensional.Perms.model).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `finite-support-permutations-sigma-independent-pair`: Boolean Completeness (type t) fails. -/
def Models.finite_support_permutations_sigma_independent_pair.boolean_completeness_t : Prop :=
  (Classicism.Meta.Intensional.Perms.model).IsModel ∧ ¬ (Classicism.Meta.Intensional.Perms.model).HoldsAx Classicism.P.BooleanCompletenessT.schemaIn

/-- `finite-support-permutations-sigma-independent-pair`: Weakly Inextensible Comprehension fails. -/
def Models.finite_support_permutations_sigma_independent_pair.weakly_inextensible_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.Perms.model).IsModel ∧ ¬ (Classicism.Meta.Intensional.Perms.model).HoldsAx Classicism.P.WeaklyInextensibleComprehension.schemaIn

/-- `finite-support-permutations-sigma-independent-pair`: Infinity Schema (type e) holds. -/
def Models.finite_support_permutations_sigma_independent_pair.infinity_e : Prop :=
  (Classicism.Meta.Intensional.Perms.model).IsModel ∧ (Classicism.Meta.Intensional.Perms.model).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- `finite-support-permutations-sigma-independent-pair`: Axiom of Infinity (type t) holds. -/
def Models.finite_support_permutations_sigma_independent_pair.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.Perms.model).IsModel ∧ (Classicism.Meta.Intensional.Perms.model).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `finite-support-permutations-sigma-independent-pair`: Infinity Schema (type t) holds. -/
def Models.finite_support_permutations_sigma_independent_pair.infinity_t : Prop :=
  (Classicism.Meta.Intensional.Perms.model).IsModel ∧ (Classicism.Meta.Intensional.Perms.model).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `finite-support-permutations-sigma-independent-pair`: □Intensional Choice holds. -/
def Models.finite_support_permutations_sigma_independent_pair.necessary_intensional_choice_r : Prop :=
  (Classicism.Meta.Intensional.Perms.model).IsModel ∧ (Classicism.Meta.Intensional.Perms.model).HoldsAx Classicism.P.NecIntensionalChoice.schemaIn

/-- `finite-support-permutations-sigma-independent-pair`: □Axiom of Infinity (type e) holds. -/
def Models.finite_support_permutations_sigma_independent_pair.necessary_axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.Perms.model).IsModel ∧ (Classicism.Meta.Intensional.Perms.model).HoldsAx Classicism.P.NecAxiomOfInfinityE.schemaIn

/-- `finite-support-permutations-sigma-independent-pair`: □Axiom of Infinity (type t) holds. -/
def Models.finite_support_permutations_sigma_independent_pair.necessary_axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.Perms.model).IsModel ∧ (Classicism.Meta.Intensional.Perms.model).HoldsAx Classicism.P.NecAxiomOfInfinityT.schemaIn

/-- `finite-support-permutations-sigma-independent-pair`: □Relational Choice holds. -/
def Models.finite_support_permutations_sigma_independent_pair.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.Perms.model).IsModel ∧ (Classicism.Meta.Intensional.Perms.model).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `finite-support-permutations-sigma-independent-pair`: □Transversal Choice holds. -/
def Models.finite_support_permutations_sigma_independent_pair.necessary_transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.Perms.model).IsModel ∧ (Classicism.Meta.Intensional.Perms.model).HoldsAx Classicism.P.NecTransversalChoice.schemaIn

/-- `finite-support-permutations-sigma-independent-pair`: No Pure Contingency holds. -/
def Models.finite_support_permutations_sigma_independent_pair.no_pure_contingency_r : Prop :=
  (Classicism.Meta.Intensional.Perms.model).IsModel ∧ (Classicism.Meta.Intensional.Perms.model).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.noContingency)

/-- `finite-support-permutations-sigma-independent-pair`: McKinsey fails. -/
def Models.finite_support_permutations_sigma_independent_pair.mckinsey : Prop :=
  (Classicism.Meta.Intensional.Perms.model).IsModel ∧ ¬ (Classicism.Meta.Intensional.Perms.model).HoldsAx Classicism.P.McKinsey.schemaIn

/-- `finite-support-permutations-sigma-independent-pair`: Transversal Choice holds. -/
def Models.finite_support_permutations_sigma_independent_pair.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.Perms.model).IsModel ∧ (Classicism.Meta.Intensional.Perms.model).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `finite-support-monotone-surjections`: Axiom of Infinity (type e) holds. -/
def Models.finite_support_monotone_surjections.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `finite-support-monotone-surjections`: Boolean Completeness (type t) fails. -/
def Models.finite_support_monotone_surjections.boolean_completeness_t : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)).HoldsAx Classicism.P.BooleanCompletenessT.schemaIn

/-- `finite-support-monotone-surjections`: Weakly Inextensible Comprehension fails. -/
def Models.finite_support_monotone_surjections.weakly_inextensible_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)).HoldsAx Classicism.P.WeaklyInextensibleComprehension.schemaIn

/-- `finite-support-monotone-surjections`: BF holds. -/
def Models.finite_support_monotone_surjections.barcan_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)).HoldsAx Classicism.P.Barcan.schemaIn

/-- `finite-support-monotone-surjections`: .3 fails. -/
def Models.finite_support_monotone_surjections.modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)).HoldsAx Classicism.P.DotThree.schemaIn

/-- `finite-support-monotone-surjections`: □.3 fails. -/
def Models.finite_support_monotone_surjections.necessary_modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)).HoldsAx Classicism.P.NecDotThree.schemaIn

/-- `finite-support-monotone-surjections`: McKinsey holds. -/
def Models.finite_support_monotone_surjections.mckinsey : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)).HoldsAx Classicism.P.McKinsey.schemaIn

/-- `finite-support-monotone-surjections`: .2 holds. -/
def Models.finite_support_monotone_surjections.modal_dot_two : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)).HoldsAx Classicism.P.DotTwo.schemaIn

/-- `finite-support-monotone-surjections`: Infinity Schema (type e) holds. -/
def Models.finite_support_monotone_surjections.infinity_e : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- `finite-support-monotone-surjections`: Axiom of Infinity (type t) holds. -/
def Models.finite_support_monotone_surjections.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `finite-support-monotone-surjections`: Infinity Schema (type t) holds. -/
def Models.finite_support_monotone_surjections.infinity_t : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `finite-support-monotone-surjections`: □Intensional Choice holds. -/
def Models.finite_support_monotone_surjections.necessary_intensional_choice_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)).HoldsAx Classicism.P.NecIntensionalChoice.schemaIn

/-- `finite-support-monotone-surjections`: □Axiom of Infinity (type e) holds. -/
def Models.finite_support_monotone_surjections.necessary_axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)).HoldsAx Classicism.P.NecAxiomOfInfinityE.schemaIn

/-- `finite-support-monotone-surjections`: □Axiom of Infinity (type t) holds. -/
def Models.finite_support_monotone_surjections.necessary_axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)).HoldsAx Classicism.P.NecAxiomOfInfinityT.schemaIn

/-- `finite-support-monotone-surjections`: □Relational Choice holds. -/
def Models.finite_support_monotone_surjections.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `finite-support-monotone-surjections`: □Transversal Choice holds. -/
def Models.finite_support_monotone_surjections.necessary_transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)).HoldsAx Classicism.P.NecTransversalChoice.schemaIn

/-- `finite-support-monotone-surjections`: No Pure Contingency holds. -/
def Models.finite_support_monotone_surjections.no_pure_contingency_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.noContingency)

/-- `finite-support-monotone-surjections`: Grz holds. -/
def Models.finite_support_monotone_surjections.grz : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)).HoldsAx Classicism.P.Grz.schemaIn

/-- `finite-support-monotone-surjections`: Transversal Choice holds. -/
def Models.finite_support_monotone_surjections.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `finite-support-monotone-surjections`: Independence (signature Σ) fails. -/
def Models.finite_support_monotone_surjections.independence_signature_r : Prop :=
  (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj))).Admitted ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj))).IsModel ∧ ¬ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj))).HoldsAx (Classicism.Meta.AxiomSet.independence _)

/-- `finite-support-monotone-surjections`: No Contingency (signature Σ) holds. -/
def Models.finite_support_monotone_surjections.no_contingency_signature_r : Prop :=
  (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj))).Admitted ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj))).IsModel ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj))).HoldsAx (Classicism.Meta.AxiomSet.noContingency _)

/-- `finite-support-monotone-surjections-sigma-independent-pair`: Atomlessness holds. -/
def Models.finite_support_monotone_surjections_sigma_independent_pair.atomlessness : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)).HoldsAx Classicism.P.Atomlessness.schemaIn

/-- `finite-support-monotone-surjections-sigma-independent-pair`: ND fails. -/
def Models.finite_support_monotone_surjections_sigma_independent_pair.distinctness_necessary_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)).HoldsAx Classicism.P.NecessityOfDistinctness.schemaIn

/-- `finite-support-monotone-surjections-sigma-independent-pair`: Boolean Completeness fails. -/
def Models.finite_support_monotone_surjections_sigma_independent_pair.boolean_completeness_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)).HoldsAx Classicism.P.BooleanCompleteness.schemaIn

/-- `finite-support-monotone-surjections-sigma-independent-pair`: Axiom of Infinity (type e) holds. -/
def Models.finite_support_monotone_surjections_sigma_independent_pair.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `finite-support-monotone-surjections-sigma-independent-pair`: Boolean Completeness (type t) fails. -/
def Models.finite_support_monotone_surjections_sigma_independent_pair.boolean_completeness_t : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)).HoldsAx Classicism.P.BooleanCompletenessT.schemaIn

/-- `finite-support-monotone-surjections-sigma-independent-pair`: Weakly Inextensible Comprehension fails. -/
def Models.finite_support_monotone_surjections_sigma_independent_pair.weakly_inextensible_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)).HoldsAx Classicism.P.WeaklyInextensibleComprehension.schemaIn

/-- `finite-support-monotone-surjections-sigma-independent-pair`: BF holds. -/
def Models.finite_support_monotone_surjections_sigma_independent_pair.barcan_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)).HoldsAx Classicism.P.Barcan.schemaIn

/-- `finite-support-monotone-surjections-sigma-independent-pair`: .3 fails. -/
def Models.finite_support_monotone_surjections_sigma_independent_pair.modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)).HoldsAx Classicism.P.DotThree.schemaIn

/-- `finite-support-monotone-surjections-sigma-independent-pair`: □.3 fails. -/
def Models.finite_support_monotone_surjections_sigma_independent_pair.necessary_modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)).HoldsAx Classicism.P.NecDotThree.schemaIn

/-- `finite-support-monotone-surjections-sigma-independent-pair`: McKinsey holds. -/
def Models.finite_support_monotone_surjections_sigma_independent_pair.mckinsey : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)).HoldsAx Classicism.P.McKinsey.schemaIn

/-- `finite-support-monotone-surjections-sigma-independent-pair`: .2 holds. -/
def Models.finite_support_monotone_surjections_sigma_independent_pair.modal_dot_two : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)).HoldsAx Classicism.P.DotTwo.schemaIn

/-- `finite-support-monotone-surjections-sigma-independent-pair`: Infinity Schema (type e) holds. -/
def Models.finite_support_monotone_surjections_sigma_independent_pair.infinity_e : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- `finite-support-monotone-surjections-sigma-independent-pair`: Axiom of Infinity (type t) holds. -/
def Models.finite_support_monotone_surjections_sigma_independent_pair.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `finite-support-monotone-surjections-sigma-independent-pair`: Infinity Schema (type t) holds. -/
def Models.finite_support_monotone_surjections_sigma_independent_pair.infinity_t : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `finite-support-monotone-surjections-sigma-independent-pair`: □Intensional Choice holds. -/
def Models.finite_support_monotone_surjections_sigma_independent_pair.necessary_intensional_choice_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)).HoldsAx Classicism.P.NecIntensionalChoice.schemaIn

/-- `finite-support-monotone-surjections-sigma-independent-pair`: □Axiom of Infinity (type e) holds. -/
def Models.finite_support_monotone_surjections_sigma_independent_pair.necessary_axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)).HoldsAx Classicism.P.NecAxiomOfInfinityE.schemaIn

/-- `finite-support-monotone-surjections-sigma-independent-pair`: □Axiom of Infinity (type t) holds. -/
def Models.finite_support_monotone_surjections_sigma_independent_pair.necessary_axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)).HoldsAx Classicism.P.NecAxiomOfInfinityT.schemaIn

/-- `finite-support-monotone-surjections-sigma-independent-pair`: □Relational Choice holds. -/
def Models.finite_support_monotone_surjections_sigma_independent_pair.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `finite-support-monotone-surjections-sigma-independent-pair`: □Transversal Choice holds. -/
def Models.finite_support_monotone_surjections_sigma_independent_pair.necessary_transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)).HoldsAx Classicism.P.NecTransversalChoice.schemaIn

/-- `finite-support-monotone-surjections-sigma-independent-pair`: No Pure Contingency holds. -/
def Models.finite_support_monotone_surjections_sigma_independent_pair.no_pure_contingency_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.noContingency)

/-- `finite-support-monotone-surjections-sigma-independent-pair`: Grz holds. -/
def Models.finite_support_monotone_surjections_sigma_independent_pair.grz : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)).HoldsAx Classicism.P.Grz.schemaIn

/-- `finite-support-monotone-surjections-sigma-independent-pair`: Transversal Choice holds. -/
def Models.finite_support_monotone_surjections_sigma_independent_pair.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `finite-support-monotone-maps`: Axiom of Infinity (type e) holds. -/
def Models.finite_support_monotone_maps.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `finite-support-monotone-maps`: BF fails. -/
def Models.finite_support_monotone_maps.barcan_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).HoldsAx Classicism.P.Barcan.schemaIn

/-- `finite-support-monotone-maps`: Boolean Completeness (type t) fails. -/
def Models.finite_support_monotone_maps.boolean_completeness_t : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).HoldsAx Classicism.P.BooleanCompletenessT.schemaIn

/-- `finite-support-monotone-maps`: Weakly Inextensible Comprehension fails. -/
def Models.finite_support_monotone_maps.weakly_inextensible_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).HoldsAx Classicism.P.WeaklyInextensibleComprehension.schemaIn

/-- `finite-support-monotone-maps`: .3 fails. -/
def Models.finite_support_monotone_maps.modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).HoldsAx Classicism.P.DotThree.schemaIn

/-- `finite-support-monotone-maps`: □.3 fails. -/
def Models.finite_support_monotone_maps.necessary_modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).HoldsAx Classicism.P.NecDotThree.schemaIn

/-- `finite-support-monotone-maps`: .2 holds. -/
def Models.finite_support_monotone_maps.modal_dot_two : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).HoldsAx Classicism.P.DotTwo.schemaIn

/-- `finite-support-monotone-maps`: Infinity Schema (type e) holds. -/
def Models.finite_support_monotone_maps.infinity_e : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- `finite-support-monotone-maps`: Axiom of Infinity (type t) holds. -/
def Models.finite_support_monotone_maps.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `finite-support-monotone-maps`: Infinity Schema (type t) holds. -/
def Models.finite_support_monotone_maps.infinity_t : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `finite-support-monotone-maps`: □Intensional Choice holds. -/
def Models.finite_support_monotone_maps.necessary_intensional_choice_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).HoldsAx Classicism.P.NecIntensionalChoice.schemaIn

/-- `finite-support-monotone-maps`: □Axiom of Infinity (type e) holds. -/
def Models.finite_support_monotone_maps.necessary_axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).HoldsAx Classicism.P.NecAxiomOfInfinityE.schemaIn

/-- `finite-support-monotone-maps`: □Axiom of Infinity (type t) holds. -/
def Models.finite_support_monotone_maps.necessary_axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).HoldsAx Classicism.P.NecAxiomOfInfinityT.schemaIn

/-- `finite-support-monotone-maps`: □Relational Choice holds. -/
def Models.finite_support_monotone_maps.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `finite-support-monotone-maps`: □Transversal Choice holds. -/
def Models.finite_support_monotone_maps.necessary_transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).HoldsAx Classicism.P.NecTransversalChoice.schemaIn

/-- `finite-support-monotone-maps`: No Pure Contingency holds. -/
def Models.finite_support_monotone_maps.no_pure_contingency_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.noContingency)

/-- `finite-support-monotone-maps`: McKinsey fails. -/
def Models.finite_support_monotone_maps.mckinsey : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).HoldsAx Classicism.P.McKinsey.schemaIn

/-- `finite-support-monotone-maps`: Transversal Choice holds. -/
def Models.finite_support_monotone_maps.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `finite-support-monotone-maps-sigma-top`: Atomlessness holds. -/
def Models.finite_support_monotone_maps_sigma_top.atomlessness : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).HoldsAx Classicism.P.Atomlessness.schemaIn

/-- `finite-support-monotone-maps-sigma-top`: Boolean Completeness fails. -/
def Models.finite_support_monotone_maps_sigma_top.boolean_completeness_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).HoldsAx Classicism.P.BooleanCompleteness.schemaIn

/-- `finite-support-monotone-maps-sigma-top`: Axiom of Infinity (type e) holds. -/
def Models.finite_support_monotone_maps_sigma_top.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `finite-support-monotone-maps-sigma-top`: BF fails. -/
def Models.finite_support_monotone_maps_sigma_top.barcan_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).HoldsAx Classicism.P.Barcan.schemaIn

/-- `finite-support-monotone-maps-sigma-top`: Boolean Completeness (type t) fails. -/
def Models.finite_support_monotone_maps_sigma_top.boolean_completeness_t : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).HoldsAx Classicism.P.BooleanCompletenessT.schemaIn

/-- `finite-support-monotone-maps-sigma-top`: Weakly Inextensible Comprehension fails. -/
def Models.finite_support_monotone_maps_sigma_top.weakly_inextensible_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).HoldsAx Classicism.P.WeaklyInextensibleComprehension.schemaIn

/-- `finite-support-monotone-maps-sigma-top`: .3 fails. -/
def Models.finite_support_monotone_maps_sigma_top.modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).HoldsAx Classicism.P.DotThree.schemaIn

/-- `finite-support-monotone-maps-sigma-top`: □.3 fails. -/
def Models.finite_support_monotone_maps_sigma_top.necessary_modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).HoldsAx Classicism.P.NecDotThree.schemaIn

/-- `finite-support-monotone-maps-sigma-top`: .2 holds. -/
def Models.finite_support_monotone_maps_sigma_top.modal_dot_two : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).HoldsAx Classicism.P.DotTwo.schemaIn

/-- `finite-support-monotone-maps-sigma-top`: Infinity Schema (type e) holds. -/
def Models.finite_support_monotone_maps_sigma_top.infinity_e : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- `finite-support-monotone-maps-sigma-top`: Axiom of Infinity (type t) holds. -/
def Models.finite_support_monotone_maps_sigma_top.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `finite-support-monotone-maps-sigma-top`: Infinity Schema (type t) holds. -/
def Models.finite_support_monotone_maps_sigma_top.infinity_t : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `finite-support-monotone-maps-sigma-top`: □Intensional Choice holds. -/
def Models.finite_support_monotone_maps_sigma_top.necessary_intensional_choice_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).HoldsAx Classicism.P.NecIntensionalChoice.schemaIn

/-- `finite-support-monotone-maps-sigma-top`: □Axiom of Infinity (type e) holds. -/
def Models.finite_support_monotone_maps_sigma_top.necessary_axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).HoldsAx Classicism.P.NecAxiomOfInfinityE.schemaIn

/-- `finite-support-monotone-maps-sigma-top`: □Axiom of Infinity (type t) holds. -/
def Models.finite_support_monotone_maps_sigma_top.necessary_axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).HoldsAx Classicism.P.NecAxiomOfInfinityT.schemaIn

/-- `finite-support-monotone-maps-sigma-top`: □Relational Choice holds. -/
def Models.finite_support_monotone_maps_sigma_top.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `finite-support-monotone-maps-sigma-top`: □Transversal Choice holds. -/
def Models.finite_support_monotone_maps_sigma_top.necessary_transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).HoldsAx Classicism.P.NecTransversalChoice.schemaIn

/-- `finite-support-monotone-maps-sigma-top`: No Pure Contingency holds. -/
def Models.finite_support_monotone_maps_sigma_top.no_pure_contingency_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.noContingency)

/-- `finite-support-monotone-maps-sigma-top`: McKinsey fails. -/
def Models.finite_support_monotone_maps_sigma_top.mckinsey : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).HoldsAx Classicism.P.McKinsey.schemaIn

/-- `finite-support-monotone-maps-sigma-top`: Transversal Choice holds. -/
def Models.finite_support_monotone_maps_sigma_top.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `finite-support-monotone-maps-sigma-top`: Independence (signature Σ) fails. -/
def Models.finite_support_monotone_maps_sigma_top.independence_signature_r : Prop :=
  (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono))).Admitted ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono))).IsModel ∧ ¬ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono))).HoldsAx (Classicism.Meta.AxiomSet.independence _)

/-- `finite-support-monotone-maps-sigma-top`: No Contingency (signature Σ) holds. -/
def Models.finite_support_monotone_maps_sigma_top.no_contingency_signature_r : Prop :=
  (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono))).Admitted ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono))).IsModel ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono))).HoldsAx (Classicism.Meta.AxiomSet.noContingency _)

/-- `finite-support-monotone-maps-sigma-independent-pair`: Atomlessness holds. -/
def Models.finite_support_monotone_maps_sigma_independent_pair.atomlessness : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).HoldsAx Classicism.P.Atomlessness.schemaIn

/-- `finite-support-monotone-maps-sigma-independent-pair`: Boolean Completeness fails. -/
def Models.finite_support_monotone_maps_sigma_independent_pair.boolean_completeness_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).HoldsAx Classicism.P.BooleanCompleteness.schemaIn

/-- `finite-support-monotone-maps-sigma-independent-pair`: Axiom of Infinity (type e) holds. -/
def Models.finite_support_monotone_maps_sigma_independent_pair.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `finite-support-monotone-maps-sigma-independent-pair`: BF fails. -/
def Models.finite_support_monotone_maps_sigma_independent_pair.barcan_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).HoldsAx Classicism.P.Barcan.schemaIn

/-- `finite-support-monotone-maps-sigma-independent-pair`: Boolean Completeness (type t) fails. -/
def Models.finite_support_monotone_maps_sigma_independent_pair.boolean_completeness_t : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).HoldsAx Classicism.P.BooleanCompletenessT.schemaIn

/-- `finite-support-monotone-maps-sigma-independent-pair`: Weakly Inextensible Comprehension fails. -/
def Models.finite_support_monotone_maps_sigma_independent_pair.weakly_inextensible_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).HoldsAx Classicism.P.WeaklyInextensibleComprehension.schemaIn

/-- `finite-support-monotone-maps-sigma-independent-pair`: .3 fails. -/
def Models.finite_support_monotone_maps_sigma_independent_pair.modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).HoldsAx Classicism.P.DotThree.schemaIn

/-- `finite-support-monotone-maps-sigma-independent-pair`: □.3 fails. -/
def Models.finite_support_monotone_maps_sigma_independent_pair.necessary_modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).HoldsAx Classicism.P.NecDotThree.schemaIn

/-- `finite-support-monotone-maps-sigma-independent-pair`: .2 holds. -/
def Models.finite_support_monotone_maps_sigma_independent_pair.modal_dot_two : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).HoldsAx Classicism.P.DotTwo.schemaIn

/-- `finite-support-monotone-maps-sigma-independent-pair`: Infinity Schema (type e) holds. -/
def Models.finite_support_monotone_maps_sigma_independent_pair.infinity_e : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- `finite-support-monotone-maps-sigma-independent-pair`: Axiom of Infinity (type t) holds. -/
def Models.finite_support_monotone_maps_sigma_independent_pair.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `finite-support-monotone-maps-sigma-independent-pair`: Infinity Schema (type t) holds. -/
def Models.finite_support_monotone_maps_sigma_independent_pair.infinity_t : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `finite-support-monotone-maps-sigma-independent-pair`: □Intensional Choice holds. -/
def Models.finite_support_monotone_maps_sigma_independent_pair.necessary_intensional_choice_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).HoldsAx Classicism.P.NecIntensionalChoice.schemaIn

/-- `finite-support-monotone-maps-sigma-independent-pair`: □Axiom of Infinity (type e) holds. -/
def Models.finite_support_monotone_maps_sigma_independent_pair.necessary_axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).HoldsAx Classicism.P.NecAxiomOfInfinityE.schemaIn

/-- `finite-support-monotone-maps-sigma-independent-pair`: □Axiom of Infinity (type t) holds. -/
def Models.finite_support_monotone_maps_sigma_independent_pair.necessary_axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).HoldsAx Classicism.P.NecAxiomOfInfinityT.schemaIn

/-- `finite-support-monotone-maps-sigma-independent-pair`: □Relational Choice holds. -/
def Models.finite_support_monotone_maps_sigma_independent_pair.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `finite-support-monotone-maps-sigma-independent-pair`: □Transversal Choice holds. -/
def Models.finite_support_monotone_maps_sigma_independent_pair.necessary_transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).HoldsAx Classicism.P.NecTransversalChoice.schemaIn

/-- `finite-support-monotone-maps-sigma-independent-pair`: No Pure Contingency holds. -/
def Models.finite_support_monotone_maps_sigma_independent_pair.no_pure_contingency_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.noContingency)

/-- `finite-support-monotone-maps-sigma-independent-pair`: McKinsey fails. -/
def Models.finite_support_monotone_maps_sigma_independent_pair.mckinsey : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).HoldsAx Classicism.P.McKinsey.schemaIn

/-- `finite-support-monotone-maps-sigma-independent-pair`: Transversal Choice holds. -/
def Models.finite_support_monotone_maps_sigma_independent_pair.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `finite-support-identity-or-collapse`: Axiom of Infinity (type e) holds. -/
def Models.finite_support_identity_or_collapse.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `finite-support-identity-or-collapse`: Actuality holds. -/
def Models.finite_support_identity_or_collapse.actuality : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).HoldsAx Classicism.P.Actuality.schemaIn

/-- `finite-support-identity-or-collapse`: Atomicity fails. -/
def Models.finite_support_identity_or_collapse.atomicity_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).HoldsAx Classicism.P.Atomicity.schemaIn

/-- `finite-support-identity-or-collapse`: Atomicity (type t) fails. -/
def Models.finite_support_identity_or_collapse.atomicity_t : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).HoldsAx Classicism.P.AtomicityT.schemaIn

/-- `finite-support-identity-or-collapse`: BF fails. -/
def Models.finite_support_identity_or_collapse.barcan_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).HoldsAx Classicism.P.Barcan.schemaIn

/-- `finite-support-identity-or-collapse`: Boolean Completeness (type t) fails. -/
def Models.finite_support_identity_or_collapse.boolean_completeness_t : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).HoldsAx Classicism.P.BooleanCompletenessT.schemaIn

/-- `finite-support-identity-or-collapse`: .3 fails. -/
def Models.finite_support_identity_or_collapse.modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).HoldsAx Classicism.P.DotThree.schemaIn

/-- `finite-support-identity-or-collapse`: □.3 fails. -/
def Models.finite_support_identity_or_collapse.necessary_modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).HoldsAx Classicism.P.NecDotThree.schemaIn

/-- `finite-support-identity-or-collapse`: .2 holds. -/
def Models.finite_support_identity_or_collapse.modal_dot_two : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).HoldsAx Classicism.P.DotTwo.schemaIn

/-- `finite-support-identity-or-collapse`: Infinity Schema (type e) holds. -/
def Models.finite_support_identity_or_collapse.infinity_e : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- `finite-support-identity-or-collapse`: Axiom of Infinity (type t) holds. -/
def Models.finite_support_identity_or_collapse.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `finite-support-identity-or-collapse`: Infinity Schema (type t) holds. -/
def Models.finite_support_identity_or_collapse.infinity_t : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `finite-support-identity-or-collapse`: □Intensional Choice holds. -/
def Models.finite_support_identity_or_collapse.necessary_intensional_choice_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).HoldsAx Classicism.P.NecIntensionalChoice.schemaIn

/-- `finite-support-identity-or-collapse`: □Axiom of Infinity (type e) holds. -/
def Models.finite_support_identity_or_collapse.necessary_axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).HoldsAx Classicism.P.NecAxiomOfInfinityE.schemaIn

/-- `finite-support-identity-or-collapse`: □Axiom of Infinity (type t) holds. -/
def Models.finite_support_identity_or_collapse.necessary_axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).HoldsAx Classicism.P.NecAxiomOfInfinityT.schemaIn

/-- `finite-support-identity-or-collapse`: □Relational Choice holds. -/
def Models.finite_support_identity_or_collapse.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `finite-support-identity-or-collapse`: □Transversal Choice holds. -/
def Models.finite_support_identity_or_collapse.necessary_transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).HoldsAx Classicism.P.NecTransversalChoice.schemaIn

/-- `finite-support-identity-or-collapse`: No Pure Contingency holds. -/
def Models.finite_support_identity_or_collapse.no_pure_contingency_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.noContingency)

/-- `finite-support-identity-or-collapse`: McKinsey fails. -/
def Models.finite_support_identity_or_collapse.mckinsey : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).HoldsAx Classicism.P.McKinsey.schemaIn

/-- `finite-support-identity-or-collapse`: Transversal Choice holds. -/
def Models.finite_support_identity_or_collapse.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `finite-support-identity-or-collapse`: Independence (signature Σ) fails. -/
def Models.finite_support_identity_or_collapse.independence_signature_r : Prop :=
  (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono01))).Admitted ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono01))).IsModel ∧ ¬ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono01))).HoldsAx (Classicism.Meta.AxiomSet.independence _)

/-- `finite-support-identity-or-collapse`: No Contingency (signature Σ) holds. -/
def Models.finite_support_identity_or_collapse.no_contingency_signature_r : Prop :=
  (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono01))).Admitted ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono01))).IsModel ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono01))).HoldsAx (Classicism.Meta.AxiomSet.noContingency _)

/-- `finite-support-identity-or-collapse-sigma-true-atom`: Boolean Completeness fails. -/
def Models.finite_support_identity_or_collapse_sigma_true_atom.boolean_completeness_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).HoldsAx Classicism.P.BooleanCompleteness.schemaIn

/-- `finite-support-identity-or-collapse-sigma-true-atom`: Axiom of Infinity (type e) holds. -/
def Models.finite_support_identity_or_collapse_sigma_true_atom.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `finite-support-identity-or-collapse-sigma-true-atom`: Actuality holds. -/
def Models.finite_support_identity_or_collapse_sigma_true_atom.actuality : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).HoldsAx Classicism.P.Actuality.schemaIn

/-- `finite-support-identity-or-collapse-sigma-true-atom`: Atomicity fails. -/
def Models.finite_support_identity_or_collapse_sigma_true_atom.atomicity_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).HoldsAx Classicism.P.Atomicity.schemaIn

/-- `finite-support-identity-or-collapse-sigma-true-atom`: Atomicity (type t) fails. -/
def Models.finite_support_identity_or_collapse_sigma_true_atom.atomicity_t : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).HoldsAx Classicism.P.AtomicityT.schemaIn

/-- `finite-support-identity-or-collapse-sigma-true-atom`: BF fails. -/
def Models.finite_support_identity_or_collapse_sigma_true_atom.barcan_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).HoldsAx Classicism.P.Barcan.schemaIn

/-- `finite-support-identity-or-collapse-sigma-true-atom`: Boolean Completeness (type t) fails. -/
def Models.finite_support_identity_or_collapse_sigma_true_atom.boolean_completeness_t : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).HoldsAx Classicism.P.BooleanCompletenessT.schemaIn

/-- `finite-support-identity-or-collapse-sigma-true-atom`: .3 fails. -/
def Models.finite_support_identity_or_collapse_sigma_true_atom.modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).HoldsAx Classicism.P.DotThree.schemaIn

/-- `finite-support-identity-or-collapse-sigma-true-atom`: □.3 fails. -/
def Models.finite_support_identity_or_collapse_sigma_true_atom.necessary_modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).HoldsAx Classicism.P.NecDotThree.schemaIn

/-- `finite-support-identity-or-collapse-sigma-true-atom`: .2 holds. -/
def Models.finite_support_identity_or_collapse_sigma_true_atom.modal_dot_two : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).HoldsAx Classicism.P.DotTwo.schemaIn

/-- `finite-support-identity-or-collapse-sigma-true-atom`: Infinity Schema (type e) holds. -/
def Models.finite_support_identity_or_collapse_sigma_true_atom.infinity_e : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- `finite-support-identity-or-collapse-sigma-true-atom`: Axiom of Infinity (type t) holds. -/
def Models.finite_support_identity_or_collapse_sigma_true_atom.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `finite-support-identity-or-collapse-sigma-true-atom`: Infinity Schema (type t) holds. -/
def Models.finite_support_identity_or_collapse_sigma_true_atom.infinity_t : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `finite-support-identity-or-collapse-sigma-true-atom`: □Intensional Choice holds. -/
def Models.finite_support_identity_or_collapse_sigma_true_atom.necessary_intensional_choice_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).HoldsAx Classicism.P.NecIntensionalChoice.schemaIn

/-- `finite-support-identity-or-collapse-sigma-true-atom`: □Axiom of Infinity (type e) holds. -/
def Models.finite_support_identity_or_collapse_sigma_true_atom.necessary_axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).HoldsAx Classicism.P.NecAxiomOfInfinityE.schemaIn

/-- `finite-support-identity-or-collapse-sigma-true-atom`: □Axiom of Infinity (type t) holds. -/
def Models.finite_support_identity_or_collapse_sigma_true_atom.necessary_axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).HoldsAx Classicism.P.NecAxiomOfInfinityT.schemaIn

/-- `finite-support-identity-or-collapse-sigma-true-atom`: □Relational Choice holds. -/
def Models.finite_support_identity_or_collapse_sigma_true_atom.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `finite-support-identity-or-collapse-sigma-true-atom`: □Transversal Choice holds. -/
def Models.finite_support_identity_or_collapse_sigma_true_atom.necessary_transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).HoldsAx Classicism.P.NecTransversalChoice.schemaIn

/-- `finite-support-identity-or-collapse-sigma-true-atom`: No Pure Contingency holds. -/
def Models.finite_support_identity_or_collapse_sigma_true_atom.no_pure_contingency_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.noContingency)

/-- `finite-support-identity-or-collapse-sigma-true-atom`: McKinsey fails. -/
def Models.finite_support_identity_or_collapse_sigma_true_atom.mckinsey : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).HoldsAx Classicism.P.McKinsey.schemaIn

/-- `finite-support-identity-or-collapse-sigma-true-atom`: Transversal Choice holds. -/
def Models.finite_support_identity_or_collapse_sigma_true_atom.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `finite-support-identity-or-collapse-sigma-independent-pair`: Boolean Completeness fails. -/
def Models.finite_support_identity_or_collapse_sigma_independent_pair.boolean_completeness_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).HoldsAx Classicism.P.BooleanCompleteness.schemaIn

/-- `finite-support-identity-or-collapse-sigma-independent-pair`: Axiom of Infinity (type e) holds. -/
def Models.finite_support_identity_or_collapse_sigma_independent_pair.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `finite-support-identity-or-collapse-sigma-independent-pair`: Actuality holds. -/
def Models.finite_support_identity_or_collapse_sigma_independent_pair.actuality : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).HoldsAx Classicism.P.Actuality.schemaIn

/-- `finite-support-identity-or-collapse-sigma-independent-pair`: Atomicity fails. -/
def Models.finite_support_identity_or_collapse_sigma_independent_pair.atomicity_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).HoldsAx Classicism.P.Atomicity.schemaIn

/-- `finite-support-identity-or-collapse-sigma-independent-pair`: Atomicity (type t) fails. -/
def Models.finite_support_identity_or_collapse_sigma_independent_pair.atomicity_t : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).HoldsAx Classicism.P.AtomicityT.schemaIn

/-- `finite-support-identity-or-collapse-sigma-independent-pair`: BF fails. -/
def Models.finite_support_identity_or_collapse_sigma_independent_pair.barcan_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).HoldsAx Classicism.P.Barcan.schemaIn

/-- `finite-support-identity-or-collapse-sigma-independent-pair`: Boolean Completeness (type t) fails. -/
def Models.finite_support_identity_or_collapse_sigma_independent_pair.boolean_completeness_t : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).HoldsAx Classicism.P.BooleanCompletenessT.schemaIn

/-- `finite-support-identity-or-collapse-sigma-independent-pair`: .3 fails. -/
def Models.finite_support_identity_or_collapse_sigma_independent_pair.modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).HoldsAx Classicism.P.DotThree.schemaIn

/-- `finite-support-identity-or-collapse-sigma-independent-pair`: □.3 fails. -/
def Models.finite_support_identity_or_collapse_sigma_independent_pair.necessary_modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).HoldsAx Classicism.P.NecDotThree.schemaIn

/-- `finite-support-identity-or-collapse-sigma-independent-pair`: .2 holds. -/
def Models.finite_support_identity_or_collapse_sigma_independent_pair.modal_dot_two : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).HoldsAx Classicism.P.DotTwo.schemaIn

/-- `finite-support-identity-or-collapse-sigma-independent-pair`: Infinity Schema (type e) holds. -/
def Models.finite_support_identity_or_collapse_sigma_independent_pair.infinity_e : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- `finite-support-identity-or-collapse-sigma-independent-pair`: Axiom of Infinity (type t) holds. -/
def Models.finite_support_identity_or_collapse_sigma_independent_pair.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `finite-support-identity-or-collapse-sigma-independent-pair`: Infinity Schema (type t) holds. -/
def Models.finite_support_identity_or_collapse_sigma_independent_pair.infinity_t : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `finite-support-identity-or-collapse-sigma-independent-pair`: □Intensional Choice holds. -/
def Models.finite_support_identity_or_collapse_sigma_independent_pair.necessary_intensional_choice_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).HoldsAx Classicism.P.NecIntensionalChoice.schemaIn

/-- `finite-support-identity-or-collapse-sigma-independent-pair`: □Axiom of Infinity (type e) holds. -/
def Models.finite_support_identity_or_collapse_sigma_independent_pair.necessary_axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).HoldsAx Classicism.P.NecAxiomOfInfinityE.schemaIn

/-- `finite-support-identity-or-collapse-sigma-independent-pair`: □Axiom of Infinity (type t) holds. -/
def Models.finite_support_identity_or_collapse_sigma_independent_pair.necessary_axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).HoldsAx Classicism.P.NecAxiomOfInfinityT.schemaIn

/-- `finite-support-identity-or-collapse-sigma-independent-pair`: □Relational Choice holds. -/
def Models.finite_support_identity_or_collapse_sigma_independent_pair.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `finite-support-identity-or-collapse-sigma-independent-pair`: □Transversal Choice holds. -/
def Models.finite_support_identity_or_collapse_sigma_independent_pair.necessary_transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).HoldsAx Classicism.P.NecTransversalChoice.schemaIn

/-- `finite-support-identity-or-collapse-sigma-independent-pair`: No Pure Contingency holds. -/
def Models.finite_support_identity_or_collapse_sigma_independent_pair.no_pure_contingency_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.noContingency)

/-- `finite-support-identity-or-collapse-sigma-independent-pair`: McKinsey fails. -/
def Models.finite_support_identity_or_collapse_sigma_independent_pair.mckinsey : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).HoldsAx Classicism.P.McKinsey.schemaIn

/-- `finite-support-identity-or-collapse-sigma-independent-pair`: Transversal Choice holds. -/
def Models.finite_support_identity_or_collapse_sigma_independent_pair.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `finite-support-identity-or-collapse-surjections`: Axiom of Infinity (type e) holds. -/
def Models.finite_support_identity_or_collapse_surjections.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `finite-support-identity-or-collapse-surjections`: Actuality holds. -/
def Models.finite_support_identity_or_collapse_surjections.actuality : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).HoldsAx Classicism.P.Actuality.schemaIn

/-- `finite-support-identity-or-collapse-surjections`: Atomicity fails. -/
def Models.finite_support_identity_or_collapse_surjections.atomicity_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).HoldsAx Classicism.P.Atomicity.schemaIn

/-- `finite-support-identity-or-collapse-surjections`: Atomicity (type t) fails. -/
def Models.finite_support_identity_or_collapse_surjections.atomicity_t : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).HoldsAx Classicism.P.AtomicityT.schemaIn

/-- `finite-support-identity-or-collapse-surjections`: Boolean Completeness (type t) fails. -/
def Models.finite_support_identity_or_collapse_surjections.boolean_completeness_t : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).HoldsAx Classicism.P.BooleanCompletenessT.schemaIn

/-- `finite-support-identity-or-collapse-surjections`: BF holds. -/
def Models.finite_support_identity_or_collapse_surjections.barcan_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).HoldsAx Classicism.P.Barcan.schemaIn

/-- `finite-support-identity-or-collapse-surjections`: .3 fails. -/
def Models.finite_support_identity_or_collapse_surjections.modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).HoldsAx Classicism.P.DotThree.schemaIn

/-- `finite-support-identity-or-collapse-surjections`: □.3 fails. -/
def Models.finite_support_identity_or_collapse_surjections.necessary_modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).HoldsAx Classicism.P.NecDotThree.schemaIn

/-- `finite-support-identity-or-collapse-surjections`: McKinsey holds. -/
def Models.finite_support_identity_or_collapse_surjections.mckinsey : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).HoldsAx Classicism.P.McKinsey.schemaIn

/-- `finite-support-identity-or-collapse-surjections`: .2 holds. -/
def Models.finite_support_identity_or_collapse_surjections.modal_dot_two : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).HoldsAx Classicism.P.DotTwo.schemaIn

/-- `finite-support-identity-or-collapse-surjections`: Infinity Schema (type e) holds. -/
def Models.finite_support_identity_or_collapse_surjections.infinity_e : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- `finite-support-identity-or-collapse-surjections`: Axiom of Infinity (type t) holds. -/
def Models.finite_support_identity_or_collapse_surjections.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `finite-support-identity-or-collapse-surjections`: Infinity Schema (type t) holds. -/
def Models.finite_support_identity_or_collapse_surjections.infinity_t : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `finite-support-identity-or-collapse-surjections`: □Intensional Choice holds. -/
def Models.finite_support_identity_or_collapse_surjections.necessary_intensional_choice_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).HoldsAx Classicism.P.NecIntensionalChoice.schemaIn

/-- `finite-support-identity-or-collapse-surjections`: □Axiom of Infinity (type e) holds. -/
def Models.finite_support_identity_or_collapse_surjections.necessary_axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).HoldsAx Classicism.P.NecAxiomOfInfinityE.schemaIn

/-- `finite-support-identity-or-collapse-surjections`: □Axiom of Infinity (type t) holds. -/
def Models.finite_support_identity_or_collapse_surjections.necessary_axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).HoldsAx Classicism.P.NecAxiomOfInfinityT.schemaIn

/-- `finite-support-identity-or-collapse-surjections`: □Relational Choice holds. -/
def Models.finite_support_identity_or_collapse_surjections.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `finite-support-identity-or-collapse-surjections`: □Transversal Choice holds. -/
def Models.finite_support_identity_or_collapse_surjections.necessary_transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).HoldsAx Classicism.P.NecTransversalChoice.schemaIn

/-- `finite-support-identity-or-collapse-surjections`: No Pure Contingency holds. -/
def Models.finite_support_identity_or_collapse_surjections.no_pure_contingency_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.noContingency)

/-- `finite-support-identity-or-collapse-surjections`: Grz holds. -/
def Models.finite_support_identity_or_collapse_surjections.grz : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).HoldsAx Classicism.P.Grz.schemaIn

/-- `finite-support-identity-or-collapse-surjections`: Transversal Choice holds. -/
def Models.finite_support_identity_or_collapse_surjections.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `finite-support-identity-or-collapse-surjections`: Independence (signature Σ) fails. -/
def Models.finite_support_identity_or_collapse_surjections.independence_signature_r : Prop :=
  (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj01))).Admitted ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj01))).IsModel ∧ ¬ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj01))).HoldsAx (Classicism.Meta.AxiomSet.independence _)

/-- `finite-support-identity-or-collapse-surjections`: No Contingency (signature Σ) holds. -/
def Models.finite_support_identity_or_collapse_surjections.no_contingency_signature_r : Prop :=
  (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj01))).Admitted ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj01))).IsModel ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj01))).HoldsAx (Classicism.Meta.AxiomSet.noContingency _)

/-- `finite-support-identity-or-collapse-surjections-sigma-true-atom`: Boolean Completeness fails. -/
def Models.finite_support_identity_or_collapse_surjections_sigma_true_atom.boolean_completeness_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).HoldsAx Classicism.P.BooleanCompleteness.schemaIn

/-- `finite-support-identity-or-collapse-surjections-sigma-true-atom`: Axiom of Infinity (type e) holds. -/
def Models.finite_support_identity_or_collapse_surjections_sigma_true_atom.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `finite-support-identity-or-collapse-surjections-sigma-true-atom`: Actuality holds. -/
def Models.finite_support_identity_or_collapse_surjections_sigma_true_atom.actuality : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).HoldsAx Classicism.P.Actuality.schemaIn

/-- `finite-support-identity-or-collapse-surjections-sigma-true-atom`: Atomicity fails. -/
def Models.finite_support_identity_or_collapse_surjections_sigma_true_atom.atomicity_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).HoldsAx Classicism.P.Atomicity.schemaIn

/-- `finite-support-identity-or-collapse-surjections-sigma-true-atom`: Atomicity (type t) fails. -/
def Models.finite_support_identity_or_collapse_surjections_sigma_true_atom.atomicity_t : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).HoldsAx Classicism.P.AtomicityT.schemaIn

/-- `finite-support-identity-or-collapse-surjections-sigma-true-atom`: Boolean Completeness (type t) fails. -/
def Models.finite_support_identity_or_collapse_surjections_sigma_true_atom.boolean_completeness_t : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).HoldsAx Classicism.P.BooleanCompletenessT.schemaIn

/-- `finite-support-identity-or-collapse-surjections-sigma-true-atom`: BF holds. -/
def Models.finite_support_identity_or_collapse_surjections_sigma_true_atom.barcan_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).HoldsAx Classicism.P.Barcan.schemaIn

/-- `finite-support-identity-or-collapse-surjections-sigma-true-atom`: .3 fails. -/
def Models.finite_support_identity_or_collapse_surjections_sigma_true_atom.modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).HoldsAx Classicism.P.DotThree.schemaIn

/-- `finite-support-identity-or-collapse-surjections-sigma-true-atom`: □.3 fails. -/
def Models.finite_support_identity_or_collapse_surjections_sigma_true_atom.necessary_modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).HoldsAx Classicism.P.NecDotThree.schemaIn

/-- `finite-support-identity-or-collapse-surjections-sigma-true-atom`: McKinsey holds. -/
def Models.finite_support_identity_or_collapse_surjections_sigma_true_atom.mckinsey : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).HoldsAx Classicism.P.McKinsey.schemaIn

/-- `finite-support-identity-or-collapse-surjections-sigma-true-atom`: .2 holds. -/
def Models.finite_support_identity_or_collapse_surjections_sigma_true_atom.modal_dot_two : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).HoldsAx Classicism.P.DotTwo.schemaIn

/-- `finite-support-identity-or-collapse-surjections-sigma-true-atom`: Infinity Schema (type e) holds. -/
def Models.finite_support_identity_or_collapse_surjections_sigma_true_atom.infinity_e : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- `finite-support-identity-or-collapse-surjections-sigma-true-atom`: Axiom of Infinity (type t) holds. -/
def Models.finite_support_identity_or_collapse_surjections_sigma_true_atom.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `finite-support-identity-or-collapse-surjections-sigma-true-atom`: Infinity Schema (type t) holds. -/
def Models.finite_support_identity_or_collapse_surjections_sigma_true_atom.infinity_t : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `finite-support-identity-or-collapse-surjections-sigma-true-atom`: □Intensional Choice holds. -/
def Models.finite_support_identity_or_collapse_surjections_sigma_true_atom.necessary_intensional_choice_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).HoldsAx Classicism.P.NecIntensionalChoice.schemaIn

/-- `finite-support-identity-or-collapse-surjections-sigma-true-atom`: □Axiom of Infinity (type e) holds. -/
def Models.finite_support_identity_or_collapse_surjections_sigma_true_atom.necessary_axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).HoldsAx Classicism.P.NecAxiomOfInfinityE.schemaIn

/-- `finite-support-identity-or-collapse-surjections-sigma-true-atom`: □Axiom of Infinity (type t) holds. -/
def Models.finite_support_identity_or_collapse_surjections_sigma_true_atom.necessary_axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).HoldsAx Classicism.P.NecAxiomOfInfinityT.schemaIn

/-- `finite-support-identity-or-collapse-surjections-sigma-true-atom`: □Relational Choice holds. -/
def Models.finite_support_identity_or_collapse_surjections_sigma_true_atom.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `finite-support-identity-or-collapse-surjections-sigma-true-atom`: □Transversal Choice holds. -/
def Models.finite_support_identity_or_collapse_surjections_sigma_true_atom.necessary_transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).HoldsAx Classicism.P.NecTransversalChoice.schemaIn

/-- `finite-support-identity-or-collapse-surjections-sigma-true-atom`: No Pure Contingency holds. -/
def Models.finite_support_identity_or_collapse_surjections_sigma_true_atom.no_pure_contingency_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.noContingency)

/-- `finite-support-identity-or-collapse-surjections-sigma-true-atom`: Grz holds. -/
def Models.finite_support_identity_or_collapse_surjections_sigma_true_atom.grz : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).HoldsAx Classicism.P.Grz.schemaIn

/-- `finite-support-identity-or-collapse-surjections-sigma-true-atom`: Transversal Choice holds. -/
def Models.finite_support_identity_or_collapse_surjections_sigma_true_atom.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `finite-support-identity-or-collapse-surjections-sigma-independent-pair`: Boolean Completeness fails. -/
def Models.finite_support_identity_or_collapse_surjections_sigma_independent_pair.boolean_completeness_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).HoldsAx Classicism.P.BooleanCompleteness.schemaIn

/-- `finite-support-identity-or-collapse-surjections-sigma-independent-pair`: Axiom of Infinity (type e) holds. -/
def Models.finite_support_identity_or_collapse_surjections_sigma_independent_pair.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `finite-support-identity-or-collapse-surjections-sigma-independent-pair`: Actuality holds. -/
def Models.finite_support_identity_or_collapse_surjections_sigma_independent_pair.actuality : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).HoldsAx Classicism.P.Actuality.schemaIn

/-- `finite-support-identity-or-collapse-surjections-sigma-independent-pair`: Atomicity fails. -/
def Models.finite_support_identity_or_collapse_surjections_sigma_independent_pair.atomicity_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).HoldsAx Classicism.P.Atomicity.schemaIn

/-- `finite-support-identity-or-collapse-surjections-sigma-independent-pair`: Atomicity (type t) fails. -/
def Models.finite_support_identity_or_collapse_surjections_sigma_independent_pair.atomicity_t : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).HoldsAx Classicism.P.AtomicityT.schemaIn

/-- `finite-support-identity-or-collapse-surjections-sigma-independent-pair`: Boolean Completeness (type t) fails. -/
def Models.finite_support_identity_or_collapse_surjections_sigma_independent_pair.boolean_completeness_t : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).HoldsAx Classicism.P.BooleanCompletenessT.schemaIn

/-- `finite-support-identity-or-collapse-surjections-sigma-independent-pair`: BF holds. -/
def Models.finite_support_identity_or_collapse_surjections_sigma_independent_pair.barcan_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).HoldsAx Classicism.P.Barcan.schemaIn

/-- `finite-support-identity-or-collapse-surjections-sigma-independent-pair`: .3 fails. -/
def Models.finite_support_identity_or_collapse_surjections_sigma_independent_pair.modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).HoldsAx Classicism.P.DotThree.schemaIn

/-- `finite-support-identity-or-collapse-surjections-sigma-independent-pair`: □.3 fails. -/
def Models.finite_support_identity_or_collapse_surjections_sigma_independent_pair.necessary_modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).HoldsAx Classicism.P.NecDotThree.schemaIn

/-- `finite-support-identity-or-collapse-surjections-sigma-independent-pair`: McKinsey holds. -/
def Models.finite_support_identity_or_collapse_surjections_sigma_independent_pair.mckinsey : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).HoldsAx Classicism.P.McKinsey.schemaIn

/-- `finite-support-identity-or-collapse-surjections-sigma-independent-pair`: .2 holds. -/
def Models.finite_support_identity_or_collapse_surjections_sigma_independent_pair.modal_dot_two : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).HoldsAx Classicism.P.DotTwo.schemaIn

/-- `finite-support-identity-or-collapse-surjections-sigma-independent-pair`: Infinity Schema (type e) holds. -/
def Models.finite_support_identity_or_collapse_surjections_sigma_independent_pair.infinity_e : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- `finite-support-identity-or-collapse-surjections-sigma-independent-pair`: Axiom of Infinity (type t) holds. -/
def Models.finite_support_identity_or_collapse_surjections_sigma_independent_pair.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `finite-support-identity-or-collapse-surjections-sigma-independent-pair`: Infinity Schema (type t) holds. -/
def Models.finite_support_identity_or_collapse_surjections_sigma_independent_pair.infinity_t : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `finite-support-identity-or-collapse-surjections-sigma-independent-pair`: □Intensional Choice holds. -/
def Models.finite_support_identity_or_collapse_surjections_sigma_independent_pair.necessary_intensional_choice_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).HoldsAx Classicism.P.NecIntensionalChoice.schemaIn

/-- `finite-support-identity-or-collapse-surjections-sigma-independent-pair`: □Axiom of Infinity (type e) holds. -/
def Models.finite_support_identity_or_collapse_surjections_sigma_independent_pair.necessary_axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).HoldsAx Classicism.P.NecAxiomOfInfinityE.schemaIn

/-- `finite-support-identity-or-collapse-surjections-sigma-independent-pair`: □Axiom of Infinity (type t) holds. -/
def Models.finite_support_identity_or_collapse_surjections_sigma_independent_pair.necessary_axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).HoldsAx Classicism.P.NecAxiomOfInfinityT.schemaIn

/-- `finite-support-identity-or-collapse-surjections-sigma-independent-pair`: □Relational Choice holds. -/
def Models.finite_support_identity_or_collapse_surjections_sigma_independent_pair.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `finite-support-identity-or-collapse-surjections-sigma-independent-pair`: □Transversal Choice holds. -/
def Models.finite_support_identity_or_collapse_surjections_sigma_independent_pair.necessary_transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).HoldsAx Classicism.P.NecTransversalChoice.schemaIn

/-- `finite-support-identity-or-collapse-surjections-sigma-independent-pair`: No Pure Contingency holds. -/
def Models.finite_support_identity_or_collapse_surjections_sigma_independent_pair.no_pure_contingency_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.noContingency)

/-- `finite-support-identity-or-collapse-surjections-sigma-independent-pair`: Grz holds. -/
def Models.finite_support_identity_or_collapse_surjections_sigma_independent_pair.grz : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).HoldsAx Classicism.P.Grz.schemaIn

/-- `finite-support-identity-or-collapse-surjections-sigma-independent-pair`: Transversal Choice holds. -/
def Models.finite_support_identity_or_collapse_surjections_sigma_independent_pair.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `finite-support-truncations`: Tame Rigidity holds. -/
def Models.finite_support_truncations.tame_rigidity_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)).HoldsAx Classicism.P.TameRigidity.schemaIn

/-- `finite-support-truncations`: Axiom of Infinity (type e) holds. -/
def Models.finite_support_truncations.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `finite-support-truncations`: Atomicity holds. -/
def Models.finite_support_truncations.atomicity_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)).HoldsAx Classicism.P.Atomicity.schemaIn

/-- `finite-support-truncations`: Weakly Inextensible Comprehension fails. -/
def Models.finite_support_truncations.weakly_inextensible_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)).HoldsAx Classicism.P.WeaklyInextensibleComprehension.schemaIn

/-- `finite-support-truncations`: .3 holds. -/
def Models.finite_support_truncations.modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)).HoldsAx Classicism.P.DotThree.schemaIn

/-- `finite-support-truncations`: □.3 holds. -/
def Models.finite_support_truncations.necessary_modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)).HoldsAx Classicism.P.NecDotThree.schemaIn

/-- `finite-support-truncations`: McKinsey holds. -/
def Models.finite_support_truncations.mckinsey : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)).HoldsAx Classicism.P.McKinsey.schemaIn

/-- `finite-support-truncations`: .2 holds. -/
def Models.finite_support_truncations.modal_dot_two : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)).HoldsAx Classicism.P.DotTwo.schemaIn

/-- `finite-support-truncations`: Infinity Schema (type e) holds. -/
def Models.finite_support_truncations.infinity_e : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- `finite-support-truncations`: Axiom of Infinity (type t) holds. -/
def Models.finite_support_truncations.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `finite-support-truncations`: Infinity Schema (type t) holds. -/
def Models.finite_support_truncations.infinity_t : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `finite-support-truncations`: □Intensional Choice holds. -/
def Models.finite_support_truncations.necessary_intensional_choice_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)).HoldsAx Classicism.P.NecIntensionalChoice.schemaIn

/-- `finite-support-truncations`: □Axiom of Infinity (type e) holds. -/
def Models.finite_support_truncations.necessary_axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)).HoldsAx Classicism.P.NecAxiomOfInfinityE.schemaIn

/-- `finite-support-truncations`: □Axiom of Infinity (type t) holds. -/
def Models.finite_support_truncations.necessary_axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)).HoldsAx Classicism.P.NecAxiomOfInfinityT.schemaIn

/-- `finite-support-truncations`: □Relational Choice holds. -/
def Models.finite_support_truncations.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `finite-support-truncations`: □Transversal Choice holds. -/
def Models.finite_support_truncations.necessary_transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)).HoldsAx Classicism.P.NecTransversalChoice.schemaIn

/-- `finite-support-truncations`: No Pure Contingency holds. -/
def Models.finite_support_truncations.no_pure_contingency_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.noContingency)

/-- `finite-support-truncations`: Grz holds. -/
def Models.finite_support_truncations.grz : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)).HoldsAx Classicism.P.Grz.schemaIn

/-- `finite-support-truncations`: Transversal Choice holds. -/
def Models.finite_support_truncations.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `finite-support-truncations`: Independence (signature Σ) fails. -/
def Models.finite_support_truncations.independence_signature_r : Prop :=
  (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.truncs))).Admitted ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.truncs))).IsModel ∧ ¬ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.truncs))).HoldsAx (Classicism.Meta.AxiomSet.independence _)

/-- `finite-support-truncations`: No Contingency (signature Σ) holds. -/
def Models.finite_support_truncations.no_contingency_signature_r : Prop :=
  (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.truncs))).Admitted ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.truncs))).IsModel ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.truncs))).HoldsAx (Classicism.Meta.AxiomSet.noContingency _)

/-- `finite-support-truncations-sigma-independent-pair`: Actuality fails. -/
def Models.finite_support_truncations_sigma_independent_pair.actuality : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)).HoldsAx Classicism.P.Actuality.schemaIn

/-- `finite-support-truncations-sigma-independent-pair`: Boolean Completeness fails. -/
def Models.finite_support_truncations_sigma_independent_pair.boolean_completeness_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)).HoldsAx Classicism.P.BooleanCompleteness.schemaIn

/-- `finite-support-truncations-sigma-independent-pair`: Tame Rigidity holds. -/
def Models.finite_support_truncations_sigma_independent_pair.tame_rigidity_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)).HoldsAx Classicism.P.TameRigidity.schemaIn

/-- `finite-support-truncations-sigma-independent-pair`: Axiom of Infinity (type e) holds. -/
def Models.finite_support_truncations_sigma_independent_pair.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `finite-support-truncations-sigma-independent-pair`: Atomicity holds. -/
def Models.finite_support_truncations_sigma_independent_pair.atomicity_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)).HoldsAx Classicism.P.Atomicity.schemaIn

/-- `finite-support-truncations-sigma-independent-pair`: Boolean Completeness (type t) fails. -/
def Models.finite_support_truncations_sigma_independent_pair.boolean_completeness_t : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)).HoldsAx Classicism.P.BooleanCompletenessT.schemaIn

/-- `finite-support-truncations-sigma-independent-pair`: Weakly Inextensible Comprehension fails. -/
def Models.finite_support_truncations_sigma_independent_pair.weakly_inextensible_comprehension_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)).HoldsAx Classicism.P.WeaklyInextensibleComprehension.schemaIn

/-- `finite-support-truncations-sigma-independent-pair`: .3 holds. -/
def Models.finite_support_truncations_sigma_independent_pair.modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)).HoldsAx Classicism.P.DotThree.schemaIn

/-- `finite-support-truncations-sigma-independent-pair`: □.3 holds. -/
def Models.finite_support_truncations_sigma_independent_pair.necessary_modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)).HoldsAx Classicism.P.NecDotThree.schemaIn

/-- `finite-support-truncations-sigma-independent-pair`: McKinsey holds. -/
def Models.finite_support_truncations_sigma_independent_pair.mckinsey : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)).HoldsAx Classicism.P.McKinsey.schemaIn

/-- `finite-support-truncations-sigma-independent-pair`: .2 holds. -/
def Models.finite_support_truncations_sigma_independent_pair.modal_dot_two : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)).HoldsAx Classicism.P.DotTwo.schemaIn

/-- `finite-support-truncations-sigma-independent-pair`: Infinity Schema (type e) holds. -/
def Models.finite_support_truncations_sigma_independent_pair.infinity_e : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- `finite-support-truncations-sigma-independent-pair`: Axiom of Infinity (type t) holds. -/
def Models.finite_support_truncations_sigma_independent_pair.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `finite-support-truncations-sigma-independent-pair`: Infinity Schema (type t) holds. -/
def Models.finite_support_truncations_sigma_independent_pair.infinity_t : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `finite-support-truncations-sigma-independent-pair`: □Intensional Choice holds. -/
def Models.finite_support_truncations_sigma_independent_pair.necessary_intensional_choice_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)).HoldsAx Classicism.P.NecIntensionalChoice.schemaIn

/-- `finite-support-truncations-sigma-independent-pair`: □Axiom of Infinity (type e) holds. -/
def Models.finite_support_truncations_sigma_independent_pair.necessary_axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)).HoldsAx Classicism.P.NecAxiomOfInfinityE.schemaIn

/-- `finite-support-truncations-sigma-independent-pair`: □Axiom of Infinity (type t) holds. -/
def Models.finite_support_truncations_sigma_independent_pair.necessary_axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)).HoldsAx Classicism.P.NecAxiomOfInfinityT.schemaIn

/-- `finite-support-truncations-sigma-independent-pair`: □Relational Choice holds. -/
def Models.finite_support_truncations_sigma_independent_pair.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `finite-support-truncations-sigma-independent-pair`: □Transversal Choice holds. -/
def Models.finite_support_truncations_sigma_independent_pair.necessary_transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)).HoldsAx Classicism.P.NecTransversalChoice.schemaIn

/-- `finite-support-truncations-sigma-independent-pair`: No Pure Contingency holds. -/
def Models.finite_support_truncations_sigma_independent_pair.no_pure_contingency_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.noContingency)

/-- `finite-support-truncations-sigma-independent-pair`: Grz holds. -/
def Models.finite_support_truncations_sigma_independent_pair.grz : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)).HoldsAx Classicism.P.Grz.schemaIn

/-- `finite-support-truncations-sigma-independent-pair`: Transversal Choice holds. -/
def Models.finite_support_truncations_sigma_independent_pair.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `finite-support-dyadic-roundings`: Tame Rigidity holds. -/
def Models.finite_support_dyadic_roundings.tame_rigidity_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).HoldsAx Classicism.P.TameRigidity.schemaIn

/-- `finite-support-dyadic-roundings`: Axiom of Infinity (type e) holds. -/
def Models.finite_support_dyadic_roundings.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `finite-support-dyadic-roundings`: Actuality holds. -/
def Models.finite_support_dyadic_roundings.actuality : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).HoldsAx Classicism.P.Actuality.schemaIn

/-- `finite-support-dyadic-roundings`: Atomicity holds. -/
def Models.finite_support_dyadic_roundings.atomicity_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).HoldsAx Classicism.P.Atomicity.schemaIn

/-- `finite-support-dyadic-roundings`: Boolean Completeness (type t) fails. -/
def Models.finite_support_dyadic_roundings.boolean_completeness_t : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).HoldsAx Classicism.P.BooleanCompletenessT.schemaIn

/-- `finite-support-dyadic-roundings`: .3 holds. -/
def Models.finite_support_dyadic_roundings.modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).HoldsAx Classicism.P.DotThree.schemaIn

/-- `finite-support-dyadic-roundings`: □.3 holds. -/
def Models.finite_support_dyadic_roundings.necessary_modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).HoldsAx Classicism.P.NecDotThree.schemaIn

/-- `finite-support-dyadic-roundings`: McKinsey holds. -/
def Models.finite_support_dyadic_roundings.mckinsey : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).HoldsAx Classicism.P.McKinsey.schemaIn

/-- `finite-support-dyadic-roundings`: .2 holds. -/
def Models.finite_support_dyadic_roundings.modal_dot_two : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).HoldsAx Classicism.P.DotTwo.schemaIn

/-- `finite-support-dyadic-roundings`: Infinity Schema (type e) holds. -/
def Models.finite_support_dyadic_roundings.infinity_e : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- `finite-support-dyadic-roundings`: Axiom of Infinity (type t) holds. -/
def Models.finite_support_dyadic_roundings.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `finite-support-dyadic-roundings`: Infinity Schema (type t) holds. -/
def Models.finite_support_dyadic_roundings.infinity_t : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `finite-support-dyadic-roundings`: □Intensional Choice holds. -/
def Models.finite_support_dyadic_roundings.necessary_intensional_choice_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).HoldsAx Classicism.P.NecIntensionalChoice.schemaIn

/-- `finite-support-dyadic-roundings`: □Axiom of Infinity (type e) holds. -/
def Models.finite_support_dyadic_roundings.necessary_axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).HoldsAx Classicism.P.NecAxiomOfInfinityE.schemaIn

/-- `finite-support-dyadic-roundings`: □Axiom of Infinity (type t) holds. -/
def Models.finite_support_dyadic_roundings.necessary_axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).HoldsAx Classicism.P.NecAxiomOfInfinityT.schemaIn

/-- `finite-support-dyadic-roundings`: □Relational Choice holds. -/
def Models.finite_support_dyadic_roundings.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `finite-support-dyadic-roundings`: □Transversal Choice holds. -/
def Models.finite_support_dyadic_roundings.necessary_transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).HoldsAx Classicism.P.NecTransversalChoice.schemaIn

/-- `finite-support-dyadic-roundings`: No Pure Contingency holds. -/
def Models.finite_support_dyadic_roundings.no_pure_contingency_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.noContingency)

/-- `finite-support-dyadic-roundings`: Grz holds. -/
def Models.finite_support_dyadic_roundings.grz : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).HoldsAx Classicism.P.Grz.schemaIn

/-- `finite-support-dyadic-roundings`: Transversal Choice holds. -/
def Models.finite_support_dyadic_roundings.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `finite-support-dyadic-roundings`: Independence (signature Σ) fails. -/
def Models.finite_support_dyadic_roundings.independence_signature_r : Prop :=
  (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pow2))).Admitted ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pow2))).IsModel ∧ ¬ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pow2))).HoldsAx (Classicism.Meta.AxiomSet.independence _)

/-- `finite-support-dyadic-roundings`: No Contingency (signature Σ) holds. -/
def Models.finite_support_dyadic_roundings.no_contingency_signature_r : Prop :=
  (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pow2))).Admitted ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pow2))).IsModel ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pow2))).HoldsAx (Classicism.Meta.AxiomSet.noContingency _)

/-- `finite-support-dyadic-roundings-sigma-true-atom`: BF fails. -/
def Models.finite_support_dyadic_roundings_sigma_true_atom.barcan_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).HoldsAx Classicism.P.Barcan.schemaIn

/-- `finite-support-dyadic-roundings-sigma-true-atom`: Boolean Completeness fails. -/
def Models.finite_support_dyadic_roundings_sigma_true_atom.boolean_completeness_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).HoldsAx Classicism.P.BooleanCompleteness.schemaIn

/-- `finite-support-dyadic-roundings-sigma-true-atom`: Tame Rigidity holds. -/
def Models.finite_support_dyadic_roundings_sigma_true_atom.tame_rigidity_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).HoldsAx Classicism.P.TameRigidity.schemaIn

/-- `finite-support-dyadic-roundings-sigma-true-atom`: Axiom of Infinity (type e) holds. -/
def Models.finite_support_dyadic_roundings_sigma_true_atom.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `finite-support-dyadic-roundings-sigma-true-atom`: Actuality holds. -/
def Models.finite_support_dyadic_roundings_sigma_true_atom.actuality : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).HoldsAx Classicism.P.Actuality.schemaIn

/-- `finite-support-dyadic-roundings-sigma-true-atom`: Atomicity holds. -/
def Models.finite_support_dyadic_roundings_sigma_true_atom.atomicity_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).HoldsAx Classicism.P.Atomicity.schemaIn

/-- `finite-support-dyadic-roundings-sigma-true-atom`: Boolean Completeness (type t) fails. -/
def Models.finite_support_dyadic_roundings_sigma_true_atom.boolean_completeness_t : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).HoldsAx Classicism.P.BooleanCompletenessT.schemaIn

/-- `finite-support-dyadic-roundings-sigma-true-atom`: .3 holds. -/
def Models.finite_support_dyadic_roundings_sigma_true_atom.modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).HoldsAx Classicism.P.DotThree.schemaIn

/-- `finite-support-dyadic-roundings-sigma-true-atom`: □.3 holds. -/
def Models.finite_support_dyadic_roundings_sigma_true_atom.necessary_modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).HoldsAx Classicism.P.NecDotThree.schemaIn

/-- `finite-support-dyadic-roundings-sigma-true-atom`: McKinsey holds. -/
def Models.finite_support_dyadic_roundings_sigma_true_atom.mckinsey : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).HoldsAx Classicism.P.McKinsey.schemaIn

/-- `finite-support-dyadic-roundings-sigma-true-atom`: .2 holds. -/
def Models.finite_support_dyadic_roundings_sigma_true_atom.modal_dot_two : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).HoldsAx Classicism.P.DotTwo.schemaIn

/-- `finite-support-dyadic-roundings-sigma-true-atom`: Infinity Schema (type e) holds. -/
def Models.finite_support_dyadic_roundings_sigma_true_atom.infinity_e : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- `finite-support-dyadic-roundings-sigma-true-atom`: Axiom of Infinity (type t) holds. -/
def Models.finite_support_dyadic_roundings_sigma_true_atom.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `finite-support-dyadic-roundings-sigma-true-atom`: Infinity Schema (type t) holds. -/
def Models.finite_support_dyadic_roundings_sigma_true_atom.infinity_t : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `finite-support-dyadic-roundings-sigma-true-atom`: □Intensional Choice holds. -/
def Models.finite_support_dyadic_roundings_sigma_true_atom.necessary_intensional_choice_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).HoldsAx Classicism.P.NecIntensionalChoice.schemaIn

/-- `finite-support-dyadic-roundings-sigma-true-atom`: □Axiom of Infinity (type e) holds. -/
def Models.finite_support_dyadic_roundings_sigma_true_atom.necessary_axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).HoldsAx Classicism.P.NecAxiomOfInfinityE.schemaIn

/-- `finite-support-dyadic-roundings-sigma-true-atom`: □Axiom of Infinity (type t) holds. -/
def Models.finite_support_dyadic_roundings_sigma_true_atom.necessary_axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).HoldsAx Classicism.P.NecAxiomOfInfinityT.schemaIn

/-- `finite-support-dyadic-roundings-sigma-true-atom`: □Relational Choice holds. -/
def Models.finite_support_dyadic_roundings_sigma_true_atom.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `finite-support-dyadic-roundings-sigma-true-atom`: □Transversal Choice holds. -/
def Models.finite_support_dyadic_roundings_sigma_true_atom.necessary_transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).HoldsAx Classicism.P.NecTransversalChoice.schemaIn

/-- `finite-support-dyadic-roundings-sigma-true-atom`: No Pure Contingency holds. -/
def Models.finite_support_dyadic_roundings_sigma_true_atom.no_pure_contingency_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.noContingency)

/-- `finite-support-dyadic-roundings-sigma-true-atom`: Grz holds. -/
def Models.finite_support_dyadic_roundings_sigma_true_atom.grz : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).HoldsAx Classicism.P.Grz.schemaIn

/-- `finite-support-dyadic-roundings-sigma-true-atom`: Transversal Choice holds. -/
def Models.finite_support_dyadic_roundings_sigma_true_atom.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `finite-support-dyadic-roundings-sigma-independent-pair`: BF fails. -/
def Models.finite_support_dyadic_roundings_sigma_independent_pair.barcan_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).HoldsAx Classicism.P.Barcan.schemaIn

/-- `finite-support-dyadic-roundings-sigma-independent-pair`: Boolean Completeness fails. -/
def Models.finite_support_dyadic_roundings_sigma_independent_pair.boolean_completeness_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).HoldsAx Classicism.P.BooleanCompleteness.schemaIn

/-- `finite-support-dyadic-roundings-sigma-independent-pair`: Tame Rigidity holds. -/
def Models.finite_support_dyadic_roundings_sigma_independent_pair.tame_rigidity_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).HoldsAx Classicism.P.TameRigidity.schemaIn

/-- `finite-support-dyadic-roundings-sigma-independent-pair`: Axiom of Infinity (type e) holds. -/
def Models.finite_support_dyadic_roundings_sigma_independent_pair.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `finite-support-dyadic-roundings-sigma-independent-pair`: Actuality holds. -/
def Models.finite_support_dyadic_roundings_sigma_independent_pair.actuality : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).HoldsAx Classicism.P.Actuality.schemaIn

/-- `finite-support-dyadic-roundings-sigma-independent-pair`: Atomicity holds. -/
def Models.finite_support_dyadic_roundings_sigma_independent_pair.atomicity_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).HoldsAx Classicism.P.Atomicity.schemaIn

/-- `finite-support-dyadic-roundings-sigma-independent-pair`: Boolean Completeness (type t) fails. -/
def Models.finite_support_dyadic_roundings_sigma_independent_pair.boolean_completeness_t : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).HoldsAx Classicism.P.BooleanCompletenessT.schemaIn

/-- `finite-support-dyadic-roundings-sigma-independent-pair`: .3 holds. -/
def Models.finite_support_dyadic_roundings_sigma_independent_pair.modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).HoldsAx Classicism.P.DotThree.schemaIn

/-- `finite-support-dyadic-roundings-sigma-independent-pair`: □.3 holds. -/
def Models.finite_support_dyadic_roundings_sigma_independent_pair.necessary_modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).HoldsAx Classicism.P.NecDotThree.schemaIn

/-- `finite-support-dyadic-roundings-sigma-independent-pair`: McKinsey holds. -/
def Models.finite_support_dyadic_roundings_sigma_independent_pair.mckinsey : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).HoldsAx Classicism.P.McKinsey.schemaIn

/-- `finite-support-dyadic-roundings-sigma-independent-pair`: .2 holds. -/
def Models.finite_support_dyadic_roundings_sigma_independent_pair.modal_dot_two : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).HoldsAx Classicism.P.DotTwo.schemaIn

/-- `finite-support-dyadic-roundings-sigma-independent-pair`: Infinity Schema (type e) holds. -/
def Models.finite_support_dyadic_roundings_sigma_independent_pair.infinity_e : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- `finite-support-dyadic-roundings-sigma-independent-pair`: Axiom of Infinity (type t) holds. -/
def Models.finite_support_dyadic_roundings_sigma_independent_pair.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `finite-support-dyadic-roundings-sigma-independent-pair`: Infinity Schema (type t) holds. -/
def Models.finite_support_dyadic_roundings_sigma_independent_pair.infinity_t : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `finite-support-dyadic-roundings-sigma-independent-pair`: □Intensional Choice holds. -/
def Models.finite_support_dyadic_roundings_sigma_independent_pair.necessary_intensional_choice_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).HoldsAx Classicism.P.NecIntensionalChoice.schemaIn

/-- `finite-support-dyadic-roundings-sigma-independent-pair`: □Axiom of Infinity (type e) holds. -/
def Models.finite_support_dyadic_roundings_sigma_independent_pair.necessary_axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).HoldsAx Classicism.P.NecAxiomOfInfinityE.schemaIn

/-- `finite-support-dyadic-roundings-sigma-independent-pair`: □Axiom of Infinity (type t) holds. -/
def Models.finite_support_dyadic_roundings_sigma_independent_pair.necessary_axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).HoldsAx Classicism.P.NecAxiomOfInfinityT.schemaIn

/-- `finite-support-dyadic-roundings-sigma-independent-pair`: □Relational Choice holds. -/
def Models.finite_support_dyadic_roundings_sigma_independent_pair.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `finite-support-dyadic-roundings-sigma-independent-pair`: □Transversal Choice holds. -/
def Models.finite_support_dyadic_roundings_sigma_independent_pair.necessary_transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).HoldsAx Classicism.P.NecTransversalChoice.schemaIn

/-- `finite-support-dyadic-roundings-sigma-independent-pair`: No Pure Contingency holds. -/
def Models.finite_support_dyadic_roundings_sigma_independent_pair.no_pure_contingency_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.noContingency)

/-- `finite-support-dyadic-roundings-sigma-independent-pair`: Grz holds. -/
def Models.finite_support_dyadic_roundings_sigma_independent_pair.grz : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).HoldsAx Classicism.P.Grz.schemaIn

/-- `finite-support-dyadic-roundings-sigma-independent-pair`: Transversal Choice holds. -/
def Models.finite_support_dyadic_roundings_sigma_independent_pair.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `finite-support-truncated-shifts`: Tame Rigidity holds. -/
def Models.finite_support_truncated_shifts.tame_rigidity_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)).HoldsAx Classicism.P.TameRigidity.schemaIn

/-- `finite-support-truncated-shifts`: Axiom of Infinity (type e) holds. -/
def Models.finite_support_truncated_shifts.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `finite-support-truncated-shifts`: Actuality holds. -/
def Models.finite_support_truncated_shifts.actuality : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)).HoldsAx Classicism.P.Actuality.schemaIn

/-- `finite-support-truncated-shifts`: Atomicity holds. -/
def Models.finite_support_truncated_shifts.atomicity_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)).HoldsAx Classicism.P.Atomicity.schemaIn

/-- `finite-support-truncated-shifts`: Boolean Completeness (type t) fails. -/
def Models.finite_support_truncated_shifts.boolean_completeness_t : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)).HoldsAx Classicism.P.BooleanCompletenessT.schemaIn

/-- `finite-support-truncated-shifts`: BF holds. -/
def Models.finite_support_truncated_shifts.barcan_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)).HoldsAx Classicism.P.Barcan.schemaIn

/-- `finite-support-truncated-shifts`: .3 holds. -/
def Models.finite_support_truncated_shifts.modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)).HoldsAx Classicism.P.DotThree.schemaIn

/-- `finite-support-truncated-shifts`: □.3 holds. -/
def Models.finite_support_truncated_shifts.necessary_modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)).HoldsAx Classicism.P.NecDotThree.schemaIn

/-- `finite-support-truncated-shifts`: McKinsey holds. -/
def Models.finite_support_truncated_shifts.mckinsey : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)).HoldsAx Classicism.P.McKinsey.schemaIn

/-- `finite-support-truncated-shifts`: .2 holds. -/
def Models.finite_support_truncated_shifts.modal_dot_two : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)).HoldsAx Classicism.P.DotTwo.schemaIn

/-- `finite-support-truncated-shifts`: Infinity Schema (type e) holds. -/
def Models.finite_support_truncated_shifts.infinity_e : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- `finite-support-truncated-shifts`: Axiom of Infinity (type t) holds. -/
def Models.finite_support_truncated_shifts.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `finite-support-truncated-shifts`: Infinity Schema (type t) holds. -/
def Models.finite_support_truncated_shifts.infinity_t : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `finite-support-truncated-shifts`: □Intensional Choice holds. -/
def Models.finite_support_truncated_shifts.necessary_intensional_choice_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)).HoldsAx Classicism.P.NecIntensionalChoice.schemaIn

/-- `finite-support-truncated-shifts`: □Axiom of Infinity (type e) holds. -/
def Models.finite_support_truncated_shifts.necessary_axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)).HoldsAx Classicism.P.NecAxiomOfInfinityE.schemaIn

/-- `finite-support-truncated-shifts`: □Axiom of Infinity (type t) holds. -/
def Models.finite_support_truncated_shifts.necessary_axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)).HoldsAx Classicism.P.NecAxiomOfInfinityT.schemaIn

/-- `finite-support-truncated-shifts`: □Relational Choice holds. -/
def Models.finite_support_truncated_shifts.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `finite-support-truncated-shifts`: □Transversal Choice holds. -/
def Models.finite_support_truncated_shifts.necessary_transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)).HoldsAx Classicism.P.NecTransversalChoice.schemaIn

/-- `finite-support-truncated-shifts`: No Pure Contingency holds. -/
def Models.finite_support_truncated_shifts.no_pure_contingency_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.noContingency)

/-- `finite-support-truncated-shifts`: Grz holds. -/
def Models.finite_support_truncated_shifts.grz : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)).HoldsAx Classicism.P.Grz.schemaIn

/-- `finite-support-truncated-shifts`: Transversal Choice holds. -/
def Models.finite_support_truncated_shifts.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `finite-support-truncated-shifts`: Independence (signature Σ) fails. -/
def Models.finite_support_truncated_shifts.independence_signature_r : Prop :=
  (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.shifts))).Admitted ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.shifts))).IsModel ∧ ¬ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.shifts))).HoldsAx (Classicism.Meta.AxiomSet.independence _)

/-- `finite-support-truncated-shifts`: No Contingency (signature Σ) holds. -/
def Models.finite_support_truncated_shifts.no_contingency_signature_r : Prop :=
  (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.shifts))).Admitted ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.shifts))).IsModel ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.shifts))).HoldsAx (Classicism.Meta.AxiomSet.noContingency _)

/-- `finite-support-truncated-shifts-sigma-true-atom`: Boolean Completeness fails. -/
def Models.finite_support_truncated_shifts_sigma_true_atom.boolean_completeness_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)).HoldsAx Classicism.P.BooleanCompleteness.schemaIn

/-- `finite-support-truncated-shifts-sigma-true-atom`: Tame Rigidity holds. -/
def Models.finite_support_truncated_shifts_sigma_true_atom.tame_rigidity_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)).HoldsAx Classicism.P.TameRigidity.schemaIn

/-- `finite-support-truncated-shifts-sigma-true-atom`: Axiom of Infinity (type e) holds. -/
def Models.finite_support_truncated_shifts_sigma_true_atom.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `finite-support-truncated-shifts-sigma-true-atom`: Actuality holds. -/
def Models.finite_support_truncated_shifts_sigma_true_atom.actuality : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)).HoldsAx Classicism.P.Actuality.schemaIn

/-- `finite-support-truncated-shifts-sigma-true-atom`: Atomicity holds. -/
def Models.finite_support_truncated_shifts_sigma_true_atom.atomicity_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)).HoldsAx Classicism.P.Atomicity.schemaIn

/-- `finite-support-truncated-shifts-sigma-true-atom`: Boolean Completeness (type t) fails. -/
def Models.finite_support_truncated_shifts_sigma_true_atom.boolean_completeness_t : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)).HoldsAx Classicism.P.BooleanCompletenessT.schemaIn

/-- `finite-support-truncated-shifts-sigma-true-atom`: BF holds. -/
def Models.finite_support_truncated_shifts_sigma_true_atom.barcan_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)).HoldsAx Classicism.P.Barcan.schemaIn

/-- `finite-support-truncated-shifts-sigma-true-atom`: .3 holds. -/
def Models.finite_support_truncated_shifts_sigma_true_atom.modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)).HoldsAx Classicism.P.DotThree.schemaIn

/-- `finite-support-truncated-shifts-sigma-true-atom`: □.3 holds. -/
def Models.finite_support_truncated_shifts_sigma_true_atom.necessary_modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)).HoldsAx Classicism.P.NecDotThree.schemaIn

/-- `finite-support-truncated-shifts-sigma-true-atom`: McKinsey holds. -/
def Models.finite_support_truncated_shifts_sigma_true_atom.mckinsey : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)).HoldsAx Classicism.P.McKinsey.schemaIn

/-- `finite-support-truncated-shifts-sigma-true-atom`: .2 holds. -/
def Models.finite_support_truncated_shifts_sigma_true_atom.modal_dot_two : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)).HoldsAx Classicism.P.DotTwo.schemaIn

/-- `finite-support-truncated-shifts-sigma-true-atom`: Infinity Schema (type e) holds. -/
def Models.finite_support_truncated_shifts_sigma_true_atom.infinity_e : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- `finite-support-truncated-shifts-sigma-true-atom`: Axiom of Infinity (type t) holds. -/
def Models.finite_support_truncated_shifts_sigma_true_atom.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `finite-support-truncated-shifts-sigma-true-atom`: Infinity Schema (type t) holds. -/
def Models.finite_support_truncated_shifts_sigma_true_atom.infinity_t : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `finite-support-truncated-shifts-sigma-true-atom`: □Intensional Choice holds. -/
def Models.finite_support_truncated_shifts_sigma_true_atom.necessary_intensional_choice_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)).HoldsAx Classicism.P.NecIntensionalChoice.schemaIn

/-- `finite-support-truncated-shifts-sigma-true-atom`: □Axiom of Infinity (type e) holds. -/
def Models.finite_support_truncated_shifts_sigma_true_atom.necessary_axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)).HoldsAx Classicism.P.NecAxiomOfInfinityE.schemaIn

/-- `finite-support-truncated-shifts-sigma-true-atom`: □Axiom of Infinity (type t) holds. -/
def Models.finite_support_truncated_shifts_sigma_true_atom.necessary_axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)).HoldsAx Classicism.P.NecAxiomOfInfinityT.schemaIn

/-- `finite-support-truncated-shifts-sigma-true-atom`: □Relational Choice holds. -/
def Models.finite_support_truncated_shifts_sigma_true_atom.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `finite-support-truncated-shifts-sigma-true-atom`: □Transversal Choice holds. -/
def Models.finite_support_truncated_shifts_sigma_true_atom.necessary_transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)).HoldsAx Classicism.P.NecTransversalChoice.schemaIn

/-- `finite-support-truncated-shifts-sigma-true-atom`: No Pure Contingency holds. -/
def Models.finite_support_truncated_shifts_sigma_true_atom.no_pure_contingency_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.noContingency)

/-- `finite-support-truncated-shifts-sigma-true-atom`: Grz holds. -/
def Models.finite_support_truncated_shifts_sigma_true_atom.grz : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)).HoldsAx Classicism.P.Grz.schemaIn

/-- `finite-support-truncated-shifts-sigma-true-atom`: Transversal Choice holds. -/
def Models.finite_support_truncated_shifts_sigma_true_atom.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `finite-support-pair-injections-or-collapses`: Axiom of Infinity (type e) holds. -/
def Models.finite_support_pair_injections_or_collapses.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `finite-support-pair-injections-or-collapses`: Boolean Completeness (type t) fails. -/
def Models.finite_support_pair_injections_or_collapses.boolean_completeness_t : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)).HoldsAx Classicism.P.BooleanCompletenessT.schemaIn

/-- `finite-support-pair-injections-or-collapses`: .3 fails. -/
def Models.finite_support_pair_injections_or_collapses.modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)).HoldsAx Classicism.P.DotThree.schemaIn

/-- `finite-support-pair-injections-or-collapses`: □.3 fails. -/
def Models.finite_support_pair_injections_or_collapses.necessary_modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)).HoldsAx Classicism.P.NecDotThree.schemaIn

/-- `finite-support-pair-injections-or-collapses`: .2 holds. -/
def Models.finite_support_pair_injections_or_collapses.modal_dot_two : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)).HoldsAx Classicism.P.DotTwo.schemaIn

/-- `finite-support-pair-injections-or-collapses`: Infinity Schema (type e) holds. -/
def Models.finite_support_pair_injections_or_collapses.infinity_e : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- `finite-support-pair-injections-or-collapses`: Axiom of Infinity (type t) holds. -/
def Models.finite_support_pair_injections_or_collapses.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `finite-support-pair-injections-or-collapses`: Infinity Schema (type t) holds. -/
def Models.finite_support_pair_injections_or_collapses.infinity_t : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `finite-support-pair-injections-or-collapses`: □Intensional Choice holds. -/
def Models.finite_support_pair_injections_or_collapses.necessary_intensional_choice_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)).HoldsAx Classicism.P.NecIntensionalChoice.schemaIn

/-- `finite-support-pair-injections-or-collapses`: □Axiom of Infinity (type e) holds. -/
def Models.finite_support_pair_injections_or_collapses.necessary_axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)).HoldsAx Classicism.P.NecAxiomOfInfinityE.schemaIn

/-- `finite-support-pair-injections-or-collapses`: □Axiom of Infinity (type t) holds. -/
def Models.finite_support_pair_injections_or_collapses.necessary_axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)).HoldsAx Classicism.P.NecAxiomOfInfinityT.schemaIn

/-- `finite-support-pair-injections-or-collapses`: □Relational Choice holds. -/
def Models.finite_support_pair_injections_or_collapses.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `finite-support-pair-injections-or-collapses`: □Transversal Choice holds. -/
def Models.finite_support_pair_injections_or_collapses.necessary_transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)).HoldsAx Classicism.P.NecTransversalChoice.schemaIn

/-- `finite-support-pair-injections-or-collapses`: No Pure Contingency holds. -/
def Models.finite_support_pair_injections_or_collapses.no_pure_contingency_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.noContingency)

/-- `finite-support-pair-injections-or-collapses`: McKinsey fails. -/
def Models.finite_support_pair_injections_or_collapses.mckinsey : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)).HoldsAx Classicism.P.McKinsey.schemaIn

/-- `finite-support-pair-injections-or-collapses`: Transversal Choice holds. -/
def Models.finite_support_pair_injections_or_collapses.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `finite-support-pair-injections-or-collapses`: Independence (signature Σ) fails. -/
def Models.finite_support_pair_injections_or_collapses.independence_signature_r : Prop :=
  (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pairInjCol))).Admitted ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pairInjCol))).IsModel ∧ ¬ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pairInjCol))).HoldsAx (Classicism.Meta.AxiomSet.independence _)

/-- `finite-support-pair-injections-or-collapses`: No Contingency (signature Σ) holds. -/
def Models.finite_support_pair_injections_or_collapses.no_contingency_signature_r : Prop :=
  (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pairInjCol))).Admitted ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pairInjCol))).IsModel ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pairInjCol))).HoldsAx (Classicism.Meta.AxiomSet.noContingency _)

/-- `finite-support-pair-injections-or-collapses-sigma-independent-pair`: Vicinity holds. -/
def Models.finite_support_pair_injections_or_collapses_sigma_independent_pair.vicinity : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)).HoldsAx Classicism.P.Vicinity.schemaIn

/-- `finite-support-pair-injections-or-collapses-sigma-independent-pair`: BF holds. -/
def Models.finite_support_pair_injections_or_collapses_sigma_independent_pair.barcan_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)).HoldsAx Classicism.P.Barcan.schemaIn

/-- `finite-support-pair-injections-or-collapses-sigma-independent-pair`: Atomlessness holds. -/
def Models.finite_support_pair_injections_or_collapses_sigma_independent_pair.atomlessness : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)).HoldsAx Classicism.P.Atomlessness.schemaIn

/-- `finite-support-pair-injections-or-collapses-sigma-independent-pair`: Rigid Power fails. -/
def Models.finite_support_pair_injections_or_collapses_sigma_independent_pair.rigid_power_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)).HoldsAx Classicism.P.RigidPower.schemaIn

/-- `finite-support-pair-injections-or-collapses-sigma-independent-pair`: Axiom of Infinity (type e) holds. -/
def Models.finite_support_pair_injections_or_collapses_sigma_independent_pair.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `finite-support-pair-injections-or-collapses-sigma-independent-pair`: Boolean Completeness (type t) fails. -/
def Models.finite_support_pair_injections_or_collapses_sigma_independent_pair.boolean_completeness_t : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)).HoldsAx Classicism.P.BooleanCompletenessT.schemaIn

/-- `finite-support-pair-injections-or-collapses-sigma-independent-pair`: .3 fails. -/
def Models.finite_support_pair_injections_or_collapses_sigma_independent_pair.modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)).HoldsAx Classicism.P.DotThree.schemaIn

/-- `finite-support-pair-injections-or-collapses-sigma-independent-pair`: □.3 fails. -/
def Models.finite_support_pair_injections_or_collapses_sigma_independent_pair.necessary_modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)).HoldsAx Classicism.P.NecDotThree.schemaIn

/-- `finite-support-pair-injections-or-collapses-sigma-independent-pair`: .2 holds. -/
def Models.finite_support_pair_injections_or_collapses_sigma_independent_pair.modal_dot_two : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)).HoldsAx Classicism.P.DotTwo.schemaIn

/-- `finite-support-pair-injections-or-collapses-sigma-independent-pair`: Infinity Schema (type e) holds. -/
def Models.finite_support_pair_injections_or_collapses_sigma_independent_pair.infinity_e : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- `finite-support-pair-injections-or-collapses-sigma-independent-pair`: Axiom of Infinity (type t) holds. -/
def Models.finite_support_pair_injections_or_collapses_sigma_independent_pair.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `finite-support-pair-injections-or-collapses-sigma-independent-pair`: Infinity Schema (type t) holds. -/
def Models.finite_support_pair_injections_or_collapses_sigma_independent_pair.infinity_t : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `finite-support-pair-injections-or-collapses-sigma-independent-pair`: □Intensional Choice holds. -/
def Models.finite_support_pair_injections_or_collapses_sigma_independent_pair.necessary_intensional_choice_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)).HoldsAx Classicism.P.NecIntensionalChoice.schemaIn

/-- `finite-support-pair-injections-or-collapses-sigma-independent-pair`: □Axiom of Infinity (type e) holds. -/
def Models.finite_support_pair_injections_or_collapses_sigma_independent_pair.necessary_axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)).HoldsAx Classicism.P.NecAxiomOfInfinityE.schemaIn

/-- `finite-support-pair-injections-or-collapses-sigma-independent-pair`: □Axiom of Infinity (type t) holds. -/
def Models.finite_support_pair_injections_or_collapses_sigma_independent_pair.necessary_axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)).HoldsAx Classicism.P.NecAxiomOfInfinityT.schemaIn

/-- `finite-support-pair-injections-or-collapses-sigma-independent-pair`: □Relational Choice holds. -/
def Models.finite_support_pair_injections_or_collapses_sigma_independent_pair.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `finite-support-pair-injections-or-collapses-sigma-independent-pair`: □Transversal Choice holds. -/
def Models.finite_support_pair_injections_or_collapses_sigma_independent_pair.necessary_transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)).HoldsAx Classicism.P.NecTransversalChoice.schemaIn

/-- `finite-support-pair-injections-or-collapses-sigma-independent-pair`: No Pure Contingency holds. -/
def Models.finite_support_pair_injections_or_collapses_sigma_independent_pair.no_pure_contingency_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.noContingency)

/-- `finite-support-pair-injections-or-collapses-sigma-independent-pair`: McKinsey fails. -/
def Models.finite_support_pair_injections_or_collapses_sigma_independent_pair.mckinsey : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)).IsModel ∧ ¬ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)).HoldsAx Classicism.P.McKinsey.schemaIn

/-- `finite-support-pair-injections-or-collapses-sigma-independent-pair`: Transversal Choice holds. -/
def Models.finite_support_pair_injections_or_collapses_sigma_independent_pair.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)).IsModel ∧ (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `coalesced-maximalist-root`: Intensional Choice fails. -/
def Models.coalesced_maximalist_root.intensional_choice_r : Prop :=
  (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.maximalistRoot)).IsModel ∧ ¬ (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.maximalistRoot)).HoldsAx Classicism.P.IntensionalChoice.schemaIn

/-- `coalesced-maximalist-root`: Relational Choice holds. -/
def Models.coalesced_maximalist_root.relational_choice_r : Prop :=
  (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.maximalistRoot)).IsModel ∧ (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.maximalistRoot)).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `coalesced-maximalist-root`: Actuality holds. -/
def Models.coalesced_maximalist_root.actuality : Prop :=
  (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.maximalistRoot)).IsModel ∧ (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.maximalistRoot)).HoldsAx Classicism.P.Actuality.schemaIn

/-- `coalesced-maximalist-root`: BF (type t) fails. -/
def Models.coalesced_maximalist_root.barcan_t : Prop :=
  (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.maximalistRoot)).IsModel ∧ ¬ (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.maximalistRoot)).HoldsAx Classicism.P.BarcanT.schemaIn

/-- `coalesced-maximalist-root`: Atomicity (type t) fails. -/
def Models.coalesced_maximalist_root.atomicity_t : Prop :=
  (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.maximalistRoot)).IsModel ∧ ¬ (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.maximalistRoot)).HoldsAx Classicism.P.AtomicityT.schemaIn

/-- `coalesced-maximalist-root`: Boolean Completeness (type t) fails. -/
def Models.coalesced_maximalist_root.boolean_completeness_t : Prop :=
  (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.maximalistRoot)).IsModel ∧ ¬ (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.maximalistRoot)).HoldsAx Classicism.P.BooleanCompletenessT.schemaIn

/-- `coalesced-maximalist-root`: Arithmetic Necessitism holds. -/
def Models.coalesced_maximalist_root.arithmetic_necessitism : Prop :=
  (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.maximalistRoot)).IsModel ∧ (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.maximalistRoot)).HoldsAx Classicism.P.ArithmeticNecessitism.schemaIn

/-- `coalesced-maximalist-root`: □Axiom of Infinity (type e) fails. -/
def Models.coalesced_maximalist_root.necessary_axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.maximalistRoot)).IsModel ∧ ¬ (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.maximalistRoot)).HoldsAx Classicism.P.NecAxiomOfInfinityE.schemaIn

/-- `coalesced-maximalist-root`: □Axiom of Infinity (type t) fails. -/
def Models.coalesced_maximalist_root.necessary_axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.maximalistRoot)).IsModel ∧ ¬ (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.maximalistRoot)).HoldsAx Classicism.P.NecAxiomOfInfinityT.schemaIn

/-- `coalesced-maximalist-root`: Self-Atomicity (type t) fails. -/
def Models.coalesced_maximalist_root.self_atomicity_t : Prop :=
  (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.maximalistRoot)).IsModel ∧ ¬ (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.maximalistRoot)).HoldsAx Classicism.P.SelfAtomicityT.schemaIn

/-- `coalesced-maximalist-root`: Atoms are self-atoms (type t) fails. -/
def Models.coalesced_maximalist_root.atoms_are_self_atoms_t : Prop :=
  (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.maximalistRoot)).IsModel ∧ ¬ (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.maximalistRoot)).HoldsAx Classicism.P.AtomsAreSelfAtomsT.schemaIn

/-- `coalesced-maximalist-root`: Truths are ND-necessary holds. -/
def Models.coalesced_maximalist_root.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.maximalistRoot)).IsModel ∧ (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.maximalistRoot)).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `coalesced-single-individual-root`: Intensional Choice fails. -/
def Models.coalesced_single_individual_root.intensional_choice_r : Prop :=
  (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.singleIndividualData)).IsModel ∧ ¬ (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.singleIndividualData)).HoldsAx Classicism.P.IntensionalChoice.schemaIn

/-- `coalesced-single-individual-root`: Relational Choice holds. -/
def Models.coalesced_single_individual_root.relational_choice_r : Prop :=
  (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.singleIndividualData)).IsModel ∧ (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.singleIndividualData)).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `coalesced-single-individual-root`: Actuality holds. -/
def Models.coalesced_single_individual_root.actuality : Prop :=
  (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.singleIndividualData)).IsModel ∧ (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.singleIndividualData)).HoldsAx Classicism.P.Actuality.schemaIn

/-- `coalesced-single-individual-root`: BF (type t) fails. -/
def Models.coalesced_single_individual_root.barcan_t : Prop :=
  (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.singleIndividualData)).IsModel ∧ ¬ (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.singleIndividualData)).HoldsAx Classicism.P.BarcanT.schemaIn

/-- `coalesced-single-individual-root`: Atomicity (type t) fails. -/
def Models.coalesced_single_individual_root.atomicity_t : Prop :=
  (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.singleIndividualData)).IsModel ∧ ¬ (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.singleIndividualData)).HoldsAx Classicism.P.AtomicityT.schemaIn

/-- `coalesced-single-individual-root`: Boolean Completeness (type t) fails. -/
def Models.coalesced_single_individual_root.boolean_completeness_t : Prop :=
  (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.singleIndividualData)).IsModel ∧ ¬ (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.singleIndividualData)).HoldsAx Classicism.P.BooleanCompletenessT.schemaIn

/-- `coalesced-single-individual-root`: Arithmetic Necessitism holds. -/
def Models.coalesced_single_individual_root.arithmetic_necessitism : Prop :=
  (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.singleIndividualData)).IsModel ∧ (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.singleIndividualData)).HoldsAx Classicism.P.ArithmeticNecessitism.schemaIn

/-- `coalesced-single-individual-root`: □Axiom of Infinity (type e) fails. -/
def Models.coalesced_single_individual_root.necessary_axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.singleIndividualData)).IsModel ∧ ¬ (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.singleIndividualData)).HoldsAx Classicism.P.NecAxiomOfInfinityE.schemaIn

/-- `coalesced-single-individual-root`: □Axiom of Infinity (type t) fails. -/
def Models.coalesced_single_individual_root.necessary_axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.singleIndividualData)).IsModel ∧ ¬ (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.singleIndividualData)).HoldsAx Classicism.P.NecAxiomOfInfinityT.schemaIn

/-- `coalesced-single-individual-root`: Self-Atomicity (type t) fails. -/
def Models.coalesced_single_individual_root.self_atomicity_t : Prop :=
  (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.singleIndividualData)).IsModel ∧ ¬ (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.singleIndividualData)).HoldsAx Classicism.P.SelfAtomicityT.schemaIn

/-- `coalesced-single-individual-root`: Atoms are self-atoms (type t) fails. -/
def Models.coalesced_single_individual_root.atoms_are_self_atoms_t : Prop :=
  (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.singleIndividualData)).IsModel ∧ ¬ (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.singleIndividualData)).HoldsAx Classicism.P.AtomsAreSelfAtomsT.schemaIn

/-- `coalesced-single-individual-root`: Truths are ND-necessary holds. -/
def Models.coalesced_single_individual_root.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.singleIndividualData)).IsModel ∧ (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.singleIndividualData)).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `coalesced-constant-indexed-root`: Intensional Choice fails. -/
def Models.coalesced_constant_indexed_root.intensional_choice_r : Prop :=
  (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.constantIndexedData)).IsModel ∧ ¬ (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.constantIndexedData)).HoldsAx Classicism.P.IntensionalChoice.schemaIn

/-- `coalesced-constant-indexed-root`: Relational Choice holds. -/
def Models.coalesced_constant_indexed_root.relational_choice_r : Prop :=
  (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.constantIndexedData)).IsModel ∧ (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.constantIndexedData)).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `coalesced-constant-indexed-root`: Actuality holds. -/
def Models.coalesced_constant_indexed_root.actuality : Prop :=
  (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.constantIndexedData)).IsModel ∧ (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.constantIndexedData)).HoldsAx Classicism.P.Actuality.schemaIn

/-- `coalesced-constant-indexed-root`: BF (type t) fails. -/
def Models.coalesced_constant_indexed_root.barcan_t : Prop :=
  (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.constantIndexedData)).IsModel ∧ ¬ (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.constantIndexedData)).HoldsAx Classicism.P.BarcanT.schemaIn

/-- `coalesced-constant-indexed-root`: Atomicity (type t) fails. -/
def Models.coalesced_constant_indexed_root.atomicity_t : Prop :=
  (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.constantIndexedData)).IsModel ∧ ¬ (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.constantIndexedData)).HoldsAx Classicism.P.AtomicityT.schemaIn

/-- `coalesced-constant-indexed-root`: Boolean Completeness (type t) fails. -/
def Models.coalesced_constant_indexed_root.boolean_completeness_t : Prop :=
  (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.constantIndexedData)).IsModel ∧ ¬ (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.constantIndexedData)).HoldsAx Classicism.P.BooleanCompletenessT.schemaIn

/-- `coalesced-constant-indexed-root`: Arithmetic Necessitism holds. -/
def Models.coalesced_constant_indexed_root.arithmetic_necessitism : Prop :=
  (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.constantIndexedData)).IsModel ∧ (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.constantIndexedData)).HoldsAx Classicism.P.ArithmeticNecessitism.schemaIn

/-- `coalesced-constant-indexed-root`: □Axiom of Infinity (type e) fails. -/
def Models.coalesced_constant_indexed_root.necessary_axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.constantIndexedData)).IsModel ∧ ¬ (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.constantIndexedData)).HoldsAx Classicism.P.NecAxiomOfInfinityE.schemaIn

/-- `coalesced-constant-indexed-root`: □Axiom of Infinity (type t) fails. -/
def Models.coalesced_constant_indexed_root.necessary_axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.constantIndexedData)).IsModel ∧ ¬ (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.constantIndexedData)).HoldsAx Classicism.P.NecAxiomOfInfinityT.schemaIn

/-- `coalesced-constant-indexed-root`: Self-Atomicity (type t) fails. -/
def Models.coalesced_constant_indexed_root.self_atomicity_t : Prop :=
  (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.constantIndexedData)).IsModel ∧ ¬ (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.constantIndexedData)).HoldsAx Classicism.P.SelfAtomicityT.schemaIn

/-- `coalesced-constant-indexed-root`: Atoms are self-atoms (type t) fails. -/
def Models.coalesced_constant_indexed_root.atoms_are_self_atoms_t : Prop :=
  (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.constantIndexedData)).IsModel ∧ ¬ (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.constantIndexedData)).HoldsAx Classicism.P.AtomsAreSelfAtomsT.schemaIn

/-- `coalesced-constant-indexed-root`: Truths are ND-necessary holds. -/
def Models.coalesced_constant_indexed_root.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.constantIndexedData)).IsModel ∧ (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.constantIndexedData)).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `coalesced-all-finite-individual-domains`: Relational Choice holds. -/
def Models.coalesced_all_finite_individual_domains.relational_choice_r : Prop :=
  (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.SumData.ofAppendixE Classicism.Meta.Coalesced.AllFinite.comp Classicism.Meta.Coalesced.AllFinite.comp_isModel)).IsModel ∧ (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.SumData.ofAppendixE Classicism.Meta.Coalesced.AllFinite.comp Classicism.Meta.Coalesced.AllFinite.comp_isModel)).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `coalesced-all-finite-individual-domains`: Actuality holds. -/
def Models.coalesced_all_finite_individual_domains.actuality : Prop :=
  (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.SumData.ofAppendixE Classicism.Meta.Coalesced.AllFinite.comp Classicism.Meta.Coalesced.AllFinite.comp_isModel)).IsModel ∧ (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.SumData.ofAppendixE Classicism.Meta.Coalesced.AllFinite.comp Classicism.Meta.Coalesced.AllFinite.comp_isModel)).HoldsAx Classicism.P.Actuality.schemaIn

/-- `coalesced-all-finite-individual-domains`: B for pure sentences fails. -/
def Models.coalesced_all_finite_individual_domains.pure_b_r : Prop :=
  (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.SumData.ofAppendixE Classicism.Meta.Coalesced.AllFinite.comp Classicism.Meta.Coalesced.AllFinite.comp_isModel)).IsModel ∧ ¬ (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.SumData.ofAppendixE Classicism.Meta.Coalesced.AllFinite.comp Classicism.Meta.Coalesced.AllFinite.comp_isModel)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.signatureB)

/-- `coalesced-all-finite-individual-domains`: □Atomicity holds. -/
def Models.coalesced_all_finite_individual_domains.necessary_atomicity_r : Prop :=
  (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.SumData.ofAppendixE Classicism.Meta.Coalesced.AllFinite.comp Classicism.Meta.Coalesced.AllFinite.comp_isModel)).IsModel ∧ (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.SumData.ofAppendixE Classicism.Meta.Coalesced.AllFinite.comp Classicism.Meta.Coalesced.AllFinite.comp_isModel)).HoldsAx Classicism.P.NecAtomicity.schemaIn

/-- `coalesced-all-finite-individual-domains`: □BF holds. -/
def Models.coalesced_all_finite_individual_domains.necessary_barcan_r : Prop :=
  (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.SumData.ofAppendixE Classicism.Meta.Coalesced.AllFinite.comp Classicism.Meta.Coalesced.AllFinite.comp_isModel)).IsModel ∧ (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.SumData.ofAppendixE Classicism.Meta.Coalesced.AllFinite.comp Classicism.Meta.Coalesced.AllFinite.comp_isModel)).HoldsAx Classicism.P.NecBarcan.schemaIn

/-- `coalesced-all-finite-individual-domains`: □Rigid Comprehension holds. -/
def Models.coalesced_all_finite_individual_domains.necessary_rigid_comprehension_r : Prop :=
  (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.SumData.ofAppendixE Classicism.Meta.Coalesced.AllFinite.comp Classicism.Meta.Coalesced.AllFinite.comp_isModel)).IsModel ∧ (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.SumData.ofAppendixE Classicism.Meta.Coalesced.AllFinite.comp Classicism.Meta.Coalesced.AllFinite.comp_isModel)).HoldsAx Classicism.P.NecRigidComprehension.schemaIn

/-- `coalesced-all-finite-individual-domains`: Axiom of Infinity (type e) holds. -/
def Models.coalesced_all_finite_individual_domains.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.SumData.ofAppendixE Classicism.Meta.Coalesced.AllFinite.comp Classicism.Meta.Coalesced.AllFinite.comp_isModel)).IsModel ∧ (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.SumData.ofAppendixE Classicism.Meta.Coalesced.AllFinite.comp Classicism.Meta.Coalesced.AllFinite.comp_isModel)).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `coalesced-all-finite-individual-domains`: Infinity Schema (type e) holds. -/
def Models.coalesced_all_finite_individual_domains.infinity_e : Prop :=
  (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.SumData.ofAppendixE Classicism.Meta.Coalesced.AllFinite.comp Classicism.Meta.Coalesced.AllFinite.comp_isModel)).IsModel ∧ (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.SumData.ofAppendixE Classicism.Meta.Coalesced.AllFinite.comp Classicism.Meta.Coalesced.AllFinite.comp_isModel)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- `coalesced-all-finite-individual-domains`: Axiom of Infinity (type t) holds. -/
def Models.coalesced_all_finite_individual_domains.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.SumData.ofAppendixE Classicism.Meta.Coalesced.AllFinite.comp Classicism.Meta.Coalesced.AllFinite.comp_isModel)).IsModel ∧ (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.SumData.ofAppendixE Classicism.Meta.Coalesced.AllFinite.comp Classicism.Meta.Coalesced.AllFinite.comp_isModel)).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `coalesced-all-finite-individual-domains`: Infinity Schema (type t) holds. -/
def Models.coalesced_all_finite_individual_domains.infinity_t : Prop :=
  (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.SumData.ofAppendixE Classicism.Meta.Coalesced.AllFinite.comp Classicism.Meta.Coalesced.AllFinite.comp_isModel)).IsModel ∧ (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.SumData.ofAppendixE Classicism.Meta.Coalesced.AllFinite.comp Classicism.Meta.Coalesced.AllFinite.comp_isModel)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- `coalesced-all-finite-individual-domains`: Truths are ND-necessary holds. -/
def Models.coalesced_all_finite_individual_domains.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.SumData.ofAppendixE Classicism.Meta.Coalesced.AllFinite.comp Classicism.Meta.Coalesced.AllFinite.comp_isModel)).IsModel ∧ (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.SumData.ofAppendixE Classicism.Meta.Coalesced.AllFinite.comp Classicism.Meta.Coalesced.AllFinite.comp_isModel)).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `coalesced-all-finite-individual-domains`: □Relational Choice holds. -/
def Models.coalesced_all_finite_individual_domains.necessary_relational_choice_r : Prop :=
  (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.SumData.ofAppendixE Classicism.Meta.Coalesced.AllFinite.comp Classicism.Meta.Coalesced.AllFinite.comp_isModel)).IsModel ∧ (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.SumData.ofAppendixE Classicism.Meta.Coalesced.AllFinite.comp Classicism.Meta.Coalesced.AllFinite.comp_isModel)).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- `coalesced-all-finite-individual-domains`: Transversal Choice holds. -/
def Models.coalesced_all_finite_individual_domains.transversal_choice_r : Prop :=
  (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.SumData.ofAppendixE Classicism.Meta.Coalesced.AllFinite.comp Classicism.Meta.Coalesced.AllFinite.comp_isModel)).IsModel ∧ (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.SumData.ofAppendixE Classicism.Meta.Coalesced.AllFinite.comp Classicism.Meta.Coalesced.AllFinite.comp_isModel)).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `coalesced-all-finite-individual-domains`: ND (type t) fails. -/
def Models.coalesced_all_finite_individual_domains.distinctness_necessary_t : Prop :=
  (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.SumData.ofAppendixE Classicism.Meta.Coalesced.AllFinite.comp Classicism.Meta.Coalesced.AllFinite.comp_isModel)).IsModel ∧ ¬ (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.SumData.ofAppendixE Classicism.Meta.Coalesced.AllFinite.comp Classicism.Meta.Coalesced.AllFinite.comp_isModel)).HoldsAx Classicism.P.NecessityOfDistinctnessT.schemaIn

/-- `coalesced-all-finite-individual-domains`: Independence (signature Σ) fails. -/
def Models.coalesced_all_finite_individual_domains.independence_signature_r : Prop :=
  (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.SumData.ofAppendixE Classicism.Meta.Coalesced.AllFinite.comp Classicism.Meta.Coalesced.AllFinite.comp_isModel)) (Classicism.Meta.Coalesced.SumData.isModel (Classicism.Meta.Coalesced.SumData.ofAppendixE Classicism.Meta.Coalesced.AllFinite.comp Classicism.Meta.Coalesced.AllFinite.comp_isModel))).Admitted ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.SumData.ofAppendixE Classicism.Meta.Coalesced.AllFinite.comp Classicism.Meta.Coalesced.AllFinite.comp_isModel)) (Classicism.Meta.Coalesced.SumData.isModel (Classicism.Meta.Coalesced.SumData.ofAppendixE Classicism.Meta.Coalesced.AllFinite.comp Classicism.Meta.Coalesced.AllFinite.comp_isModel))).IsModel ∧ ¬ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.SumData.ofAppendixE Classicism.Meta.Coalesced.AllFinite.comp Classicism.Meta.Coalesced.AllFinite.comp_isModel)) (Classicism.Meta.Coalesced.SumData.isModel (Classicism.Meta.Coalesced.SumData.ofAppendixE Classicism.Meta.Coalesced.AllFinite.comp Classicism.Meta.Coalesced.AllFinite.comp_isModel))).HoldsAx (Classicism.Meta.AxiomSet.independence _)

/-- `coalesced-pinned-interpretations-root`: Relational Choice holds. -/
def Models.coalesced_pinned_interpretations_root.relational_choice_r : Prop :=
  (Classicism.Meta.Coalesced.pinnedInterpRoot).IsModel ∧ (Classicism.Meta.Coalesced.pinnedInterpRoot).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `coalesced-pinned-interpretations-root`: Actuality holds. -/
def Models.coalesced_pinned_interpretations_root.actuality : Prop :=
  (Classicism.Meta.Coalesced.pinnedInterpRoot).IsModel ∧ (Classicism.Meta.Coalesced.pinnedInterpRoot).HoldsAx Classicism.P.Actuality.schemaIn

/-- `coalesced-pinned-interpretations-root`: □Vicinity fails. -/
def Models.coalesced_pinned_interpretations_root.necessary_vicinity : Prop :=
  (Classicism.Meta.Coalesced.pinnedInterpRoot).IsModel ∧ ¬ (Classicism.Meta.Coalesced.pinnedInterpRoot).HoldsAx Classicism.P.NecVicinity.schemaIn

/-- `coalesced-pinned-interpretations-root`: □Weakly Inextensible Comprehension fails. -/
def Models.coalesced_pinned_interpretations_root.necessary_weakly_inextensible_comprehension_r : Prop :=
  (Classicism.Meta.Coalesced.pinnedInterpRoot).IsModel ∧ ¬ (Classicism.Meta.Coalesced.pinnedInterpRoot).HoldsAx Classicism.P.NecWeaklyInextensibleComprehension.schemaIn

/-- `coalesced-pinned-interpretations-root`: □Transversal fails. -/
def Models.coalesced_pinned_interpretations_root.necessary_transversal_r : Prop :=
  (Classicism.Meta.Coalesced.pinnedInterpRoot).IsModel ∧ ¬ (Classicism.Meta.Coalesced.pinnedInterpRoot).HoldsAx Classicism.P.NecTransversal.schemaIn

/-- `coalesced-pinned-interpretations-root`: Arithmetic Necessitism holds. -/
def Models.coalesced_pinned_interpretations_root.arithmetic_necessitism : Prop :=
  (Classicism.Meta.Coalesced.pinnedInterpRoot).IsModel ∧ (Classicism.Meta.Coalesced.pinnedInterpRoot).HoldsAx Classicism.P.ArithmeticNecessitism.schemaIn

/-- `coalesced-pinned-interpretations-root`: □Axiom of Infinity (type e) fails. -/
def Models.coalesced_pinned_interpretations_root.necessary_axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Coalesced.pinnedInterpRoot).IsModel ∧ ¬ (Classicism.Meta.Coalesced.pinnedInterpRoot).HoldsAx Classicism.P.NecAxiomOfInfinityE.schemaIn

/-- `coalesced-pinned-interpretations-root`: □Axiom of Infinity (type t) fails. -/
def Models.coalesced_pinned_interpretations_root.necessary_axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Coalesced.pinnedInterpRoot).IsModel ∧ ¬ (Classicism.Meta.Coalesced.pinnedInterpRoot).HoldsAx Classicism.P.NecAxiomOfInfinityT.schemaIn

/-- `coalesced-pinned-interpretations-root`: Truths are ND-necessary holds. -/
def Models.coalesced_pinned_interpretations_root.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Coalesced.pinnedInterpRoot).IsModel ∧ (Classicism.Meta.Coalesced.pinnedInterpRoot).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `coalesced-pinned-substitutions-root`: □Vicinity fails. -/
def Models.coalesced_pinned_substitutions_root.necessary_vicinity : Prop :=
  (Classicism.Meta.Coalesced.pinnedSubstRoot).IsModel ∧ ¬ (Classicism.Meta.Coalesced.pinnedSubstRoot).HoldsAx Classicism.P.NecVicinity.schemaIn

/-- `coalesced-pinned-substitutions-root`: □Weakly Inextensible Comprehension fails. -/
def Models.coalesced_pinned_substitutions_root.necessary_weakly_inextensible_comprehension_r : Prop :=
  (Classicism.Meta.Coalesced.pinnedSubstRoot).IsModel ∧ ¬ (Classicism.Meta.Coalesced.pinnedSubstRoot).HoldsAx Classicism.P.NecWeaklyInextensibleComprehension.schemaIn

/-- `coalesced-pinned-substitutions-root`: □Transversal fails. -/
def Models.coalesced_pinned_substitutions_root.necessary_transversal_r : Prop :=
  (Classicism.Meta.Coalesced.pinnedSubstRoot).IsModel ∧ ¬ (Classicism.Meta.Coalesced.pinnedSubstRoot).HoldsAx Classicism.P.NecTransversal.schemaIn

/-- `coalesced-pinned-substitutions-root`: Arithmetic Necessitism holds. -/
def Models.coalesced_pinned_substitutions_root.arithmetic_necessitism : Prop :=
  (Classicism.Meta.Coalesced.pinnedSubstRoot).IsModel ∧ (Classicism.Meta.Coalesced.pinnedSubstRoot).HoldsAx Classicism.P.ArithmeticNecessitism.schemaIn

/-- `coalesced-pinned-substitutions-root`: □Axiom of Infinity (type e) fails. -/
def Models.coalesced_pinned_substitutions_root.necessary_axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Coalesced.pinnedSubstRoot).IsModel ∧ ¬ (Classicism.Meta.Coalesced.pinnedSubstRoot).HoldsAx Classicism.P.NecAxiomOfInfinityE.schemaIn

/-- `coalesced-pinned-substitutions-root`: □Axiom of Infinity (type t) fails. -/
def Models.coalesced_pinned_substitutions_root.necessary_axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Coalesced.pinnedSubstRoot).IsModel ∧ ¬ (Classicism.Meta.Coalesced.pinnedSubstRoot).HoldsAx Classicism.P.NecAxiomOfInfinityT.schemaIn

/-- `coalesced-substitutions-fullest-root`: Relational Choice holds. -/
def Models.coalesced_substitutions_fullest_root.relational_choice_r : Prop :=
  (Classicism.Meta.Coalesced.substitutionsFullestRoot).IsModel ∧ (Classicism.Meta.Coalesced.substitutionsFullestRoot).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `coalesced-substitutions-fullest-root`: □Vicinity fails. -/
def Models.coalesced_substitutions_fullest_root.necessary_vicinity : Prop :=
  (Classicism.Meta.Coalesced.substitutionsFullestRoot).IsModel ∧ ¬ (Classicism.Meta.Coalesced.substitutionsFullestRoot).HoldsAx Classicism.P.NecVicinity.schemaIn

/-- `coalesced-substitutions-fullest-root`: □Weakly Inextensible Comprehension fails. -/
def Models.coalesced_substitutions_fullest_root.necessary_weakly_inextensible_comprehension_r : Prop :=
  (Classicism.Meta.Coalesced.substitutionsFullestRoot).IsModel ∧ ¬ (Classicism.Meta.Coalesced.substitutionsFullestRoot).HoldsAx Classicism.P.NecWeaklyInextensibleComprehension.schemaIn

/-- `coalesced-substitutions-fullest-root`: □Transversal fails. -/
def Models.coalesced_substitutions_fullest_root.necessary_transversal_r : Prop :=
  (Classicism.Meta.Coalesced.substitutionsFullestRoot).IsModel ∧ ¬ (Classicism.Meta.Coalesced.substitutionsFullestRoot).HoldsAx Classicism.P.NecTransversal.schemaIn

/-- `coalesced-substitutions-fullest-root`: Arithmetic Necessitism holds. -/
def Models.coalesced_substitutions_fullest_root.arithmetic_necessitism : Prop :=
  (Classicism.Meta.Coalesced.substitutionsFullestRoot).IsModel ∧ (Classicism.Meta.Coalesced.substitutionsFullestRoot).HoldsAx Classicism.P.ArithmeticNecessitism.schemaIn

/-- `coalesced-substitutions-fullest-root`: □Axiom of Infinity (type e) fails. -/
def Models.coalesced_substitutions_fullest_root.necessary_axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Coalesced.substitutionsFullestRoot).IsModel ∧ ¬ (Classicism.Meta.Coalesced.substitutionsFullestRoot).HoldsAx Classicism.P.NecAxiomOfInfinityE.schemaIn

/-- `coalesced-substitutions-fullest-root`: □Axiom of Infinity (type t) fails. -/
def Models.coalesced_substitutions_fullest_root.necessary_axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Coalesced.substitutionsFullestRoot).IsModel ∧ ¬ (Classicism.Meta.Coalesced.substitutionsFullestRoot).HoldsAx Classicism.P.NecAxiomOfInfinityT.schemaIn

/-- `coalesced-definable-root`: Truths are ND-necessary holds. -/
def Models.coalesced_definable_root.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Coalesced.definableRoot).IsModel ∧ (Classicism.Meta.Coalesced.definableRoot).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `coalesced-definable-root`: Independence (signature Σ) fails. -/
def Models.coalesced_definable_root.independence_signature_r : Prop :=
  (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Coalesced.definableRoot) (Classicism.Meta.Coalesced.definableRoot_isModel)).Admitted ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Coalesced.definableRoot) (Classicism.Meta.Coalesced.definableRoot_isModel)).IsModel ∧ ¬ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Coalesced.definableRoot) (Classicism.Meta.Coalesced.definableRoot_isModel)).HoldsAx (Classicism.Meta.AxiomSet.independence _)

/-- `symmetry-constrained-full-collapse`: .3 holds. -/
def Models.symmetry_constrained_full_collapse.modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.permsCollapses).IsModel ∧ (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.permsCollapses).HoldsAx Classicism.P.DotThree.schemaIn

/-- `symmetry-constrained-full-collapse`: □.3 holds. -/
def Models.symmetry_constrained_full_collapse.necessary_modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.permsCollapses).IsModel ∧ (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.permsCollapses).HoldsAx Classicism.P.NecDotThree.schemaIn

/-- `symmetry-constrained-full-collapse`: .2 holds. -/
def Models.symmetry_constrained_full_collapse.modal_dot_two : Prop :=
  (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.permsCollapses).IsModel ∧ (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.permsCollapses).HoldsAx Classicism.P.DotTwo.schemaIn

/-- `symmetry-constrained-full-collapse`: □.2 holds. -/
def Models.symmetry_constrained_full_collapse.necessary_modal_dot_two : Prop :=
  (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.permsCollapses).IsModel ∧ (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.permsCollapses).HoldsAx Classicism.P.NecDotTwo.schemaIn

/-- `symmetry-constrained-full-collapse`: Grz holds. -/
def Models.symmetry_constrained_full_collapse.grz : Prop :=
  (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.permsCollapses).IsModel ∧ (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.permsCollapses).HoldsAx Classicism.P.Grz.schemaIn

/-- `symmetry-constrained-full-collapse`: □Grz holds. -/
def Models.symmetry_constrained_full_collapse.necessary_grz : Prop :=
  (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.permsCollapses).IsModel ∧ (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.permsCollapses).HoldsAx Classicism.P.NecGrz.schemaIn

/-- `symmetry-constrained-full-collapse`: Truths are ND-necessary holds. -/
def Models.symmetry_constrained_full_collapse.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.permsCollapses).IsModel ∧ (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.permsCollapses).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `symmetry-constrained-full-collapse`: No Pure Contingency holds. -/
def Models.symmetry_constrained_full_collapse.no_pure_contingency_r : Prop :=
  (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.permsCollapses).IsModel ∧ (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.permsCollapses).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.noContingency)

/-- `symmetry-constrained-full-collapse`: McKinsey holds. -/
def Models.symmetry_constrained_full_collapse.mckinsey : Prop :=
  (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.permsCollapses).IsModel ∧ (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.permsCollapses).HoldsAx Classicism.P.McKinsey.schemaIn

/-- `symmetry-constrained-full-collapse`: □McKinsey holds. -/
def Models.symmetry_constrained_full_collapse.necessary_mckinsey : Prop :=
  (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.permsCollapses).IsModel ∧ (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.permsCollapses).HoldsAx Classicism.P.NecMcKinsey.schemaIn

/-- `symmetry-constrained-full-collapse`: Transversal Choice holds. -/
def Models.symmetry_constrained_full_collapse.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.permsCollapses).IsModel ∧ (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.permsCollapses).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `symmetry-constrained-full-collapse`: Independence (signature Σ) fails. -/
def Models.symmetry_constrained_full_collapse.independence_signature_r : Prop :=
  (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.permsCollapses) (Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.permsCollapses)).Admitted ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.permsCollapses) (Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.permsCollapses)).IsModel ∧ ¬ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.permsCollapses) (Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.permsCollapses)).HoldsAx (Classicism.Meta.AxiomSet.independence _)

/-- `symmetry-constrained-full-collapse`: No Contingency (signature Σ) holds. -/
def Models.symmetry_constrained_full_collapse.no_contingency_signature_r : Prop :=
  (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.permsCollapses) (Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.permsCollapses)).Admitted ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.permsCollapses) (Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.permsCollapses)).IsModel ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.permsCollapses) (Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.permsCollapses)).HoldsAx (Classicism.Meta.AxiomSet.noContingency _)

/-- `symmetry-constrained-full-collapse-sigma-true-atom`: .3 holds. -/
def Models.symmetry_constrained_full_collapse_sigma_true_atom.modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.permsCollapses).IsModel ∧ (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.permsCollapses).HoldsAx Classicism.P.DotThree.schemaIn

/-- `symmetry-constrained-full-collapse-sigma-true-atom`: □.3 holds. -/
def Models.symmetry_constrained_full_collapse_sigma_true_atom.necessary_modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.permsCollapses).IsModel ∧ (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.permsCollapses).HoldsAx Classicism.P.NecDotThree.schemaIn

/-- `symmetry-constrained-full-collapse-sigma-true-atom`: .2 holds. -/
def Models.symmetry_constrained_full_collapse_sigma_true_atom.modal_dot_two : Prop :=
  (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.permsCollapses).IsModel ∧ (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.permsCollapses).HoldsAx Classicism.P.DotTwo.schemaIn

/-- `symmetry-constrained-full-collapse-sigma-true-atom`: □.2 holds. -/
def Models.symmetry_constrained_full_collapse_sigma_true_atom.necessary_modal_dot_two : Prop :=
  (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.permsCollapses).IsModel ∧ (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.permsCollapses).HoldsAx Classicism.P.NecDotTwo.schemaIn

/-- `symmetry-constrained-full-collapse-sigma-true-atom`: Grz holds. -/
def Models.symmetry_constrained_full_collapse_sigma_true_atom.grz : Prop :=
  (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.permsCollapses).IsModel ∧ (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.permsCollapses).HoldsAx Classicism.P.Grz.schemaIn

/-- `symmetry-constrained-full-collapse-sigma-true-atom`: □Grz holds. -/
def Models.symmetry_constrained_full_collapse_sigma_true_atom.necessary_grz : Prop :=
  (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.permsCollapses).IsModel ∧ (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.permsCollapses).HoldsAx Classicism.P.NecGrz.schemaIn

/-- `symmetry-constrained-full-collapse-sigma-true-atom`: Truths are ND-necessary holds. -/
def Models.symmetry_constrained_full_collapse_sigma_true_atom.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.permsCollapses).IsModel ∧ (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.permsCollapses).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `symmetry-constrained-full-collapse-sigma-true-atom`: No Pure Contingency holds. -/
def Models.symmetry_constrained_full_collapse_sigma_true_atom.no_pure_contingency_r : Prop :=
  (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.permsCollapses).IsModel ∧ (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.permsCollapses).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.noContingency)

/-- `symmetry-constrained-full-collapse-sigma-true-atom`: McKinsey holds. -/
def Models.symmetry_constrained_full_collapse_sigma_true_atom.mckinsey : Prop :=
  (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.permsCollapses).IsModel ∧ (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.permsCollapses).HoldsAx Classicism.P.McKinsey.schemaIn

/-- `symmetry-constrained-full-collapse-sigma-true-atom`: □McKinsey holds. -/
def Models.symmetry_constrained_full_collapse_sigma_true_atom.necessary_mckinsey : Prop :=
  (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.permsCollapses).IsModel ∧ (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.permsCollapses).HoldsAx Classicism.P.NecMcKinsey.schemaIn

/-- `symmetry-constrained-full-collapse-sigma-true-atom`: Transversal Choice holds. -/
def Models.symmetry_constrained_full_collapse_sigma_true_atom.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.permsCollapses).IsModel ∧ (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.permsCollapses).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `symmetry-constrained-full-all-maps`: .3 fails. -/
def Models.symmetry_constrained_full_all_maps.modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps).HoldsAx Classicism.P.DotThree.schemaIn

/-- `symmetry-constrained-full-all-maps`: □.3 fails. -/
def Models.symmetry_constrained_full_all_maps.necessary_modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps).HoldsAx Classicism.P.NecDotThree.schemaIn

/-- `symmetry-constrained-full-all-maps`: .2 holds. -/
def Models.symmetry_constrained_full_all_maps.modal_dot_two : Prop :=
  (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps).IsModel ∧ (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps).HoldsAx Classicism.P.DotTwo.schemaIn

/-- `symmetry-constrained-full-all-maps`: □.2 holds. -/
def Models.symmetry_constrained_full_all_maps.necessary_modal_dot_two : Prop :=
  (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps).IsModel ∧ (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps).HoldsAx Classicism.P.NecDotTwo.schemaIn

/-- `symmetry-constrained-full-all-maps`: Grz holds. -/
def Models.symmetry_constrained_full_all_maps.grz : Prop :=
  (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps).IsModel ∧ (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps).HoldsAx Classicism.P.Grz.schemaIn

/-- `symmetry-constrained-full-all-maps`: □Grz holds. -/
def Models.symmetry_constrained_full_all_maps.necessary_grz : Prop :=
  (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps).IsModel ∧ (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps).HoldsAx Classicism.P.NecGrz.schemaIn

/-- `symmetry-constrained-full-all-maps`: Truths are ND-necessary holds. -/
def Models.symmetry_constrained_full_all_maps.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps).IsModel ∧ (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `symmetry-constrained-full-all-maps`: No Pure Contingency holds. -/
def Models.symmetry_constrained_full_all_maps.no_pure_contingency_r : Prop :=
  (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps).IsModel ∧ (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.noContingency)

/-- `symmetry-constrained-full-all-maps`: McKinsey holds. -/
def Models.symmetry_constrained_full_all_maps.mckinsey : Prop :=
  (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps).IsModel ∧ (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps).HoldsAx Classicism.P.McKinsey.schemaIn

/-- `symmetry-constrained-full-all-maps`: □McKinsey holds. -/
def Models.symmetry_constrained_full_all_maps.necessary_mckinsey : Prop :=
  (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps).IsModel ∧ (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps).HoldsAx Classicism.P.NecMcKinsey.schemaIn

/-- `symmetry-constrained-full-all-maps`: Transversal Choice holds. -/
def Models.symmetry_constrained_full_all_maps.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps).IsModel ∧ (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `symmetry-constrained-full-all-maps`: Independence (signature Σ) fails. -/
def Models.symmetry_constrained_full_all_maps.independence_signature_r : Prop :=
  (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps) (Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.allMaps)).Admitted ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps) (Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.allMaps)).IsModel ∧ ¬ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps) (Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.allMaps)).HoldsAx (Classicism.Meta.AxiomSet.independence _)

/-- `symmetry-constrained-full-all-maps`: No Contingency (signature Σ) holds. -/
def Models.symmetry_constrained_full_all_maps.no_contingency_signature_r : Prop :=
  (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps) (Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.allMaps)).Admitted ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps) (Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.allMaps)).IsModel ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps) (Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.allMaps)).HoldsAx (Classicism.Meta.AxiomSet.noContingency _)

/-- `symmetry-constrained-full-all-maps-sigma-true-atom`: .3 fails. -/
def Models.symmetry_constrained_full_all_maps_sigma_true_atom.modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps).HoldsAx Classicism.P.DotThree.schemaIn

/-- `symmetry-constrained-full-all-maps-sigma-true-atom`: □.3 fails. -/
def Models.symmetry_constrained_full_all_maps_sigma_true_atom.necessary_modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps).HoldsAx Classicism.P.NecDotThree.schemaIn

/-- `symmetry-constrained-full-all-maps-sigma-true-atom`: .2 holds. -/
def Models.symmetry_constrained_full_all_maps_sigma_true_atom.modal_dot_two : Prop :=
  (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps).IsModel ∧ (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps).HoldsAx Classicism.P.DotTwo.schemaIn

/-- `symmetry-constrained-full-all-maps-sigma-true-atom`: □.2 holds. -/
def Models.symmetry_constrained_full_all_maps_sigma_true_atom.necessary_modal_dot_two : Prop :=
  (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps).IsModel ∧ (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps).HoldsAx Classicism.P.NecDotTwo.schemaIn

/-- `symmetry-constrained-full-all-maps-sigma-true-atom`: Grz holds. -/
def Models.symmetry_constrained_full_all_maps_sigma_true_atom.grz : Prop :=
  (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps).IsModel ∧ (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps).HoldsAx Classicism.P.Grz.schemaIn

/-- `symmetry-constrained-full-all-maps-sigma-true-atom`: □Grz holds. -/
def Models.symmetry_constrained_full_all_maps_sigma_true_atom.necessary_grz : Prop :=
  (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps).IsModel ∧ (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps).HoldsAx Classicism.P.NecGrz.schemaIn

/-- `symmetry-constrained-full-all-maps-sigma-true-atom`: Truths are ND-necessary holds. -/
def Models.symmetry_constrained_full_all_maps_sigma_true_atom.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps).IsModel ∧ (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `symmetry-constrained-full-all-maps-sigma-true-atom`: No Pure Contingency holds. -/
def Models.symmetry_constrained_full_all_maps_sigma_true_atom.no_pure_contingency_r : Prop :=
  (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps).IsModel ∧ (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.noContingency)

/-- `symmetry-constrained-full-all-maps-sigma-true-atom`: McKinsey holds. -/
def Models.symmetry_constrained_full_all_maps_sigma_true_atom.mckinsey : Prop :=
  (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps).IsModel ∧ (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps).HoldsAx Classicism.P.McKinsey.schemaIn

/-- `symmetry-constrained-full-all-maps-sigma-true-atom`: □McKinsey holds. -/
def Models.symmetry_constrained_full_all_maps_sigma_true_atom.necessary_mckinsey : Prop :=
  (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps).IsModel ∧ (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps).HoldsAx Classicism.P.NecMcKinsey.schemaIn

/-- `symmetry-constrained-full-all-maps-sigma-true-atom`: Transversal Choice holds. -/
def Models.symmetry_constrained_full_all_maps_sigma_true_atom.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps).IsModel ∧ (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `symmetry-constrained-full-all-maps-sigma-independent-pair`: .3 fails. -/
def Models.symmetry_constrained_full_all_maps_sigma_independent_pair.modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps).HoldsAx Classicism.P.DotThree.schemaIn

/-- `symmetry-constrained-full-all-maps-sigma-independent-pair`: □.3 fails. -/
def Models.symmetry_constrained_full_all_maps_sigma_independent_pair.necessary_modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps).HoldsAx Classicism.P.NecDotThree.schemaIn

/-- `symmetry-constrained-full-all-maps-sigma-independent-pair`: .2 holds. -/
def Models.symmetry_constrained_full_all_maps_sigma_independent_pair.modal_dot_two : Prop :=
  (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps).IsModel ∧ (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps).HoldsAx Classicism.P.DotTwo.schemaIn

/-- `symmetry-constrained-full-all-maps-sigma-independent-pair`: □.2 holds. -/
def Models.symmetry_constrained_full_all_maps_sigma_independent_pair.necessary_modal_dot_two : Prop :=
  (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps).IsModel ∧ (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps).HoldsAx Classicism.P.NecDotTwo.schemaIn

/-- `symmetry-constrained-full-all-maps-sigma-independent-pair`: Grz holds. -/
def Models.symmetry_constrained_full_all_maps_sigma_independent_pair.grz : Prop :=
  (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps).IsModel ∧ (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps).HoldsAx Classicism.P.Grz.schemaIn

/-- `symmetry-constrained-full-all-maps-sigma-independent-pair`: □Grz holds. -/
def Models.symmetry_constrained_full_all_maps_sigma_independent_pair.necessary_grz : Prop :=
  (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps).IsModel ∧ (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps).HoldsAx Classicism.P.NecGrz.schemaIn

/-- `symmetry-constrained-full-all-maps-sigma-independent-pair`: Truths are ND-necessary holds. -/
def Models.symmetry_constrained_full_all_maps_sigma_independent_pair.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps).IsModel ∧ (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `symmetry-constrained-full-all-maps-sigma-independent-pair`: No Pure Contingency holds. -/
def Models.symmetry_constrained_full_all_maps_sigma_independent_pair.no_pure_contingency_r : Prop :=
  (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps).IsModel ∧ (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.noContingency)

/-- `symmetry-constrained-full-all-maps-sigma-independent-pair`: McKinsey holds. -/
def Models.symmetry_constrained_full_all_maps_sigma_independent_pair.mckinsey : Prop :=
  (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps).IsModel ∧ (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps).HoldsAx Classicism.P.McKinsey.schemaIn

/-- `symmetry-constrained-full-all-maps-sigma-independent-pair`: □McKinsey holds. -/
def Models.symmetry_constrained_full_all_maps_sigma_independent_pair.necessary_mckinsey : Prop :=
  (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps).IsModel ∧ (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps).HoldsAx Classicism.P.NecMcKinsey.schemaIn

/-- `symmetry-constrained-full-all-maps-sigma-independent-pair`: Transversal Choice holds. -/
def Models.symmetry_constrained_full_all_maps_sigma_independent_pair.transversal_choice_r : Prop :=
  (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps).IsModel ∧ (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- `symmetric-qualitative-contrast`: Relational Choice fails. -/
def Models.symmetric_qualitative_contrast.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.contrastBase)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.contrastBase)).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `symmetric-qualitative-contrast`: Axiom of Infinity (type e) holds. -/
def Models.symmetric_qualitative_contrast.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.contrastBase)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.contrastBase)).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `symmetric-qualitative-contrast`: Independence (signature Σ) fails. -/
def Models.symmetric_qualitative_contrast.independence_signature_r : Prop :=
  (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.contrastBase)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.contrastBase))).Admitted ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.contrastBase)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.contrastBase))).IsModel ∧ ¬ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.contrastBase)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.contrastBase))).HoldsAx (Classicism.Meta.AxiomSet.independence _)

/-- `symmetric-qualitative-contrast-sigma-true-atom`: Relational Choice fails. -/
def Models.symmetric_qualitative_contrast_sigma_true_atom.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.contrastBase)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.contrastBase)).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `symmetric-qualitative-contrast-sigma-true-atom`: Axiom of Infinity (type e) holds. -/
def Models.symmetric_qualitative_contrast_sigma_true_atom.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.contrastBase)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.contrastBase)).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `symmetric-qualitative-contrast-sigma-independent-pair`: Relational Choice fails. -/
def Models.symmetric_qualitative_contrast_sigma_independent_pair.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.contrastBase)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.contrastBase)).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `symmetric-qualitative-contrast-sigma-independent-pair`: Axiom of Infinity (type e) holds. -/
def Models.symmetric_qualitative_contrast_sigma_independent_pair.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.contrastBase)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.contrastBase)).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `symmetric-all-surjections`: Relational Choice fails. -/
def Models.symmetric_all_surjections.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj)).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `symmetric-all-surjections`: Axiom of Infinity (type e) holds. -/
def Models.symmetric_all_surjections.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj)).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `symmetric-all-surjections`: BF holds. -/
def Models.symmetric_all_surjections.barcan_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj)).HoldsAx Classicism.P.Barcan.schemaIn

/-- `symmetric-all-surjections`: Boolean Completeness holds. -/
def Models.symmetric_all_surjections.boolean_completeness_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj)).HoldsAx Classicism.P.BooleanCompleteness.schemaIn

/-- `symmetric-all-surjections`: .3 fails. -/
def Models.symmetric_all_surjections.modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj)).HoldsAx Classicism.P.DotThree.schemaIn

/-- `symmetric-all-surjections`: □.3 fails. -/
def Models.symmetric_all_surjections.necessary_modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj)).HoldsAx Classicism.P.NecDotThree.schemaIn

/-- `symmetric-all-surjections`: □Axiom of Infinity (type e) holds. -/
def Models.symmetric_all_surjections.necessary_axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj)).HoldsAx Classicism.P.NecAxiomOfInfinityE.schemaIn

/-- `symmetric-all-surjections`: No Pure Contingency holds. -/
def Models.symmetric_all_surjections.no_pure_contingency_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.noContingency)

/-- `symmetric-all-surjections`: McKinsey holds. -/
def Models.symmetric_all_surjections.mckinsey : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj)).HoldsAx Classicism.P.McKinsey.schemaIn

/-- `symmetric-all-surjections`: Independence (signature Σ) fails. -/
def Models.symmetric_all_surjections.independence_signature_r : Prop :=
  (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj))).Admitted ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj))).IsModel ∧ ¬ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj))).HoldsAx (Classicism.Meta.AxiomSet.independence _)

/-- `symmetric-all-surjections`: No Contingency (signature Σ) holds. -/
def Models.symmetric_all_surjections.no_contingency_signature_r : Prop :=
  (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj))).Admitted ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj))).IsModel ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj))).HoldsAx (Classicism.Meta.AxiomSet.noContingency _)

/-- `symmetric-all-surjections-sigma-independent-pair`: Relational Choice fails. -/
def Models.symmetric_all_surjections_sigma_independent_pair.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj)).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `symmetric-all-surjections-sigma-independent-pair`: Axiom of Infinity (type e) holds. -/
def Models.symmetric_all_surjections_sigma_independent_pair.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj)).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `symmetric-all-surjections-sigma-independent-pair`: BF holds. -/
def Models.symmetric_all_surjections_sigma_independent_pair.barcan_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj)).HoldsAx Classicism.P.Barcan.schemaIn

/-- `symmetric-all-surjections-sigma-independent-pair`: Boolean Completeness holds. -/
def Models.symmetric_all_surjections_sigma_independent_pair.boolean_completeness_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj)).HoldsAx Classicism.P.BooleanCompleteness.schemaIn

/-- `symmetric-all-surjections-sigma-independent-pair`: .3 fails. -/
def Models.symmetric_all_surjections_sigma_independent_pair.modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj)).HoldsAx Classicism.P.DotThree.schemaIn

/-- `symmetric-all-surjections-sigma-independent-pair`: □.3 fails. -/
def Models.symmetric_all_surjections_sigma_independent_pair.necessary_modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj)).HoldsAx Classicism.P.NecDotThree.schemaIn

/-- `symmetric-all-surjections-sigma-independent-pair`: □Axiom of Infinity (type e) holds. -/
def Models.symmetric_all_surjections_sigma_independent_pair.necessary_axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj)).HoldsAx Classicism.P.NecAxiomOfInfinityE.schemaIn

/-- `symmetric-all-surjections-sigma-independent-pair`: No Pure Contingency holds. -/
def Models.symmetric_all_surjections_sigma_independent_pair.no_pure_contingency_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.noContingency)

/-- `symmetric-all-surjections-sigma-independent-pair`: McKinsey holds. -/
def Models.symmetric_all_surjections_sigma_independent_pair.mckinsey : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj)).HoldsAx Classicism.P.McKinsey.schemaIn

/-- `symmetric-collapse-pair`: Relational Choice fails. -/
def Models.symmetric_collapse_pair.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `symmetric-collapse-pair`: Axiom of Infinity (type e) holds. -/
def Models.symmetric_collapse_pair.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `symmetric-collapse-pair`: Axiom of Infinity (type t) holds. -/
def Models.symmetric_collapse_pair.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `symmetric-collapse-pair`: BF holds. -/
def Models.symmetric_collapse_pair.barcan_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)).HoldsAx Classicism.P.Barcan.schemaIn

/-- `symmetric-collapse-pair`: Actuality holds. -/
def Models.symmetric_collapse_pair.actuality : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)).HoldsAx Classicism.P.Actuality.schemaIn

/-- `symmetric-collapse-pair`: Boolean Completeness holds. -/
def Models.symmetric_collapse_pair.boolean_completeness_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)).HoldsAx Classicism.P.BooleanCompleteness.schemaIn

/-- `symmetric-collapse-pair`: .3 fails. -/
def Models.symmetric_collapse_pair.modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)).HoldsAx Classicism.P.DotThree.schemaIn

/-- `symmetric-collapse-pair`: □.3 fails. -/
def Models.symmetric_collapse_pair.necessary_modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)).HoldsAx Classicism.P.NecDotThree.schemaIn

/-- `symmetric-collapse-pair`: Truths are ND-necessary holds. -/
def Models.symmetric_collapse_pair.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `symmetric-collapse-pair`: □Axiom of Infinity (type e) holds. -/
def Models.symmetric_collapse_pair.necessary_axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)).HoldsAx Classicism.P.NecAxiomOfInfinityE.schemaIn

/-- `symmetric-collapse-pair`: No Pure Contingency holds. -/
def Models.symmetric_collapse_pair.no_pure_contingency_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.noContingency)

/-- `symmetric-collapse-pair`: McKinsey fails. -/
def Models.symmetric_collapse_pair.mckinsey : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)).HoldsAx Classicism.P.McKinsey.schemaIn

/-- `symmetric-collapse-pair`: Independence (signature Σ) fails. -/
def Models.symmetric_collapse_pair.independence_signature_r : Prop :=
  (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair))).Admitted ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair))).IsModel ∧ ¬ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair))).HoldsAx (Classicism.Meta.AxiomSet.independence _)

/-- `symmetric-collapse-pair`: No Contingency (signature Σ) holds. -/
def Models.symmetric_collapse_pair.no_contingency_signature_r : Prop :=
  (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair))).Admitted ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair))).IsModel ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair))).HoldsAx (Classicism.Meta.AxiomSet.noContingency _)

/-- `symmetric-collapse-pair-sigma-true-atom`: Relational Choice fails. -/
def Models.symmetric_collapse_pair_sigma_true_atom.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `symmetric-collapse-pair-sigma-true-atom`: Axiom of Infinity (type e) holds. -/
def Models.symmetric_collapse_pair_sigma_true_atom.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `symmetric-collapse-pair-sigma-true-atom`: Axiom of Infinity (type t) holds. -/
def Models.symmetric_collapse_pair_sigma_true_atom.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `symmetric-collapse-pair-sigma-true-atom`: BF holds. -/
def Models.symmetric_collapse_pair_sigma_true_atom.barcan_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)).HoldsAx Classicism.P.Barcan.schemaIn

/-- `symmetric-collapse-pair-sigma-true-atom`: Actuality holds. -/
def Models.symmetric_collapse_pair_sigma_true_atom.actuality : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)).HoldsAx Classicism.P.Actuality.schemaIn

/-- `symmetric-collapse-pair-sigma-true-atom`: Boolean Completeness holds. -/
def Models.symmetric_collapse_pair_sigma_true_atom.boolean_completeness_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)).HoldsAx Classicism.P.BooleanCompleteness.schemaIn

/-- `symmetric-collapse-pair-sigma-true-atom`: .3 fails. -/
def Models.symmetric_collapse_pair_sigma_true_atom.modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)).HoldsAx Classicism.P.DotThree.schemaIn

/-- `symmetric-collapse-pair-sigma-true-atom`: □.3 fails. -/
def Models.symmetric_collapse_pair_sigma_true_atom.necessary_modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)).HoldsAx Classicism.P.NecDotThree.schemaIn

/-- `symmetric-collapse-pair-sigma-true-atom`: Truths are ND-necessary holds. -/
def Models.symmetric_collapse_pair_sigma_true_atom.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `symmetric-collapse-pair-sigma-true-atom`: □Axiom of Infinity (type e) holds. -/
def Models.symmetric_collapse_pair_sigma_true_atom.necessary_axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)).HoldsAx Classicism.P.NecAxiomOfInfinityE.schemaIn

/-- `symmetric-collapse-pair-sigma-true-atom`: No Pure Contingency holds. -/
def Models.symmetric_collapse_pair_sigma_true_atom.no_pure_contingency_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.noContingency)

/-- `symmetric-collapse-pair-sigma-true-atom`: McKinsey fails. -/
def Models.symmetric_collapse_pair_sigma_true_atom.mckinsey : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)).HoldsAx Classicism.P.McKinsey.schemaIn

/-- `symmetric-collapse-pair-sigma-independent-pair`: Relational Choice fails. -/
def Models.symmetric_collapse_pair_sigma_independent_pair.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `symmetric-collapse-pair-sigma-independent-pair`: Axiom of Infinity (type e) holds. -/
def Models.symmetric_collapse_pair_sigma_independent_pair.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `symmetric-collapse-pair-sigma-independent-pair`: Axiom of Infinity (type t) holds. -/
def Models.symmetric_collapse_pair_sigma_independent_pair.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `symmetric-collapse-pair-sigma-independent-pair`: BF holds. -/
def Models.symmetric_collapse_pair_sigma_independent_pair.barcan_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)).HoldsAx Classicism.P.Barcan.schemaIn

/-- `symmetric-collapse-pair-sigma-independent-pair`: Actuality holds. -/
def Models.symmetric_collapse_pair_sigma_independent_pair.actuality : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)).HoldsAx Classicism.P.Actuality.schemaIn

/-- `symmetric-collapse-pair-sigma-independent-pair`: Boolean Completeness holds. -/
def Models.symmetric_collapse_pair_sigma_independent_pair.boolean_completeness_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)).HoldsAx Classicism.P.BooleanCompleteness.schemaIn

/-- `symmetric-collapse-pair-sigma-independent-pair`: .3 fails. -/
def Models.symmetric_collapse_pair_sigma_independent_pair.modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)).HoldsAx Classicism.P.DotThree.schemaIn

/-- `symmetric-collapse-pair-sigma-independent-pair`: □.3 fails. -/
def Models.symmetric_collapse_pair_sigma_independent_pair.necessary_modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)).HoldsAx Classicism.P.NecDotThree.schemaIn

/-- `symmetric-collapse-pair-sigma-independent-pair`: Truths are ND-necessary holds. -/
def Models.symmetric_collapse_pair_sigma_independent_pair.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `symmetric-collapse-pair-sigma-independent-pair`: □Axiom of Infinity (type e) holds. -/
def Models.symmetric_collapse_pair_sigma_independent_pair.necessary_axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)).HoldsAx Classicism.P.NecAxiomOfInfinityE.schemaIn

/-- `symmetric-collapse-pair-sigma-independent-pair`: No Pure Contingency holds. -/
def Models.symmetric_collapse_pair_sigma_independent_pair.no_pure_contingency_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.noContingency)

/-- `symmetric-collapse-pair-sigma-independent-pair`: McKinsey fails. -/
def Models.symmetric_collapse_pair_sigma_independent_pair.mckinsey : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)).HoldsAx Classicism.P.McKinsey.schemaIn

/-- `symmetric-two-object-unpinned`: Relational Choice fails. -/
def Models.symmetric_two_object_unpinned.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `symmetric-two-object-unpinned`: Axiom of Infinity (type e) holds. -/
def Models.symmetric_two_object_unpinned.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `symmetric-two-object-unpinned`: Axiom of Infinity (type t) holds. -/
def Models.symmetric_two_object_unpinned.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `symmetric-two-object-unpinned`: Boolean Completeness holds. -/
def Models.symmetric_two_object_unpinned.boolean_completeness_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)).HoldsAx Classicism.P.BooleanCompleteness.schemaIn

/-- `symmetric-two-object-unpinned`: .3 fails. -/
def Models.symmetric_two_object_unpinned.modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)).HoldsAx Classicism.P.DotThree.schemaIn

/-- `symmetric-two-object-unpinned`: □.3 fails. -/
def Models.symmetric_two_object_unpinned.necessary_modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)).HoldsAx Classicism.P.NecDotThree.schemaIn

/-- `symmetric-two-object-unpinned`: .2 holds. -/
def Models.symmetric_two_object_unpinned.modal_dot_two : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)).HoldsAx Classicism.P.DotTwo.schemaIn

/-- `symmetric-two-object-unpinned`: □.2 holds. -/
def Models.symmetric_two_object_unpinned.necessary_modal_dot_two : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)).HoldsAx Classicism.P.NecDotTwo.schemaIn

/-- `symmetric-two-object-unpinned`: Truths are ND-necessary holds. -/
def Models.symmetric_two_object_unpinned.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `symmetric-two-object-unpinned`: McKinsey holds. -/
def Models.symmetric_two_object_unpinned.mckinsey : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)).HoldsAx Classicism.P.McKinsey.schemaIn

/-- `symmetric-two-object-unpinned`: □McKinsey holds. -/
def Models.symmetric_two_object_unpinned.necessary_mckinsey : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)).HoldsAx Classicism.P.NecMcKinsey.schemaIn

/-- `symmetric-two-object-unpinned`: Independence (signature Σ) fails. -/
def Models.symmetric_two_object_unpinned.independence_signature_r : Prop :=
  (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.twoBase))).Admitted ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.twoBase))).IsModel ∧ ¬ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.twoBase))).HoldsAx (Classicism.Meta.AxiomSet.independence _)

/-- `symmetric-two-object-unpinned-sigma-true-atom`: □Boolean Completeness holds. -/
def Models.symmetric_two_object_unpinned_sigma_true_atom.necessary_boolean_completeness_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)).HoldsAx Classicism.P.NecBooleanCompleteness.schemaIn

/-- `symmetric-two-object-unpinned-sigma-true-atom`: Relational Choice fails. -/
def Models.symmetric_two_object_unpinned_sigma_true_atom.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `symmetric-two-object-unpinned-sigma-true-atom`: Axiom of Infinity (type e) holds. -/
def Models.symmetric_two_object_unpinned_sigma_true_atom.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `symmetric-two-object-unpinned-sigma-true-atom`: Axiom of Infinity (type t) holds. -/
def Models.symmetric_two_object_unpinned_sigma_true_atom.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `symmetric-two-object-unpinned-sigma-true-atom`: Boolean Completeness holds. -/
def Models.symmetric_two_object_unpinned_sigma_true_atom.boolean_completeness_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)).HoldsAx Classicism.P.BooleanCompleteness.schemaIn

/-- `symmetric-two-object-unpinned-sigma-true-atom`: .3 fails. -/
def Models.symmetric_two_object_unpinned_sigma_true_atom.modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)).HoldsAx Classicism.P.DotThree.schemaIn

/-- `symmetric-two-object-unpinned-sigma-true-atom`: □.3 fails. -/
def Models.symmetric_two_object_unpinned_sigma_true_atom.necessary_modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)).HoldsAx Classicism.P.NecDotThree.schemaIn

/-- `symmetric-two-object-unpinned-sigma-true-atom`: .2 holds. -/
def Models.symmetric_two_object_unpinned_sigma_true_atom.modal_dot_two : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)).HoldsAx Classicism.P.DotTwo.schemaIn

/-- `symmetric-two-object-unpinned-sigma-true-atom`: □.2 holds. -/
def Models.symmetric_two_object_unpinned_sigma_true_atom.necessary_modal_dot_two : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)).HoldsAx Classicism.P.NecDotTwo.schemaIn

/-- `symmetric-two-object-unpinned-sigma-true-atom`: Truths are ND-necessary holds. -/
def Models.symmetric_two_object_unpinned_sigma_true_atom.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `symmetric-two-object-unpinned-sigma-true-atom`: McKinsey holds. -/
def Models.symmetric_two_object_unpinned_sigma_true_atom.mckinsey : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)).HoldsAx Classicism.P.McKinsey.schemaIn

/-- `symmetric-two-object-unpinned-sigma-true-atom`: □McKinsey holds. -/
def Models.symmetric_two_object_unpinned_sigma_true_atom.necessary_mckinsey : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)).HoldsAx Classicism.P.NecMcKinsey.schemaIn

/-- `symmetric-two-object-unpinned-sigma-independent-pair`: □Boolean Completeness holds. -/
def Models.symmetric_two_object_unpinned_sigma_independent_pair.necessary_boolean_completeness_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)).HoldsAx Classicism.P.NecBooleanCompleteness.schemaIn

/-- `symmetric-two-object-unpinned-sigma-independent-pair`: Relational Choice fails. -/
def Models.symmetric_two_object_unpinned_sigma_independent_pair.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `symmetric-two-object-unpinned-sigma-independent-pair`: Axiom of Infinity (type e) holds. -/
def Models.symmetric_two_object_unpinned_sigma_independent_pair.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `symmetric-two-object-unpinned-sigma-independent-pair`: Axiom of Infinity (type t) holds. -/
def Models.symmetric_two_object_unpinned_sigma_independent_pair.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `symmetric-two-object-unpinned-sigma-independent-pair`: Boolean Completeness holds. -/
def Models.symmetric_two_object_unpinned_sigma_independent_pair.boolean_completeness_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)).HoldsAx Classicism.P.BooleanCompleteness.schemaIn

/-- `symmetric-two-object-unpinned-sigma-independent-pair`: .3 fails. -/
def Models.symmetric_two_object_unpinned_sigma_independent_pair.modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)).HoldsAx Classicism.P.DotThree.schemaIn

/-- `symmetric-two-object-unpinned-sigma-independent-pair`: □.3 fails. -/
def Models.symmetric_two_object_unpinned_sigma_independent_pair.necessary_modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)).HoldsAx Classicism.P.NecDotThree.schemaIn

/-- `symmetric-two-object-unpinned-sigma-independent-pair`: .2 holds. -/
def Models.symmetric_two_object_unpinned_sigma_independent_pair.modal_dot_two : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)).HoldsAx Classicism.P.DotTwo.schemaIn

/-- `symmetric-two-object-unpinned-sigma-independent-pair`: □.2 holds. -/
def Models.symmetric_two_object_unpinned_sigma_independent_pair.necessary_modal_dot_two : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)).HoldsAx Classicism.P.NecDotTwo.schemaIn

/-- `symmetric-two-object-unpinned-sigma-independent-pair`: Truths are ND-necessary holds. -/
def Models.symmetric_two_object_unpinned_sigma_independent_pair.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `symmetric-two-object-unpinned-sigma-independent-pair`: McKinsey holds. -/
def Models.symmetric_two_object_unpinned_sigma_independent_pair.mckinsey : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)).HoldsAx Classicism.P.McKinsey.schemaIn

/-- `symmetric-two-object-unpinned-sigma-independent-pair`: □McKinsey holds. -/
def Models.symmetric_two_object_unpinned_sigma_independent_pair.necessary_mckinsey : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)).HoldsAx Classicism.P.NecMcKinsey.schemaIn

/-- `symmetric-range-gap`: Relational Choice fails. -/
def Models.symmetric_range_gap.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `symmetric-range-gap`: Axiom of Infinity (type e) holds. -/
def Models.symmetric_range_gap.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `symmetric-range-gap`: Axiom of Infinity (type t) holds. -/
def Models.symmetric_range_gap.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `symmetric-range-gap`: Actuality holds. -/
def Models.symmetric_range_gap.actuality : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)).HoldsAx Classicism.P.Actuality.schemaIn

/-- `symmetric-range-gap`: BF fails. -/
def Models.symmetric_range_gap.barcan_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)).HoldsAx Classicism.P.Barcan.schemaIn

/-- `symmetric-range-gap`: Boolean Completeness holds. -/
def Models.symmetric_range_gap.boolean_completeness_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)).HoldsAx Classicism.P.BooleanCompleteness.schemaIn

/-- `symmetric-range-gap`: .3 fails. -/
def Models.symmetric_range_gap.modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)).HoldsAx Classicism.P.DotThree.schemaIn

/-- `symmetric-range-gap`: □.3 fails. -/
def Models.symmetric_range_gap.necessary_modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)).HoldsAx Classicism.P.NecDotThree.schemaIn

/-- `symmetric-range-gap`: .2 holds. -/
def Models.symmetric_range_gap.modal_dot_two : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)).HoldsAx Classicism.P.DotTwo.schemaIn

/-- `symmetric-range-gap`: Truths are ND-necessary holds. -/
def Models.symmetric_range_gap.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `symmetric-range-gap`: □Axiom of Infinity (type e) holds. -/
def Models.symmetric_range_gap.necessary_axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)).HoldsAx Classicism.P.NecAxiomOfInfinityE.schemaIn

/-- `symmetric-range-gap`: No Pure Contingency holds. -/
def Models.symmetric_range_gap.no_pure_contingency_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.noContingency)

/-- `symmetric-range-gap`: McKinsey holds. -/
def Models.symmetric_range_gap.mckinsey : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)).HoldsAx Classicism.P.McKinsey.schemaIn

/-- `symmetric-range-gap`: Independence (signature Σ) fails. -/
def Models.symmetric_range_gap.independence_signature_r : Prop :=
  (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap))).Admitted ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap))).IsModel ∧ ¬ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap))).HoldsAx (Classicism.Meta.AxiomSet.independence _)

/-- `symmetric-range-gap`: No Contingency (signature Σ) holds. -/
def Models.symmetric_range_gap.no_contingency_signature_r : Prop :=
  (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap))).Admitted ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap))).IsModel ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap))).HoldsAx (Classicism.Meta.AxiomSet.noContingency _)

/-- `symmetric-range-gap-sigma-true-atom`: Relational Choice fails. -/
def Models.symmetric_range_gap_sigma_true_atom.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `symmetric-range-gap-sigma-true-atom`: Axiom of Infinity (type e) holds. -/
def Models.symmetric_range_gap_sigma_true_atom.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `symmetric-range-gap-sigma-true-atom`: Axiom of Infinity (type t) holds. -/
def Models.symmetric_range_gap_sigma_true_atom.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `symmetric-range-gap-sigma-true-atom`: Actuality holds. -/
def Models.symmetric_range_gap_sigma_true_atom.actuality : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)).HoldsAx Classicism.P.Actuality.schemaIn

/-- `symmetric-range-gap-sigma-true-atom`: BF fails. -/
def Models.symmetric_range_gap_sigma_true_atom.barcan_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)).HoldsAx Classicism.P.Barcan.schemaIn

/-- `symmetric-range-gap-sigma-true-atom`: Boolean Completeness holds. -/
def Models.symmetric_range_gap_sigma_true_atom.boolean_completeness_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)).HoldsAx Classicism.P.BooleanCompleteness.schemaIn

/-- `symmetric-range-gap-sigma-true-atom`: .3 fails. -/
def Models.symmetric_range_gap_sigma_true_atom.modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)).HoldsAx Classicism.P.DotThree.schemaIn

/-- `symmetric-range-gap-sigma-true-atom`: □.3 fails. -/
def Models.symmetric_range_gap_sigma_true_atom.necessary_modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)).HoldsAx Classicism.P.NecDotThree.schemaIn

/-- `symmetric-range-gap-sigma-true-atom`: .2 holds. -/
def Models.symmetric_range_gap_sigma_true_atom.modal_dot_two : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)).HoldsAx Classicism.P.DotTwo.schemaIn

/-- `symmetric-range-gap-sigma-true-atom`: Truths are ND-necessary holds. -/
def Models.symmetric_range_gap_sigma_true_atom.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `symmetric-range-gap-sigma-true-atom`: □Axiom of Infinity (type e) holds. -/
def Models.symmetric_range_gap_sigma_true_atom.necessary_axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)).HoldsAx Classicism.P.NecAxiomOfInfinityE.schemaIn

/-- `symmetric-range-gap-sigma-true-atom`: No Pure Contingency holds. -/
def Models.symmetric_range_gap_sigma_true_atom.no_pure_contingency_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.noContingency)

/-- `symmetric-range-gap-sigma-true-atom`: McKinsey holds. -/
def Models.symmetric_range_gap_sigma_true_atom.mckinsey : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)).HoldsAx Classicism.P.McKinsey.schemaIn

/-- `symmetric-range-gap-sigma-independent-pair`: Relational Choice fails. -/
def Models.symmetric_range_gap_sigma_independent_pair.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `symmetric-range-gap-sigma-independent-pair`: Axiom of Infinity (type e) holds. -/
def Models.symmetric_range_gap_sigma_independent_pair.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `symmetric-range-gap-sigma-independent-pair`: Axiom of Infinity (type t) holds. -/
def Models.symmetric_range_gap_sigma_independent_pair.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `symmetric-range-gap-sigma-independent-pair`: Actuality holds. -/
def Models.symmetric_range_gap_sigma_independent_pair.actuality : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)).HoldsAx Classicism.P.Actuality.schemaIn

/-- `symmetric-range-gap-sigma-independent-pair`: BF fails. -/
def Models.symmetric_range_gap_sigma_independent_pair.barcan_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)).HoldsAx Classicism.P.Barcan.schemaIn

/-- `symmetric-range-gap-sigma-independent-pair`: Boolean Completeness holds. -/
def Models.symmetric_range_gap_sigma_independent_pair.boolean_completeness_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)).HoldsAx Classicism.P.BooleanCompleteness.schemaIn

/-- `symmetric-range-gap-sigma-independent-pair`: .3 fails. -/
def Models.symmetric_range_gap_sigma_independent_pair.modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)).HoldsAx Classicism.P.DotThree.schemaIn

/-- `symmetric-range-gap-sigma-independent-pair`: □.3 fails. -/
def Models.symmetric_range_gap_sigma_independent_pair.necessary_modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)).HoldsAx Classicism.P.NecDotThree.schemaIn

/-- `symmetric-range-gap-sigma-independent-pair`: .2 holds. -/
def Models.symmetric_range_gap_sigma_independent_pair.modal_dot_two : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)).HoldsAx Classicism.P.DotTwo.schemaIn

/-- `symmetric-range-gap-sigma-independent-pair`: Truths are ND-necessary holds. -/
def Models.symmetric_range_gap_sigma_independent_pair.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `symmetric-range-gap-sigma-independent-pair`: □Axiom of Infinity (type e) holds. -/
def Models.symmetric_range_gap_sigma_independent_pair.necessary_axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)).HoldsAx Classicism.P.NecAxiomOfInfinityE.schemaIn

/-- `symmetric-range-gap-sigma-independent-pair`: No Pure Contingency holds. -/
def Models.symmetric_range_gap_sigma_independent_pair.no_pure_contingency_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.noContingency)

/-- `symmetric-range-gap-sigma-independent-pair`: McKinsey holds. -/
def Models.symmetric_range_gap_sigma_independent_pair.mckinsey : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)).HoldsAx Classicism.P.McKinsey.schemaIn

/-- `symmetric-range-gap-without-actuality`: Relational Choice fails. -/
def Models.symmetric_range_gap_without_actuality.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct)).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `symmetric-range-gap-without-actuality`: Axiom of Infinity (type e) holds. -/
def Models.symmetric_range_gap_without_actuality.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct)).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `symmetric-range-gap-without-actuality`: BF fails. -/
def Models.symmetric_range_gap_without_actuality.barcan_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct)).HoldsAx Classicism.P.Barcan.schemaIn

/-- `symmetric-range-gap-without-actuality`: Boolean Completeness holds. -/
def Models.symmetric_range_gap_without_actuality.boolean_completeness_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct)).HoldsAx Classicism.P.BooleanCompleteness.schemaIn

/-- `symmetric-range-gap-without-actuality`: .3 fails. -/
def Models.symmetric_range_gap_without_actuality.modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct)).HoldsAx Classicism.P.DotThree.schemaIn

/-- `symmetric-range-gap-without-actuality`: □.3 fails. -/
def Models.symmetric_range_gap_without_actuality.necessary_modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct)).HoldsAx Classicism.P.NecDotThree.schemaIn

/-- `symmetric-range-gap-without-actuality`: .2 holds. -/
def Models.symmetric_range_gap_without_actuality.modal_dot_two : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct)).HoldsAx Classicism.P.DotTwo.schemaIn

/-- `symmetric-range-gap-without-actuality`: □Axiom of Infinity (type e) holds. -/
def Models.symmetric_range_gap_without_actuality.necessary_axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct)).HoldsAx Classicism.P.NecAxiomOfInfinityE.schemaIn

/-- `symmetric-range-gap-without-actuality`: No Pure Contingency holds. -/
def Models.symmetric_range_gap_without_actuality.no_pure_contingency_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.noContingency)

/-- `symmetric-range-gap-without-actuality`: McKinsey holds. -/
def Models.symmetric_range_gap_without_actuality.mckinsey : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct)).HoldsAx Classicism.P.McKinsey.schemaIn

/-- `symmetric-range-gap-without-actuality`: Independence (signature Σ) fails. -/
def Models.symmetric_range_gap_without_actuality.independence_signature_r : Prop :=
  (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct))).Admitted ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct))).IsModel ∧ ¬ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct))).HoldsAx (Classicism.Meta.AxiomSet.independence _)

/-- `symmetric-range-gap-without-actuality`: No Contingency (signature Σ) holds. -/
def Models.symmetric_range_gap_without_actuality.no_contingency_signature_r : Prop :=
  (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct))).Admitted ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct))).IsModel ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct))).HoldsAx (Classicism.Meta.AxiomSet.noContingency _)

/-- `symmetric-range-gap-without-actuality-sigma-independent-pair`: Relational Choice fails. -/
def Models.symmetric_range_gap_without_actuality_sigma_independent_pair.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct)).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `symmetric-range-gap-without-actuality-sigma-independent-pair`: Axiom of Infinity (type e) holds. -/
def Models.symmetric_range_gap_without_actuality_sigma_independent_pair.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct)).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `symmetric-range-gap-without-actuality-sigma-independent-pair`: BF fails. -/
def Models.symmetric_range_gap_without_actuality_sigma_independent_pair.barcan_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct)).HoldsAx Classicism.P.Barcan.schemaIn

/-- `symmetric-range-gap-without-actuality-sigma-independent-pair`: Boolean Completeness holds. -/
def Models.symmetric_range_gap_without_actuality_sigma_independent_pair.boolean_completeness_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct)).HoldsAx Classicism.P.BooleanCompleteness.schemaIn

/-- `symmetric-range-gap-without-actuality-sigma-independent-pair`: .3 fails. -/
def Models.symmetric_range_gap_without_actuality_sigma_independent_pair.modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct)).HoldsAx Classicism.P.DotThree.schemaIn

/-- `symmetric-range-gap-without-actuality-sigma-independent-pair`: □.3 fails. -/
def Models.symmetric_range_gap_without_actuality_sigma_independent_pair.necessary_modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct)).HoldsAx Classicism.P.NecDotThree.schemaIn

/-- `symmetric-range-gap-without-actuality-sigma-independent-pair`: .2 holds. -/
def Models.symmetric_range_gap_without_actuality_sigma_independent_pair.modal_dot_two : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct)).HoldsAx Classicism.P.DotTwo.schemaIn

/-- `symmetric-range-gap-without-actuality-sigma-independent-pair`: □Axiom of Infinity (type e) holds. -/
def Models.symmetric_range_gap_without_actuality_sigma_independent_pair.necessary_axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct)).HoldsAx Classicism.P.NecAxiomOfInfinityE.schemaIn

/-- `symmetric-range-gap-without-actuality-sigma-independent-pair`: No Pure Contingency holds. -/
def Models.symmetric_range_gap_without_actuality_sigma_independent_pair.no_pure_contingency_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.noContingency)

/-- `symmetric-range-gap-without-actuality-sigma-independent-pair`: McKinsey holds. -/
def Models.symmetric_range_gap_without_actuality_sigma_independent_pair.mckinsey : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct)).HoldsAx Classicism.P.McKinsey.schemaIn

/-- `symmetric-qualitative-links`: Relational Choice fails. -/
def Models.symmetric_qualitative_links.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.QualitativeLinks.base)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.QualitativeLinks.base)).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `symmetric-qualitative-links`: Axiom of Infinity (type e) holds. -/
def Models.symmetric_qualitative_links.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.QualitativeLinks.base)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.QualitativeLinks.base)).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `symmetric-qualitative-links`: Axiom of Infinity (type t) holds. -/
def Models.symmetric_qualitative_links.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.QualitativeLinks.base)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.QualitativeLinks.base)).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `symmetric-qualitative-links`: BF holds. -/
def Models.symmetric_qualitative_links.barcan_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.QualitativeLinks.base)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.QualitativeLinks.base)).HoldsAx Classicism.P.Barcan.schemaIn

/-- `symmetric-qualitative-links`: Actuality holds. -/
def Models.symmetric_qualitative_links.actuality : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.QualitativeLinks.base)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.QualitativeLinks.base)).HoldsAx Classicism.P.Actuality.schemaIn

/-- `symmetric-qualitative-links`: Truths are ND-necessary holds. -/
def Models.symmetric_qualitative_links.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.QualitativeLinks.base)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.QualitativeLinks.base)).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `symmetric-qualitative-links`: □Axiom of Infinity (type e) holds. -/
def Models.symmetric_qualitative_links.necessary_axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.QualitativeLinks.base)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.QualitativeLinks.base)).HoldsAx Classicism.P.NecAxiomOfInfinityE.schemaIn

/-- `symmetric-qualitative-links`: No Pure Contingency holds. -/
def Models.symmetric_qualitative_links.no_pure_contingency_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.QualitativeLinks.base)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.QualitativeLinks.base)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.noContingency)

/-- `symmetric-qualitative-links`: Independence (signature Σ) fails. -/
def Models.symmetric_qualitative_links.independence_signature_r : Prop :=
  (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.QualitativeLinks.base)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.QualitativeLinks.base))).Admitted ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.QualitativeLinks.base)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.QualitativeLinks.base))).IsModel ∧ ¬ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.QualitativeLinks.base)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.QualitativeLinks.base))).HoldsAx (Classicism.Meta.AxiomSet.independence _)

/-- `symmetric-qualitative-links`: No Contingency (signature Σ) holds. -/
def Models.symmetric_qualitative_links.no_contingency_signature_r : Prop :=
  (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.QualitativeLinks.base)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.QualitativeLinks.base))).Admitted ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.QualitativeLinks.base)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.QualitativeLinks.base))).IsModel ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.QualitativeLinks.base)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.QualitativeLinks.base))).HoldsAx (Classicism.Meta.AxiomSet.noContingency _)

/-- `symmetric-qualitative-links-sigma-true-atom`: Relational Choice fails. -/
def Models.symmetric_qualitative_links_sigma_true_atom.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.QualitativeLinks.base)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.QualitativeLinks.base)).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `symmetric-qualitative-links-sigma-true-atom`: Axiom of Infinity (type e) holds. -/
def Models.symmetric_qualitative_links_sigma_true_atom.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.QualitativeLinks.base)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.QualitativeLinks.base)).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `symmetric-qualitative-links-sigma-true-atom`: Axiom of Infinity (type t) holds. -/
def Models.symmetric_qualitative_links_sigma_true_atom.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.QualitativeLinks.base)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.QualitativeLinks.base)).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `symmetric-qualitative-links-sigma-true-atom`: BF holds. -/
def Models.symmetric_qualitative_links_sigma_true_atom.barcan_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.QualitativeLinks.base)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.QualitativeLinks.base)).HoldsAx Classicism.P.Barcan.schemaIn

/-- `symmetric-qualitative-links-sigma-true-atom`: Actuality holds. -/
def Models.symmetric_qualitative_links_sigma_true_atom.actuality : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.QualitativeLinks.base)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.QualitativeLinks.base)).HoldsAx Classicism.P.Actuality.schemaIn

/-- `symmetric-qualitative-links-sigma-true-atom`: Truths are ND-necessary holds. -/
def Models.symmetric_qualitative_links_sigma_true_atom.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.QualitativeLinks.base)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.QualitativeLinks.base)).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `symmetric-qualitative-links-sigma-true-atom`: □Axiom of Infinity (type e) holds. -/
def Models.symmetric_qualitative_links_sigma_true_atom.necessary_axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.QualitativeLinks.base)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.QualitativeLinks.base)).HoldsAx Classicism.P.NecAxiomOfInfinityE.schemaIn

/-- `symmetric-qualitative-links-sigma-true-atom`: No Pure Contingency holds. -/
def Models.symmetric_qualitative_links_sigma_true_atom.no_pure_contingency_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.QualitativeLinks.base)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.QualitativeLinks.base)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.noContingency)

/-- `symmetric-qualitative-links-sigma-independent-pair`: Relational Choice fails. -/
def Models.symmetric_qualitative_links_sigma_independent_pair.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.QualitativeLinks.base)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.QualitativeLinks.base)).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `symmetric-qualitative-links-sigma-independent-pair`: Axiom of Infinity (type e) holds. -/
def Models.symmetric_qualitative_links_sigma_independent_pair.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.QualitativeLinks.base)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.QualitativeLinks.base)).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `symmetric-qualitative-links-sigma-independent-pair`: Axiom of Infinity (type t) holds. -/
def Models.symmetric_qualitative_links_sigma_independent_pair.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.QualitativeLinks.base)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.QualitativeLinks.base)).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `symmetric-qualitative-links-sigma-independent-pair`: BF holds. -/
def Models.symmetric_qualitative_links_sigma_independent_pair.barcan_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.QualitativeLinks.base)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.QualitativeLinks.base)).HoldsAx Classicism.P.Barcan.schemaIn

/-- `symmetric-qualitative-links-sigma-independent-pair`: Actuality holds. -/
def Models.symmetric_qualitative_links_sigma_independent_pair.actuality : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.QualitativeLinks.base)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.QualitativeLinks.base)).HoldsAx Classicism.P.Actuality.schemaIn

/-- `symmetric-qualitative-links-sigma-independent-pair`: Truths are ND-necessary holds. -/
def Models.symmetric_qualitative_links_sigma_independent_pair.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.QualitativeLinks.base)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.QualitativeLinks.base)).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `symmetric-qualitative-links-sigma-independent-pair`: □Axiom of Infinity (type e) holds. -/
def Models.symmetric_qualitative_links_sigma_independent_pair.necessary_axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.QualitativeLinks.base)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.QualitativeLinks.base)).HoldsAx Classicism.P.NecAxiomOfInfinityE.schemaIn

/-- `symmetric-qualitative-links-sigma-independent-pair`: No Pure Contingency holds. -/
def Models.symmetric_qualitative_links_sigma_independent_pair.no_pure_contingency_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.QualitativeLinks.base)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.QualitativeLinks.base)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.noContingency)

/-- `symmetric-qualitative-contrast-at-w1`: Axiom of Infinity (type e) holds. -/
def Models.symmetric_qualitative_contrast_at_w1.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.contrastBaseW₁)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.contrastBaseW₁)).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `symmetric-qualitative-contrast-at-w1`: Independence (signature Σ) fails. -/
def Models.symmetric_qualitative_contrast_at_w1.independence_signature_r : Prop :=
  (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.contrastBaseW₁)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.contrastBaseW₁))).Admitted ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.contrastBaseW₁)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.contrastBaseW₁))).IsModel ∧ ¬ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.contrastBaseW₁)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.contrastBaseW₁))).HoldsAx (Classicism.Meta.AxiomSet.independence _)

/-- `symmetric-qualitative-contrast-at-w1-sigma-independent-pair`: Axiom of Infinity (type e) holds. -/
def Models.symmetric_qualitative_contrast_at_w1_sigma_independent_pair.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.contrastBaseW₁)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.contrastBaseW₁)).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `symmetric-collapse-pair-and-point`: Relational Choice fails. -/
def Models.symmetric_collapse_pair_and_point.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.ptBase)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.ptBase)).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `symmetric-collapse-pair-and-point`: Axiom of Infinity (type e) holds. -/
def Models.symmetric_collapse_pair_and_point.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.ptBase)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.ptBase)).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `symmetric-collapse-pair-and-point`: Axiom of Infinity (type t) holds. -/
def Models.symmetric_collapse_pair_and_point.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.ptBase)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.ptBase)).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `symmetric-collapse-pair-and-point`: Actuality holds. -/
def Models.symmetric_collapse_pair_and_point.actuality : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.ptBase)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.ptBase)).HoldsAx Classicism.P.Actuality.schemaIn

/-- `symmetric-collapse-pair-and-point`: Boolean Completeness holds. -/
def Models.symmetric_collapse_pair_and_point.boolean_completeness_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.ptBase)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.ptBase)).HoldsAx Classicism.P.BooleanCompleteness.schemaIn

/-- `symmetric-collapse-pair-and-point`: .3 fails. -/
def Models.symmetric_collapse_pair_and_point.modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.ptBase)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.ptBase)).HoldsAx Classicism.P.DotThree.schemaIn

/-- `symmetric-collapse-pair-and-point`: □.3 fails. -/
def Models.symmetric_collapse_pair_and_point.necessary_modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.ptBase)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.ptBase)).HoldsAx Classicism.P.NecDotThree.schemaIn

/-- `symmetric-collapse-pair-and-point`: .2 holds. -/
def Models.symmetric_collapse_pair_and_point.modal_dot_two : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.ptBase)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.ptBase)).HoldsAx Classicism.P.DotTwo.schemaIn

/-- `symmetric-collapse-pair-and-point`: □.2 holds. -/
def Models.symmetric_collapse_pair_and_point.necessary_modal_dot_two : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.ptBase)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.ptBase)).HoldsAx Classicism.P.NecDotTwo.schemaIn

/-- `symmetric-collapse-pair-and-point`: Truths are ND-necessary holds. -/
def Models.symmetric_collapse_pair_and_point.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.ptBase)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.ptBase)).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `symmetric-collapse-pair-and-point`: McKinsey fails. -/
def Models.symmetric_collapse_pair_and_point.mckinsey : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.ptBase)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.ptBase)).HoldsAx Classicism.P.McKinsey.schemaIn

/-- `symmetric-collapse-pair-and-point`: Independence (signature Σ) fails. -/
def Models.symmetric_collapse_pair_and_point.independence_signature_r : Prop :=
  (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.ptBase)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.ptBase))).Admitted ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.ptBase)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.ptBase))).IsModel ∧ ¬ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.ptBase)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.ptBase))).HoldsAx (Classicism.Meta.AxiomSet.independence _)

/-- `symmetric-collapse-pair-and-point-sigma-true-atom`: Relational Choice fails. -/
def Models.symmetric_collapse_pair_and_point_sigma_true_atom.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.ptBase)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.ptBase)).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `symmetric-collapse-pair-and-point-sigma-true-atom`: Axiom of Infinity (type e) holds. -/
def Models.symmetric_collapse_pair_and_point_sigma_true_atom.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.ptBase)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.ptBase)).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `symmetric-collapse-pair-and-point-sigma-true-atom`: Axiom of Infinity (type t) holds. -/
def Models.symmetric_collapse_pair_and_point_sigma_true_atom.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.ptBase)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.ptBase)).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `symmetric-collapse-pair-and-point-sigma-true-atom`: Actuality holds. -/
def Models.symmetric_collapse_pair_and_point_sigma_true_atom.actuality : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.ptBase)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.ptBase)).HoldsAx Classicism.P.Actuality.schemaIn

/-- `symmetric-collapse-pair-and-point-sigma-true-atom`: Boolean Completeness holds. -/
def Models.symmetric_collapse_pair_and_point_sigma_true_atom.boolean_completeness_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.ptBase)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.ptBase)).HoldsAx Classicism.P.BooleanCompleteness.schemaIn

/-- `symmetric-collapse-pair-and-point-sigma-true-atom`: .3 fails. -/
def Models.symmetric_collapse_pair_and_point_sigma_true_atom.modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.ptBase)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.ptBase)).HoldsAx Classicism.P.DotThree.schemaIn

/-- `symmetric-collapse-pair-and-point-sigma-true-atom`: □.3 fails. -/
def Models.symmetric_collapse_pair_and_point_sigma_true_atom.necessary_modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.ptBase)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.ptBase)).HoldsAx Classicism.P.NecDotThree.schemaIn

/-- `symmetric-collapse-pair-and-point-sigma-true-atom`: .2 holds. -/
def Models.symmetric_collapse_pair_and_point_sigma_true_atom.modal_dot_two : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.ptBase)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.ptBase)).HoldsAx Classicism.P.DotTwo.schemaIn

/-- `symmetric-collapse-pair-and-point-sigma-true-atom`: □.2 holds. -/
def Models.symmetric_collapse_pair_and_point_sigma_true_atom.necessary_modal_dot_two : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.ptBase)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.ptBase)).HoldsAx Classicism.P.NecDotTwo.schemaIn

/-- `symmetric-collapse-pair-and-point-sigma-true-atom`: Truths are ND-necessary holds. -/
def Models.symmetric_collapse_pair_and_point_sigma_true_atom.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.ptBase)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.ptBase)).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `symmetric-collapse-pair-and-point-sigma-true-atom`: McKinsey fails. -/
def Models.symmetric_collapse_pair_and_point_sigma_true_atom.mckinsey : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.ptBase)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.ptBase)).HoldsAx Classicism.P.McKinsey.schemaIn

/-- `symmetric-collapse-pair-and-point-sigma-independent-pair`: Relational Choice fails. -/
def Models.symmetric_collapse_pair_and_point_sigma_independent_pair.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.ptBase)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.ptBase)).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `symmetric-collapse-pair-and-point-sigma-independent-pair`: Axiom of Infinity (type e) holds. -/
def Models.symmetric_collapse_pair_and_point_sigma_independent_pair.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.ptBase)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.ptBase)).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `symmetric-collapse-pair-and-point-sigma-independent-pair`: Axiom of Infinity (type t) holds. -/
def Models.symmetric_collapse_pair_and_point_sigma_independent_pair.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.ptBase)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.ptBase)).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `symmetric-collapse-pair-and-point-sigma-independent-pair`: Actuality holds. -/
def Models.symmetric_collapse_pair_and_point_sigma_independent_pair.actuality : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.ptBase)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.ptBase)).HoldsAx Classicism.P.Actuality.schemaIn

/-- `symmetric-collapse-pair-and-point-sigma-independent-pair`: Boolean Completeness holds. -/
def Models.symmetric_collapse_pair_and_point_sigma_independent_pair.boolean_completeness_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.ptBase)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.ptBase)).HoldsAx Classicism.P.BooleanCompleteness.schemaIn

/-- `symmetric-collapse-pair-and-point-sigma-independent-pair`: .3 fails. -/
def Models.symmetric_collapse_pair_and_point_sigma_independent_pair.modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.ptBase)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.ptBase)).HoldsAx Classicism.P.DotThree.schemaIn

/-- `symmetric-collapse-pair-and-point-sigma-independent-pair`: □.3 fails. -/
def Models.symmetric_collapse_pair_and_point_sigma_independent_pair.necessary_modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.ptBase)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.ptBase)).HoldsAx Classicism.P.NecDotThree.schemaIn

/-- `symmetric-collapse-pair-and-point-sigma-independent-pair`: .2 holds. -/
def Models.symmetric_collapse_pair_and_point_sigma_independent_pair.modal_dot_two : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.ptBase)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.ptBase)).HoldsAx Classicism.P.DotTwo.schemaIn

/-- `symmetric-collapse-pair-and-point-sigma-independent-pair`: □.2 holds. -/
def Models.symmetric_collapse_pair_and_point_sigma_independent_pair.necessary_modal_dot_two : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.ptBase)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.ptBase)).HoldsAx Classicism.P.NecDotTwo.schemaIn

/-- `symmetric-collapse-pair-and-point-sigma-independent-pair`: Truths are ND-necessary holds. -/
def Models.symmetric_collapse_pair_and_point_sigma_independent_pair.truths_are_nd_necessary : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.ptBase)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.ptBase)).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- `symmetric-collapse-pair-and-point-sigma-independent-pair`: McKinsey fails. -/
def Models.symmetric_collapse_pair_and_point_sigma_independent_pair.mckinsey : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.ptBase)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.ptBase)).HoldsAx Classicism.P.McKinsey.schemaIn

/-- `symmetric-two-object-all-maps`: Relational Choice fails. -/
def Models.symmetric_two_object_all_maps.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.allMapsBase)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.allMapsBase)).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `symmetric-two-object-all-maps`: Axiom of Infinity (type e) holds. -/
def Models.symmetric_two_object_all_maps.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.allMapsBase)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.allMapsBase)).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `symmetric-two-object-all-maps`: Axiom of Infinity (type t) holds. -/
def Models.symmetric_two_object_all_maps.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.allMapsBase)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.allMapsBase)).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `symmetric-two-object-all-maps`: Boolean Completeness holds. -/
def Models.symmetric_two_object_all_maps.boolean_completeness_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.allMapsBase)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.allMapsBase)).HoldsAx Classicism.P.BooleanCompleteness.schemaIn

/-- `symmetric-two-object-all-maps`: .3 fails. -/
def Models.symmetric_two_object_all_maps.modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.allMapsBase)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.allMapsBase)).HoldsAx Classicism.P.DotThree.schemaIn

/-- `symmetric-two-object-all-maps`: □.3 fails. -/
def Models.symmetric_two_object_all_maps.necessary_modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.allMapsBase)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.allMapsBase)).HoldsAx Classicism.P.NecDotThree.schemaIn

/-- `symmetric-two-object-all-maps`: .2 holds. -/
def Models.symmetric_two_object_all_maps.modal_dot_two : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.allMapsBase)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.allMapsBase)).HoldsAx Classicism.P.DotTwo.schemaIn

/-- `symmetric-two-object-all-maps`: □.2 holds. -/
def Models.symmetric_two_object_all_maps.necessary_modal_dot_two : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.allMapsBase)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.allMapsBase)).HoldsAx Classicism.P.NecDotTwo.schemaIn

/-- `symmetric-two-object-all-maps`: Independence (signature Σ) fails. -/
def Models.symmetric_two_object_all_maps.independence_signature_r : Prop :=
  (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.allMapsBase)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.allMapsBase))).Admitted ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.allMapsBase)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.allMapsBase))).IsModel ∧ ¬ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.allMapsBase)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.allMapsBase))).HoldsAx (Classicism.Meta.AxiomSet.independence _)

/-- `symmetric-two-object-all-maps-sigma-independent-pair`: Relational Choice fails. -/
def Models.symmetric_two_object_all_maps_sigma_independent_pair.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.allMapsBase)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.allMapsBase)).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `symmetric-two-object-all-maps-sigma-independent-pair`: Axiom of Infinity (type e) holds. -/
def Models.symmetric_two_object_all_maps_sigma_independent_pair.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.allMapsBase)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.allMapsBase)).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `symmetric-two-object-all-maps-sigma-independent-pair`: Axiom of Infinity (type t) holds. -/
def Models.symmetric_two_object_all_maps_sigma_independent_pair.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.allMapsBase)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.allMapsBase)).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `symmetric-two-object-all-maps-sigma-independent-pair`: Boolean Completeness holds. -/
def Models.symmetric_two_object_all_maps_sigma_independent_pair.boolean_completeness_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.allMapsBase)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.allMapsBase)).HoldsAx Classicism.P.BooleanCompleteness.schemaIn

/-- `symmetric-two-object-all-maps-sigma-independent-pair`: .3 fails. -/
def Models.symmetric_two_object_all_maps_sigma_independent_pair.modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.allMapsBase)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.allMapsBase)).HoldsAx Classicism.P.DotThree.schemaIn

/-- `symmetric-two-object-all-maps-sigma-independent-pair`: □.3 fails. -/
def Models.symmetric_two_object_all_maps_sigma_independent_pair.necessary_modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.allMapsBase)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.allMapsBase)).HoldsAx Classicism.P.NecDotThree.schemaIn

/-- `symmetric-two-object-all-maps-sigma-independent-pair`: .2 holds. -/
def Models.symmetric_two_object_all_maps_sigma_independent_pair.modal_dot_two : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.allMapsBase)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.allMapsBase)).HoldsAx Classicism.P.DotTwo.schemaIn

/-- `symmetric-two-object-all-maps-sigma-independent-pair`: □.2 holds. -/
def Models.symmetric_two_object_all_maps_sigma_independent_pair.necessary_modal_dot_two : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.allMapsBase)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.allMapsBase)).HoldsAx Classicism.P.NecDotTwo.schemaIn

/-- `symmetric-infinite-classes`: Relational Choice fails. -/
def Models.symmetric_infinite_classes.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.infClasses)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.infClasses)).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `symmetric-infinite-classes`: Axiom of Infinity (type e) holds. -/
def Models.symmetric_infinite_classes.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.infClasses)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.infClasses)).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `symmetric-infinite-classes`: BF holds. -/
def Models.symmetric_infinite_classes.barcan_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.infClasses)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.infClasses)).HoldsAx Classicism.P.Barcan.schemaIn

/-- `symmetric-infinite-classes`: Boolean Completeness holds. -/
def Models.symmetric_infinite_classes.boolean_completeness_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.infClasses)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.infClasses)).HoldsAx Classicism.P.BooleanCompleteness.schemaIn

/-- `symmetric-infinite-classes`: .3 fails. -/
def Models.symmetric_infinite_classes.modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.infClasses)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.infClasses)).HoldsAx Classicism.P.DotThree.schemaIn

/-- `symmetric-infinite-classes`: □.3 fails. -/
def Models.symmetric_infinite_classes.necessary_modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.infClasses)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.infClasses)).HoldsAx Classicism.P.NecDotThree.schemaIn

/-- `symmetric-infinite-classes`: □Axiom of Infinity (type e) holds. -/
def Models.symmetric_infinite_classes.necessary_axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.infClasses)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.infClasses)).HoldsAx Classicism.P.NecAxiomOfInfinityE.schemaIn

/-- `symmetric-infinite-classes`: No Pure Contingency holds. -/
def Models.symmetric_infinite_classes.no_pure_contingency_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.infClasses)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.infClasses)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.noContingency)

/-- `symmetric-infinite-classes`: Independence (signature Σ) fails. -/
def Models.symmetric_infinite_classes.independence_signature_r : Prop :=
  (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.infClasses)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.infClasses))).Admitted ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.infClasses)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.infClasses))).IsModel ∧ ¬ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.infClasses)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.infClasses))).HoldsAx (Classicism.Meta.AxiomSet.independence _)

/-- `symmetric-infinite-classes`: No Contingency (signature Σ) holds. -/
def Models.symmetric_infinite_classes.no_contingency_signature_r : Prop :=
  (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.infClasses)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.infClasses))).Admitted ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.infClasses)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.infClasses))).IsModel ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.infClasses)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.infClasses))).HoldsAx (Classicism.Meta.AxiomSet.noContingency _)

/-- `symmetric-infinite-classes-sigma-independent-pair`: Relational Choice fails. -/
def Models.symmetric_infinite_classes_sigma_independent_pair.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.infClasses)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.infClasses)).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `symmetric-infinite-classes-sigma-independent-pair`: Axiom of Infinity (type e) holds. -/
def Models.symmetric_infinite_classes_sigma_independent_pair.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.infClasses)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.infClasses)).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `symmetric-infinite-classes-sigma-independent-pair`: BF holds. -/
def Models.symmetric_infinite_classes_sigma_independent_pair.barcan_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.infClasses)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.infClasses)).HoldsAx Classicism.P.Barcan.schemaIn

/-- `symmetric-infinite-classes-sigma-independent-pair`: Boolean Completeness holds. -/
def Models.symmetric_infinite_classes_sigma_independent_pair.boolean_completeness_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.infClasses)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.infClasses)).HoldsAx Classicism.P.BooleanCompleteness.schemaIn

/-- `symmetric-infinite-classes-sigma-independent-pair`: .3 fails. -/
def Models.symmetric_infinite_classes_sigma_independent_pair.modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.infClasses)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.infClasses)).HoldsAx Classicism.P.DotThree.schemaIn

/-- `symmetric-infinite-classes-sigma-independent-pair`: □.3 fails. -/
def Models.symmetric_infinite_classes_sigma_independent_pair.necessary_modal_dot_three : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.infClasses)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.infClasses)).HoldsAx Classicism.P.NecDotThree.schemaIn

/-- `symmetric-infinite-classes-sigma-independent-pair`: □Axiom of Infinity (type e) holds. -/
def Models.symmetric_infinite_classes_sigma_independent_pair.necessary_axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.infClasses)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.infClasses)).HoldsAx Classicism.P.NecAxiomOfInfinityE.schemaIn

/-- `symmetric-infinite-classes-sigma-independent-pair`: No Pure Contingency holds. -/
def Models.symmetric_infinite_classes_sigma_independent_pair.no_pure_contingency_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.infClasses)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.infClasses)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.noContingency)

/-- `symmetric-permutations-infinite-classes`: Relational Choice fails. -/
def Models.symmetric_permutations_infinite_classes.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.permInfClasses)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.permInfClasses)).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `symmetric-permutations-infinite-classes`: Axiom of Infinity (type e) holds. -/
def Models.symmetric_permutations_infinite_classes.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.permInfClasses)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.permInfClasses)).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `symmetric-permutations-infinite-classes`: BF holds. -/
def Models.symmetric_permutations_infinite_classes.barcan_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.permInfClasses)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.permInfClasses)).HoldsAx Classicism.P.Barcan.schemaIn

/-- `symmetric-permutations-infinite-classes`: □Axiom of Infinity (type e) holds. -/
def Models.symmetric_permutations_infinite_classes.necessary_axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.permInfClasses)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.permInfClasses)).HoldsAx Classicism.P.NecAxiomOfInfinityE.schemaIn

/-- `symmetric-permutations-infinite-classes`: No Pure Contingency holds. -/
def Models.symmetric_permutations_infinite_classes.no_pure_contingency_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.permInfClasses)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.permInfClasses)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.noContingency)

/-- `symmetric-permutations-infinite-classes`: Independence (signature Σ) fails. -/
def Models.symmetric_permutations_infinite_classes.independence_signature_r : Prop :=
  (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.permInfClasses)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.permInfClasses))).Admitted ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.permInfClasses)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.permInfClasses))).IsModel ∧ ¬ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.permInfClasses)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.permInfClasses))).HoldsAx (Classicism.Meta.AxiomSet.independence _)

/-- `symmetric-permutations-infinite-classes`: No Contingency (signature Σ) holds. -/
def Models.symmetric_permutations_infinite_classes.no_contingency_signature_r : Prop :=
  (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.permInfClasses)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.permInfClasses))).Admitted ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.permInfClasses)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.permInfClasses))).IsModel ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.permInfClasses)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.permInfClasses))).HoldsAx (Classicism.Meta.AxiomSet.noContingency _)

/-- `symmetric-permutations-infinite-classes-sigma-independent-pair`: Relational Choice fails. -/
def Models.symmetric_permutations_infinite_classes_sigma_independent_pair.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.permInfClasses)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.permInfClasses)).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `symmetric-permutations-infinite-classes-sigma-independent-pair`: Axiom of Infinity (type e) holds. -/
def Models.symmetric_permutations_infinite_classes_sigma_independent_pair.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.permInfClasses)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.permInfClasses)).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `symmetric-permutations-infinite-classes-sigma-independent-pair`: BF holds. -/
def Models.symmetric_permutations_infinite_classes_sigma_independent_pair.barcan_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.permInfClasses)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.permInfClasses)).HoldsAx Classicism.P.Barcan.schemaIn

/-- `symmetric-permutations-infinite-classes-sigma-independent-pair`: □Axiom of Infinity (type e) holds. -/
def Models.symmetric_permutations_infinite_classes_sigma_independent_pair.necessary_axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.permInfClasses)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.permInfClasses)).HoldsAx Classicism.P.NecAxiomOfInfinityE.schemaIn

/-- `symmetric-permutations-infinite-classes-sigma-independent-pair`: No Pure Contingency holds. -/
def Models.symmetric_permutations_infinite_classes_sigma_independent_pair.no_pure_contingency_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.permInfClasses)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.permInfClasses)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.noContingency)

/-- `symmetric-class-reflecting-surjections`: Relational Choice fails. -/
def Models.symmetric_class_reflecting_surjections.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.classReflect)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.classReflect)).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `symmetric-class-reflecting-surjections`: Axiom of Infinity (type e) holds. -/
def Models.symmetric_class_reflecting_surjections.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.classReflect)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.classReflect)).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `symmetric-class-reflecting-surjections`: BF holds. -/
def Models.symmetric_class_reflecting_surjections.barcan_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.classReflect)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.classReflect)).HoldsAx Classicism.P.Barcan.schemaIn

/-- `symmetric-class-reflecting-surjections`: □Axiom of Infinity (type e) holds. -/
def Models.symmetric_class_reflecting_surjections.necessary_axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.classReflect)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.classReflect)).HoldsAx Classicism.P.NecAxiomOfInfinityE.schemaIn

/-- `symmetric-class-reflecting-surjections`: No Pure Contingency holds. -/
def Models.symmetric_class_reflecting_surjections.no_pure_contingency_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.classReflect)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.classReflect)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.noContingency)

/-- `symmetric-class-reflecting-surjections`: Independence (signature Σ) fails. -/
def Models.symmetric_class_reflecting_surjections.independence_signature_r : Prop :=
  (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.classReflect)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.classReflect))).Admitted ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.classReflect)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.classReflect))).IsModel ∧ ¬ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.classReflect)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.classReflect))).HoldsAx (Classicism.Meta.AxiomSet.independence _)

/-- `symmetric-class-reflecting-surjections`: No Contingency (signature Σ) holds. -/
def Models.symmetric_class_reflecting_surjections.no_contingency_signature_r : Prop :=
  (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.classReflect)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.classReflect))).Admitted ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.classReflect)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.classReflect))).IsModel ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.classReflect)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.classReflect))).HoldsAx (Classicism.Meta.AxiomSet.noContingency _)

/-- `symmetric-class-reflecting-surjections-sigma-independent-pair`: Relational Choice fails. -/
def Models.symmetric_class_reflecting_surjections_sigma_independent_pair.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.classReflect)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.classReflect)).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `symmetric-class-reflecting-surjections-sigma-independent-pair`: Axiom of Infinity (type e) holds. -/
def Models.symmetric_class_reflecting_surjections_sigma_independent_pair.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.classReflect)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.classReflect)).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `symmetric-class-reflecting-surjections-sigma-independent-pair`: BF holds. -/
def Models.symmetric_class_reflecting_surjections_sigma_independent_pair.barcan_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.classReflect)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.classReflect)).HoldsAx Classicism.P.Barcan.schemaIn

/-- `symmetric-class-reflecting-surjections-sigma-independent-pair`: □Axiom of Infinity (type e) holds. -/
def Models.symmetric_class_reflecting_surjections_sigma_independent_pair.necessary_axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.classReflect)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.classReflect)).HoldsAx Classicism.P.NecAxiomOfInfinityE.schemaIn

/-- `symmetric-class-reflecting-surjections-sigma-independent-pair`: No Pure Contingency holds. -/
def Models.symmetric_class_reflecting_surjections_sigma_independent_pair.no_pure_contingency_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.classReflect)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.classReflect)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.noContingency)

/-- `symmetric-entrance-qualitative-links`: Independence (signature Σ) fails. -/
def Models.symmetric_entrance_qualitative_links.independence_signature_r : Prop :=
  (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.FixedPointEntrance.Qualitative.model) (Classicism.Meta.Intensional.FixedPointEntrance.Qualitative.isModel)).Admitted ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.FixedPointEntrance.Qualitative.model) (Classicism.Meta.Intensional.FixedPointEntrance.Qualitative.isModel)).IsModel ∧ ¬ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.FixedPointEntrance.Qualitative.model) (Classicism.Meta.Intensional.FixedPointEntrance.Qualitative.isModel)).HoldsAx (Classicism.Meta.AxiomSet.independence _)

/-- `symmetric-entrance-qualitative-links-sigma-true-atom`: Relational Choice holds. -/
def Models.symmetric_entrance_qualitative_links_sigma_true_atom.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.FixedPointEntrance.Qualitative.model).IsModel ∧ (Classicism.Meta.Intensional.FixedPointEntrance.Qualitative.model).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `symmetric-entrance-qualitative-links-sigma-true-atom`: BF (type t) fails. -/
def Models.symmetric_entrance_qualitative_links_sigma_true_atom.barcan_t : Prop :=
  (Classicism.Meta.Intensional.FixedPointEntrance.Qualitative.model).IsModel ∧ ¬ (Classicism.Meta.Intensional.FixedPointEntrance.Qualitative.model).HoldsAx Classicism.P.BarcanT.schemaIn

/-- `symmetric-finite-compression-entrance`: Relational Choice fails. -/
def Models.symmetric_finite_compression_entrance.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.FiniteCompression.base Classicism.Meta.Intensional.FiniteCompression.A)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.FiniteCompression.base Classicism.Meta.Intensional.FiniteCompression.A)).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `symmetric-finite-compression-entrance`: Axiom of Infinity (type e) holds. -/
def Models.symmetric_finite_compression_entrance.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.FiniteCompression.base Classicism.Meta.Intensional.FiniteCompression.A)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.FiniteCompression.base Classicism.Meta.Intensional.FiniteCompression.A)).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `symmetric-finite-compression-entrance`: Axiom of Infinity (type t) holds. -/
def Models.symmetric_finite_compression_entrance.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.FiniteCompression.base Classicism.Meta.Intensional.FiniteCompression.A)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.FiniteCompression.base Classicism.Meta.Intensional.FiniteCompression.A)).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `symmetric-finite-compression-entrance`: Boolean Completeness holds. -/
def Models.symmetric_finite_compression_entrance.boolean_completeness_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.FiniteCompression.base Classicism.Meta.Intensional.FiniteCompression.A)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.FiniteCompression.base Classicism.Meta.Intensional.FiniteCompression.A)).HoldsAx Classicism.P.BooleanCompleteness.schemaIn

/-- `symmetric-finite-compression-entrance`: Independence (signature Σ) fails. -/
def Models.symmetric_finite_compression_entrance.independence_signature_r : Prop :=
  (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.FiniteCompression.base Classicism.Meta.Intensional.FiniteCompression.A)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.FiniteCompression.base Classicism.Meta.Intensional.FiniteCompression.A))).Admitted ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.FiniteCompression.base Classicism.Meta.Intensional.FiniteCompression.A)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.FiniteCompression.base Classicism.Meta.Intensional.FiniteCompression.A))).IsModel ∧ ¬ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.FiniteCompression.base Classicism.Meta.Intensional.FiniteCompression.A)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.FiniteCompression.base Classicism.Meta.Intensional.FiniteCompression.A))).HoldsAx (Classicism.Meta.AxiomSet.independence _)

/-- `symmetric-finite-compression-entrance-sigma-independent-pair`: Tame Rigidity holds. -/
def Models.symmetric_finite_compression_entrance_sigma_independent_pair.tame_rigidity_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.FiniteCompression.base Classicism.Meta.Intensional.FiniteCompression.A)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.FiniteCompression.base Classicism.Meta.Intensional.FiniteCompression.A)).HoldsAx Classicism.P.TameRigidity.schemaIn

/-- `symmetric-finite-compression-entrance-sigma-independent-pair`: Rigid Power holds. -/
def Models.symmetric_finite_compression_entrance_sigma_independent_pair.rigid_power_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.FiniteCompression.base Classicism.Meta.Intensional.FiniteCompression.A)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.FiniteCompression.base Classicism.Meta.Intensional.FiniteCompression.A)).HoldsAx Classicism.P.RigidPower.schemaIn

/-- `symmetric-finite-compression-entrance-sigma-independent-pair`: Weakly Rigid Power fails. -/
def Models.symmetric_finite_compression_entrance_sigma_independent_pair.weakly_rigid_power_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.FiniteCompression.base Classicism.Meta.Intensional.FiniteCompression.A)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.FiniteCompression.base Classicism.Meta.Intensional.FiniteCompression.A)).HoldsAx Classicism.P.WeaklyRigidPower.schemaIn

/-- `symmetric-finite-compression-entrance-sigma-independent-pair`: Relational Choice fails. -/
def Models.symmetric_finite_compression_entrance_sigma_independent_pair.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.FiniteCompression.base Classicism.Meta.Intensional.FiniteCompression.A)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.FiniteCompression.base Classicism.Meta.Intensional.FiniteCompression.A)).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `symmetric-finite-compression-entrance-sigma-independent-pair`: Axiom of Infinity (type e) holds. -/
def Models.symmetric_finite_compression_entrance_sigma_independent_pair.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.FiniteCompression.base Classicism.Meta.Intensional.FiniteCompression.A)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.FiniteCompression.base Classicism.Meta.Intensional.FiniteCompression.A)).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `symmetric-finite-compression-entrance-sigma-independent-pair`: Axiom of Infinity (type t) holds. -/
def Models.symmetric_finite_compression_entrance_sigma_independent_pair.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.FiniteCompression.base Classicism.Meta.Intensional.FiniteCompression.A)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.FiniteCompression.base Classicism.Meta.Intensional.FiniteCompression.A)).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `symmetric-finite-compression-entrance-sigma-independent-pair`: Boolean Completeness holds. -/
def Models.symmetric_finite_compression_entrance_sigma_independent_pair.boolean_completeness_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.FiniteCompression.base Classicism.Meta.Intensional.FiniteCompression.A)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.FiniteCompression.base Classicism.Meta.Intensional.FiniteCompression.A)).HoldsAx Classicism.P.BooleanCompleteness.schemaIn

/-- `symmetric-recurrent-colours`: Relational Choice fails. -/
def Models.symmetric_recurrent_colours.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.colourBase)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.colourBase)).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `symmetric-recurrent-colours`: Axiom of Infinity (type e) holds. -/
def Models.symmetric_recurrent_colours.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.colourBase)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.colourBase)).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `symmetric-recurrent-colours`: Axiom of Infinity (type t) holds. -/
def Models.symmetric_recurrent_colours.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.colourBase)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.colourBase)).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `symmetric-recurrent-colours`: BF holds. -/
def Models.symmetric_recurrent_colours.barcan_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.colourBase)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.colourBase)).HoldsAx Classicism.P.Barcan.schemaIn

/-- `symmetric-recurrent-colours`: Boolean Completeness holds. -/
def Models.symmetric_recurrent_colours.boolean_completeness_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.colourBase)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.colourBase)).HoldsAx Classicism.P.BooleanCompleteness.schemaIn

/-- `symmetric-recurrent-colours`: Independence (signature Σ) fails. -/
def Models.symmetric_recurrent_colours.independence_signature_r : Prop :=
  (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.colourBase)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.colourBase))).Admitted ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.colourBase)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.colourBase))).IsModel ∧ ¬ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.colourBase)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.colourBase))).HoldsAx (Classicism.Meta.AxiomSet.independence _)

/-- `symmetric-recurrent-colours-sigma-independent-pair`: Relational Choice fails. -/
def Models.symmetric_recurrent_colours_sigma_independent_pair.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.colourBase)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.colourBase)).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `symmetric-recurrent-colours-sigma-independent-pair`: Axiom of Infinity (type e) holds. -/
def Models.symmetric_recurrent_colours_sigma_independent_pair.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.colourBase)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.colourBase)).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `symmetric-recurrent-colours-sigma-independent-pair`: Axiom of Infinity (type t) holds. -/
def Models.symmetric_recurrent_colours_sigma_independent_pair.axiom_of_infinity_t : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.colourBase)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.colourBase)).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `symmetric-recurrent-colours-sigma-independent-pair`: BF holds. -/
def Models.symmetric_recurrent_colours_sigma_independent_pair.barcan_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.colourBase)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.colourBase)).HoldsAx Classicism.P.Barcan.schemaIn

/-- `symmetric-recurrent-colours-sigma-independent-pair`: Boolean Completeness holds. -/
def Models.symmetric_recurrent_colours_sigma_independent_pair.boolean_completeness_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.colourBase)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.colourBase)).HoldsAx Classicism.P.BooleanCompleteness.schemaIn

/-- `symmetric-old-new-individuals`: Relational Choice fails. -/
def Models.symmetric_old_new_individuals.relational_choice_r : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.OldNew.base)).IsModel ∧ ¬ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.OldNew.base)).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `symmetric-old-new-individuals`: Axiom of Infinity (type e) holds. -/
def Models.symmetric_old_new_individuals.axiom_of_infinity_e : Prop :=
  (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.OldNew.base)).IsModel ∧ (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.OldNew.base)).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `symmetric-old-new-individuals`: Independence (signature Σ) fails. -/
def Models.symmetric_old_new_individuals.independence_signature_r : Prop :=
  (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.OldNew.base)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.OldNew.base))).Admitted ∧ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.OldNew.base)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.OldNew.base))).IsModel ∧ ¬ (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.OldNew.base)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.OldNew.base))).HoldsAx (Classicism.Meta.AxiomSet.independence _)

/-- argument `barcan-d6`: BF holds in every model meeting its conditions. -/
def Arguments.barcan_d6.barcan_r : Prop :=
  ∀ {Sig : Classicism.Meta.Signature} {C : Type} [CategoryTheory.SmallCategory C] (A : Classicism.Meta.Intensional.Premodel Sig C), A.IsModel → Classicism.Meta.Intensional.Premodel.D6Surjective A → (A).HoldsAx Classicism.P.Barcan.schemaIn

/-- argument `coherent-retractions`: Gallin Extensional Comprehension holds in every model meeting its conditions. -/
def Arguments.coherent_retractions.gallin_extensional_comprehension_r : Prop :=
  ∀ {Sig : Classicism.Meta.Signature} {C : Type} [CategoryTheory.SmallCategory C] (A : Classicism.Meta.Intensional.Premodel Sig C), A.IsModel → Classicism.Meta.Intensional.Premodel.Full A → Classicism.Meta.Intensional.Premodel.CoherentRetractions A → (A).HoldsAx Classicism.P.GallinExtensionalComprehension.schemaIn

/-- argument `comparable-dot-three`: .3 holds in every model meeting its conditions. -/
def Arguments.comparable_dot_three.modal_dot_three : Prop :=
  ∀ {Sig : Classicism.Meta.Signature} {C : Type} [CategoryTheory.SmallCategory C] (A : Classicism.Meta.Intensional.Premodel Sig C), A.IsModel → Classicism.Meta.Intensional.Premodel.ComparableArrows A → (A).HoldsAx Classicism.P.DotThree.schemaIn

/-- argument `comparable-necessary-dot-three`: □.3 holds in every model meeting its conditions. -/
def Arguments.comparable_necessary_dot_three.necessary_modal_dot_three : Prop :=
  ∀ {Sig : Classicism.Meta.Signature} {C : Type} [CategoryTheory.SmallCategory C] (A : Classicism.Meta.Intensional.Premodel Sig C), A.IsModel → Classicism.Meta.Intensional.Premodel.ComparableArrowsEverywhere A → (A).HoldsAx Classicism.P.NecDotThree.schemaIn

/-- argument `crossing-persistent-dot-three`: .3 fails in every model meeting its conditions. -/
def Arguments.crossing_persistent_dot_three.modal_dot_three : Prop :=
  ∀ {Sig : Classicism.Meta.Signature} {C : Type} [CategoryTheory.SmallCategory C] (A : Classicism.Meta.Intensional.Premodel Sig C), A.IsModel → Classicism.Meta.Intensional.Premodel.CrossingPersistentPropositions A → ¬ (A).HoldsAx Classicism.P.DotThree.schemaIn

/-- argument `crossing-persistent-necessary-dot-three`: □.3 fails in every model meeting its conditions. -/
def Arguments.crossing_persistent_necessary_dot_three.necessary_modal_dot_three : Prop :=
  ∀ {Sig : Classicism.Meta.Signature} {C : Type} [CategoryTheory.SmallCategory C] (A : Classicism.Meta.Intensional.Premodel Sig C), A.IsModel → Classicism.Meta.Intensional.Premodel.CrossingPersistentPropositionsSomewhere A → ¬ (A).HoldsAx Classicism.P.NecDotThree.schemaIn

/-- argument `dead-end-mckinsey`: McKinsey holds in every model meeting its conditions. -/
def Arguments.dead_end_mckinsey.mckinsey : Prop :=
  ∀ {Sig : Classicism.Meta.Signature} {C : Type} [CategoryTheory.SmallCategory C] (A : Classicism.Meta.Intensional.Premodel Sig C), A.IsModel → Classicism.Meta.Intensional.Premodel.DeadEndArrow A → (A).HoldsAx Classicism.P.McKinsey.schemaIn

/-- argument `dead-end-necessary-mckinsey`: □McKinsey holds in every model meeting its conditions. -/
def Arguments.dead_end_necessary_mckinsey.necessary_mckinsey : Prop :=
  ∀ {Sig : Classicism.Meta.Signature} {C : Type} [CategoryTheory.SmallCategory C] (A : Classicism.Meta.Intensional.Premodel Sig C), A.IsModel → Classicism.Meta.Intensional.Premodel.DeadEndArrowsEverywhere A → (A).HoldsAx Classicism.P.NecMcKinsey.schemaIn

/-- argument `directed-dot-two`: .2 holds in every model meeting its conditions. -/
def Arguments.directed_dot_two.modal_dot_two : Prop :=
  ∀ {Sig : Classicism.Meta.Signature} {C : Type} [CategoryTheory.SmallCategory C] (A : Classicism.Meta.Intensional.Premodel Sig C), A.IsModel → Classicism.Meta.Intensional.Premodel.DirectedArrows A → (A).HoldsAx Classicism.P.DotTwo.schemaIn

/-- argument `directed-necessary-dot-two`: □.2 holds in every model meeting its conditions. -/
def Arguments.directed_necessary_dot_two.necessary_modal_dot_two : Prop :=
  ∀ {Sig : Classicism.Meta.Signature} {C : Type} [CategoryTheory.SmallCategory C] (A : Classicism.Meta.Intensional.Premodel Sig C), A.IsModel → Classicism.Meta.Intensional.Premodel.DirectedArrowsEverywhere A → (A).HoldsAx Classicism.P.NecDotTwo.schemaIn

/-- argument `disjoint-persistent-dot-two`: .2 fails in every model meeting its conditions. -/
def Arguments.disjoint_persistent_dot_two.modal_dot_two : Prop :=
  ∀ {Sig : Classicism.Meta.Signature} {C : Type} [CategoryTheory.SmallCategory C] (A : Classicism.Meta.Intensional.Premodel Sig C), A.IsModel → Classicism.Meta.Intensional.Premodel.DisjointPersistentPropositions A → ¬ (A).HoldsAx Classicism.P.DotTwo.schemaIn

/-- argument `disjoint-persistent-necessary-dot-two`: □.2 fails in every model meeting its conditions. -/
def Arguments.disjoint_persistent_necessary_dot_two.necessary_modal_dot_two : Prop :=
  ∀ {Sig : Classicism.Meta.Signature} {C : Type} [CategoryTheory.SmallCategory C] (A : Classicism.Meta.Intensional.Premodel Sig C), A.IsModel → Classicism.Meta.Intensional.Premodel.DisjointPersistentPropositionsSomewhere A → ¬ (A).HoldsAx Classicism.P.NecDotTwo.schemaIn

/-- argument `eventually-fixed-mckinsey-dot-two`: McKinsey holds in every model meeting its conditions. -/
def Arguments.eventually_fixed_mckinsey_dot_two.mckinsey : Prop :=
  ∀ {Sig : Classicism.Meta.Signature} {C : Type} [CategoryTheory.SmallCategory C] (A : Classicism.Meta.Intensional.Premodel Sig C), A.IsModel → Classicism.Meta.Intensional.Premodel.EventuallyFixedOnFiniteSets A → (A).HoldsAx Classicism.P.McKinsey.schemaIn

/-- argument `eventually-fixed-mckinsey-dot-two`: .2 holds in every model meeting its conditions. -/
def Arguments.eventually_fixed_mckinsey_dot_two.modal_dot_two : Prop :=
  ∀ {Sig : Classicism.Meta.Signature} {C : Type} [CategoryTheory.SmallCategory C] (A : Classicism.Meta.Intensional.Premodel Sig C), A.IsModel → Classicism.Meta.Intensional.Premodel.EventuallyFixedOnFiniteSets A → (A).HoldsAx Classicism.P.DotTwo.schemaIn

/-- argument `fewer-propositions-after`: B for pure sentences fails in every model meeting its conditions. -/
def Arguments.fewer_propositions_after.pure_b_r : Prop :=
  ∀ {Sig : Classicism.Meta.Signature} {C : Type} [CategoryTheory.SmallCategory C] (A : Classicism.Meta.Intensional.Premodel Sig C), A.IsModel → Classicism.Meta.Intensional.Premodel.FewerPropositionsAfter A → ¬ (A).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.signatureB)

/-- argument `finitely-many-propositions-everywhere`: Possible Infinity (type t) fails in every model meeting its conditions. -/
def Arguments.finitely_many_propositions_everywhere.possible_infinity_t : Prop :=
  ∀ {Sig : Classicism.Meta.Signature} {C : Type} [CategoryTheory.SmallCategory C] (A : Classicism.Meta.Intensional.Premodel Sig C), A.IsModel → Classicism.Meta.Intensional.Premodel.FinitelyManyPropositionsEverywhere A → ¬ (A).HoldsAx Classicism.P.PossibleInfinityT.schemaIn

/-- argument `finitely-many-propositions`: Infinity Schema (type t) fails in every model meeting its conditions. -/
def Arguments.finitely_many_propositions.infinity_t : Prop :=
  ∀ {Sig : Classicism.Meta.Signature} {C : Type} [CategoryTheory.SmallCategory C] (A : Classicism.Meta.Intensional.Premodel Sig C), A.IsModel → Classicism.Meta.Intensional.Premodel.Full A → Classicism.Meta.Intensional.Premodel.FinitelyManyPropositions A → ¬ (A).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- argument `finitely-many-propositions`: Axiom of Infinity (type t) fails in every model meeting its conditions. -/
def Arguments.finitely_many_propositions.axiom_of_infinity_t : Prop :=
  ∀ {Sig : Classicism.Meta.Signature} {C : Type} [CategoryTheory.SmallCategory C] (A : Classicism.Meta.Intensional.Premodel Sig C), A.IsModel → Classicism.Meta.Intensional.Premodel.Full A → Classicism.Meta.Intensional.Premodel.FinitelyManyPropositions A → ¬ (A).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- argument `full-atomicity`: □Atomicity holds in every model meeting its conditions. -/
def Arguments.full_atomicity.necessary_atomicity_r : Prop :=
  ∀ {Sig : Classicism.Meta.Signature} {C : Type} [CategoryTheory.SmallCategory C] (A : Classicism.Meta.Intensional.Premodel Sig C), A.IsModel → Classicism.Meta.Intensional.Premodel.Full A → (A).HoldsAx Classicism.P.NecAtomicity.schemaIn

/-- argument `full-epic-barcan`: □BF holds in every model meeting its conditions. -/
def Arguments.full_epic_barcan.necessary_barcan_r : Prop :=
  ∀ {Sig : Classicism.Meta.Signature} {C : Type} [CategoryTheory.SmallCategory C] (A : Classicism.Meta.Intensional.Premodel Sig C), A.IsModel → Classicism.Meta.Intensional.Premodel.Full A → Classicism.Meta.Intensional.Premodel.EpicArrows A → (A).HoldsAx Classicism.P.NecBarcan.schemaIn

/-- argument `full-rigid-comprehension`: □Rigid Comprehension holds in every model meeting its conditions. -/
def Arguments.full_rigid_comprehension.necessary_rigid_comprehension_r : Prop :=
  ∀ {Sig : Classicism.Meta.Signature} {C : Type} [CategoryTheory.SmallCategory C] (A : Classicism.Meta.Intensional.Premodel Sig C), A.IsModel → Classicism.Meta.Intensional.Premodel.Full A → (A).HoldsAx Classicism.P.NecRigidComprehension.schemaIn

/-- argument `incomparable-dot-three`: .3 fails in every model meeting its conditions. -/
def Arguments.incomparable_dot_three.modal_dot_three : Prop :=
  ∀ {Sig : Classicism.Meta.Signature} {C : Type} [CategoryTheory.SmallCategory C] (A : Classicism.Meta.Intensional.Premodel Sig C), A.IsModel → Classicism.Meta.Intensional.Premodel.Full A → Classicism.Meta.Intensional.Premodel.IncomparableArrows A → ¬ (A).HoldsAx Classicism.P.DotThree.schemaIn

/-- argument `incomparable-necessary-dot-three`: □.3 fails in every model meeting its conditions. -/
def Arguments.incomparable_necessary_dot_three.necessary_modal_dot_three : Prop :=
  ∀ {Sig : Classicism.Meta.Signature} {C : Type} [CategoryTheory.SmallCategory C] (A : Classicism.Meta.Intensional.Premodel Sig C), A.IsModel → Classicism.Meta.Intensional.Premodel.Full A → Classicism.Meta.Intensional.Premodel.IncomparableArrowsSomewhere A → ¬ (A).HoldsAx Classicism.P.NecDotThree.schemaIn

/-- argument `infinitely-many-individuals`: Axiom of Infinity (type e) holds in every model meeting its conditions. -/
def Arguments.infinitely_many_individuals.axiom_of_infinity_e : Prop :=
  ∀ {Sig : Classicism.Meta.Signature} {C : Type} [CategoryTheory.SmallCategory C] (A : Classicism.Meta.Intensional.Premodel Sig C), A.IsModel → Classicism.Meta.Intensional.Premodel.ExtFull A → Classicism.Meta.Intensional.Premodel.InfinitelyManyIndividuals A → (A).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- argument `infinitely-many-individuals`: Infinity Schema (type e) holds in every model meeting its conditions. -/
def Arguments.infinitely_many_individuals.infinity_e : Prop :=
  ∀ {Sig : Classicism.Meta.Signature} {C : Type} [CategoryTheory.SmallCategory C] (A : Classicism.Meta.Intensional.Premodel Sig C), A.IsModel → Classicism.Meta.Intensional.Premodel.ExtFull A → Classicism.Meta.Intensional.Premodel.InfinitelyManyIndividuals A → (A).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- argument `infinitely-many-propositions`: Axiom of Infinity (type t) holds in every model meeting its conditions. -/
def Arguments.infinitely_many_propositions.axiom_of_infinity_t : Prop :=
  ∀ {Sig : Classicism.Meta.Signature} {C : Type} [CategoryTheory.SmallCategory C] (A : Classicism.Meta.Intensional.Premodel Sig C), A.IsModel → Classicism.Meta.Intensional.Premodel.ExtFull A → Classicism.Meta.Intensional.Premodel.InfinitelyManyPropositions A → (A).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- argument `infinitely-many-propositions`: Infinity Schema (type t) holds in every model meeting its conditions. -/
def Arguments.infinitely_many_propositions.infinity_t : Prop :=
  ∀ {Sig : Classicism.Meta.Signature} {C : Type} [CategoryTheory.SmallCategory C] (A : Classicism.Meta.Intensional.Premodel Sig C), A.IsModel → Classicism.Meta.Intensional.Premodel.ExtFull A → Classicism.Meta.Intensional.Premodel.InfinitelyManyPropositions A → (A).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityT)

/-- argument `intensional-choice-well-ordering`: □Intensional Choice holds in every model meeting its conditions. -/
def Arguments.intensional_choice_well_ordering.necessary_intensional_choice_r : Prop :=
  ∀ {Sig : Classicism.Meta.Signature} {C : Type} [CategoryTheory.SmallCategory C] (A : Classicism.Meta.Intensional.Premodel Sig C), A.IsModel → Classicism.Meta.Intensional.Premodel.CodomainIntensions A → (A).HoldsAx Classicism.P.NecIntensionalChoice.schemaIn

/-- argument `invertible-arrows`: □ND holds in every model meeting its conditions. -/
def Arguments.invertible_arrows.necessary_distinctness_necessary_r : Prop :=
  ∀ {Sig : Classicism.Meta.Signature} {C : Type} [CategoryTheory.SmallCategory C] (A : Classicism.Meta.Intensional.Premodel Sig C), A.IsModel → Classicism.Meta.Intensional.Premodel.InvertibleArrows A → (A).HoldsAx Classicism.P.NecNecessityOfDistinctness.schemaIn

/-- argument `invertible-arrows`: □BF holds in every model meeting its conditions. -/
def Arguments.invertible_arrows.necessary_barcan_r : Prop :=
  ∀ {Sig : Classicism.Meta.Signature} {C : Type} [CategoryTheory.SmallCategory C] (A : Classicism.Meta.Intensional.Premodel Sig C), A.IsModel → Classicism.Meta.Intensional.Premodel.InvertibleArrows A → (A).HoldsAx Classicism.P.NecBarcan.schemaIn

/-- argument `maximal-partial-order-grz`: Grz holds in every model meeting its conditions. -/
def Arguments.maximal_partial_order_grz.grz : Prop :=
  ∀ {Sig : Classicism.Meta.Signature} {C : Type} [CategoryTheory.SmallCategory C] (A : Classicism.Meta.Intensional.Premodel Sig C), A.IsModel → Classicism.Meta.Intensional.Premodel.MaximalPartialOrder A → (A).HoldsAx Classicism.P.Grz.schemaIn

/-- argument `maximal-partial-order-necessary-grz`: □Grz holds in every model meeting its conditions. -/
def Arguments.maximal_partial_order_necessary_grz.necessary_grz : Prop :=
  ∀ {Sig : Classicism.Meta.Signature} {C : Type} [CategoryTheory.SmallCategory C] (A : Classicism.Meta.Intensional.Premodel Sig C), A.IsModel → Classicism.Meta.Intensional.Premodel.MaximalPartialOrderEverywhere A → (A).HoldsAx Classicism.P.NecGrz.schemaIn

/-- argument `maximal-preorder-up-to-symmetry-grz`: Grz holds in every model meeting its conditions. -/
def Arguments.maximal_preorder_up_to_symmetry_grz.grz : Prop :=
  ∀ {Sig : Classicism.Meta.Signature} {C : Type} [CategoryTheory.SmallCategory C] (A : Classicism.Meta.Intensional.Premodel Sig C), A.IsModel → Classicism.Meta.Intensional.Premodel.MaximalPreorderUpToSymmetry A → (A).HoldsAx Classicism.P.Grz.schemaIn

/-- argument `maximal-preorder-up-to-symmetry-necessary-grz`: □Grz holds in every model meeting its conditions. -/
def Arguments.maximal_preorder_up_to_symmetry_necessary_grz.necessary_grz : Prop :=
  ∀ {Sig : Classicism.Meta.Signature} {C : Type} [CategoryTheory.SmallCategory C] (A : Classicism.Meta.Intensional.Premodel Sig C), A.IsModel → Classicism.Meta.Intensional.Premodel.MaximalPreorderUpToSymmetryEverywhere A → (A).HoldsAx Classicism.P.NecGrz.schemaIn

/-- argument `nd-necessity-isolated-actual-world`: Truths are ND-necessary holds in every model meeting its conditions. -/
def Arguments.nd_necessity_isolated_actual_world.truths_are_nd_necessary : Prop :=
  ∀ {Sig : Classicism.Meta.Signature} {C : Type} [CategoryTheory.SmallCategory C] (A : Classicism.Meta.Intensional.Premodel Sig C), A.IsModel → Classicism.Meta.Intensional.Premodel.ActualWorldIsolated A → (A).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- argument `nd-necessity-returning-arrow`: Truths are ND-necessary fails in every model meeting its conditions. -/
def Arguments.nd_necessity_returning_arrow.truths_are_nd_necessary : Prop :=
  ∀ {Sig : Classicism.Meta.Signature} {C : Type} [CategoryTheory.SmallCategory C] (A : Classicism.Meta.Intensional.Premodel Sig C), A.IsModel → Classicism.Meta.Intensional.Premodel.Full A → Classicism.Meta.Intensional.Premodel.ReturningArrow A → ¬ (A).HoldsAx Classicism.P.TruthsAreNDNecessary.schemaIn

/-- argument `necessary-axiom-of-infinity-individuals`: □Axiom of Infinity (type e) holds in every model meeting its conditions. -/
def Arguments.necessary_axiom_of_infinity_individuals.necessary_axiom_of_infinity_e : Prop :=
  ∀ {Sig : Classicism.Meta.Signature} {C : Type} [CategoryTheory.SmallCategory C] (A : Classicism.Meta.Intensional.Premodel Sig C), A.IsModel → Classicism.Meta.Intensional.Premodel.FiniteExtensionPropertiesEverywhere A → Classicism.Meta.Intensional.Premodel.InfinitelyManyIndividualsEverywhere A → (A).HoldsAx Classicism.P.NecAxiomOfInfinityE.schemaIn

/-- argument `necessary-axiom-of-infinity-propositions`: □Axiom of Infinity (type t) holds in every model meeting its conditions. -/
def Arguments.necessary_axiom_of_infinity_propositions.necessary_axiom_of_infinity_t : Prop :=
  ∀ {Sig : Classicism.Meta.Signature} {C : Type} [CategoryTheory.SmallCategory C] (A : Classicism.Meta.Intensional.Premodel Sig C), A.IsModel → Classicism.Meta.Intensional.Premodel.FiniteExtensionPropertiesEverywhere A → Classicism.Meta.Intensional.Premodel.InfinitelyManyPropositionsEverywhere A → (A).HoldsAx Classicism.P.NecAxiomOfInfinityT.schemaIn

/-- argument `necessary-relational-choice-codomain-intensions`: □Relational Choice holds in every model meeting its conditions. -/
def Arguments.necessary_relational_choice_codomain_intensions.necessary_relational_choice_r : Prop :=
  ∀ {Sig : Classicism.Meta.Signature} {C : Type} [CategoryTheory.SmallCategory C] (A : Classicism.Meta.Intensional.Premodel Sig C), A.IsModel → Classicism.Meta.Intensional.Premodel.CodomainIntensions A → (A).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- argument `necessary-relational-choice-codomain-intensions`: □Transversal Choice holds in every model meeting its conditions. -/
def Arguments.necessary_relational_choice_codomain_intensions.necessary_transversal_choice_r : Prop :=
  ∀ {Sig : Classicism.Meta.Signature} {C : Type} [CategoryTheory.SmallCategory C] (A : Classicism.Meta.Intensional.Premodel Sig C), A.IsModel → Classicism.Meta.Intensional.Premodel.CodomainIntensions A → (A).HoldsAx Classicism.P.NecTransversalChoice.schemaIn

/-- argument `no-pure-contingency-one-object`: No Pure Contingency holds in every model meeting its conditions. -/
def Arguments.no_pure_contingency_one_object.no_pure_contingency_r : Prop :=
  ∀ {Sig : Classicism.Meta.Signature} {C : Type} [CategoryTheory.SmallCategory C] (A : Classicism.Meta.Intensional.Premodel Sig C), A.IsModel → Classicism.Meta.Intensional.Premodel.OneObject A → (A).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.noContingency)

/-- argument `non-increasing-grz`: Grz holds in every model meeting its conditions. -/
def Arguments.non_increasing_grz.grz : Prop :=
  ∀ {Sig : Classicism.Meta.Signature} {C : Type} [CategoryTheory.SmallCategory C] (A : Classicism.Meta.Intensional.Premodel Sig C), A.IsModel → Classicism.Meta.Intensional.Premodel.NonIncreasingArrows A → (A).HoldsAx Classicism.P.Grz.schemaIn

/-- argument `nonepic-strong-atomicity`: Strong Atomicity (type t) fails in every model meeting its conditions. -/
def Arguments.nonepic_strong_atomicity.strong_atomicity_t : Prop :=
  ∀ {Sig : Classicism.Meta.Signature} {C : Type} [CategoryTheory.SmallCategory C] (A : Classicism.Meta.Intensional.Premodel Sig C), A.IsModel → Classicism.Meta.Intensional.Premodel.Full A → Classicism.Meta.Intensional.Premodel.NonepicArrow A → ¬ (A).HoldsAx Classicism.P.StrongAtomicityT.schemaIn

/-- argument `nonidentity-arrow`: Fregean Axiom fails in every model meeting its conditions. -/
def Arguments.nonidentity_arrow.fregean_axiom : Prop :=
  ∀ {Sig : Classicism.Meta.Signature} {C : Type} [CategoryTheory.SmallCategory C] (A : Classicism.Meta.Intensional.Premodel Sig C), A.IsModel → Classicism.Meta.Intensional.Premodel.Full A → Classicism.Meta.Intensional.Premodel.NonidentityArrow A → ¬ (A).HoldsAx Classicism.P.FregeanAxiom.schemaIn

/-- argument `one-individual`: Infinity Schema (type e) fails in every model meeting its conditions. -/
def Arguments.one_individual.infinity_e : Prop :=
  ∀ {Sig : Classicism.Meta.Signature} {C : Type} [CategoryTheory.SmallCategory C] (A : Classicism.Meta.Intensional.Premodel Sig C), A.IsModel → Classicism.Meta.Intensional.Premodel.OneIndividual A → ¬ (A).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- argument `one-individual`: Axiom of Infinity (type e) fails in every model meeting its conditions. -/
def Arguments.one_individual.axiom_of_infinity_e : Prop :=
  ∀ {Sig : Classicism.Meta.Signature} {C : Type} [CategoryTheory.SmallCategory C] (A : Classicism.Meta.Intensional.Premodel Sig C), A.IsModel → Classicism.Meta.Intensional.Premodel.OneIndividual A → ¬ (A).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- argument `one-individual`: Possible Infinity (type e) fails in every model meeting its conditions. -/
def Arguments.one_individual.possible_infinity_e : Prop :=
  ∀ {Sig : Classicism.Meta.Signature} {C : Type} [CategoryTheory.SmallCategory C] (A : Classicism.Meta.Intensional.Premodel Sig C), A.IsModel → Classicism.Meta.Intensional.Premodel.OneIndividual A → ¬ (A).HoldsAx Classicism.P.PossibleInfinityE.schemaIn

/-- argument `potential-infinity-one-individual`: Potential Infinity (type e) fails in every model meeting its conditions. -/
def Arguments.potential_infinity_one_individual.potential_infinity_e : Prop :=
  ∀ {Sig : Classicism.Meta.Signature} {C : Type} [CategoryTheory.SmallCategory C] (A : Classicism.Meta.Intensional.Premodel Sig C), A.IsModel → Classicism.Meta.Intensional.Premodel.OneIndividual A → ¬ (A).HoldsAx Classicism.P.PotentialInfinityE.schemaIn

/-- argument `recurrent-proposition-grz`: Grz fails in every model meeting its conditions. -/
def Arguments.recurrent_proposition_grz.grz : Prop :=
  ∀ {Sig : Classicism.Meta.Signature} {C : Type} [CategoryTheory.SmallCategory C] (A : Classicism.Meta.Intensional.Premodel Sig C), A.IsModel → Classicism.Meta.Intensional.Premodel.RecurrentProposition A → ¬ (A).HoldsAx Classicism.P.Grz.schemaIn

/-- argument `relational-choice-full-boxed`: □Relational Choice holds in every model meeting its conditions. -/
def Arguments.relational_choice_full_boxed.necessary_relational_choice_r : Prop :=
  ∀ {Sig : Classicism.Meta.Signature} {C : Type} [CategoryTheory.SmallCategory C] (A : Classicism.Meta.Intensional.Premodel Sig C), A.IsModel → Classicism.Meta.Intensional.Premodel.Full A → (A).HoldsAx Classicism.P.NecRelationalChoice.schemaIn

/-- argument `relational-choice-full`: Relational Choice holds in every model meeting its conditions. -/
def Arguments.relational_choice_full.relational_choice_r : Prop :=
  ∀ {Sig : Classicism.Meta.Signature} {C : Type} [CategoryTheory.SmallCategory C] (A : Classicism.Meta.Intensional.Premodel Sig C), A.IsModel → Classicism.Meta.Intensional.Premodel.Full A → (A).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- argument `retractions`: ND holds in every model meeting its conditions. -/
def Arguments.retractions.distinctness_necessary_r : Prop :=
  ∀ {Sig : Classicism.Meta.Signature} {C : Type} [CategoryTheory.SmallCategory C] (A : Classicism.Meta.Intensional.Premodel Sig C), A.IsModel → Classicism.Meta.Intensional.Premodel.Retractions A → (A).HoldsAx Classicism.P.NecessityOfDistinctness.schemaIn

/-- argument `returning-worlds-mckinsey`: McKinsey fails in every model meeting its conditions. -/
def Arguments.returning_worlds_mckinsey.mckinsey : Prop :=
  ∀ {Sig : Classicism.Meta.Signature} {C : Type} [CategoryTheory.SmallCategory C] (A : Classicism.Meta.Intensional.Premodel Sig C), A.IsModel → Classicism.Meta.Intensional.Premodel.Full A → Classicism.Meta.Intensional.Premodel.Retractions A → Classicism.Meta.Intensional.Premodel.NonidentityArrow A → ¬ (A).HoldsAx Classicism.P.McKinsey.schemaIn

/-- argument `rigid-power-tight`: Rigid Power holds in every model meeting its conditions. -/
def Arguments.rigid_power_tight.rigid_power_r : Prop :=
  ∀ {Sig : Classicism.Meta.Signature} {C : Type} [CategoryTheory.SmallCategory C] (A : Classicism.Meta.Intensional.Premodel Sig C), A.IsModel → Classicism.Meta.Intensional.Premodel.RigidHaecceityDisjunctions A → (A).HoldsAx Classicism.P.RigidPower.schemaIn

/-- argument `rigid-power-tight`: □Rigid Power holds in every model meeting its conditions. -/
def Arguments.rigid_power_tight.necessary_rigid_power_r : Prop :=
  ∀ {Sig : Classicism.Meta.Signature} {C : Type} [CategoryTheory.SmallCategory C] (A : Classicism.Meta.Intensional.Premodel Sig C), A.IsModel → Classicism.Meta.Intensional.Premodel.RigidHaecceityDisjunctions A → (A).HoldsAx Classicism.P.NecRigidPower.schemaIn

/-- argument `separated-by-a-point-dot-two`: .2 fails in every model meeting its conditions. -/
def Arguments.separated_by_a_point_dot_two.modal_dot_two : Prop :=
  ∀ {Sig : Classicism.Meta.Signature} {C : Type} [CategoryTheory.SmallCategory C] (A : Classicism.Meta.Intensional.Premodel Sig C), A.IsModel → Classicism.Meta.Intensional.Premodel.SeparatedByAPoint A → ¬ (A).HoldsAx Classicism.P.DotTwo.schemaIn

/-- argument `separated-retractions-strong-actuality`: Strong Actuality fails in every model meeting its conditions. -/
def Arguments.separated_retractions_strong_actuality.strong_actuality : Prop :=
  ∀ {Sig : Classicism.Meta.Signature} {C : Type} [CategoryTheory.SmallCategory C] (A : Classicism.Meta.Intensional.Premodel Sig C), A.IsModel → Classicism.Meta.Intensional.Premodel.SeparatedRetractions A → ¬ (A).HoldsAx Classicism.P.StrongActuality.schemaIn

/-- argument `settling-arrows-mckinsey`: McKinsey holds in every model meeting its conditions. -/
def Arguments.settling_arrows_mckinsey.mckinsey : Prop :=
  ∀ {Sig : Classicism.Meta.Signature} {C : Type} [CategoryTheory.SmallCategory C] (A : Classicism.Meta.Intensional.Premodel Sig C), A.IsModel → Classicism.Meta.Intensional.Premodel.SettlingArrows A → (A).HoldsAx Classicism.P.McKinsey.schemaIn

/-- argument `sigma-top-npc`: No Contingency (signature Σ) holds in every model meeting its conditions. -/
def Arguments.sigma_top_npc.no_contingency_signature_r : Prop :=
  ∀ {Sig : Classicism.Meta.Signature} {C : Type} [CategoryTheory.SmallCategory C] (A : Classicism.Meta.Intensional.Premodel Sig C), A.IsModel → (A).Admitted → Classicism.Meta.Intensional.Premodel.SigmaTop A → (A).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.noContingency) → (A).HoldsAx (Classicism.Meta.AxiomSet.noContingency _)

/-- argument `sigma-top-pure-b`: B for sentences of Σ holds in every model meeting its conditions. -/
def Arguments.sigma_top_pure_b.signature_b_r : Prop :=
  ∀ {Sig : Classicism.Meta.Signature} {C : Type} [CategoryTheory.SmallCategory C] (A : Classicism.Meta.Intensional.Premodel Sig C), A.IsModel → (A).Admitted → Classicism.Meta.Intensional.Premodel.SigmaTop A → (A).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.signatureB) → (A).HoldsAx (Classicism.Meta.AxiomSet.signatureB _)

/-- argument `sigma-top`: Independence (signature Σ) fails in every model meeting its conditions. -/
def Arguments.sigma_top.independence_signature_r : Prop :=
  ∀ {Sig : Classicism.Meta.Signature} {C : Type} [CategoryTheory.SmallCategory C] (A : Classicism.Meta.Intensional.Premodel Sig C), A.IsModel → (A).Admitted → Classicism.Meta.Intensional.Premodel.SigmaTop A → ¬ (A).HoldsAx (Classicism.Meta.AxiomSet.independence _)

/-- argument `split-by-a-point-mckinsey`: McKinsey fails in every model meeting its conditions. -/
def Arguments.split_by_a_point_mckinsey.mckinsey : Prop :=
  ∀ {Sig : Classicism.Meta.Signature} {C : Type} [CategoryTheory.SmallCategory C] (A : Classicism.Meta.Intensional.Premodel Sig C), A.IsModel → Classicism.Meta.Intensional.Premodel.SplitByAPoint A → ¬ (A).HoldsAx Classicism.P.McKinsey.schemaIn

/-- argument `split-proposition-mckinsey`: McKinsey fails in every model meeting its conditions. -/
def Arguments.split_proposition_mckinsey.mckinsey : Prop :=
  ∀ {Sig : Classicism.Meta.Signature} {C : Type} [CategoryTheory.SmallCategory C] (A : Classicism.Meta.Intensional.Premodel Sig C), A.IsModel → Classicism.Meta.Intensional.Premodel.SplitProposition A → ¬ (A).HoldsAx Classicism.P.McKinsey.schemaIn

/-- argument `split-proposition-necessary-mckinsey`: □McKinsey fails in every model meeting its conditions. -/
def Arguments.split_proposition_necessary_mckinsey.necessary_mckinsey : Prop :=
  ∀ {Sig : Classicism.Meta.Signature} {C : Type} [CategoryTheory.SmallCategory C] (A : Classicism.Meta.Intensional.Premodel Sig C), A.IsModel → Classicism.Meta.Intensional.Premodel.SplitPropositionSomewhere A → ¬ (A).HoldsAx Classicism.P.NecMcKinsey.schemaIn

/-- argument `strong-actuality-unique-retractions`: Strong Actuality holds in every model meeting its conditions. -/
def Arguments.strong_actuality_unique_retractions.strong_actuality : Prop :=
  ∀ {Sig : Classicism.Meta.Signature} {C : Type} [CategoryTheory.SmallCategory C] (A : Classicism.Meta.Intensional.Premodel Sig C), A.IsModel → Classicism.Meta.Intensional.Premodel.IdentitySingletons A → Classicism.Meta.Intensional.Premodel.UniqueRetractionsEverywhere A → (A).HoldsAx Classicism.P.StrongActuality.schemaIn

/-- argument `strong-actuality-unique-retractions`: □Strong Actuality holds in every model meeting its conditions. -/
def Arguments.strong_actuality_unique_retractions.necessary_strong_actuality : Prop :=
  ∀ {Sig : Classicism.Meta.Signature} {C : Type} [CategoryTheory.SmallCategory C] (A : Classicism.Meta.Intensional.Premodel Sig C), A.IsModel → Classicism.Meta.Intensional.Premodel.IdentitySingletons A → Classicism.Meta.Intensional.Premodel.UniqueRetractionsEverywhere A → (A).HoldsAx Classicism.P.NecStrongActuality.schemaIn

/-- argument `symmetric-dead-end-mckinsey`: McKinsey holds in every model meeting its conditions. -/
def Arguments.symmetric_dead_end_mckinsey.mckinsey : Prop :=
  ∀ {Sig : Classicism.Meta.Signature} {C : Type} [CategoryTheory.SmallCategory C] (A : Classicism.Meta.Intensional.Premodel Sig C), A.IsModel → Classicism.Meta.Intensional.Premodel.SymmetricDeadEnd A → (A).HoldsAx Classicism.P.McKinsey.schemaIn

/-- argument `symmetric-dead-end-necessary-mckinsey`: □McKinsey holds in every model meeting its conditions. -/
def Arguments.symmetric_dead_end_necessary_mckinsey.necessary_mckinsey : Prop :=
  ∀ {Sig : Classicism.Meta.Signature} {C : Type} [CategoryTheory.SmallCategory C] (A : Classicism.Meta.Intensional.Premodel Sig C), A.IsModel → Classicism.Meta.Intensional.Premodel.SymmetricDeadEndEverywhere A → (A).HoldsAx Classicism.P.NecMcKinsey.schemaIn

/-- argument `transversal-choice-extensionally-full`: Transversal Choice holds in every model meeting its conditions. -/
def Arguments.transversal_choice_extensionally_full.transversal_choice_r : Prop :=
  ∀ {Sig : Classicism.Meta.Signature} {C : Type} [CategoryTheory.SmallCategory C] (A : Classicism.Meta.Intensional.Premodel Sig C), A.IsModel → Classicism.Meta.Intensional.Premodel.ExtFull A → (A).HoldsAx Classicism.P.TransversalChoice.schemaIn

/-- argument `undirected-dot-two`: .2 fails in every model meeting its conditions. -/
def Arguments.undirected_dot_two.modal_dot_two : Prop :=
  ∀ {Sig : Classicism.Meta.Signature} {C : Type} [CategoryTheory.SmallCategory C] (A : Classicism.Meta.Intensional.Premodel Sig C), A.IsModel → Classicism.Meta.Intensional.Premodel.Full A → Classicism.Meta.Intensional.Premodel.UndirectedArrows A → ¬ (A).HoldsAx Classicism.P.DotTwo.schemaIn

/-- argument `undirected-necessary-dot-two`: □.2 fails in every model meeting its conditions. -/
def Arguments.undirected_necessary_dot_two.necessary_modal_dot_two : Prop :=
  ∀ {Sig : Classicism.Meta.Signature} {C : Type} [CategoryTheory.SmallCategory C] (A : Classicism.Meta.Intensional.Premodel Sig C), A.IsModel → Classicism.Meta.Intensional.Premodel.Full A → Classicism.Meta.Intensional.Premodel.UndirectedArrowsSomewhere A → ¬ (A).HoldsAx Classicism.P.NecDotTwo.schemaIn

/-- argument `unretracted-arrow`: ND (type t) fails in every model meeting its conditions. -/
def Arguments.unretracted_arrow.distinctness_necessary_t : Prop :=
  ∀ {Sig : Classicism.Meta.Signature} {C : Type} [CategoryTheory.SmallCategory C] (A : Classicism.Meta.Intensional.Premodel Sig C), A.IsModel → Classicism.Meta.Intensional.Premodel.Full A → Classicism.Meta.Intensional.Premodel.UnretractedArrow A → ¬ (A).HoldsAx Classicism.P.NecessityOfDistinctnessT.schemaIn

/-- `coalesced-sums`, argument `intensional-choice-component`: Intensional Choice fails in every model meeting its conditions. -/
def Arguments.coalesced_sums.intensional_choice_component.intensional_choice_r : Prop :=
  ∀ (D : Classicism.Meta.Coalesced.SumData), Classicism.Meta.Coalesced.SumData.CompleteComponents D → Classicism.Meta.Coalesced.SumData.DistinguishedArrows D → Classicism.Meta.Coalesced.SumData.FullestDomains D → ¬ ((Classicism.Meta.Coalesced.SumData.model D)).HoldsAx Classicism.P.IntensionalChoice.schemaIn

/-- `coalesced-sums`, argument `relational-choice-free-root`: Relational Choice holds in every model meeting its conditions. -/
def Arguments.coalesced_sums.relational_choice_free_root.relational_choice_r : Prop :=
  ∀ (D : Classicism.Meta.Coalesced.SumData), Classicism.Meta.Coalesced.SumData.FreeRootComponent D → ((Classicism.Meta.Coalesced.SumData.model D)).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `coalesced-sums`, argument `actuality-singleton-root`: Actuality holds in every model meeting its conditions. -/
def Arguments.coalesced_sums.actuality_singleton_root.actuality : Prop :=
  ∀ (D : Classicism.Meta.Coalesced.SumData), Classicism.Meta.Intensional.Premodel.ActualWorldIsolated (Classicism.Meta.Coalesced.SumData.model D) → ((Classicism.Meta.Coalesced.SumData.model D)).HoldsAx Classicism.P.Actuality.schemaIn

/-- `coalesced-sums`, argument `barcan-t-component`: BF (type t) fails in every model meeting its conditions. -/
def Arguments.coalesced_sums.barcan_t_component.barcan_t : Prop :=
  ∀ (D : Classicism.Meta.Coalesced.SumData), Classicism.Meta.Coalesced.SumData.CompleteComponents D → Classicism.Meta.Coalesced.SumData.DistinguishedArrows D → Classicism.Meta.Coalesced.SumData.FullestDomains D → ¬ ((Classicism.Meta.Coalesced.SumData.model D)).HoldsAx Classicism.P.BarcanT.schemaIn

/-- `coalesced-sums`, argument `atomicity-t-component`: Atomicity (type t) fails in every model meeting its conditions. -/
def Arguments.coalesced_sums.atomicity_t_component.atomicity_t : Prop :=
  ∀ (D : Classicism.Meta.Coalesced.SumData), Classicism.Meta.Coalesced.SumData.CompleteComponents D → Classicism.Meta.Coalesced.SumData.DistinguishedArrows D → Classicism.Meta.Coalesced.SumData.FullestDomains D → ¬ ((Classicism.Meta.Coalesced.SumData.model D)).HoldsAx Classicism.P.AtomicityT.schemaIn

/-- `coalesced-sums`, argument `boolean-completeness-t-component`: Boolean Completeness (type t) fails in every model meeting its conditions. -/
def Arguments.coalesced_sums.boolean_completeness_t_component.boolean_completeness_t : Prop :=
  ∀ (D : Classicism.Meta.Coalesced.SumData), Classicism.Meta.Coalesced.SumData.CompleteComponents D → Classicism.Meta.Coalesced.SumData.DistinguishedArrows D → Classicism.Meta.Coalesced.SumData.FullestDomains D → ¬ ((Classicism.Meta.Coalesced.SumData.model D)).HoldsAx Classicism.P.BooleanCompletenessT.schemaIn

/-- `coalesced-sums`, argument `pure-sentences-possible`: □Vicinity fails in every model meeting its conditions. -/
def Arguments.coalesced_sums.pure_sentences_possible.necessary_vicinity : Prop :=
  ∀ (D : Classicism.Meta.Coalesced.SumData), Classicism.Meta.Coalesced.SumData.CompleteComponents D → ¬ ((Classicism.Meta.Coalesced.SumData.model D)).HoldsAx Classicism.P.NecVicinity.schemaIn

/-- `coalesced-sums`, argument `pure-sentences-possible`: □Weakly Inextensible Comprehension fails in every model meeting its conditions. -/
def Arguments.coalesced_sums.pure_sentences_possible.necessary_weakly_inextensible_comprehension_r : Prop :=
  ∀ (D : Classicism.Meta.Coalesced.SumData), Classicism.Meta.Coalesced.SumData.CompleteComponents D → ¬ ((Classicism.Meta.Coalesced.SumData.model D)).HoldsAx Classicism.P.NecWeaklyInextensibleComprehension.schemaIn

/-- `coalesced-sums`, argument `transversal-boxed`: □Transversal fails in every model meeting its conditions. -/
def Arguments.coalesced_sums.transversal_boxed.necessary_transversal_r : Prop :=
  ∀ (D : Classicism.Meta.Coalesced.SumData), Classicism.Meta.Coalesced.SumData.CompleteComponents D → ¬ ((Classicism.Meta.Coalesced.SumData.model D)).HoldsAx Classicism.P.NecTransversal.schemaIn

/-- `coalesced-sums`, argument `arithmetic-necessitism-complete-components`: Arithmetic Necessitism holds in every model meeting its conditions. -/
def Arguments.coalesced_sums.arithmetic_necessitism_complete_components.arithmetic_necessitism : Prop :=
  ∀ (D : Classicism.Meta.Coalesced.SumData), Classicism.Meta.Coalesced.SumData.CompleteComponents D → ((Classicism.Meta.Coalesced.SumData.model D)).HoldsAx Classicism.P.ArithmeticNecessitism.schemaIn

/-- `coalesced-sums`, argument `necessary-axiom-of-infinity-complete-components`: □Axiom of Infinity (type e) fails in every model meeting its conditions. -/
def Arguments.coalesced_sums.necessary_axiom_of_infinity_complete_components.necessary_axiom_of_infinity_e : Prop :=
  ∀ (D : Classicism.Meta.Coalesced.SumData), Classicism.Meta.Coalesced.SumData.CompleteComponents D → ¬ ((Classicism.Meta.Coalesced.SumData.model D)).HoldsAx Classicism.P.NecAxiomOfInfinityE.schemaIn

/-- `coalesced-sums`, argument `necessary-axiom-of-infinity-complete-components`: □Axiom of Infinity (type t) fails in every model meeting its conditions. -/
def Arguments.coalesced_sums.necessary_axiom_of_infinity_complete_components.necessary_axiom_of_infinity_t : Prop :=
  ∀ (D : Classicism.Meta.Coalesced.SumData), Classicism.Meta.Coalesced.SumData.CompleteComponents D → ¬ ((Classicism.Meta.Coalesced.SumData.model D)).HoldsAx Classicism.P.NecAxiomOfInfinityT.schemaIn

/-- `coalesced-sums`, argument `self-atomicity-component`: Self-Atomicity (type t) fails in every model meeting its conditions. -/
def Arguments.coalesced_sums.self_atomicity_component.self_atomicity_t : Prop :=
  ∀ (D : Classicism.Meta.Coalesced.SumData), Classicism.Meta.Coalesced.SumData.CompleteComponents D → Classicism.Meta.Coalesced.SumData.DistinguishedArrows D → Classicism.Meta.Coalesced.SumData.FullestDomains D → ¬ ((Classicism.Meta.Coalesced.SumData.model D)).HoldsAx Classicism.P.SelfAtomicityT.schemaIn

/-- `coalesced-sums`, argument `self-atomicity-component`: Atoms are self-atoms (type t) fails in every model meeting its conditions. -/
def Arguments.coalesced_sums.self_atomicity_component.atoms_are_self_atoms_t : Prop :=
  ∀ (D : Classicism.Meta.Coalesced.SumData), Classicism.Meta.Coalesced.SumData.CompleteComponents D → Classicism.Meta.Coalesced.SumData.DistinguishedArrows D → Classicism.Meta.Coalesced.SumData.FullestDomains D → ¬ ((Classicism.Meta.Coalesced.SumData.model D)).HoldsAx Classicism.P.AtomsAreSelfAtomsT.schemaIn

/-- `finite-support-one-object`, argument `tame-rigidity`: Tame Rigidity holds in every model meeting its conditions. -/
def Arguments.finite_support_one_object.tame_rigidity.tame_rigidity_r : Prop :=
  ∀ (M : Type) [Monoid M] [MulAction M ℕ] [FaithfulSMul M ℕ], Classicism.Meta.Intensional.MonoidModel.ArrowsFinitelyDetermined M → ((Classicism.Meta.Intensional.MonoidModel.model M)).HoldsAx Classicism.P.TameRigidity.schemaIn

/-- `finite-support-one-object`, argument `axiom-of-infinity`: Axiom of Infinity (type e) holds in every model meeting its conditions. -/
def Arguments.finite_support_one_object.axiom_of_infinity.axiom_of_infinity_e : Prop :=
  ∀ (M : Type) [Monoid M] [MulAction M ℕ] [FaithfulSMul M ℕ], ((Classicism.Meta.Intensional.MonoidModel.model M)).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `finite-support-one-object`, argument `actual-world`: Actuality holds in every model meeting its conditions. -/
def Arguments.finite_support_one_object.actual_world.actuality : Prop :=
  ∀ (M : Type) [Monoid M] [MulAction M ℕ] [FaithfulSMul M ℕ], Classicism.Meta.Intensional.MonoidModel.ActualWorldPinned M → ((Classicism.Meta.Intensional.MonoidModel.model M)).HoldsAx Classicism.P.Actuality.schemaIn

/-- `finite-support-one-object`, argument `atomicity`: Atomicity holds in every model meeting its conditions. -/
def Arguments.finite_support_one_object.atomicity.atomicity_r : Prop :=
  ∀ (M : Type) [Monoid M] [MulAction M ℕ] [FaithfulSMul M ℕ], Classicism.Meta.Intensional.MonoidModel.PinnedAtoms M → ((Classicism.Meta.Intensional.MonoidModel.model M)).HoldsAx Classicism.P.Atomicity.schemaIn

/-- `finite-support-one-object`, argument `collapsing-atomless`: Atomicity fails in every model meeting its conditions. -/
def Arguments.finite_support_one_object.collapsing_atomless.atomicity_r : Prop :=
  ∀ (M : Type) [Monoid M] [MulAction M ℕ] [FaithfulSMul M ℕ], Classicism.Meta.Intensional.MonoidModel.CollapseUnpinned M → ¬ ((Classicism.Meta.Intensional.MonoidModel.model M)).HoldsAx Classicism.P.Atomicity.schemaIn

/-- `finite-support-one-object`, argument `collapsing-atomless`: Atomicity (type t) fails in every model meeting its conditions. -/
def Arguments.finite_support_one_object.collapsing_atomless.atomicity_t : Prop :=
  ∀ (M : Type) [Monoid M] [MulAction M ℕ] [FaithfulSMul M ℕ], Classicism.Meta.Intensional.MonoidModel.CollapseUnpinned M → ¬ ((Classicism.Meta.Intensional.MonoidModel.model M)).HoldsAx Classicism.P.AtomicityT.schemaIn

/-- `finite-support-one-object`, argument `barcan-positive`: BF fails in every model meeting its conditions. -/
def Arguments.finite_support_one_object.barcan_positive.barcan_r : Prop :=
  ∀ (M : Type) [Monoid M] [MulAction M ℕ] [FaithfulSMul M ℕ], Classicism.Meta.Intensional.MonoidModel.PositivePreserving M → ¬ ((Classicism.Meta.Intensional.MonoidModel.model M)).HoldsAx Classicism.P.Barcan.schemaIn

/-- `finite-support-one-object`, argument `boolean-completeness-t`: Boolean Completeness (type t) fails in every model meeting its conditions. -/
def Arguments.finite_support_one_object.boolean_completeness_t.boolean_completeness_t : Prop :=
  ∀ (M : Type) [Monoid M] [MulAction M ℕ] [FaithfulSMul M ℕ], Classicism.Meta.Intensional.MonoidModel.NoLeastPinnedCover M → ¬ ((Classicism.Meta.Intensional.MonoidModel.model M)).HoldsAx Classicism.P.BooleanCompletenessT.schemaIn

/-- `finite-support-one-object`, argument `weakly-inextensible-comprehension`: Weakly Inextensible Comprehension fails in every model meeting its conditions. -/
def Arguments.finite_support_one_object.weakly_inextensible_comprehension.weakly_inextensible_comprehension_r : Prop :=
  ∀ (M : Type) [Monoid M] [MulAction M ℕ] [FaithfulSMul M ℕ], Classicism.Meta.Intensional.MonoidModel.EvensAvoidable M → ¬ ((Classicism.Meta.Intensional.MonoidModel.model M)).HoldsAx Classicism.P.WeaklyInextensibleComprehension.schemaIn

/-- `henkin`, argument `extensionality`: Extensionality holds in every model meeting its conditions. -/
def Arguments.henkin.extensionality.extensionality_r : Prop :=
  ∀ (D : Type) [Nonempty D], ((Classicism.Meta.Intensional.Henkin.model D)).HoldsAx Classicism.P.Extensionality.schemaIn

/-- `henkin`, argument `functional-choice`: Functional Choice holds in every model meeting its conditions. -/
def Arguments.henkin.functional_choice.functional_choice_r : Prop :=
  ∀ (D : Type) [Nonempty D], ((Classicism.Meta.Intensional.Henkin.model D)).HoldsAx Classicism.P.FunctionalChoice.schemaIn

/-- `henkin`, argument `finitely-many-individuals`: Infinity Schema (type e) fails in every model meeting its conditions. -/
def Arguments.henkin.finitely_many_individuals.infinity_e : Prop :=
  ∀ (D : Type) [Nonempty D], Classicism.Meta.Intensional.Henkin.FinitelyManyIndividuals D → ¬ ((Classicism.Meta.Intensional.Henkin.model D)).HoldsAx (Classicism.Meta.AxiomSet.pureVersion Classicism.Meta.AxiomSet.infinityE)

/-- `symmetric-ideally-full`, argument `relational-choice`: Relational Choice fails in every model meeting its conditions. -/
def Arguments.symmetric_ideally_full.relational_choice.relational_choice_r : Prop :=
  ∀ (S : Classicism.Meta.Intensional.SymBase), Classicism.Meta.Intensional.SymBase.Transposable S → ¬ ((Classicism.Meta.Intensional.SymBase.model S)).HoldsAx Classicism.P.RelationalChoice.schemaIn

/-- `symmetric-ideally-full`, argument `axiom-of-infinity-e`: Axiom of Infinity (type e) holds in every model meeting its conditions. -/
def Arguments.symmetric_ideally_full.axiom_of_infinity_e.axiom_of_infinity_e : Prop :=
  ∀ (S : Classicism.Meta.Intensional.SymBase), Classicism.Meta.Intensional.Premodel.InfinitelyManyIndividuals (Classicism.Meta.Intensional.SymBase.model S) → ((Classicism.Meta.Intensional.SymBase.model S)).HoldsAx Classicism.P.AxiomOfInfinityE.schemaIn

/-- `symmetric-ideally-full`, argument `axiom-of-infinity-t`: Axiom of Infinity (type t) holds in every model meeting its conditions. -/
def Arguments.symmetric_ideally_full.axiom_of_infinity_t.axiom_of_infinity_t : Prop :=
  ∀ (S : Classicism.Meta.Intensional.SymBase), Classicism.Meta.Intensional.SymBase.SeparableCollapses S → ((Classicism.Meta.Intensional.SymBase.model S)).HoldsAx Classicism.P.AxiomOfInfinityT.schemaIn

/-- `symmetric-ideally-full`, argument `barcan-surjective`: BF holds in every model meeting its conditions. -/
def Arguments.symmetric_ideally_full.barcan_surjective.barcan_r : Prop :=
  ∀ (S : Classicism.Meta.Intensional.SymBase), Classicism.Meta.Intensional.SymBase.SurjectiveArrows S → Classicism.Meta.Intensional.SymBase.FinitePinning S → ((Classicism.Meta.Intensional.SymBase.model S)).HoldsAx Classicism.P.Barcan.schemaIn

/-- `symmetric-ideally-full`, argument `actuality`: Actuality holds in every model meeting its conditions. -/
def Arguments.symmetric_ideally_full.actuality.actuality : Prop :=
  ∀ (S : Classicism.Meta.Intensional.SymBase), Classicism.Meta.Intensional.SymBase.SymmetryGroupPinned S → ((Classicism.Meta.Intensional.SymBase.model S)).HoldsAx Classicism.P.Actuality.schemaIn

/-- `symmetric-ideally-full`, argument `barcan-fixes-or-omits`: BF fails in every model meeting its conditions. -/
def Arguments.symmetric_ideally_full.barcan_fixes_or_omits.barcan_r : Prop :=
  ∀ (S : Classicism.Meta.Intensional.SymBase), Classicism.Meta.Intensional.SymBase.FixesOrOmits S → ¬ ((Classicism.Meta.Intensional.SymBase.model S)).HoldsAx Classicism.P.Barcan.schemaIn

/-- `symmetric-ideally-full`, argument `boolean-completeness`: Boolean Completeness holds in every model meeting its conditions. -/
def Arguments.symmetric_ideally_full.boolean_completeness.boolean_completeness_r : Prop :=
  ∀ (S : Classicism.Meta.Intensional.SymBase), Classicism.Meta.Intensional.SymBase.HullConditions S → ((Classicism.Meta.Intensional.SymBase.model S)).HoldsAx Classicism.P.BooleanCompleteness.schemaIn

end Classicism.Statements
