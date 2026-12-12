import Classicism.MapL4
import Classicism.Certified.L5
import Classicism.Syntax.VecClosedTypes
import Classicism.Results.Other.L5Witnesses
import Classicism.Results.Other.L5Forcing
import Classicism.Results.Other.L5Infinity

/-!
# The L5 results, certified (12 December 2026)

Certificates, as in `Map.lean`, for records of the map that had Lean statements but no proofs,
proved on branch `cloud/l5-arithmetic-analysis` (Claude Opus 5.5 (Anthropic), prompted by Cian
Dorr).

- The list forms of the finite-rigidity principles are in the paper's language
  (`P.X.listSchema_closedTypes`, by `listSchema_closedTypes_of`, `Syntax/VecClosedTypes.lean`),
  so No Pure Contingency necessitates them (`npc_union_entails_box_pure`).
- Maximalism (pure) against Self-atoms are atoms at `t` and the two boxed self-atom principles
  (`Results/Other/L5Witnesses.lean`).
- Forcing Possibilism against Atomlessness (`Results/Other/L5Forcing.lean`): the schema at a
  signature includes its pure schema read there (`ofPure_revisedMP_subset`).
- Distinctness Maximalism and the Infinity schema at `t`, by completeness
  (`Results/Other/L5Infinity.lean`).
- The boxed finite-rigidity records: the shallow proofs of `Results/Records/L5.lean`, certified
  in list form (`Certified/L5.lean`) and vectorized at every relational type
  (`schema_subset_args`).
-/

namespace Classicism.P

open Classicism.Meta Classicism.Meta.AxiomSet

/-! ### The list forms of the finite-rigidity principles are in the paper's language -/

theorem FiniteRigidity.listSchema_closedTypes : ClosedTypes FiniteRigidity.listSchema :=
  listSchema_closedTypes_of FiniteRigidity.quoted (by decide)

theorem FiniteWeakRigidity.listSchema_closedTypes : ClosedTypes FiniteWeakRigidity.listSchema :=
  listSchema_closedTypes_of FiniteWeakRigidity.quoted (by decide)

theorem FiniteInextensibility.listSchema_closedTypes :
    ClosedTypes FiniteInextensibility.listSchema :=
  listSchema_closedTypes_of FiniteInextensibility.quoted (by decide)

theorem FiniteWeakInextensibility.listSchema_closedTypes :
    ClosedTypes FiniteWeakInextensibility.listSchema :=
  listSchema_closedTypes_of FiniteWeakInextensibility.quoted (by decide)

end Classicism.P

namespace Classicism.Meta
open AxiomSet

/-! ### No Pure Contingency and the finite-rigidity principles -/

/-- `no-pure-contingency-and-finite-rigidity-imply-necessary-finite-rigidity`. -/
theorem npc_finiteRigidity_entails_nec :
    npc Signature.pure ∪ P.FiniteRigidity.listSchema ⟹ P.NecFiniteRigidity.listSchema := by
  rintro a ⟨σs, hσs, rfl⟩
  exact npc_union_entails_box_pure P.FiniteRigidity.listSchema_closedTypes _
    ⟨_, ⟨σs, hσs, rfl⟩, rfl⟩

/-- `no-pure-contingency-and-finite-weak-rigidity-imply-necessary-finite-weak-rigidity`. -/
theorem npc_finiteWeakRigidity_entails_nec :
    npc Signature.pure ∪ P.FiniteWeakRigidity.listSchema ⟹ P.NecFiniteWeakRigidity.listSchema := by
  rintro a ⟨σs, hσs, rfl⟩
  exact npc_union_entails_box_pure P.FiniteWeakRigidity.listSchema_closedTypes _
    ⟨_, ⟨σs, hσs, rfl⟩, rfl⟩

/-- `no-pure-contingency-and-finite-inextensibility-imply-necessary-finite-inextensibility`. -/
theorem npc_finiteInextensibility_entails_nec :
    npc Signature.pure ∪ P.FiniteInextensibility.listSchema ⟹
      P.NecFiniteInextensibility.listSchema := by
  rintro a ⟨σs, hσs, rfl⟩
  exact npc_union_entails_box_pure P.FiniteInextensibility.listSchema_closedTypes _
    ⟨_, ⟨σs, hσs, rfl⟩, rfl⟩

/-- `no-pure-contingency-and-finite-weak-inextensibility-imply-necessary-finite-weak-inextensibility`. -/
theorem npc_finiteWeakInextensibility_entails_nec :
    npc Signature.pure ∪ P.FiniteWeakInextensibility.listSchema ⟹
      P.NecFiniteWeakInextensibility.listSchema := by
  rintro a ⟨σs, hσs, rfl⟩
  exact npc_union_entails_box_pure P.FiniteWeakInextensibility.listSchema_closedTypes _
    ⟨_, ⟨σs, hσs, rfl⟩, rfl⟩

/-! ### The boxed finite-rigidity records, at every relational type -/

/-- `necessary-finite-rigidity-implies-necessary-rigid-power`, at every relational type. -/
theorem necessary_finite_rigidity_implies_necessary_rigid_power :
    P.NecFiniteRigidity.listSchema ⟹ P.NecRigidPower.schema :=
  Entails.mono_right (schema_subset_args _)
    Proofs.necessary_finite_rigidity_implies_necessary_rigid_power.listEntails

/-- `necessary-finite-weak-rigidity-implies-necessary-tame-rigidity`, at every relational type. -/
theorem necessary_finite_weak_rigidity_implies_necessary_tame_rigidity :
    P.NecFiniteWeakRigidity.listSchema ⟹ P.NecTameRigidity.schema :=
  Entails.mono_right (schema_subset_args _)
    Proofs.necessary_finite_weak_rigidity_implies_necessary_tame_rigidity.listEntails

/-- `necessary-finite-weak-rigidity-implies-necessary-weakly-rigid-power`, at every relational type. -/
theorem necessary_finite_weak_rigidity_implies_necessary_weakly_rigid_power :
    P.NecFiniteWeakRigidity.listSchema ⟹ P.NecWeaklyRigidPower.schema :=
  Entails.mono_right (schema_subset_args _)
    Proofs.necessary_finite_weak_rigidity_implies_necessary_weakly_rigid_power.listEntails

end Classicism.Meta

namespace Classicism.Map

open Meta Meta.AxiomSet

-- cloud/l5-arithmetic-analysis (12 December 2026)

/-- `no-pure-contingency-and-finite-rigidity-imply-necessary-finite-rigidity` -/
theorem no_pure_contingency_and_finite_rigidity_imply_necessary_finite_rigidity : Statements.no_pure_contingency_and_finite_rigidity_imply_necessary_finite_rigidity := by
  map_cert npc_finiteRigidity_entails_nec

/-- `no-pure-contingency-and-finite-weak-rigidity-imply-necessary-finite-weak-rigidity` -/
theorem no_pure_contingency_and_finite_weak_rigidity_imply_necessary_finite_weak_rigidity : Statements.no_pure_contingency_and_finite_weak_rigidity_imply_necessary_finite_weak_rigidity := by
  map_cert npc_finiteWeakRigidity_entails_nec

/-- `no-pure-contingency-and-finite-inextensibility-imply-necessary-finite-inextensibility` -/
theorem no_pure_contingency_and_finite_inextensibility_imply_necessary_finite_inextensibility : Statements.no_pure_contingency_and_finite_inextensibility_imply_necessary_finite_inextensibility := by
  map_cert npc_finiteInextensibility_entails_nec

/-- `no-pure-contingency-and-finite-weak-inextensibility-imply-necessary-finite-weak-inextensibility` -/
theorem no_pure_contingency_and_finite_weak_inextensibility_imply_necessary_finite_weak_inextensibility : Statements.no_pure_contingency_and_finite_weak_inextensibility_imply_necessary_finite_weak_inextensibility := by
  map_cert npc_finiteWeakInextensibility_entails_nec

/-- `necessary-finite-rigidity-implies-necessary-rigid-power` -/
theorem necessary_finite_rigidity_implies_necessary_rigid_power : Statements.necessary_finite_rigidity_implies_necessary_rigid_power := by
  map_cert Meta.necessary_finite_rigidity_implies_necessary_rigid_power

/-- `necessary-finite-weak-rigidity-implies-necessary-tame-rigidity` -/
theorem necessary_finite_weak_rigidity_implies_necessary_tame_rigidity : Statements.necessary_finite_weak_rigidity_implies_necessary_tame_rigidity := by
  map_cert Meta.necessary_finite_weak_rigidity_implies_necessary_tame_rigidity

/-- `necessary-finite-weak-rigidity-implies-necessary-weakly-rigid-power` -/
theorem necessary_finite_weak_rigidity_implies_necessary_weakly_rigid_power : Statements.necessary_finite_weak_rigidity_implies_necessary_weakly_rigid_power := by
  map_cert Meta.necessary_finite_weak_rigidity_implies_necessary_weakly_rigid_power

/-- `maximalism-incompatible-with-self-atoms-are-atoms-t` -/
theorem maximalism_incompatible_with_self_atoms_are_atoms_t : Statements.maximalism_incompatible_with_self_atoms_are_atoms_t := by
  map_cert_incompatible maximalist_selfAtomsAreAtomsT_inconsistent

/-- `possibility-and-necessary-self-atoms-are-atoms-t-incompatible` -/
theorem possibility_and_necessary_self_atoms_are_atoms_t_incompatible : Statements.possibility_and_necessary_self_atoms_are_atoms_t_incompatible := by
  map_cert_incompatible maximalist_necSelfAtomsAreAtomsT_inconsistent

/-- `possibility-and-necessary-self-atoms-are-strong-atoms-t-incompatible` -/
theorem possibility_and_necessary_self_atoms_are_strong_atoms_t_incompatible : Statements.possibility_and_necessary_self_atoms_are_strong_atoms_t_incompatible := by
  map_cert_incompatible maximalist_necSelfAtomsAreStrongAtomsT_inconsistent

/-- `atomlessness-incompatible-with-forcing-possibilism` -/
theorem atomlessness_incompatible_with_forcing_possibilism : Statements.atomlessness_incompatible_with_forcing_possibilism := by
  intro _ _ _ h₁ h₂ hc
  exact AxiomSet.not_consistent_ofPure atomlessness_revisedMP_inconsistent
    (AxiomSet.Consistent.of_entails (AxiomSet.Entails.ofPure_union h₁
      (AxiomSet.Entails.trans h₂ (AxiomSet.Entails.of_subset ofPure_revisedMP_subset))) hc)

/-- `pure-distinctness-implies-infinity-t`, by completeness -/
theorem pure_distinctness_implies_infinity_t : Statements.pure_distinctness_implies_infinity_t := by
  map_cert distinctness_entails_infinityT

end Classicism.Map
