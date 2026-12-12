import Classicism.Results.Records.L4

/-!
# Proofs of map records: the necessitated finite-rigidity results (L5, 12 December 2026)

Shallow proofs added on branch `cloud/l5-arithmetic-analysis` (Claude Opus 5.5 (Anthropic),
prompted by Cian Dorr). The three boxed companions of L4's finite-rigidity records: the unboxed
proof (`Results/Records/L4.lean`, through the Background's `internally-finite-rigid-power`)
necessitated, then `K`.

The conventions are in `Results/Records.lean`; the certificates in `MapL5.lean`.
-/

namespace Classicism.Proofs
open Classicism.P Classicism.Paper

section necFinitePowers
variable {σ : Type} [Ty σ]

/-- `necessary-finite-rigidity-implies-necessary-rigid-power`: `finite-rigidity-implies-rigid-power`
necessitated, then `K`. -/
theorem necessary_finite_rigidity_implies_necessary_rigid_power :
    NecFiniteRigidity σ → NecRigidPower (σ → Prop) := fun h =>
  modal_K _ _ (nec% (finite_rigidity_implies_rigid_power (σ := σ))) h

/-- `necessary-finite-weak-rigidity-implies-necessary-tame-rigidity`:
`finite-weak-rigidity-implies-tame-rigidity` necessitated, then `K`. -/
theorem necessary_finite_weak_rigidity_implies_necessary_tame_rigidity :
    NecFiniteWeakRigidity σ → NecTameRigidity (σ → Prop) := fun h =>
  modal_K _ _ (nec% (finite_weak_rigidity_implies_tame_rigidity (σ := σ))) h

/-- `necessary-finite-weak-rigidity-implies-necessary-weakly-rigid-power`:
`finite-weak-rigidity-implies-weakly-rigid-power` necessitated, then `K`. -/
theorem necessary_finite_weak_rigidity_implies_necessary_weakly_rigid_power :
    NecFiniteWeakRigidity σ → NecWeaklyRigidPower (σ → Prop) := fun h =>
  modal_K _ _ (nec% (finite_weak_rigidity_implies_weakly_rigid_power (σ := σ))) h

end necFinitePowers

end Classicism.Proofs
