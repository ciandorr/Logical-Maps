import Classicism.MapModels
import Classicism.Models.R3Pair
import Classicism.Models.R3Meets
import Classicism.Models.R3MeetsSmallFull
import Classicism.Models.R3MeetsSym

/-!
# Topic arguments certified on branch `cloud/r3-sigma-interpretations`

The arguments about `Σ` interpreted by the true atom and by an independent pair
(`Models/R3Sigma.lean`, `Models/R3Pair.lean`). Each verdict is one theorem,
`Classicism.Map.Arguments.<argument>.<principle>`, whose type is the statement the map
generates (`ModelStatements.lean`): for every intensional action model of an admitted signature
meeting the argument's conditions, the verdict. Only the verdicts the map's engine does not
derive from these and Lean-certified results are proved: for `sigma-true-atom`, Independence
relative to `Σ` (whose failure gives those of Separated Structure, Witnessed Possibility and
Distinctness relative to `Σ`); for `sigma-true-atom-modal-freedom` and `independent-pair`,
Modal Freedom relative to `Σ` (whose failure gives that of No Contingency relative to `Σ`).

Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 12 December 2026.
-/

namespace Classicism.Map.Arguments

open CategoryTheory Meta Meta.Intensional Meta.Intensional.Premodel

namespace sigma_true_atom

/-- A constant of `Σ` other than the designated two denotes top, so `e ≠ ⊤_ρ` is a false
instance of Independence (`R3.not_holdsAx_independence_of_sigmaTrueAtom`). -/
theorem independence_signature_r : Statements.Arguments.sigma_true_atom.independence_signature_r :=
  fun _ M hS hT _ => R3.not_holdsAx_independence_of_sigmaTrueAtom M hS hT

end sigma_true_atom

namespace sigma_true_atom_modal_freedom

/-- `∀x̄. c x̄` and `∀x̄. d x̄` are each possible and jointly impossible
(`R3.not_holdsAx_modalFreedom_of_sigmaTrueAtom`). -/
theorem modal_freedom_signature_r :
    Statements.Arguments.sigma_true_atom_modal_freedom.modal_freedom_signature_r :=
  fun _ M hS hT hAC => R3.not_holdsAx_modalFreedom_of_sigmaTrueAtom M hS hT hAC

end sigma_true_atom_modal_freedom

namespace sigma_true_atom_b

/-- `∀x̄. c x̄` is true and impossible at an irreversible arrow
(`R3.not_holdsAx_signatureB_of_sigmaTrueAtom`). -/
theorem signature_b_r : Statements.Arguments.sigma_true_atom_b.signature_b_r :=
  fun _ M hS hT _ hIrr => R3.not_holdsAx_signatureB_of_sigmaTrueAtom M hS hT hIrr

end sigma_true_atom_b

namespace independent_pair

/-- Independence relative to `Σ` holds (`R3.holdsAx_independence_of_pair`). -/
theorem independence_signature_r : Statements.Arguments.independent_pair.independence_signature_r :=
  fun _ M _ hP hS => R3.holdsAx_independence_of_pair M hP hS

/-- Modal Freedom relative to `Σ` fails (`R3.not_holdsAx_modalFreedom_of_pair`). -/
theorem modal_freedom_signature_r : Statements.Arguments.independent_pair.modal_freedom_signature_r :=
  fun _ M hS hP hSP => R3.not_holdsAx_modalFreedom_of_pair M hS hP hSP

end independent_pair

end Classicism.Map.Arguments
