import Classicism.MapModels
import Classicism.Models.FiniteSupportL7Meets

/-!
# Group arguments of `finite-support-one-object`, certified (L7, 12 December 2026)

Each theorem is the map's generated statement for one verdict of one of the group's shared
arguments (`ModelStatements.lean`): for every monoid acting faithfully on `ℕ` meeting the
argument's conditions, the verdict in its ideally full model `MonoidModel.model`. The semantic
facts are in `Models/FiniteSupportL7.lean`, the members' conditions in
`Models/FiniteSupportL7Meets.lean`. Claude Opus 5.5 (Anthropic), prompted by Cian Dorr.
-/

namespace Classicism.Map.Arguments.finite_support_one_object

open Classicism.Meta Classicism.Meta.Intensional Classicism.Meta.Intensional.Premodel
  Classicism.Meta.Intensional.MonoidModel

namespace axiom_of_infinity

/-- The individuals are `ℕ` and the model is extensionally full (`MonoidModel.holds_axInf_e`). -/
theorem axiom_of_infinity_e :
    Statements.Arguments.finite_support_one_object.axiom_of_infinity.axiom_of_infinity_e :=
  fun M _ _ _ => verdict_holds (model_isModel M) (holdsAx_eq.2 (holds_axInf_e M)) |>.2

end axiom_of_infinity

namespace atomicity

/-- Below a nonzero relation is the singleton of one of its tuples whose arrow has a finitely
pinned singleton (`MonoidModel.holds_atomicity_of_pinnedAtoms`). -/
theorem atomicity_r : Statements.Arguments.finite_support_one_object.atomicity.atomicity_r :=
  fun M _ _ _ h => verdict_holds (model_isModel M)
    (holdsAx_indexed.2 fun ρ _ => holds_atomicity_of_pinnedAtoms h ρ) |>.2

end atomicity

namespace boolean_completeness_t

/-- A greatest lower bound of the upper bounds of the condition's family would be its least
finitely pinned cover (`MonoidModel.not_bcT_of_noLeastPinnedCover`). -/
theorem boolean_completeness_t :
    Statements.Arguments.finite_support_one_object.boolean_completeness_t.boolean_completeness_t :=
  fun M _ _ _ h => verdict_fails (model_isModel M)
    (not_holdsAx_of (Ax := P.BooleanCompletenessT.schema) rfl (not_bcT_of_noLeastPinnedCover h)) |>.2

end boolean_completeness_t

namespace tame_rigidity

/-- A weakly rigid relation is the transport of its extension, the arrows other than the
identity being finitely determined (`MonoidModel.holds_tameRigidity_of`). -/
theorem tame_rigidity_r : Statements.Arguments.finite_support_one_object.tame_rigidity.tame_rigidity_r :=
  fun M _ _ _ h => verdict_holds (model_isModel M)
    (holdsAx_indexed.2 fun ρ _ => holds_tameRigidity_of h ρ) |>.2

end tame_rigidity

namespace weakly_inextensible_comprehension

/-- No property coextensive with being even is weakly inextensible
(`MonoidModel.not_wic_of_evensAvoidable`). -/
theorem weakly_inextensible_comprehension_r :
    Statements.Arguments.finite_support_one_object.weakly_inextensible_comprehension.weakly_inextensible_comprehension_r :=
  fun M _ _ _ h => verdict_fails (model_isModel M)
    (not_holdsAx_of ⟨.arr .e .t, by simp, rfl⟩ (not_wic_of_evensAvoidable h)) |>.2

end weakly_inextensible_comprehension

end Classicism.Map.Arguments.finite_support_one_object
