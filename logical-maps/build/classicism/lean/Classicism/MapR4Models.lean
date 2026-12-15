import Classicism.MapModels
import Classicism.Models.R4Absorbing

/-!
# Model verdicts of `absorbing-entrance-swappable-pairs`, certified (R4, 12 December 2026)

The member's own verdicts that no general argument gives, on its Lean model
(`Models/R4Absorbing.lean`). Claude Opus 5.5 (Anthropic), prompted by Cian Dorr.
-/

namespace Classicism.Map.Models.absorbing_entrance_swappable_pairs

open Classicism.Meta Classicism.Meta.Intensional Classicism.Meta.Intensional.Premodel
  Classicism.Meta.Intensional.R4Ext

/-- The union of a supported property's instances is supported (`R4Ext.extSup_holds_box_bcLUB`). -/
theorem necessary_boolean_completeness_r :
    Statements.Models.absorbing_entrance_swappable_pairs.necessary_boolean_completeness_r :=
  verdict_holds Absorbing.model_isModel (Absorbing.model.entails_holds Absorbing.model_isModel
    P.NecBooleanCompleteness.of_lub.entails (holdsAx_indexed.2 fun ρ _ => Absorbing.holds_box_bcLUB ρ))

/-- The transport profile of a relation's actual extension is supported and rigid
(`R4Ext.extSup_holds_box_rigidComprehension`). -/
theorem necessary_rigid_comprehension_r :
    Statements.Models.absorbing_entrance_swappable_pairs.necessary_rigid_comprehension_r :=
  verdict_holds Absorbing.model_isModel (holdsAx_indexed.2 fun ρ _ => Absorbing.holds_box_rigidComprehension ρ)

/-- A transversal of being in the same pair has finite support; the swap of a pair outside it
(`Absorbing.not_tc`). -/
theorem transversal_choice_r :
    Statements.Models.absorbing_entrance_swappable_pairs.transversal_choice_r :=
  verdict_fails Absorbing.model_isModel (not_holdsAx_of ⟨.e, trivial, rfl⟩ Absorbing.not_tc)

end Classicism.Map.Models.absorbing_entrance_swappable_pairs
