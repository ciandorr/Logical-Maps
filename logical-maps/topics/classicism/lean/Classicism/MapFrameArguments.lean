import Classicism.ModelStatements
import Classicism.Models.FrameConditions
import Classicism.Models.FrameMeets

/-!
# The topic's frame arguments, certified

The topic's arguments for Grz, McKinsey, .2 and .3 from properties of the arrows of an action
model (`arguments/*.yaml`), each verdict one theorem `Arguments.<argument>.<principle>`, whose
type is the statement the map generates (`ModelStatements.lean`), as in `MapArguments.lean`,
which imports this file. The conditions are in `Models/FrameConditions.lean` and the semantics
in `Semantics/Frames.lean`; the models' proofs that they meet the conditions are in
`Models/FrameMeets.lean`.

Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 12 December 2026.
-/

namespace Classicism.Map.Arguments

open CategoryTheory Meta Meta.Intensional Meta.Intensional.Premodel

namespace maximal_partial_order_grz

/-- Grz holds where the arrows out of the evaluation object form a partial order with maximal
members (`Premodel.holds_grz_of_maxPO`). -/
theorem grz : Statements.Arguments.maximal_partial_order_grz.grz := by
  intro Sig C _ A M hP
  rw [holdsAx_ofPure]
  rintro _ rfl
  exact holds_grz_of_maxPO (A.reduct_isModel M) (𝟙 _) hP

end maximal_partial_order_grz

namespace maximal_partial_order_necessary_grz

/-- And necessarily, where they do at every reachable object. -/
theorem necessary_grz : Statements.Arguments.maximal_partial_order_necessary_grz.necessary_grz := by
  intro Sig C _ A M hP
  rw [holdsAx_ofPure]
  rintro _ rfl
  exact holdsSentence_box_of_forall (A.reduct_isModel M) fun k =>
    holds_grz_of_maxPO (A.reduct_isModel M) k (hP k)

end maximal_partial_order_necessary_grz

namespace recurrent_proposition_grz

/-- Grz fails where a true proposition is lost and regained after each of its worlds
(`Premodel.not_holds_grz_of_recurrent`). -/
theorem grz : Statements.Arguments.recurrent_proposition_grz.grz := by
  intro Sig C _ A M hR H
  rw [holdsAx_ofPure] at H
  exact not_holds_grz_of_recurrent (A.reduct_isModel M) (𝟙 _) hR (H _ rfl)

end recurrent_proposition_grz

namespace maximal_preorder_up_to_symmetry_grz

/-- Grz holds where the arrows out of the evaluation object have maximal members up to symmetry
(`Premodel.holds_grz_of_maxPreorderSym`). -/
theorem grz : Statements.Arguments.maximal_preorder_up_to_symmetry_grz.grz := by
  intro Sig C _ A M hP
  rw [holdsAx_ofPure]
  rintro _ rfl
  exact holds_grz_of_maxPreorderSym (A.reduct_isModel M) (𝟙 _) hP

end maximal_preorder_up_to_symmetry_grz

namespace maximal_preorder_up_to_symmetry_necessary_grz

/-- And necessarily, where they do at every reachable object. -/
theorem necessary_grz :
    Statements.Arguments.maximal_preorder_up_to_symmetry_necessary_grz.necessary_grz := by
  intro Sig C _ A M hP
  rw [holdsAx_ofPure]
  rintro _ rfl
  exact holdsSentence_box_of_forall (A.reduct_isModel M) fun k =>
    holds_grz_of_maxPreorderSym (A.reduct_isModel M) k (hP k)

end maximal_preorder_up_to_symmetry_necessary_grz

end Classicism.Map.Arguments
