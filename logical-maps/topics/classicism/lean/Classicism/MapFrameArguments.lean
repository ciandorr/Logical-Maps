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

namespace directed_dot_two

/-- .2 holds where any two arrows out of the evaluation object have a common later world (`Premodel.dot2At_of_directed`). -/
theorem modal_dot_two : Statements.Arguments.directed_dot_two.modal_dot_two := by
  intro Sig C _ A M hD
  rw [holdsAx_ofPure]
  rintro _ rfl
  exact (holds_dotTwo_iff (A.reduct_isModel M) (𝟙 _)).2 (dot2At_of_directed hD)

end directed_dot_two

namespace directed_necessary_dot_two

/-- And necessarily, where they do at every reachable object. -/
theorem necessary_modal_dot_two : Statements.Arguments.directed_necessary_dot_two.necessary_modal_dot_two := by
  intro Sig C _ A M hD
  rw [holdsAx_ofPure]
  rintro _ rfl
  exact holdsSentence_box_of_forall (A.reduct_isModel M) fun k =>
    (holds_dotTwo_iff (A.reduct_isModel M) k).2 (dot2At_of_directed (hD k))

end directed_necessary_dot_two

namespace undirected_dot_two

/-- .2 fails in a full model where two arrows out of the evaluation object have no common later world (`Premodel.not_dot2At_of_undirected`). -/
theorem modal_dot_two : Statements.Arguments.undirected_dot_two.modal_dot_two := by
  intro Sig C _ A M hF hU H
  rw [holdsAx_ofPure] at H
  exact not_dot2At_of_undirected (A := A.reduct) hF hU ((holds_dotTwo_iff (A.reduct_isModel M) (𝟙 _)).1 (H _ rfl))

end undirected_dot_two

namespace undirected_necessary_dot_two

/-- And its necessitation, where two arrows out of some reachable object have none. -/
theorem necessary_modal_dot_two : Statements.Arguments.undirected_necessary_dot_two.necessary_modal_dot_two := by
  intro Sig C _ A M hF hU H
  rw [holdsAx_ofPure] at H
  obtain ⟨V, k, hU⟩ := hU
  exact not_holdsSentence_box_of_exists (A.reduct_isModel M) k
    (fun H' => not_dot2At_of_undirected (A := A.reduct) hF hU ((holds_dotTwo_iff (A.reduct_isModel M) k).1 H')) (H _ rfl)

end undirected_necessary_dot_two

namespace disjoint_persistent_dot_two

/-- .2 fails where two nonempty disjoint propositions are persistent (`Premodel.not_dot2At_of_disjointPersistent`). -/
theorem modal_dot_two : Statements.Arguments.disjoint_persistent_dot_two.modal_dot_two := by
  intro Sig C _ A M hP H
  rw [holdsAx_ofPure] at H
  exact not_dot2At_of_disjointPersistent (A := A.reduct) hP ((holds_dotTwo_iff (A.reduct_isModel M) (𝟙 _)).1 (H _ rfl))

end disjoint_persistent_dot_two

namespace disjoint_persistent_necessary_dot_two

/-- And its necessitation, where there are two at some reachable object. -/
theorem necessary_modal_dot_two : Statements.Arguments.disjoint_persistent_necessary_dot_two.necessary_modal_dot_two := by
  intro Sig C _ A M hP H
  rw [holdsAx_ofPure] at H
  obtain ⟨V, k, hP⟩ := hP
  exact not_holdsSentence_box_of_exists (A.reduct_isModel M) k
    (fun H' => not_dot2At_of_disjointPersistent (A := A.reduct) hP ((holds_dotTwo_iff (A.reduct_isModel M) k).1 H')) (H _ rfl)

end disjoint_persistent_necessary_dot_two

namespace separated_by_a_point_dot_two

/-- .2 fails where a proposition by a point is settled true after one arrow and settled false after another (`Premodel.not_dot2At_of_separated`). -/
theorem modal_dot_two : Statements.Arguments.separated_by_a_point_dot_two.modal_dot_two := by
  intro Sig C _ A M hS H
  rw [holdsAx_ofPure] at H
  exact not_dot2At_of_separated (A := A.reduct) hS.separatedProposition ((holds_dotTwo_iff (A.reduct_isModel M) (𝟙 _)).1 (H _ rfl))

end separated_by_a_point_dot_two

namespace comparable_dot_three

/-- .3 holds where any two arrows out of the evaluation object are comparable (`Premodel.dot3At_of_comparable`). -/
theorem modal_dot_three : Statements.Arguments.comparable_dot_three.modal_dot_three := by
  intro Sig C _ A M hC
  rw [holdsAx_ofPure]
  rintro _ rfl
  exact (holds_dotThree_iff (A.reduct_isModel M) (𝟙 _)).2 (dot3At_of_comparable hC)

end comparable_dot_three

namespace comparable_necessary_dot_three

/-- And necessarily, where they are at every reachable object. -/
theorem necessary_modal_dot_three : Statements.Arguments.comparable_necessary_dot_three.necessary_modal_dot_three := by
  intro Sig C _ A M hC
  rw [holdsAx_ofPure]
  rintro _ rfl
  exact holdsSentence_box_of_forall (A.reduct_isModel M) fun k =>
    (holds_dotThree_iff (A.reduct_isModel M) k).2 (dot3At_of_comparable (hC k))

end comparable_necessary_dot_three

namespace incomparable_dot_three

/-- .3 fails in a full model where two arrows out of the evaluation object are incomparable (`Premodel.not_dot3At_of_incomparable`). -/
theorem modal_dot_three : Statements.Arguments.incomparable_dot_three.modal_dot_three := by
  intro Sig C _ A M hF hI H
  rw [holdsAx_ofPure] at H
  exact not_dot3At_of_incomparable (A := A.reduct) hF hI ((holds_dotThree_iff (A.reduct_isModel M) (𝟙 _)).1 (H _ rfl))

end incomparable_dot_three

namespace incomparable_necessary_dot_three

/-- And its necessitation, where two arrows out of some reachable object are. -/
theorem necessary_modal_dot_three : Statements.Arguments.incomparable_necessary_dot_three.necessary_modal_dot_three := by
  intro Sig C _ A M hF hI H
  rw [holdsAx_ofPure] at H
  obtain ⟨V, k, hI⟩ := hI
  exact not_holdsSentence_box_of_exists (A.reduct_isModel M) k
    (fun H' => not_dot3At_of_incomparable (A := A.reduct) hF hI ((holds_dotThree_iff (A.reduct_isModel M) k).1 H')) (H _ rfl)

end incomparable_necessary_dot_three

namespace crossing_persistent_dot_three

/-- .3 fails where two persistent propositions cross (`Premodel.not_dot3At_of_crossing`). -/
theorem modal_dot_three : Statements.Arguments.crossing_persistent_dot_three.modal_dot_three := by
  intro Sig C _ A M hP H
  rw [holdsAx_ofPure] at H
  exact not_dot3At_of_crossing (A := A.reduct) hP ((holds_dotThree_iff (A.reduct_isModel M) (𝟙 _)).1 (H _ rfl))

end crossing_persistent_dot_three

namespace crossing_persistent_necessary_dot_three

/-- And its necessitation, where two cross at some reachable object. -/
theorem necessary_modal_dot_three : Statements.Arguments.crossing_persistent_necessary_dot_three.necessary_modal_dot_three := by
  intro Sig C _ A M hP H
  rw [holdsAx_ofPure] at H
  obtain ⟨V, k, hP⟩ := hP
  exact not_holdsSentence_box_of_exists (A.reduct_isModel M) k
    (fun H' => not_dot3At_of_crossing (A := A.reduct) hP ((holds_dotThree_iff (A.reduct_isModel M) k).1 H')) (H _ rfl)

end crossing_persistent_necessary_dot_three

namespace dead_end_mckinsey

/-- McKinsey holds where some arrow out of the evaluation object is a dead end (`Premodel.mcKinseyAt_of_deadEnd`). -/
theorem mckinsey : Statements.Arguments.dead_end_mckinsey.mckinsey := by
  intro Sig C _ A M hD
  rw [holdsAx_ofPure]
  rintro _ rfl
  exact (holds_mcKinsey_iff (A.reduct_isModel M) (𝟙 _)).2 (mcKinseyAt_of_deadEnd hD)

end dead_end_mckinsey

namespace dead_end_necessary_mckinsey

/-- And necessarily, where there is one out of every reachable object. -/
theorem necessary_mckinsey : Statements.Arguments.dead_end_necessary_mckinsey.necessary_mckinsey := by
  intro Sig C _ A M hD
  rw [holdsAx_ofPure]
  rintro _ rfl
  exact holdsSentence_box_of_forall (A.reduct_isModel M) fun k =>
    (holds_mcKinsey_iff (A.reduct_isModel M) k).2 (mcKinseyAt_of_deadEnd (hD k))

end dead_end_necessary_mckinsey

namespace split_proposition_mckinsey

/-- McKinsey fails where some proposition is split (`Premodel.not_mcKinseyAt_of_split`). -/
theorem mckinsey : Statements.Arguments.split_proposition_mckinsey.mckinsey := by
  intro Sig C _ A M hS H
  rw [holdsAx_ofPure] at H
  exact not_mcKinseyAt_of_split (A := A.reduct) hS ((holds_mcKinsey_iff (A.reduct_isModel M) (𝟙 _)).1 (H _ rfl))

end split_proposition_mckinsey

namespace split_proposition_necessary_mckinsey

/-- And its necessitation, where one is split at some reachable object. -/
theorem necessary_mckinsey : Statements.Arguments.split_proposition_necessary_mckinsey.necessary_mckinsey := by
  intro Sig C _ A M hS H
  rw [holdsAx_ofPure] at H
  obtain ⟨V, k, hS⟩ := hS
  exact not_holdsSentence_box_of_exists (A.reduct_isModel M) k
    (fun H' => not_mcKinseyAt_of_split (A := A.reduct) hS ((holds_mcKinsey_iff (A.reduct_isModel M) k).1 H')) (H _ rfl)

end split_proposition_necessary_mckinsey

namespace split_by_a_point_mckinsey

/-- McKinsey fails where a proposition by a point is split (`SplitByAPoint.splitProposition`). -/
theorem mckinsey : Statements.Arguments.split_by_a_point_mckinsey.mckinsey := by
  intro Sig C _ A M hS H
  rw [holdsAx_ofPure] at H
  exact not_mcKinseyAt_of_split (A := A.reduct) hS.splitProposition ((holds_mcKinsey_iff (A.reduct_isModel M) (𝟙 _)).1 (H _ rfl))

end split_by_a_point_mckinsey

namespace symmetric_dead_end_mckinsey

/-- McKinsey holds where some arrow out of the evaluation object is a dead end up to symmetry (`Premodel.mcKinseyAt_of_symmetricDeadEnd`). -/
theorem mckinsey : Statements.Arguments.symmetric_dead_end_mckinsey.mckinsey := by
  intro Sig C _ A M hD
  rw [holdsAx_ofPure]
  rintro _ rfl
  exact (holds_mcKinsey_iff (A.reduct_isModel M) (𝟙 _)).2 (mcKinseyAt_of_symmetricDeadEnd hD)

end symmetric_dead_end_mckinsey

namespace symmetric_dead_end_necessary_mckinsey

/-- And necessarily, where there is one out of every reachable object. -/
theorem necessary_mckinsey : Statements.Arguments.symmetric_dead_end_necessary_mckinsey.necessary_mckinsey := by
  intro Sig C _ A M hD
  rw [holdsAx_ofPure]
  rintro _ rfl
  exact holdsSentence_box_of_forall (A.reduct_isModel M) fun k =>
    (holds_mcKinsey_iff (A.reduct_isModel M) k).2 (mcKinseyAt_of_symmetricDeadEnd (hD k))

end symmetric_dead_end_necessary_mckinsey

namespace returning_worlds_mckinsey

/-- McKinsey fails in a full model in which every arrow out of the evaluation object has a
retraction and some arrow is not the identity (`Premodel.not_mcKinseyAt_of_returning`). -/
theorem mckinsey : Statements.Arguments.returning_worlds_mckinsey.mckinsey := by
  intro Sig C _ A M hF hR hN H
  rw [holdsAx_ofPure] at H
  refine not_mcKinseyAt_of_returning (A := A.reduct) hF (fun s => hR s.2) ?_
    ((holds_mcKinsey_iff (A.reduct_isModel M) (𝟙 _)).1 (H _ rfl))
  obtain ⟨V, k, hk⟩ := hN
  exact ⟨⟨V, k⟩, fun e => hk (congrArg (fun s : FrameWorld A.W₀ =>
    (⟨s.1, PUnit.unit, s.2⟩ : Tuple A.inner .t A.W₀)) e)⟩

end returning_worlds_mckinsey

namespace non_increasing_grz

/-- Grz holds where the points never increase along the arrows and every proposition is pinned
down by a finite set of points (`Premodel.holds_grz_of_nonIncreasing`). -/
theorem grz : Statements.Arguments.non_increasing_grz.grz := by
  intro Sig C _ A M ⟨ι, hle, hpin⟩
  rw [holdsAx_ofPure]
  rintro _ rfl
  exact holds_grz_of_nonIncreasing (A.reduct_isModel M) (𝟙 _) ι hle hpin

end non_increasing_grz

namespace eventually_fixed_mckinsey_dot_two

/-- McKinsey holds where the arrows are eventually fixed on every finite set of points
(`Premodel.mcKinseyAt_of_eventuallyFixed`). -/
theorem mckinsey : Statements.Arguments.eventually_fixed_mckinsey_dot_two.mckinsey := by
  intro Sig C _ A M ⟨ι, hP, hE⟩
  rw [holdsAx_ofPure]
  rintro _ rfl
  exact (holds_mcKinsey_iff (A.reduct_isModel M) (𝟙 _)).2
    (mcKinseyAt_of_eventuallyFixed (A := A.reduct) hP hE)

/-- And .2 (`Premodel.dot2At_of_eventuallyFixed`). -/
theorem modal_dot_two : Statements.Arguments.eventually_fixed_mckinsey_dot_two.modal_dot_two := by
  intro Sig C _ A M ⟨ι, hP, hE⟩
  rw [holdsAx_ofPure]
  rintro _ rfl
  exact (holds_dotTwo_iff (A.reduct_isModel M) (𝟙 _)).2
    (dot2At_of_eventuallyFixed (A := A.reduct) hP hE)

end eventually_fixed_mckinsey_dot_two

namespace settling_arrows_mckinsey

/-- McKinsey holds where, for every finite set of points, some arrow is settled on it up to
symmetry (`Premodel.mcKinseyAt_of_settling`). -/
theorem mckinsey : Statements.Arguments.settling_arrows_mckinsey.mckinsey := by
  intro Sig C _ A M ⟨ι, G, hG, hsym, hP, hS⟩
  rw [holdsAx_ofPure]
  rintro _ rfl
  exact (holds_mcKinsey_iff (A.reduct_isModel M) (𝟙 _)).2
    (mcKinseyAt_of_settling (A := A.reduct) hG hsym hP hS)

end settling_arrows_mckinsey

end Classicism.Map.Arguments
