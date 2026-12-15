import Classicism.MapModels
import Classicism.Models.R4FreeWordsInfinity
import Classicism.Models.R4ExtSupportRigid
import Classicism.Models.R4FreeWordsAtoms
import Classicism.Models.R4FreeWordsPower

/-!
# Group arguments of `externally-supported-action-models`, certified (R4, 12 December 2026)

Each theorem is the map's generated statement for one verdict of one of the group's shared
arguments (`ModelStatements.lean`): for every word alphabet `α` meeting the argument's conditions,
the verdict in the free-words model `R4Ext.FreeWords.model α` (the group's Lean family covers the
frame `free-words`). The construction and the general facts are in `Models/R4ExtSupport.lean` and
`Models/R4ExtSupportFacts.lean`, the frame in `Models/R4FreeWords.lean`. Claude Opus 5.5
(Anthropic), prompted by Cian Dorr.
-/

namespace Classicism.Map.Arguments.externally_supported_action_models

open Classicism.Meta Classicism.Meta.Intensional Classicism.Meta.Intensional.Premodel
  Classicism.Meta.Intensional.R4Ext

namespace suffix_lift_barcan

/-- Every word is right-cancellable and the identity on individuals, so every transport is onto:
the suffix lift of a supported intension is supported by what supports it
(`R4Ext.extSup_holds_box_bf`). -/
theorem necessary_barcan_r :
    Statements.Arguments.externally_supported_action_models.suffix_lift_barcan.necessary_barcan_r :=
  fun α _ => verdict_holds (FreeWords.model_isModel α)
    (holdsAx_indexed.2 fun σ _ => extSup_holds_box_bf FreeWords.countableSupport (FreeWords.indivs α)
      (FreeWords.star α) _ (FreeWords.indivs_supported α) (FreeWords.arrows_epi α) σ) |>.2

end suffix_lift_barcan

namespace unions_at_each_arrow

/-- The union of a supported property's instances is supported by what supports the property, the
group permuting the instances: it is their least upper bound, at every world
(`R4Ext.extSup_holds_box_bcLUB`). -/
theorem necessary_boolean_completeness_r :
    Statements.Arguments.externally_supported_action_models.unions_at_each_arrow.necessary_boolean_completeness_r :=
  fun α _ => verdict_holds (FreeWords.model_isModel α)
    ((FreeWords.model α).entails_holds (FreeWords.model_isModel α) P.NecBooleanCompleteness.of_lub.entails
      (holdsAx_indexed.2 fun ρ _ => extSup_holds_box_bcLUB FreeWords.countableSupport (FreeWords.indivs α)
        (FreeWords.star α) _ (FreeWords.indivs_supported α) ρ)) |>.2

end unions_at_each_arrow

namespace unsupported_pair

/-! A relation's countable support misses some pair, and the flip of that pair fixes the relation
while exchanging the pair's members (`Models/R4FreeWordsChoice.lean`). -/

theorem relational_choice_r :
    Statements.Arguments.externally_supported_action_models.unsupported_pair.relational_choice_r :=
  fun α _ => verdict_fails (FreeWords.model_isModel α)
    (not_holdsAx_of ⟨.rel (.arr .e .t), .e, ⟨trivial, trivial⟩, trivial, rfl⟩ FreeWords.not_rc) |>.2

theorem transversal_choice_r :
    Statements.Arguments.externally_supported_action_models.unsupported_pair.transversal_choice_r :=
  fun α _ => verdict_fails (FreeWords.model_isModel α) (not_holdsAx_of ⟨.e, trivial, rfl⟩ FreeWords.not_tc) |>.2

theorem well_ordering_r :
    Statements.Arguments.externally_supported_action_models.unsupported_pair.well_ordering_r :=
  fun α _ => verdict_fails (FreeWords.model_isModel α) (not_holdsAx_of ⟨.e, trivial, rfl⟩ FreeWords.not_wo) |>.2

end unsupported_pair

namespace infinity

/-- The property of having finitely many instances is fixed by every flip, so in the domain; there
are infinitely many individuals and propositions (`FreeWords.holds_box_axInf`). -/
theorem necessary_axiom_of_infinity_e :
    Statements.Arguments.externally_supported_action_models.infinity.necessary_axiom_of_infinity_e :=
  fun α _ => verdict_holds (FreeWords.model_isModel α) (holdsAx_eq.2 (FreeWords.holds_box_axInf .e (Or.inl rfl))) |>.2

theorem necessary_axiom_of_infinity_t :
    Statements.Arguments.externally_supported_action_models.infinity.necessary_axiom_of_infinity_t :=
  fun α _ => verdict_holds (FreeWords.model_isModel α)
    (holdsAx_eq.2 (FreeWords.holds_box_axInf (.rel .t) (Or.inr rfl))) |>.2

end infinity

namespace strong_atoms

/-- The singleton of the identity word is a proposition, and no word has two retractions
(`Premodel.holds_box_strongActuality_of_unique`). -/
theorem necessary_strong_actuality :
    Statements.Arguments.externally_supported_action_models.strong_atoms.necessary_strong_actuality :=
  fun α _ => verdict_holds (FreeWords.model_isModel α) (holdsAx_eq.2
    (holds_box_strongActuality_of_unique (FreeWords.model_isModel α) FreeWords.identitySingletons
      FreeWords.uniqueRetractionsEverywhere).2) |>.2

/-- The singleton of a tuple at a word is supported, and along any word becomes a singleton or
empty, words being right-cancellable (`FreeWords.holds_box_strongAtomicity`). -/
theorem necessary_strong_atomicity_r :
    Statements.Arguments.externally_supported_action_models.strong_atoms.necessary_strong_atomicity_r :=
  fun α _ => verdict_holds (FreeWords.model_isModel α)
    (holdsAx_indexed.2 fun ρ _ => FreeWords.holds_box_strongAtomicity ρ) |>.2

end strong_atoms

namespace rigid_comprehension

/-- The transport profile of a relation's actual extension is supported by what supports the
relation, and is rigid (`R4Ext.extSup_holds_box_rigidComprehension`). -/
theorem necessary_rigid_comprehension_r :
    Statements.Arguments.externally_supported_action_models.rigid_comprehension.necessary_rigid_comprehension_r :=
  fun α _ => verdict_holds (FreeWords.model_isModel α)
    (holdsAx_indexed.2 fun ρ _ => extSup_holds_box_rigidComprehension FreeWords.countableSupport
      (FreeWords.indivs α) (FreeWords.star α) _ (FreeWords.indivs_supported α) ρ) |>.2

end rigid_comprehension

namespace uncountable_word_choice

/-- A letter for each pair; the flip of a pair outside a subproperty's countable support moves its
instance at that pair's word (`FreeWords.not_ic`). -/
theorem intensional_choice_r :
    Statements.Arguments.externally_supported_action_models.uncountable_word_choice.intensional_choice_r :=
  fun α _ h => verdict_fails (FreeWords.model_isModel α)
    (not_holdsAx_of ⟨.e, trivial, rfl⟩ (FreeWords.not_ic h)) |>.2

end uncountable_word_choice

namespace countable_word_choice

/-- An instance chosen at each of the countably many words; the union of their countable supports
supports the choice (`FreeWords.holds_box_ic`; uses choice). -/
theorem necessary_intensional_choice_r :
    Statements.Arguments.externally_supported_action_models.countable_word_choice.necessary_intensional_choice_r :=
  fun α _ h => verdict_holds (FreeWords.model_isModel α)
    (holdsAx_indexed.2 fun σ _ => FreeWords.holds_box_ic h σ) |>.2

end countable_word_choice

namespace rigid_power

/-- Every rigid relation is the transport profile of its countably supported actual extension, and
a rigid subrelation of a transport is the transport of the rigid relation on the supported
`E ∩ l⁻¹[U]` (`FreeWords.holds_box_rigidPower`). -/
theorem necessary_rigid_power_r :
    Statements.Arguments.externally_supported_action_models.rigid_power.necessary_rigid_power_r :=
  fun α _ => verdict_holds (FreeWords.model_isModel α)
    (holdsAx_indexed.2 fun ρ _ => FreeWords.holds_box_rigidPower ρ) |>.2

end rigid_power

end Classicism.Map.Arguments.externally_supported_action_models
