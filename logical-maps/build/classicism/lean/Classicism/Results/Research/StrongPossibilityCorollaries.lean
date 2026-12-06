import Classicism.Results.Research.StrongPossibilityMap

/-! Short certificates for consequences of the two Strong Possibility inconsistency theorems.
The individual result records also give their direct mathematical arguments. -/

namespace Classicism.Map

open Meta

private theorem pure : Statements.strong_possibility_r_inconsistent :=
  StrongPossibilityMap.strong_possibility_r_inconsistent

private theorem named : Statements.strong_possibility_signature_r_inconsistent :=
  StrongPossibilityMap.strong_possibility_signature_r_inconsistent

private theorem entails_of_inconsistent {Sig : Signature} {Ax B : AxiomSet Sig}
    (h : ¬ AxiomSet.Consistent Ax) : AxiomSet.Entails Ax B :=
  fun _ _ => Derivable.botE (Classical.byContradiction h)

theorem maximalism_signature_incompatible_with_strong_possibility_pure :
    Statements.maximalism_signature_incompatible_with_strong_possibility_pure :=
  fun hs Ax _ sp => pure hs Ax sp


theorem strong_possibility_and_strong_actuality_incompatible :
    Statements.strong_possibility_and_strong_actuality_incompatible :=
  fun hs Ax sp _ => pure hs Ax sp


theorem strong_possibility_incompatible_with_barcan_t :
    Statements.strong_possibility_incompatible_with_barcan_t :=
  fun hs Ax sp _ => pure hs Ax sp


theorem strong_possibility_signature_and_truths_are_nd_necessary_incompatible :
    Statements.strong_possibility_signature_and_truths_are_nd_necessary_incompatible :=
  fun hs Ax sp _ => named hs Ax sp


theorem strong_possibility_signature_r_implies_distinctness_signature_r :
    Statements.strong_possibility_signature_r_implies_distinctness_signature_r :=
  fun hs Ax sp => entails_of_inconsistent (named hs Ax sp)


end Classicism.Map
