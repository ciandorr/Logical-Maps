import Classicism.Map
import Classicism.Results.Other.R6Witnesses
import Classicism.Results.Other.R6Infinity
import Classicism.Results.Other.R6Irrecoverability

/-!
# The R6 results, certified (12 December 2026)

Certificates, as in `Map.lean`, for records whose Lean proofs waited for a model, proved on
branch `cloud/r6-result-models` (Claude Opus 5.5 (Anthropic), prompted by Cian Dorr).

- `maximalism-incompatible-with-intensional-choice`: the record's `Q` is true at the evaluation
  point of the point and three (`Models/R6PointThree.lean`), and `◇Q` refutes Intensional
  Choice at `e` in `C` (`Results/Other/R6Witnesses.lean`).
- `maximalism-incompatible-with-modalized-relational-choice`: through the certified
  `modalized-relational-choice-implies-intensional-choice`, as the first record's notes say. The
  record's own route, evaluating its `P` in `symmetric-class-reflecting-surjections`, is not
  needed.
- `pure-possibility-implies-axiom-of-infinity-t`: the write-up's `Π` holds in the full model on
  all maps between nonempty finite sets (`Models/R6FiniteSets.lean`), and `◇Π` gives the Axiom of
  Infinity at `t` in `C⁻` (`Results/Other/R6Infinity.lean`).
- `maximalist-distinctness-incompatible-with-necessary-irrecoverability`: Irrecoverability fails in
  the Lean model of `full-omega-chain-new-individuals` (`Results/Other/R6Irrecoverability.lean`).
-/

namespace Classicism.Map

open Meta AxiomSet

/-- `maximalism-incompatible-with-intensional-choice` -/
theorem maximalism_incompatible_with_intensional_choice :
    Statements.maximalism_incompatible_with_intensional_choice := by
  map_cert_incompatible r6_maximalist_ic_inconsistent

/-- `maximalism-incompatible-with-modalized-relational-choice` -/
theorem maximalism_incompatible_with_modalized_relational_choice :
    Statements.maximalism_incompatible_with_modalized_relational_choice :=
  fun hSig Ax hMax hMRC =>
    maximalism_incompatible_with_intensional_choice hSig Ax hMax
      (modalized_relational_choice_implies_intensional_choice hSig Ax hMRC)

/-- `pure-possibility-implies-axiom-of-infinity-t` -/
theorem pure_possibility_implies_axiom_of_infinity_t :
    Statements.pure_possibility_implies_axiom_of_infinity_t := by
  map_cert r6_possibility_entails_axiomOfInfinityT

/-- `maximalist-distinctness-incompatible-with-necessary-irrecoverability` -/
theorem maximalist_distinctness_incompatible_with_necessary_irrecoverability :
    Statements.maximalist_distinctness_incompatible_with_necessary_irrecoverability := by
  map_cert_incompatible r6_maximalist_necIrrecoverability_inconsistent

end Classicism.Map
