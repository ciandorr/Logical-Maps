import Classicism.MapModels
import Classicism.Models.R2Facts
import Classicism.Models.R2SelfAtoms
import Classicism.MapL6Arguments
import Classicism.Results.Arity

/-!
# Topic arguments certified on branch `cloud/r2-finite-counting`

Each verdict is one theorem, `Classicism.Map.Arguments.<argument>.<principle>`, whose type is the
statement the map generates (`ModelStatements.lean`): for every intensional action model meeting
the argument's conditions (`Models/R2Conditions.lean`), the verdict. The semantic facts are in
`Models/R2Facts.lean`. Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 12 December 2026.
-/

namespace Classicism.Map.Arguments

open CategoryTheory Meta Meta.Intensional Meta.Intensional.Premodel

namespace finitely_many_arrows_and_individuals

/-- Every closed type is finite at every reachable object, so Finitude holds
(`Premodel.holdsAx_finitude`). Fullness is not used. -/
theorem finitude_r : Statements.Arguments.finitely_many_arrows_and_individuals.finitude_r := by
  intro Sig C _ A M _ hA hI
  rw [holdsAx_ofPure]
  exact holdsAx_finitude (A.reduct_isModel M) hA hI

end finitely_many_arrows_and_individuals

namespace analysis_finite_everywhere

/-- Finitude holds (`Premodel.holdsAx_finitude`), and entails Second-Order Analytic Necessitism
(`finitude-implies-second-order-analytic-necessitism`). -/
theorem second_order_analytic_necessitism :
    Statements.Arguments.analysis_finite_everywhere.second_order_analytic_necessitism := by
  intro Sig C _ A M hA hI
  rw [holdsAx_ofPure]
  exact A.reduct.entails_holds (A.reduct_isModel M) R2.finitude_entails_soan
    (holdsAx_finitude (A.reduct_isModel M) hA hI)

/-- Second-Order Analytic Necessitism gives Analytic Necessitism. -/
theorem analytic_necessitism :
    Statements.Arguments.analysis_finite_everywhere.analytic_necessitism := by
  intro Sig C _ A M hA hI
  rw [holdsAx_ofPure]
  exact A.reduct.entails_holds (A.reduct_isModel M)
    (AxiomSet.Entails.trans R2.finitude_entails_soan
      secondOrderAnalyticNecessitism_entails_analyticNecessitism)
    (holdsAx_finitude (A.reduct_isModel M) hA hI)

/-- Under Finitude no real number structure is possible, so every instance holds vacuously
(`Premodel.holdsAx_nsoa_of_finitude`). -/
theorem necessity_of_second_order_analysis :
    Statements.Arguments.analysis_finite_everywhere.necessity_of_second_order_analysis := by
  intro Sig C _ A M hA hI
  rw [holdsAx_ofPure]
  exact holdsAx_nsoa_of_finitude (A.reduct_isModel M) (holdsAx_finitude (A.reduct_isModel M) hA hI)

end analysis_finite_everywhere

namespace finite_rigidity_finite_everywhere

/-- Under Finitude every relation is finite (`finitude_finite_weak_inextensibility`). -/
theorem finite_weak_inextensibility_r :
    Statements.Arguments.finite_rigidity_finite_everywhere.finite_weak_inextensibility_r := by
  intro Sig C _ A M hA hI
  rw [holdsAx_ofPure]
  exact A.reduct.entails_holds (A.reduct_isModel M)
    Proofs.finitude_finite_weak_inextensibility.listEntails
    (holdsAx_finitude (A.reduct_isModel M) hA hI)

/-- Finitude is necessary, and so is the finiteness of every relation
(`finitude-implies-necessary-finite-weak-inextensibility`). -/
theorem necessary_finite_weak_inextensibility_r :
    Statements.Arguments.finite_rigidity_finite_everywhere.necessary_finite_weak_inextensibility_r := by
  intro Sig C _ A M hA hI
  rw [holdsAx_ofPure]
  exact A.reduct.entails_holds (A.reduct_isModel M)
    R2.finitude_entails_nfwi
    (holdsAx_finitude (A.reduct_isModel M) hA hI)

end finite_rigidity_finite_everywhere

namespace finitely_many_individuals_somewhere

/-- At the reachable object with finitely many individuals the Axiom of Infinity at `e` fails
(`Premodel.not_holds_axInf_of_finite`), so its necessitation fails. -/
theorem necessary_axiom_of_infinity_e :
    Statements.Arguments.finitely_many_individuals_somewhere.necessary_axiom_of_infinity_e := by
  rintro Sig C _ A M ⟨V, k, hV⟩ H
  rw [holdsAx_ofPure] at H
  have H1 : A.reduct.Holds (𝟙 _) (Term.box (axInf .e)) .nil := H _ rfl
  rw [A.reduct.holds_box (A.reduct_isModel M)] at H1
  have : Finite (A.reduct.Dom V .e) := hV
  exact not_holds_axInf_of_finite (A.reduct_isModel M) (𝟙 _ ≫ k) .e (H1 k)

end finitely_many_individuals_somewhere

namespace finitely_many_propositions_somewhere

/-- The same at `t`. -/
theorem necessary_axiom_of_infinity_t :
    Statements.Arguments.finitely_many_propositions_somewhere.necessary_axiom_of_infinity_t := by
  rintro Sig C _ A M ⟨V, k, hV⟩ H
  rw [holdsAx_ofPure] at H
  have H1 : A.reduct.Holds (𝟙 _) (Term.box (axInf (.rel .t))) .nil := H _ rfl
  rw [A.reduct.holds_box (A.reduct_isModel M)] at H1
  have : Finite (A.reduct.Dom V (.rel .t)) := hV
  exact not_holds_axInf_of_finite (A.reduct_isModel M) (𝟙 _ ≫ k) (.rel .t) (H1 k)

end finitely_many_propositions_somewhere

namespace full_fixed_arrow_no_self_atom

/-- The atom `{k}`, `k` fixed by `m ≠ 1`, becomes along `k` a proposition with `{1}` strictly below
it (`Premodel.not_holds_aasaT_of_fixed`). -/
theorem atoms_are_self_atoms_t :
    Statements.Arguments.full_fixed_arrow_no_self_atom.atoms_are_self_atoms_t := by
  intro Sig C _ A M hF hX H
  rw [holdsAx_ofPure] at H
  exact A.reduct.not_holds_aasaT_of_fixed (A.reduct_isModel M) hF hX (H _ rfl)

/-- The only possible proposition below `{k}` is `{k}`, no self-atom
(`Premodel.not_holds_selfAtomicityT_of_fixed`). -/
theorem self_atomicity_t :
    Statements.Arguments.full_fixed_arrow_no_self_atom.self_atomicity_t := by
  intro Sig C _ A M hF hX H
  rw [holdsAx_ofPure] at H
  exact A.reduct.not_holds_selfAtomicityT_of_fixed (A.reduct_isModel M) hF hX (H _ rfl)

end full_fixed_arrow_no_self_atom

namespace full_self_atomicity_trivial_stabilisers

/-- Self-Atomicity at `t` holds at every reachable world, every singleton being a self-atom
(`Premodel.holds_box_selfAtomicityT_of_trivial`); a full model has □Intensional Choice
(`intensional-choice-well-ordering`, as it meets `codomain-intensions`), and the two give
□Self-Atomicity at every relational type
(`necessary-self-atomicity-t-and-necessary-intensional-choice-imply-necessary-self-atomicity-r`). -/
theorem necessary_self_atomicity_r :
    Statements.Arguments.full_self_atomicity_trivial_stabilisers.necessary_self_atomicity_r := by
  intro Sig C _ A M hF hT
  have hIC := intensional_choice_well_ordering.necessary_intensional_choice_r A M
    (Full.codomainIntensions hF)
  rw [holdsAx_ofPure] at hIC ⊢
  refine A.reduct.entails_holds (A.reduct_isModel M)
    Meta.necessary_self_atomicity_t_and_necessary_intensional_choice_imply_necessary_self_atomicity_r
    fun a ha => ha.elim (fun e => ?_) (hIC a)
  rw [show a = _ from e]
  exact A.reduct.holds_box_selfAtomicityT_of_trivial (A.reduct_isModel M) hF hT

end full_self_atomicity_trivial_stabilisers

namespace full_epic_barcan_relational

/-- In a full model transport along an epimorphism is onto at every relational type
(`Premodel.full_map_surjective_of_epi`), so BF holds at every relational type at every world. -/
theorem necessary_barcan_relational :
    Statements.Arguments.full_epic_barcan_relational.necessary_barcan_relational := by
  intro Sig C _ A M hF hE
  rw [holdsAx_ofPure]
  rintro _ ⟨ρ, -, rfl⟩
  show A.reduct.Holds (𝟙 _) (Term.box (Sentence.bf (.rel ρ))) .nil
  rw [A.reduct.holds_box (A.reduct_isModel M)]
  intro V k
  exact A.reduct.holds_bf_of_surjective (A.reduct_isModel M) (.rel ρ) (𝟙 _ ≫ k) fun {U} l => by
    have := hE (𝟙 _ ≫ k) l
    exact full_map_surjective_of_epi hF l ρ

end full_epic_barcan_relational

end Classicism.Map.Arguments
