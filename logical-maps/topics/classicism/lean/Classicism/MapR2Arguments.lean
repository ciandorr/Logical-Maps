import Classicism.MapModels
import Classicism.Models.R2Facts
import Classicism.Models.R2SelfAtoms
import Classicism.MapL6Arguments
import Classicism.Results.Arity
import Classicism.Results.Other.R2Atoms
import Classicism.Models.R2Bounded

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

namespace necessary_potential_infinity_propositions

/-- At every reachable object `V` there is an arrow to an object with infinitely many propositions, where
the Axiom of Infinity at `(.rel .t)` holds (`Premodel.holds_axInf_of_finiteCards`); so Possible Infinity
holds at `V`, and Potential Infinity follows in `C`
(`possible-infinity-t-implies-potential-infinity-t`, sound at `V`). -/
theorem necessary_potential_infinity_t :
    Statements.Arguments.necessary_potential_infinity_propositions.necessary_potential_infinity_t := by
  intro Sig C _ A M hFin hEv
  have M' : A.reduct.IsModel := A.reduct_isModel M
  rw [holdsAx_ofPure]
  rintro _ rfl
  show A.reduct.Holds (𝟙 _) (Term.box P.PotentialInfinityT.quoted) .nil
  rw [A.reduct.holds_box M']
  intro V k
  obtain ⟨U, j, hU⟩ := hEv (𝟙 _ ≫ k)
  have : Infinite (A.reduct.Dom U (.rel .t)) := hU
  obtain ⟨Φ, hΦ⟩ := hFin ((𝟙 _ ≫ k) ≫ j) (.rel .t) (Or.inr rfl)
  have hAx : A.reduct.Holds ((𝟙 _ ≫ k) ≫ j) (axInf (.rel .t)) .nil :=
    holds_axInf_of_finiteCards M' ((𝟙 _ ≫ k) ≫ j) (.rel .t) (exists_finCards M' ((𝟙 _ ≫ k) ≫ j) (.rel .t) Φ hΦ)
  have hDia : A.reduct.Holds (𝟙 _ ≫ k) P.PossibleInfinityT.quoted .nil := by
    rw [possibleInfinityT_eq, A.reduct.holds_dia M']
    exact ⟨U, j, hAx⟩
  exact holds_at_of_entails M' Proofs.possible_infinity_t_implies_potential_infinity_t.entails
    (𝟙 _ ≫ k) (by rintro _ rfl; exact hDia) _ rfl

end necessary_potential_infinity_propositions

namespace necessary_potential_infinity_individuals

/-- At every reachable object `V` there is an arrow to an object with infinitely many individuals, where
the Axiom of Infinity at `.e` holds (`Premodel.holds_axInf_of_finiteCards`); so Possible Infinity
holds at `V`, and Potential Infinity follows in `C`
(`possible-infinity-e-implies-potential-infinity-e`, sound at `V`). -/
theorem necessary_potential_infinity_e :
    Statements.Arguments.necessary_potential_infinity_individuals.necessary_potential_infinity_e := by
  intro Sig C _ A M hFin hEv
  have M' : A.reduct.IsModel := A.reduct_isModel M
  rw [holdsAx_ofPure]
  rintro _ rfl
  show A.reduct.Holds (𝟙 _) (Term.box P.PotentialInfinityE.quoted) .nil
  rw [A.reduct.holds_box M']
  intro V k
  obtain ⟨U, j, hU⟩ := hEv (𝟙 _ ≫ k)
  have : Infinite (A.reduct.Dom U .e) := hU
  obtain ⟨Φ, hΦ⟩ := hFin ((𝟙 _ ≫ k) ≫ j) .e (Or.inl rfl)
  have hAx : A.reduct.Holds ((𝟙 _ ≫ k) ≫ j) (axInf .e) .nil :=
    holds_axInf_of_finiteCards M' ((𝟙 _ ≫ k) ≫ j) .e (exists_finCards M' ((𝟙 _ ≫ k) ≫ j) .e Φ hΦ)
  have hDia : A.reduct.Holds (𝟙 _ ≫ k) P.PossibleInfinityE.quoted .nil := by
    rw [possibleInfinityE_eq, A.reduct.holds_dia M']
    exact ⟨U, j, hAx⟩
  exact holds_at_of_entails M' Proofs.possible_infinity_e_implies_potential_infinity_e.entails
    (𝟙 _ ≫ k) (by rintro _ rfl; exact hDia) _ rfl

end necessary_potential_infinity_individuals

namespace full_comparable_free_arrows_self_atoms

/-- A self-atom's transport along each of its arrows is `{𝟙}`, so its arrows are free and, being
comparable, one (`Premodel.holds_selfAtomsAreAtomsT_of_comparable`): Self-atoms are atoms at `t`,
and so at every relational type (`self-atoms-are-atoms-t-implies-self-atoms-are-atoms-r`). -/
theorem self_atoms_are_atoms_r :
    Statements.Arguments.full_comparable_free_arrows_self_atoms.self_atoms_are_atoms_r := by
  intro Sig C _ A M hF hC
  rw [holdsAx_ofPure]
  refine A.reduct.entails_holds (A.reduct_isModel M)
    Proofs.self_atoms_are_atoms_t_implies_self_atoms_are_atoms_r.entails fun a e => ?_
  rw [show a = _ from e]
  exact A.reduct.holds_selfAtomsAreAtomsT_of_comparable (A.reduct_isModel M) hF (𝟙 _) hC

end full_comparable_free_arrows_self_atoms

namespace full_comparable_free_arrows_everywhere_self_atoms

/-- The same at every reachable world (`Premodel.holds_box_selfAtomsAreAtomsT_of_comparable`),
necessitated (`necessary-self-atoms-are-atoms-t-implies-necessary-self-atoms-are-atoms-r`). -/
theorem necessary_self_atoms_are_atoms_r :
    Statements.Arguments.full_comparable_free_arrows_everywhere_self_atoms.necessary_self_atoms_are_atoms_r := by
  intro Sig C _ A M hF hC
  rw [holdsAx_ofPure]
  refine A.reduct.entails_holds (A.reduct_isModel M)
    Proofs.necessary_self_atoms_are_atoms_t_implies_necessary_self_atoms_are_atoms_r.entails
    fun a e => ?_
  rw [show a = _ from e]
  exact A.reduct.holds_box_selfAtomsAreAtomsT_of_comparable (A.reduct_isModel M) hF hC

end full_comparable_free_arrows_everywhere_self_atoms

namespace full_uniquely_factored_everywhere_self_atoms_strong

/-- □Self-atoms are atoms, as in `full-comparable-free-arrows-everywhere-self-atoms`, gives
□Self-atoms are strong atoms
(`necessary-self-atoms-are-atoms-r-implies-necessary-self-atoms-are-strong-atoms-r`); the unique
factorization is not needed for it. -/
theorem necessary_self_atoms_are_strong_atoms_r :
    Statements.Arguments.full_uniquely_factored_everywhere_self_atoms_strong.necessary_self_atoms_are_strong_atoms_r := by
  intro Sig C _ A M hF hC _
  have h := full_comparable_free_arrows_everywhere_self_atoms.necessary_self_atoms_are_atoms_r A M hF hC
  rw [holdsAx_ofPure] at h ⊢
  exact A.reduct.entails_holds (A.reduct_isModel M) R2Atoms.nec_saa_implies_nec_sasa_r2.entails h

end full_uniquely_factored_everywhere_self_atoms_strong

namespace boundedly_many_individuals

/-- The numeral `Suc^{n+1} 𝟎` at `e` holds, at every world, of no property
(`Premodel.not_holds_potInf_of_bounded`). -/
theorem potential_infinity_e :
    Statements.Arguments.boundedly_many_individuals.potential_infinity_e := by
  rintro Sig C _ A M ⟨n, hb⟩ H
  rw [holdsAx_ofPure] at H
  exact not_holds_potInf_of_bounded (A.reduct_isModel M) .e n hb (H _ rfl)

end boundedly_many_individuals

namespace boundedly_many_propositions

/-- The same at `t`. -/
theorem potential_infinity_t :
    Statements.Arguments.boundedly_many_propositions.potential_infinity_t := by
  rintro Sig C _ A M ⟨n, hb⟩ H
  rw [holdsAx_ofPure] at H
  exact not_holds_potInf_of_bounded (A.reduct_isModel M) (.rel .t) n hb (H _ rfl)

end boundedly_many_propositions

end Classicism.Map.Arguments
