import Classicism.MapModels
import Classicism.Models.L6Facts
import Classicism.Models.L6Meets

/-!
# Topic arguments certified on branch `cloud/l6-topic-arguments`

Each verdict is one theorem, `Classicism.Map.Arguments.<argument>.<principle>`, whose type is the
statement the map generates (`ModelStatements.lean`): for every intensional action model meeting
the argument's conditions (`Models/L6Conditions.lean`), the verdict. The semantic facts are in
`Models/L6Facts.lean` and `Semantics/`. Claude Opus 5.5 (Anthropic), prompted by Cian Dorr,
12 December 2026.
-/

namespace Classicism.Map.Arguments

open CategoryTheory Meta Meta.Intensional Meta.Intensional.Premodel

namespace potential_infinity_one_individual

/-- With one individual at every world, Potential Infinity at `e` fails: it gives possibly two
distinct individuals (`Premodel.not_holds_potentialInfinityE`). -/
theorem potential_infinity_e :
    Statements.Arguments.potential_infinity_one_individual.potential_infinity_e := by
  intro Sig C _ A M h1 H
  rw [holdsAx_ofPure] at H
  exact not_holds_potentialInfinityE (A.reduct_isModel M) (fun {V} _ => h1 V) (H _ rfl)

end potential_infinity_one_individual

namespace necessary_axiom_of_infinity_individuals

/-- At every world the property of holding only of finite properties is present and there are
infinitely many individuals, so the Axiom of Infinity at `e` holds there
(`Premodel.holds_axInf_of_finiteCards`). -/
theorem necessary_axiom_of_infinity_e :
    Statements.Arguments.necessary_axiom_of_infinity_individuals.necessary_axiom_of_infinity_e := by
  intro Sig C _ A M hFin hInf
  rw [holdsAx_ofPure]
  rintro _ rfl
  show A.reduct.Holds (𝟙 _) (Term.box (axInf .e)) .nil
  rw [A.reduct.holds_box (A.reduct_isModel M)]
  intro V k
  have : Infinite (A.reduct.Dom V .e) := hInf (𝟙 _ ≫ k)
  obtain ⟨Φ, hΦ⟩ := hFin (𝟙 _ ≫ k) .e (Or.inl rfl)
  exact holds_axInf_of_finiteCards (A.reduct_isModel M) (𝟙 _ ≫ k) .e
    (exists_finCards (A.reduct_isModel M) (𝟙 _ ≫ k) .e Φ hΦ)

end necessary_axiom_of_infinity_individuals

namespace necessary_axiom_of_infinity_propositions

/-- The same at `t` (`Premodel.holds_axInf_of_finiteCards`). -/
theorem necessary_axiom_of_infinity_t :
    Statements.Arguments.necessary_axiom_of_infinity_propositions.necessary_axiom_of_infinity_t := by
  intro Sig C _ A M hFin hInf
  rw [holdsAx_ofPure]
  rintro _ rfl
  show A.reduct.Holds (𝟙 _) (Term.box (axInf (.rel .t))) .nil
  rw [A.reduct.holds_box (A.reduct_isModel M)]
  intro V k
  have : Infinite (A.reduct.Dom V (.rel .t)) := hInf (𝟙 _ ≫ k)
  obtain ⟨Φ, hΦ⟩ := hFin (𝟙 _ ≫ k) (.rel .t) (Or.inr rfl)
  exact holds_axInf_of_finiteCards (A.reduct_isModel M) (𝟙 _ ≫ k) (.rel .t)
    (exists_finCards (A.reduct_isModel M) (𝟙 _ ≫ k) (.rel .t) Φ hΦ)

end necessary_axiom_of_infinity_propositions

namespace necessary_relational_choice_codomain_intensions

/-- At every world the model is extensionally full there (`CodomainIntensions.extFullAt`), so
Relational Choice holds there (`Premodel.holds_rc_at`). -/
theorem necessary_relational_choice_r :
    Statements.Arguments.necessary_relational_choice_codomain_intensions.necessary_relational_choice_r := by
  intro Sig C _ A M hC
  rw [holdsAx_ofPure]
  rintro _ ⟨σ, τ, -, -, rfl⟩
  show A.reduct.Holds (𝟙 _) (Term.box (P.RelationalChoice.quoted σ τ)) .nil
  rw [A.reduct.holds_box (A.reduct_isModel M)]
  intro V k
  exact holds_rc_at (A.reduct_isModel M) (fun ρ E => hC.extFullAt (𝟙 _ ≫ k) ρ E) (𝟙 _ ≫ k) σ τ

/-- And Transversal Choice (`Premodel.holds_tc_at`). -/
theorem necessary_transversal_choice_r :
    Statements.Arguments.necessary_relational_choice_codomain_intensions.necessary_transversal_choice_r := by
  intro Sig C _ A M hC
  rw [holdsAx_ofPure]
  rintro _ ⟨σ, -, rfl⟩
  show A.reduct.Holds (𝟙 _) (Term.box (P.TransversalChoice.quoted σ)) .nil
  rw [A.reduct.holds_box (A.reduct_isModel M)]
  intro V k
  exact holds_tc_at (A.reduct_isModel M) (fun ρ E => hC.extFullAt (𝟙 _ ≫ k) ρ E) (𝟙 _ ≫ k) σ

end necessary_relational_choice_codomain_intensions

namespace intensional_choice_well_ordering

/-- At every world `V`, the relation whose extension at every arrow into `U` is a well-ordering of
`U`'s domain depends only on the codomain, so is in the domain (`codomain-intensions`), and the least
instance of `F` under it witnesses Intensional Choice (`Premodel.holds_ic_of_wo`, in the truncation
at `V`). -/
theorem necessary_intensional_choice_r :
    Statements.Arguments.intensional_choice_well_ordering.necessary_intensional_choice_r := by
  intro Sig C _ A M hC
  rw [holdsAx_ofPure]
  rintro _ ⟨σ, -, rfl⟩
  show A.reduct.HoldsSentence (Term.box (P.IntensionalChoice.quoted σ))
  rw [A.reduct.box_iff_truncate (A.reduct_isModel M)]
  intro V h
  obtain ⟨Wo, hWo⟩ := hC h (.arr σ (.arr σ .t))
    {p | WellOrderingRel p.2.1.1 p.2.1.2.1} (fun _ _ _ _ hp => hp)
  refine holds_ic_of_wo (A.reduct.isModel_truncate h (A.reduct_isModel M)) σ Wo
    (fun {U} k x y => ?_)
  show (⟨U, (y, (x, PUnit.unit)), k⟩ : Tuple A.inner (.arr σ (.arr σ .t)) V) ∈ A.incl _ V Wo ↔ _
  rw [hWo]
  rfl

end intensional_choice_well_ordering

namespace sigma_top_pure_b

/-- With `Σ` by tops, each constant is defined by `⊤` at its type, so Pure B gives B relative to
`Σ` (`Premodel.holdsAx_b_of_definitions`). -/
theorem signature_b_r : Statements.Arguments.sigma_top_pure_b.signature_b_r := by
  intro Sig C _ A M _ hT hPB
  rw [AxiomSet.pureVersion_signatureB, holdsAx_ofPure, AxiomSet.pureB_pure_eq] at hPB
  exact holdsAx_b_of_definitions (B := A.reduct) (topDefs_definitions M hT)
    (topDefs_closedTypes M hT) hPB

end sigma_top_pure_b

namespace rigid_power_tight

/-- Where the rigid relations at every world are the disjunctions of haecceities, the power property
of a rigid relation is rigid (`Premodel.holds_rigidPower_of_hInt`). -/
theorem rigid_power_r : Statements.Arguments.rigid_power_tight.rigid_power_r := by
  intro Sig C _ A M hC
  rw [holdsAx_ofPure]
  rintro _ ⟨ρ, -, rfl⟩
  exact holds_rigidPower_of_hInt (A.reduct_isModel M) (𝟙 _) ρ (fun {V} k => hC (𝟙 _ ≫ k) ρ)

/-- And at every world. -/
theorem necessary_rigid_power_r : Statements.Arguments.rigid_power_tight.necessary_rigid_power_r := by
  intro Sig C _ A M hC
  rw [holdsAx_ofPure]
  rintro _ ⟨ρ, -, rfl⟩
  show A.reduct.Holds (𝟙 _) (Term.box (P.RigidPower.quoted ρ)) .nil
  rw [A.reduct.holds_box (A.reduct_isModel M)]
  intro V k
  exact holds_rigidPower_of_hInt (A.reduct_isModel M) (𝟙 _ ≫ k) ρ
    (fun {U} l => hC ((𝟙 _ ≫ k) ≫ l) ρ)

end rigid_power_tight

end Classicism.Map.Arguments
