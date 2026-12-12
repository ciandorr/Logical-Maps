import Classicism.Map
import Classicism.Certified.L4
import Classicism.Results.Lists

/-!
# The L4 results, certified (11–12 December 2026)

Certificates, as in `Map.lean`, for records of the map that had Lean statements but no proofs,
proved on branch `cloud/l4-older-results` (Claude Opus 5.5 (Anthropic), prompted by Cian Dorr).
The shallow proofs are in `Results/Records/L4.lean`, certified as entailments, and derived, in
`Certified/L4.lean`. The two incompatibilities with three premises are assembled here from the
derivation of `A → B → ¬D` (`not_consistent_of_imp_imp_neg`); the Rigid Comprehension result
is the unary record vectorized, at every relational type (`schema_subset_args`).
-/

namespace Classicism.Meta
open AxiomSet

/-- `C⁻ ⊢ A → B → ¬D` makes `A`, `B` and `D` together inconsistent: the form in which the
translator derives a record with three premises concluding `False`. -/
theorem not_consistent_of_imp_imp_neg {Sig : Signature} {A B D : Sentence Sig}
    (h : C.TheoremMinus (Term.imp A (Term.imp B (Term.neg D)))) :
    ¬ Consistent (single A ∪ single B ∪ single D) :=
  fun hc => hc (Derivable.notE (Theorem.ax (Or.inr rfl))
    (Theorem.mp (Theorem.mp (Theorem.ofCMinus h) (Theorem.ax (Or.inl (Or.inl rfl))))
      (Theorem.ax (Or.inl (Or.inr rfl)))))

/-- A derivation transfers to a sentence with the same `β`-normal form after `n` passes, the
equation decided by evaluation (`Conv.of_nf`): the bridge from the translator's derivation of
a shallow theorem, whose sentence is `β`-reduced where the quoted principles are not, to the
quoted sentences. -/
theorem Theorem.of_nf {Ax : AxiomSet Sig} {p q : Sentence Sig} (h : Theorem Ax p) (n : Nat)
    (e : Term.nf n p = Term.nf n q) : Theorem Ax q :=
  Derivable.conv h (Conv.of_nf n p q e)

/-- `barcan-and-axiom-of-infinity-t-incompatible-with-finite-weak-rigidity`, through the
instance of Finite Weak Rigidity at `t` (the list form at the one-element list `[t]`). -/
theorem bfT_infT_finiteWeakRigidity_inconsistent :
    ¬ Consistent (P.BarcanT.schema ∪ P.AxiomOfInfinityT.schema ∪
      P.FiniteWeakRigidity.listSchema) := fun hc =>
  not_consistent_of_imp_imp_neg (D := P.FiniteWeakRigidity.quoted Ty.t)
    (Theorem.of_nf Proofs.barcan_and_axiom_of_infinity_t_incompatible_with_finite_weak_rigidity.derivable 8 rfl)
    (Consistent.of_entails (Entails.union (Entails.union
      (Entails.trans (Entails.union_left _ _) (Entails.union_left _ _))
      (Entails.trans (Entails.union_left _ _) (Entails.union_right _ _)))
      (Entails.trans (Entails.trans (Entails.union_right _ _)
        P.FiniteWeakRigidity.listSchema_entails_schema)
        (Entails.of_subset fun _ h => ⟨Ty.t, trivial, h⟩))) hc)

set_option maxHeartbeats 4000000 in
/-- `necessary-barcan-and-axiom-of-infinity-t-incompatible-with-finite-rigidity`. -/
theorem necBfT_infT_finiteRigidity_inconsistent :
    ¬ Consistent (P.NecBarcanT.schema ∪ P.AxiomOfInfinityT.schema ∪
      P.FiniteRigidity.listSchema) := fun hc =>
  not_consistent_of_imp_imp_neg (D := P.FiniteRigidity.quoted Ty.t)
    (Theorem.of_nf Proofs.necessary_barcan_and_axiom_of_infinity_t_incompatible_with_finite_rigidity.derivable 8 rfl)
    (Consistent.of_entails (Entails.union (Entails.union
      (Entails.trans (Entails.union_left _ _) (Entails.union_left _ _))
      (Entails.trans (Entails.union_left _ _) (Entails.union_right _ _)))
      (Entails.trans (Entails.trans (Entails.union_right _ _)
        P.FiniteRigidity.listSchema_entails_schema)
        (Entails.of_subset fun _ h => ⟨Ty.t, trivial, h⟩))) hc)

/-- `strong-atomicity-t-rigid-comprehension-and-barcan-relational-imply-necessary-rigid-comprehension`,
at every relational type: the record at `σt`, vectorized. -/
theorem strong_atomicity_t_rigid_comprehension_and_barcan_relational_imply_necessary_rigid_comprehension :
    P.StrongAtomicityT.schema ∪ P.RigidComprehension.schema ∪ P.BarcanRelational.schema ⟹
      P.NecRigidComprehension.schema :=
  Entails.mono_right (schema_subset_args _)
    (Entails.trans (Entails.of_subset fun _ h => by
        rcases h with ((((h | h) | h) | h) | h)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
        · exact Or.inr h)
      Proofs.strong_atomicity_t_rigid_comprehension_and_barcan_relational_imply_necessary_rigid_comprehension.listEntails)

/-! ### Maximalism and `□`Finite Rigidity -/

/-- The Fregean Axiom holds in the full Henkin model on `ℕ`, as in `Prop` (it is `propext`). -/
theorem fregean_holds_nat : Sentence.holds (Interp.ofDomain ℕ) P.FregeanAxiom.quoted := by
  intro p q
  show (¬ ((¬ p ∨ q) ∧ (¬ q ∨ p))) ∨ p = q
  by_cases h : (¬ p ∨ q) ∧ (¬ q ∨ p)
  · exact Or.inr (propext ⟨fun hp => h.1.resolve_left (not_not.mpr hp),
      fun hq => h.2.resolve_left (not_not.mpr hq)⟩)
  · exact Or.inl h

set_option maxHeartbeats 4000000 in
/-- **Finite Rigidity at `e` fails in the full Henkin model on `ℕ`**: the Fregean Axiom and the
Axiom of Infinity at `e` hold there, and `C⁻` derives from them the negation of Finite Rigidity
at `e` (`Proofs.fregean_and_axiom_of_infinity_e_exclude_finite_rigidity`), so it holds there. -/
theorem not_finiteRigidityE_holds_nat :
    Sentence.holds (Interp.ofDomain ℕ) (Term.neg (P.FiniteRigidity.quoted Ty.e)) :=
  have h : ¬ Sentence.holds (Interp.ofDomain ℕ) P.FregeanAxiom.quoted ∨
      (¬ Sentence.holds (Interp.ofDomain ℕ) P.AxiomOfInfinityE.quoted ∨
        Sentence.holds (Interp.ofDomain ℕ) (Term.neg (P.FiniteRigidity.quoted Ty.e))) :=
    C.TheoremMinus.holds (Interp.ofDomain ℕ)
      (p := Term.imp P.FregeanAxiom.quoted (Term.imp P.AxiomOfInfinityE.quoted
        (Term.neg (P.FiniteRigidity.quoted Ty.e))))
      (Theorem.of_nf Proofs.fregean_and_axiom_of_infinity_e_exclude_finite_rigidity.derivable 8 rfl)
  (h.resolve_left (not_not.mpr fregean_holds_nat)).resolve_left
    (not_not.mpr axiomOfInfinityE_holds_nat)

/-- The negation of Finite Rigidity at `e` is consistent with `C`. -/
theorem not_finiteRigidityE_consistent :
    Consistent (single (Term.neg (P.FiniteRigidity.quoted Ty.e))) :=
  Consistent.of_interp (Interp.ofDomain ℕ) fun _ h => h ▸ not_finiteRigidityE_holds_nat

/-- `maximalist-distinctness-incompatible-with-necessary-finite-rigidity-r`: Maximalism makes the
negation of Finite Rigidity at `e` possible, against the necessitation of that instance, which is
the list form of `□`Finite Rigidity at the one-element list `[e]`. -/
theorem maximalist_necFiniteRigidity_inconsistent :
    ¬ Consistent (maximalist (Sig := Signature.pure) ∪ P.NecFiniteRigidity.listSchema) := fun hc =>
  max_box_inconsistent (Consistent.empty_union not_finiteRigidityE_consistent) rfl
    (Consistent.mono (fun a ha => ha.elim Or.inl fun h => Or.inr
      ⟨[Ty.e], by decide, by rw [P.NecFiniteRigidity.listQuoted_single]; exact h⟩) hc)

/-! ### Finite (Weak) Rigidity: the records at `σt`, vectorized, at every relational type -/

/-- `finite-weak-rigidity-implies-tame-rigidity`, at every relational type. -/
theorem finite_weak_rigidity_implies_tame_rigidity :
    P.FiniteWeakRigidity.listSchema ⟹ P.TameRigidity.schema :=
  Entails.mono_right (schema_subset_args _)
    Proofs.finite_weak_rigidity_implies_tame_rigidity.listEntails

/-- `finite-rigidity-implies-rigid-power`, at every relational type. -/
theorem finite_rigidity_implies_rigid_power :
    P.FiniteRigidity.listSchema ⟹ P.RigidPower.schema :=
  Entails.mono_right (schema_subset_args _)
    Proofs.finite_rigidity_implies_rigid_power.listEntails

/-- `finite-weak-rigidity-implies-weakly-rigid-power`, at every relational type. -/
theorem finite_weak_rigidity_implies_weakly_rigid_power :
    P.FiniteWeakRigidity.listSchema ⟹ P.WeaklyRigidPower.schema :=
  Entails.mono_right (schema_subset_args _)
    Proofs.finite_weak_rigidity_implies_weakly_rigid_power.listEntails

/-! ### Finitude (December 2026)

The records with Finitude as premise use it at the type `(σ̄t)t` of the numbers counted at the
tuple (`finitude_box`), a single type, through `P.Finitude.listSchema_entails_schema`. -/

/-- `finitude-and-potential-infinity-e-incompatible`, through Finitude at `(et)t`. -/
theorem finitude_potInfE_inconsistent :
    ¬ Consistent (P.Finitude.listSchema ∪ P.PotentialInfinityE.schema) := fun hc =>
  not_consistent_of_imp_neg
    (A := P.Finitude.quoted (.rel (.arr (.rel (.arr .e .t)) .t))) (B := P.PotentialInfinityE.quoted)
    Proofs.finitude_and_potential_infinity_e_incompatible.derivable
    (Consistent.of_entails (Entails.union
      (Entails.trans (Entails.trans (Entails.union_left _ _) P.Finitude.listSchema_entails_schema)
        (Entails.of_subset fun _ h => ⟨_, by decide, h⟩))
      (Entails.union_right _ _)) hc)

/-- `finitude-and-potential-infinity-t-incompatible`, through Finitude at `(tt)t`. -/
theorem finitude_potInfT_inconsistent :
    ¬ Consistent (P.Finitude.listSchema ∪ P.PotentialInfinityT.schema) := fun hc =>
  not_consistent_of_imp_neg
    (A := P.Finitude.quoted (.rel (.arr (.rel (.arr (.rel .t) .t)) .t)))
    (B := P.PotentialInfinityT.quoted)
    Proofs.finitude_and_potential_infinity_t_incompatible.derivable
    (Consistent.of_entails (Entails.union
      (Entails.trans (Entails.trans (Entails.union_left _ _) P.Finitude.listSchema_entails_schema)
        (Entails.of_subset fun _ h => ⟨_, by decide, h⟩))
      (Entails.union_right _ _)) hc)

/-- `finitude-implies-necessary-finite-weak-inextensibility`. -/
theorem finitude_implies_necessary_finite_weak_inextensibility :
    P.Finitude.listSchema ⟹ P.NecFiniteWeakInextensibility.listSchema :=
  Entails.trans P.Finitude.listSchema_entails_schema
    Proofs.finitude_implies_necessary_finite_weak_inextensibility.listEntails

/-- `finitude-implies-necessary-rigid-comprehension`, at every relational type. -/
theorem finitude_implies_necessary_rigid_comprehension :
    P.Finitude.listSchema ⟹ P.NecRigidComprehension.schema :=
  Entails.mono_right (schema_subset_args _) (Entails.trans P.Finitude.listSchema_entails_schema
    Proofs.finitude_implies_necessary_rigid_comprehension.listEntails)

/-- `finitude-implies-necessary-well-ordering`. -/
theorem finitude_implies_necessary_well_ordering :
    P.Finitude.listSchema ⟹ P.NecWellOrdering.schema :=
  Entails.trans P.Finitude.listSchema_entails_schema
    Proofs.finitude_implies_necessary_well_ordering.entails

/-- `finitude-implies-necessary-atomicity`. -/
theorem finitude_implies_necessary_atomicity :
    P.Finitude.listSchema ⟹ P.NecAtomicity.schema :=
  Entails.trans P.Finitude.listSchema_entails_schema
    Proofs.finitude_implies_necessary_atomicity.entails

/-- `necessary-barcan-and-finite-rigidity-imply-finitude`, with `□`BF over every list. -/
theorem necessary_barcan_and_finite_rigidity_imply_finitude :
    P.NecBarcan.schema ∪ P.FiniteRigidity.listSchema ⟹ P.Finitude.listSchema :=
  Entails.trans (Entails.union
      (Entails.trans (Entails.union_left _ _) P.NecBarcan.schema_entails_listSchema)
      (Entails.union_right _ _))
    Proofs.necessary_barcan_and_finite_rigidity_imply_finitude.listEntails

/-- `vanishing-actuality-and-finite-rigidity-imply-finitude`, through Finite Rigidity at the
single type `σ̄t`. -/
theorem vanishing_actuality_and_finite_rigidity_imply_finitude :
    P.VanishingActuality.schema ∪ P.FiniteRigidity.listSchema ⟹ P.Finitude.listSchema :=
  Entails.trans (Entails.union (Entails.union_left _ _)
      (Entails.trans (Entails.union_right _ _) P.FiniteRigidity.listSchema_entails_schema))
    Proofs.vanishing_actuality_and_finite_rigidity_imply_finitude.listEntails

end Classicism.Meta

namespace Classicism.Map

open Meta Meta.AxiomSet

-- cloud/l4-older-results (11 December 2026)

/-- `barcan-and-axiom-of-infinity-t-incompatible-with-finite-weak-rigidity` -/
theorem barcan_and_axiom_of_infinity_t_incompatible_with_finite_weak_rigidity : Statements.barcan_and_axiom_of_infinity_t_incompatible_with_finite_weak_rigidity := by
  map_cert_incompatible bfT_infT_finiteWeakRigidity_inconsistent

/-- `necessary-barcan-and-axiom-of-infinity-t-incompatible-with-finite-rigidity` -/
theorem necessary_barcan_and_axiom_of_infinity_t_incompatible_with_finite_rigidity : Statements.necessary_barcan_and_axiom_of_infinity_t_incompatible_with_finite_rigidity := by
  map_cert_incompatible necBfT_infT_finiteRigidity_inconsistent

/-- `strong-atomicity-t-rigid-comprehension-and-barcan-relational-imply-necessary-rigid-comprehension` -/
theorem strong_atomicity_t_rigid_comprehension_and_barcan_relational_imply_necessary_rigid_comprehension : Statements.strong_atomicity_t_rigid_comprehension_and_barcan_relational_imply_necessary_rigid_comprehension := by
  map_cert Meta.strong_atomicity_t_rigid_comprehension_and_barcan_relational_imply_necessary_rigid_comprehension

/-- `self-atomicity-zorn-and-weak-rigid-comprehension-imply-intensional-choice` -/
theorem self_atomicity_zorn_and_weak_rigid_comprehension_imply_intensional_choice : Statements.self_atomicity_zorn_and_weak_rigid_comprehension_imply_intensional_choice := by
  map_cert Proofs.self_atomicity_zorn_and_weak_rigid_comprehension_imply_intensional_choice.entails

/-- `necessary-self-atomicity-necessary-transversal-choice-and-necessary-weak-rigid-comprehension-imply-necessary-intensional-choice` -/
theorem necessary_self_atomicity_necessary_transversal_choice_and_necessary_weak_rigid_comprehension_imply_necessary_intensional_choice : Statements.necessary_self_atomicity_necessary_transversal_choice_and_necessary_weak_rigid_comprehension_imply_necessary_intensional_choice := by
  map_cert Proofs.necessary_self_atomicity_necessary_transversal_choice_and_necessary_weak_rigid_comprehension_imply_necessary_intensional_choice.entails

/-- `maximalist-distinctness-incompatible-with-necessary-finite-rigidity-r` -/
theorem maximalist_distinctness_incompatible_with_necessary_finite_rigidity_r : Statements.maximalist_distinctness_incompatible_with_necessary_finite_rigidity_r := by
  map_cert_incompatible maximalist_necFiniteRigidity_inconsistent

/-- `finite-weak-rigidity-implies-tame-rigidity` -/
theorem finite_weak_rigidity_implies_tame_rigidity : Statements.finite_weak_rigidity_implies_tame_rigidity := by
  map_cert Meta.finite_weak_rigidity_implies_tame_rigidity

/-- `finite-rigidity-implies-rigid-power` -/
theorem finite_rigidity_implies_rigid_power : Statements.finite_rigidity_implies_rigid_power := by
  map_cert Meta.finite_rigidity_implies_rigid_power

/-- `finite-weak-rigidity-implies-weakly-rigid-power` -/
theorem finite_weak_rigidity_implies_weakly_rigid_power : Statements.finite_weak_rigidity_implies_weakly_rigid_power := by
  map_cert Meta.finite_weak_rigidity_implies_weakly_rigid_power

/-- `finitude-and-potential-infinity-e-incompatible` -/
theorem finitude_and_potential_infinity_e_incompatible : Statements.finitude_and_potential_infinity_e_incompatible := by
  map_cert_incompatible finitude_potInfE_inconsistent

/-- `finitude-and-potential-infinity-t-incompatible` -/
theorem finitude_and_potential_infinity_t_incompatible : Statements.finitude_and_potential_infinity_t_incompatible := by
  map_cert_incompatible finitude_potInfT_inconsistent

/-- `finitude-implies-necessary-finite-weak-inextensibility` -/
theorem finitude_implies_necessary_finite_weak_inextensibility : Statements.finitude_implies_necessary_finite_weak_inextensibility := by
  map_cert Meta.finitude_implies_necessary_finite_weak_inextensibility

/-- `finitude-implies-necessary-rigid-comprehension` -/
theorem finitude_implies_necessary_rigid_comprehension : Statements.finitude_implies_necessary_rigid_comprehension := by
  map_cert Meta.finitude_implies_necessary_rigid_comprehension

/-- `finitude-implies-necessary-well-ordering` -/
theorem finitude_implies_necessary_well_ordering : Statements.finitude_implies_necessary_well_ordering := by
  map_cert Meta.finitude_implies_necessary_well_ordering

/-- `finitude-implies-necessary-atomicity` -/
theorem finitude_implies_necessary_atomicity : Statements.finitude_implies_necessary_atomicity := by
  map_cert Meta.finitude_implies_necessary_atomicity

/-- `inextensible-comprehension-and-finite-inextensibility-imply-finitude` -/
theorem inextensible_comprehension_and_finite_inextensibility_imply_finitude : Statements.inextensible_comprehension_and_finite_inextensibility_imply_finitude := by
  map_cert Proofs.inextensible_comprehension_and_finite_inextensibility_imply_finitude.listEntails

/-- `weak-rigid-comprehension-and-finite-weak-rigidity-imply-finitude` -/
theorem weak_rigid_comprehension_and_finite_weak_rigidity_imply_finitude : Statements.weak_rigid_comprehension_and_finite_weak_rigidity_imply_finitude := by
  map_cert Proofs.weak_rigid_comprehension_and_finite_weak_rigidity_imply_finitude.listEntails

/-- `weakly-inextensible-comprehension-and-finite-weak-inextensibility-imply-finitude` -/
theorem weakly_inextensible_comprehension_and_finite_weak_inextensibility_imply_finitude : Statements.weakly_inextensible_comprehension_and_finite_weak_inextensibility_imply_finitude := by
  map_cert Proofs.weakly_inextensible_comprehension_and_finite_weak_inextensibility_imply_finitude.listEntails

/-- `necessary-barcan-and-finite-rigidity-imply-finitude` -/
theorem necessary_barcan_and_finite_rigidity_imply_finitude : Statements.necessary_barcan_and_finite_rigidity_imply_finitude := by
  map_cert Meta.necessary_barcan_and_finite_rigidity_imply_finitude

/-- `vanishing-actuality-and-finite-rigidity-imply-finitude` -/
theorem vanishing_actuality_and_finite_rigidity_imply_finitude : Statements.vanishing_actuality_and_finite_rigidity_imply_finitude := by
  map_cert Meta.vanishing_actuality_and_finite_rigidity_imply_finitude

end Classicism.Map
