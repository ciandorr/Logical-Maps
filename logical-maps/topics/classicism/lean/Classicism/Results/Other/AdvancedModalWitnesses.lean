import Classicism.Results.Other.Witnesses
import Classicism.Certified.AdvancedModal

/-!
# Maximalism (pure) and McKinsey, .2 (12 December 2026)

- `possibility_entails_mcKinsey`: **Maximalism (pure) gives McKinsey**, through Possibility:
  the Fregean Axiom is consistent (`Prop`), so possible, and wherever it holds every
  proposition is settled (`dia_fregean_mckinsey`). The map's
  `maximalist-distinctness-implies-mckinsey` (its record uses `∀q. q → □q`, which the
  Fregean Axiom implies).
- `maximalist_necMcKinsey_inconsistent`: **McKinsey fails in the full model on the
  two-element group** (`full-involution-group`): 5 holds there (from `□`ND, certified), the
  Fregean Axiom fails, and McKinsey with 5 gives the Fregean Axiom. So
  `maximalist_box_inconsistent_of_model` applies: the map's
  `maximalist-distinctness-incompatible-with-necessary-mckinsey`.
- `maximalist_dotTwo_inconsistent`: **Maximalism (pure) refutes .2**: `□FA` is consistent
  (`Prop`) and so is `□¬FA` (the same model on one object, where the pure truth `¬FA` is
  necessary); Possibility makes both possible, against the convergence form of .2. The map's
  `maximalist-distinctness-incompatible-with-modal-dot-two` (its record uses `∀xy. x = y` in
  place of FA).

Claude Opus 5.5 (Anthropic), prompted by Cian Dorr.
-/

namespace Classicism

/-- Where the Fregean Axiom is possible, McKinsey holds: possibly every truth is necessary,
so possibly `□p ∨ □¬p`. -/
theorem dia_fregean_mckinsey : ◇ P.FregeanAxiom → P.McKinsey := fun h =>
  P.McKinsey.of_settled fun p => dia_mono _ _ (nec% (fun (f : P.FregeanAxiom) =>
    ((em p).elim (fun hp => Or.inl (fregean_box p f hp))
      (fun hn => Or.inr (fregean_box (¬ p) f hn)) : □ p ∨ □ (¬ p)))) h

/-- `◇□FA` and `◇□¬FA` refute .2. -/
theorem dot_two_fregean_contra :
    P.DotTwo → ◇ □ P.FregeanAxiom → ◇ □ (¬ P.FregeanAxiom) → False := fun d h₁ h₂ =>
  P.DotTwo.to_convergence d P.FregeanAxiom ⟨h₁, h₂⟩

#classicism_derive Classicism.dia_fregean_mckinsey Classicism.dot_two_fregean_contra

namespace Meta

open AxiomSet Intensional Witness

/-- `maximalist-distinctness-implies-mckinsey`, through Possibility. -/
theorem possibility_entails_mcKinsey :
    possibility (empty : AxiomSet Signature.pure) ⟹ P.McKinsey.schema := by
  rintro a rfl
  exact Theorem.mp (Theorem.ofCMinus dia_fregean_mckinsey.derivable)
    (Theorem.ax (possibility_mem rfl (Consistent.empty_union fregean_consistent)))

namespace AdvancedModalWitness

local notation "A" => MSet.model Intensional.Invol
local notation "M" => MSet.model_isModel Intensional.Invol

/-- 5 holds in the full model on the two-element group: `□`ND gives `□5`. -/
theorem invol_holdsAx_five : (A).HoldsAx P.ModalFive.schema :=
  holds₁ M Proofs.necessary_modal_five_implies_modal_five.entails
    (holds₁ M Proofs.necessary_distinctness_necessary_r_implies_necessary_modal_five.entails
      (pure_of Map.Models.full_involution_group.necessary_distinctness_necessary_r.2))

/-- The Fregean Axiom fails there. -/
theorem invol_not_fregean : ¬ (A).HoldsAx P.FregeanAxiom.schema := fun h =>
  Map.Models.full_involution_group.fregean_axiom.2 ((Premodel.holdsAx_schemaIn_iff _ _).2 h)

/-- **McKinsey fails** there: with 5 it would give the Fregean Axiom. -/
theorem invol_not_mckinsey : ¬ (A).HoldsAx P.McKinsey.schema :=
  not_holds_left M Proofs.mckinsey_and_five_imply_fregean_axiom.entails invol_holdsAx_five
    invol_not_fregean

/-- `□¬FA` is consistent: `¬FA` is a pure truth of the model on one object, so necessary. -/
theorem box_not_fregean_consistent :
    Consistent (empty ∪ single (Term.box (Term.neg P.FregeanAxiom.quoted))) :=
  Consistent.of_model A M (Ax := empty ∪ single (Term.box (Term.neg P.FregeanAxiom.quoted)))
    fun a ha => ha.elim (fun h => h.elim) fun h => by
      rw [show a = Term.box (Term.neg P.FregeanAxiom.quoted) from h]
      exact Premodel.holdsSentence_box_of_npc M rfl
        ((Premodel.holdsSentence_neg A M _).2 fun hf => invol_not_fregean fun _ e => e ▸ hf)

end AdvancedModalWitness

open AdvancedModalWitness

/-- `maximalist-distinctness-incompatible-with-necessary-mckinsey`. -/
theorem maximalist_necMcKinsey_inconsistent :
    ¬ Consistent (maximalist (Sig := Signature.pure) ∪ P.NecMcKinsey.schema) :=
  maximalist_box_inconsistent_of_model _ (MSet.model_isModel Intensional.Invol)
    P.McKinsey.schema_closedTypes invol_not_mckinsey
    (by rintro _ ⟨_, rfl, rfl⟩; rfl)

/-- `maximalist-distinctness-incompatible-with-modal-dot-two`. -/
theorem maximalist_dotTwo_inconsistent :
    ¬ Consistent (maximalist (Sig := Signature.pure) ∪ P.DotTwo.schema) := fun hc => hc <|
  let FA := P.FregeanAxiom.quoted
  have h₁ : Theorem (C.axioms ∪ (maximalist ∪ P.DotTwo.schema)) (Term.dia (Term.box FA)) :=
    Entails.mono_left (subset_union_left _ _) (maximalist_entails_possibility) _
      (possibility_mem rfl (Consistent.empty_union box_fregean_consistent))
  have h₂ : Theorem (C.axioms ∪ (maximalist ∪ P.DotTwo.schema))
      (Term.dia (Term.box (Term.neg FA))) :=
    Entails.mono_left (subset_union_left _ _) (maximalist_entails_possibility) _
      (possibility_mem rfl box_not_fregean_consistent)
  have hd : Theorem (C.axioms ∪ (maximalist ∪ P.DotTwo.schema)) P.DotTwo.quoted :=
    Theorem.ax (Or.inr rfl)
  Derivable.notE h₂ ((Theorem.ofCMinus dot_two_fregean_contra.derivable).mp₂ hd h₁)

end Meta

end Classicism
