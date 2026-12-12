import Classicism.Results.SentenceSchemas.PossibilityDistinctness
import Classicism.Results.Records.Choice
import Classicism.Models.R6PointThree
import Classicism.Coalesced.TransferChoice

/-!
# Maximalism (pure) against Intensional Choice (R6, 12 December 2026)

The record `maximalism-incompatible-with-intensional-choice`. For an individual `x` let
`F_x := λy. (∃z. z ≠ x) → y ≠ x`, necessarily instantiated. Let `Q` be the closed pure sentence

  `∃x. (∀z. z = x) ∧ ∀G. □(∀y. Gy → F_x y) → ¬□∃y. Gy ∧ ∀y'. Gy' → y' = y`

(`P.R6SoleNoChoice`). It is the record's `Q`, with `G ≤ F_x` written as the boxed inclusion it
is (`le_iff_arrow`). `Q` is true at the evaluation point of
`symmetry-constrained-full-point-and-three` (`R6PointThree.r6_holds_soleNoChoice`), so it is
consistent with `C`, and Maximalism (pure) makes it possible. In `C` (`r6_soleNoChoice_ic_contra`):
take any individual `x₀`; Intensional Choice at `e` gives `G ≤ F_{x₀}` necessarily uniquely
instantiated; both facts are necessary by `4`; where `Q` holds with sole individual `a`, `x₀ = a`,
so `G` refutes `Q`'s second conjunct.

Claude Opus 5.5 (Anthropic), prompted by Cian Dorr (branch `cloud/r6-result-models`).
-/

namespace Classicism.P

open Classicism.Paper in
/-- The record's `Q`: there is exactly one individual, and no property necessarily holding only
of what is distinct from it (if anything is) is necessarily uniquely instantiated. -/
def R6SoleNoChoice : Prop :=
  ∃ x : e, (∀ z : e, z = x) ∧ ∀ G : e → Prop,
    □ (∀ y : e, G y → (∃ z : e, ¬ z = x) → ¬ y = x) →
      ¬ □ (∃ y : e, G y ∧ ∀ y' : e, G y' → y' = y)

end Classicism.P

#classicism_schema Classicism.P.R6SoleNoChoice

namespace Classicism

open Paper

/-- `F_x` is necessarily instantiated. -/
theorem r6_fx_inst (x : e) : ∃ y : e, (∃ z : e, ¬ z = x) → ¬ y = x :=
  (em (∃ z : e, ¬ z = x)).elim
    (fun h => h.elim fun z hz => ⟨z, fun _ => hz⟩)
    (fun h => ⟨x, fun h' => (h h').elim⟩)

/-- Inside the box: a `G` boxed-below `F_x`, necessarily uniquely instantiated, refutes `Q`. -/
theorem r6_refutes (x : e) (G : e → Prop) :
    □ (∀ y : e, G y → (∃ z : e, ¬ z = x) → ¬ y = x) →
      □ (∃ y : e, G y ∧ ∀ y' : e, G y' → y' = y) → P.R6SoleNoChoice → False :=
  fun hb hu hq => hq.elim fun _ ha =>
    ha.2 G (Eq.mp (congrArg (fun w : e => □ (∀ y : e, G y → (∃ z : e, ¬ z = w) → ¬ y = w))
      (ha.1 x)) hb) hu

/-- **`◇Q` and Intensional Choice at `e` are incompatible in `C`.** -/
theorem r6_soleNoChoice_ic_contra : ◇ P.R6SoleNoChoice → P.IntensionalChoice e → False :=
  fun hd hic => e_exists.elim fun x _ =>
    (hic (fun y : e => (∃ z : e, ¬ z = x) → ¬ y = x) (nec% (r6_fx_inst x))).elim fun G hG =>
      have hb : □ (∀ y : e, G y → (∃ z : e, ¬ z = x) → ¬ y = x) :=
        modal_K _ _ (nec% (fun (a : Rel.incl G (fun y : e => (∃ z : e, ¬ z = x) → ¬ y = x)) (y : e) (hy : G y) =>
          (a y hy : (∃ z : e, ¬ z = x) → ¬ y = x))) ((le_iff _ _).1 hG.1)
      not_dia_of_box_not _
        (modal_K _ _ (modal_K _ _ (nec% (r6_refutes x G)) (modal_four _ hb)) (modal_four _ hG.2)) hd

#classicism_derive Classicism.r6_soleNoChoice_ic_contra

namespace Meta

open AxiomSet

namespace Intensional.R6PointThree

/-- **`Q` holds at the evaluation point of the point and three.** -/
theorem r6_holds_soleNoChoice : model.HoldsSentence P.R6SoleNoChoice.quoted := by
  have M : model.IsModel := model_isModel
  simp only [Premodel.HoldsSentence, P.R6SoleNoChoice.quoted, model.holds_forall M, model.holds_imp M,
    model.holds_exists M, model.holds_conj M, model.holds_box M, model.holds_neg M,
    Premodel.holds_app_var1, model.holds_eq_var M, IEnv.get, IEnv.get_map, model.mem_ext_map]
  exact ⟨(show ptCat.X ptBase.W₀ from ()), fun _ => rfl, fun G hle hu =>
    r6_no_unique_below G (fun k y hy hz => hle k y hy hz) hu⟩

end Intensional.R6PointThree

theorem r6_soleNoChoice_consistent : Consistent (empty ∪ single P.R6SoleNoChoice.quoted) :=
  Consistent.empty_union (Consistent.of_model _ Intensional.R6PointThree.model_isModel
    (Intensional.Premodel.holdsAx_single _ Intensional.R6PointThree.r6_holds_soleNoChoice))

/-- `maximalism-incompatible-with-intensional-choice`. -/
theorem r6_maximalist_ic_inconsistent :
    ¬ Consistent (maximalist (Sig := Signature.pure) ∪ P.IntensionalChoice.schema) := fun hc => hc <|
  have h : Theorem (C.axioms ∪ (maximalist ∪ P.IntensionalChoice.schema)) (Term.dia P.R6SoleNoChoice.quoted) :=
    Entails.mono_left (subset_union_left _ _) maximalist_entails_possibility _
      (possibility_mem rfl r6_soleNoChoice_consistent)
  Derivable.notE (Theorem.ax (Or.inr ⟨.e, by decide, rfl⟩))
    (Derivable.conv ((Theorem.ofC r6_soleNoChoice_ic_contra.derivable).mp h)
      (Conv.of_nf 8 _ (Term.neg (P.IntensionalChoice.quoted .e)) rfl))

end Meta

end Classicism
