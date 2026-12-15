import Classicism.Models.R2Conditions
import Classicism.Semantics.Numerals

/-!
# Potential Infinity fails with boundedly many entities (R2, 12 December 2026)

`not_holds_potInf_of_bounded`: where some `n` bounds the entities of type `σ` at every reachable
object, Potential Infinity at `σ` fails. The numeral `Suc^{n+1} 𝟎`, a finite cardinality
(the induction of `not_holds_axInf_of_finite`), would possibly hold of a property; its transport
along an arrow is the numeral there (`numeral_map`), which holds only of properties with `n + 1`
instances (`holdsOf_numeral`), more than there are entities.

Claude Opus 5.5 (Anthropic), prompted by Cian Dorr (branch `cloud/r2-finite-counting`).
-/

namespace Classicism.Meta.Intensional

open CategoryTheory

namespace Premodel

variable {C : Type} [SmallCategory C] {B : Premodel Signature.pure C} (M : B.IsModel)
include M

/-- **The numerals are transported to the numerals.** -/
theorem numeral_map {W V : C} (h : B.W₀ ⟶ W) (k : W ⟶ V) (σ : Ty) :
    ∀ n, (B.inner (tC σ)).map k (numeral M h σ n) = numeral M (h ≫ k) σ n
  | 0 => B.Incl_injective _ V (by
      rw [B.Incl_map, numeral_zero_spec, numeral_zero_spec, ← B.sem_push, IEnv.nil_eq (B.push k _)])
  | n + 1 => B.Incl_injective _ V (by
      rw [B.Incl_map, numeral_succ_spec, numeral_succ_spec, ← B.sem_push, B.push_cons,
        numeral_map h k σ n, IEnv.nil_eq (B.push k _)])

/-- **Potential Infinity at `σ` fails where some `n` bounds the entities of type `σ` at every
reachable object.** -/
theorem not_holds_potInf_of_bounded (σ : Ty) (n : ℕ)
    (hb : ∀ {V : C} (_ : B.W₀ ⟶ V), Finite (B.Dom V σ) ∧ Nat.card (B.Dom V σ) ≤ n)
    (H : B.Holds (𝟙 B.W₀) (Term.forall' (σ := tC σ) (Term.imp
      (Term.forall' (σ := .rel (.arr (tC σ) .t)) (Term.imp
        (Term.conj (Term.app (Term.var .zero) ((zeroT σ).rename Ren.ofEmpty))
          (Term.forall' (σ := tC σ) (Term.imp (Term.app (Term.var Var.zero.succ) (Term.var .zero))
            (Term.app (Term.var Var.zero.succ) ((sucT σ).rename (Ren.lift Ren.ofEmpty))))))
        (Term.app (Term.var .zero) (Term.var Var.zero.succ))))
      (Term.dia (Term.exists' (σ := tP σ) (Term.app (Term.var Var.zero.succ) (Term.var .zero))))))
      .nil) : False := by
  let Z := numeral M (𝟙 B.W₀) σ (n + 1)
  rw [B.holds_forall M] at H
  have H1 := (B.holds_imp M _ _ _ _).1 (H Z) (by
    rw [B.holds_forall M]
    intro X
    rw [B.holds_imp M, B.holds_conj M, B.holds_forall M]
    rintro ⟨hX0, hstep⟩
    have e0 : B.Incl _ B.W₀ (numeral M (𝟙 B.W₀) σ 0) = B.sem (𝟙 B.W₀) ((zeroT σ).rename Ren.ofEmpty)
        (.cons X (.cons Z .nil)) := by
      rw [B.sem_rename, IEnv.nil_eq (IEnv.ren _ _)]
      exact numeral_zero_spec M (𝟙 B.W₀) σ
    have h0 := (B.holds_app (𝟙 B.W₀) _ (Term.var .zero) _ e0).1 hX0
    have key : ∀ m, (⟨B.W₀, (numeral M (𝟙 B.W₀) σ m, PUnit.unit), 𝟙 B.W₀⟩ :
        Tuple B.inner (.arr (tC σ) .t) B.W₀) ∈ B.sem (𝟙 B.W₀) (Term.var .zero) (.cons X (.cons Z .nil)) := by
      intro m
      induction m with
      | zero => exact h0
      | succ m ih =>
        have hs := (B.holds_imp M _ _ _ _).1 (hstep (numeral M (𝟙 B.W₀) σ m))
          ((B.holds_app (𝟙 B.W₀) _ (Term.var Var.zero.succ) (Term.var .zero)
            (a' := numeral M (𝟙 B.W₀) σ m) rfl).2 ih)
        have e1 : B.Incl _ B.W₀ (numeral M (𝟙 B.W₀) σ (m + 1)) = B.sem (𝟙 B.W₀)
            ((sucT σ).rename (Ren.lift Ren.ofEmpty))
            (.cons (numeral M (𝟙 B.W₀) σ m) (.cons X (.cons Z .nil))) := by
          rw [B.sem_rename]
          exact (numeral_succ_spec M (𝟙 B.W₀) σ m).trans (congrArg _ (IEnv.ext fun _ v => by cases v <;> rfl))
        exact (B.holds_app (𝟙 B.W₀) _ _ _ e1).1 hs
    exact (B.holds_app (𝟙 B.W₀) _ (Term.var .zero) (Term.var Var.zero.succ) (a' := Z) rfl).2 (key _))
  rw [B.holds_dia M] at H1
  obtain ⟨V, k, hk⟩ := H1
  rw [B.holds_exists M] at hk
  obtain ⟨X, hX⟩ := hk
  rw [holds_app_var1] at hX
  have hX' : holdsOf ((B.inner (tC σ)).map k Z) X := hX
  rw [numeral_map M (𝟙 B.W₀) k σ (n + 1), holdsOf_numeral M (𝟙 B.W₀ ≫ k) σ (n + 1) X] at hX'
  obtain ⟨hfin, hcard⟩ := hb (𝟙 B.W₀ ≫ k)
  have hle : (pext X).encard ≤ (Nat.card (B.Dom V σ) : ℕ∞) := by
    calc (pext X).encard ≤ (Set.univ : Set (B.Dom V σ)).encard := Set.encard_le_encard (Set.subset_univ _)
      _ = ENat.card (B.Dom V σ) := Set.encard_univ _
      _ = (Nat.card (B.Dom V σ) : ℕ∞) := ENat.card_eq_coe_natCard _
  rw [hX'] at hle
  have : n + 1 ≤ Nat.card (B.Dom V σ) := by exact_mod_cast hle
  omega

end Premodel

end Classicism.Meta.Intensional
