import Classicism.Results.Other.Meta
import Classicism.Models.SmallFull

/-!
# Maximalism (pure) against `□`Irrecoverability (R6, 12 December 2026)

The record `maximalist-distinctness-incompatible-with-necessary-irrecoverability`: Irrecoverability
fails in `full-omega-chain-new-individuals` (the full model on the order `ℕ`, `SmallFull.omegaModel`),
so its negation is consistent with `C`, and Maximalism refutes its necessitation
(`maximalist_box_inconsistent_of_model`).

The failure (`r6_omega_not_irrecoverability`): let `p` hold at the even worlds. At any even
world `n`, let `q` hold at `n` alone. From `n` the world `n + 1` falsifies `p`, and from there
`n + 2` verifies `p` while seeing no world where `q` holds, every world after it being later
than `n`.

Claude Opus 5.5 (Anthropic), prompted by Cian Dorr (branch `cloud/r6-result-models`).
-/

namespace Classicism.Meta.Intensional.SmallFull

open CategoryTheory

/-- A proposition transported along `k` holds after `l` iff it holds after `k ≫ l`. -/
theorem r6_omega_mem_map {W V U : ℕ} (k : W ⟶ V) (x : omegaModel.Dom W (.rel .t)) (l : V ⟶ U) :
    (⟨U, PUnit.unit, l⟩ : Tuple omegaModel.inner .t V) ∈
        omegaModel.incl .t V ((omegaModel.inner (.rel .t)).map k x) ↔
      (⟨U, PUnit.unit, k ≫ l⟩ : Tuple omegaModel.inner .t W) ∈ omegaModel.incl .t W x := by
  rw [omegaModel.incl_map, Intension.mem_map]

/-- **Irrecoverability fails in `full-omega-chain-new-individuals`.** -/
theorem r6_omega_not_irrecoverability : ¬ omegaModel.HoldsSentence P.Irrecoverability.quoted := by
  have M : omegaModel.IsModel := omega_isModel
  simp only [Premodel.HoldsSentence, P.Irrecoverability.quoted, omegaModel.holds_forall M,
    omegaModel.holds_imp M, omegaModel.holds_dia M, omegaModel.holds_box M, omegaModel.holds_conj M,
    omegaModel.holds_neg M, Premodel.holds_var, IEnv.get, Premodel.push_cons, Category.id_comp]
  obtain ⟨p, hp⟩ := omega_full .t omegaModel.W₀
    {t : Tuple omegaModel.inner .t omegaModel.W₀ | Even (show ℕ from t.1)}
  -- `p` holds after an arrow iff its target is even
  have hpk : ∀ {U : ℕ} (k : omegaModel.W₀ ⟶ U),
      (⟨U, PUnit.unit, k⟩ : Tuple omegaModel.inner .t omegaModel.W₀) ∈ omegaModel.incl .t omegaModel.W₀ p ↔
        Even (show ℕ from U) := fun k => by rw [hp]; rfl
  intro H
  obtain ⟨V, k, hk, H⟩ := H p ((hpk _).2 ⟨0, rfl⟩)
  have hkV : Even (show ℕ from V) := by
    have := (r6_omega_mem_map k p (𝟙 V)).1 hk
    rw [Category.comp_id] at this
    exact (hpk k).1 this
  obtain ⟨q, hq⟩ := omega_full .t V {t : Tuple omegaModel.inner .t V | t = ⟨V, PUnit.unit, 𝟙 V⟩}
  have hV : (show ℕ from V) ≤ V + 1 := Nat.le_succ _
  have hV1 : (show ℕ from V + 1) ≤ V + 2 := Nat.le_succ _
  obtain ⟨V₃, k₃, h₃⟩ := H q (by rw [hq]; rfl) (homOfLE hV) (fun h => by
      have h' := (r6_omega_mem_map (homOfLE hV) _ (𝟙 _)).1 h
      have h'' := (r6_omega_mem_map k p _).1 h'
      exact Nat.not_even_iff_odd.2 (Even.add_one hkV) ((hpk _).1 h''))
    (homOfLE hV1) (by
      refine (r6_omega_mem_map (homOfLE hV1) _ (𝟙 _)).2 ((r6_omega_mem_map (homOfLE hV) _ _).2
        ((r6_omega_mem_map k p _).2 ((hpk _).2 ?_)))
      show Even (V + 2)
      exact hkV.add (by decide))
  have h₄ := (r6_omega_mem_map (homOfLE hV) q _).1 ((r6_omega_mem_map (homOfLE hV1) _ _).1
    ((r6_omega_mem_map k₃ _ (𝟙 _)).1 h₃))
  rw [hq] at h₄
  have e : V₃ = V := congrArg (fun t : Tuple omegaModel.inner .t V => t.1) h₄
  have hle : V + 1 + 1 ≤ V₃ := leOfHom k₃
  omega

/-- Irrecoverability fails there, as an axiom set. -/
theorem r6_omega_not_holdsAx_irrecoverability : ¬ omegaModel.HoldsAx P.Irrecoverability.schema :=
  fun h => r6_omega_not_irrecoverability (h _ rfl)

end Classicism.Meta.Intensional.SmallFull

namespace Classicism.Meta

open AxiomSet

/-- `maximalist-distinctness-incompatible-with-necessary-irrecoverability`. -/
theorem r6_maximalist_necIrrecoverability_inconsistent :
    ¬ Consistent (maximalist (Sig := Signature.pure) ∪ P.NecIrrecoverability.schema) :=
  maximalist_box_inconsistent_of_model _ Intensional.SmallFull.omega_isModel
    P.Irrecoverability.schema_closedTypes Intensional.SmallFull.r6_omega_not_holdsAx_irrecoverability
    (by rintro _ ⟨_, rfl, rfl⟩; rfl)

end Classicism.Meta
