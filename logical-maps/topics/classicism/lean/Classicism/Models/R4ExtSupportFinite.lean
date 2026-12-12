import Classicism.Models.R4ExtSupportFacts
import Classicism.Models.L6Conditions

/-!
# The property of being finite, in every supported model

In every supported model (`Models/R4ExtSupport.lean`), at every object and type, the property of
properties with finitely many instances is fixed by the whole group, which moves a property's
instances bijectively; so it is in the domain, and the model meets the topic condition
`finite-extension-properties-everywhere` (`extSup_finiteExtensionPropertiesEverywhere`).
12 December 2026, Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, agent R4.
-/

namespace Classicism.Meta.Intensional.R4Ext

open CategoryTheory Premodel

variable {C : Type} [SmallCategory C] {G : Type} [Group G] (Fl : SubgroupFilter G) (De : GFun C G)
  (W₀ : C) (nonempty_e : ∀ W : C, Nonempty (De.F.obj W))

theorem extSup_exists_finiteProp (V : C) (σ : Ty) :
    ∃ Φ : (extModel Fl De W₀ nonempty_e).Dom V (tC σ),
      ((extModel Fl De W₀ nonempty_e).incl _ V Φ).ext' (extModel Fl De W₀ nonempty_e).inner =
        {a | (pext (B := extModel Fl De W₀ nonempty_e) a.1).Finite} := by
  have hA : IsGAction (extModelAct Fl De W₀ nonempty_e) :=
    extSup_isGAction (Sig := Signature.pure) Fl De W₀ nonempty_e (fun c => nomatch c)
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (extModel Fl De W₀ nonempty_e).Dom V (tC σ), (extModel Fl De W₀ nonempty_e).incl _ V Φ =
    {p | {u : (extModel Fl De W₀ nonempty_e).Dom p.1 σ |
      (⟨p.1, (u, PUnit.unit), 𝟙 p.1⟩ : Tuple (extModel Fl De W₀ nonempty_e).inner (.arr σ .t) p.1) ∈
        (extModel Fl De W₀ nonempty_e).incl _ p.1 p.2.1.1}.Finite} := extSup_inner (Sig := Signature.pure) Fl De W₀ nonempty_e (fun c => nomatch c)
    (.arr (tP σ) .t) V
    {p | {u : (extModel Fl De W₀ nonempty_e).Dom p.1 σ |
      (⟨p.1, (u, PUnit.unit), 𝟙 p.1⟩ : Tuple (extModel Fl De W₀ nonempty_e).inner (.arr σ .t) p.1) ∈
        (extModel Fl De W₀ nonempty_e).incl _ p.1 p.2.1.1}.Finite}
    ⟨⊤, Fl.top_mem, fun g _ => by
      ext ⟨U, ⟨P, u⟩, k⟩
      show {u : (extModel Fl De W₀ nonempty_e).Dom U σ |
          (⟨U, (u, PUnit.unit), 𝟙 U⟩ : Tuple (extModel Fl De W₀ nonempty_e).inner (.arr σ .t) U) ∈
          (extModel Fl De W₀ nonempty_e).incl _ U (extModelAct Fl De W₀ nonempty_e (tP σ) U g⁻¹ P)}.Finite ↔ _
      rw [hA.incl]
      simp only [mem_actI, inv_inv, actTup, actArgs]
      have e : {u : (extModel Fl De W₀ nonempty_e).Dom U σ |
            (⟨U, (extModelAct Fl De W₀ nonempty_e σ U g u, PUnit.unit), 𝟙 U⟩ :
              Tuple (extModel Fl De W₀ nonempty_e).inner (.arr σ .t) U) ∈
              (extModel Fl De W₀ nonempty_e).incl _ U P} =
          extModelAct Fl De W₀ nonempty_e σ U g ⁻¹' {u | (⟨U, (u, PUnit.unit), 𝟙 U⟩ :
            Tuple (extModel Fl De W₀ nonempty_e).inner (.arr σ .t) U) ∈ (extModel Fl De W₀ nonempty_e).incl _ U P} :=
        rfl
      rw [e]
      have hinj : Function.Injective (extModelAct Fl De W₀ nonempty_e σ U g) := fun x y h => by
        rw [← act_inv_act hA σ _ g x, h, act_inv_act hA]
      have hsurj : Function.Surjective (extModelAct Fl De W₀ nonempty_e σ U g) := fun x =>
        ⟨_, act_act_inv hA σ _ g x⟩
      exact ⟨fun h => by
          have := h.image (extModelAct Fl De W₀ nonempty_e σ U g)
          rwa [Set.image_preimage_eq _ hsurj] at this,
        fun h => h.preimage hinj.injOn⟩⟩
  refine ⟨Φ, ?_⟩
  ext ⟨P, ⟨⟩⟩
  change (⟨V, (P, PUnit.unit), 𝟙 V⟩ : Tuple (extModel Fl De W₀ nonempty_e).inner (.arr (tP σ) .t) V) ∈
    (extModel Fl De W₀ nonempty_e).incl _ _ Φ ↔ (pext (B := extModel Fl De W₀ nonempty_e) P).Finite
  rw [hΦ]
  rfl

/-- **`finite-extension-properties-everywhere`** in every supported model. -/
theorem extSup_finiteExtensionPropertiesEverywhere :
    (extModel Fl De W₀ nonempty_e).FiniteExtensionPropertiesEverywhere :=
  fun {V} _ σ _ => extSup_exists_finiteProp Fl De W₀ nonempty_e V σ

end Classicism.Meta.Intensional.R4Ext
