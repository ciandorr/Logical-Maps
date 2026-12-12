import Classicism.Models.R4ExtSupportFacts

/-!
# Rigid Comprehension in every supported model

The transport profile of a relation's actual extension, holding at an arrow `i` of exactly the
`i`-images of the actual extension, is supported by what supports the relation, since the group
commutes with transport. So Rigid Comprehension holds at every world of every supported model
(`extSup_holds_box_rigidComprehension`): the proof of `Premodel.holds_rigid_comprehension` for
full models uses nothing but the presence of that profile (`holds_rigidComprehension_of`). The
argument `rigid-comprehension` of the frame `free-words`. 12 December 2026, Claude Opus 5.5
(Anthropic), prompted by Cian Dorr, agent R4.
-/

namespace Classicism.Meta.Intensional

open CategoryTheory

namespace Premodel

variable {C : Type} [SmallCategory C]

/-- The transport profile of the actual extension of `X`. -/
def imageProfile {B : Premodel Signature.pure C} {ρ : RTy} {W : C} (X : B.Dom W (.rel ρ)) :
    Intension B.inner ρ W :=
  {p | ∃ e, (⟨W, e, 𝟙 W⟩ : Tuple B.inner ρ W) ∈ B.incl ρ W X ∧ p.2.1 = Args.map B.inner ρ p.2.2 e}

/-- Rigid Comprehension at `ρ`, at any arrow to an object where the transport profile of every
relation's actual extension is in the domain (the proof of `holds_rigid_comprehension`). -/
theorem holds_rigidComprehension_of {B : Premodel Signature.pure C} (M : B.IsModel) {W : C}
    (hI : ∀ X : B.Dom W (.rel ρ), ∃ Y : B.Dom W (.rel ρ), B.incl ρ W Y = imageProfile X)
    (h : B.W₀ ⟶ W) : B.Holds h (P.RigidComprehension.quoted ρ) .nil := by
  simp only [P.RigidComprehension.quoted, B.holds_forall M, B.holds_exists M, B.holds_conj M,
    B.holds_box M, B.holds_imp M, holds_inclR M, holds_coextR M, sem_boxR M, sem_var, IEnv.get,
    IEnv.get_map, B.incl_map, Intension.mem_map, Set.mem_ofPred_eq, Category.comp_id,
    Category.id_comp]
  intro X
  obtain ⟨Y, hY⟩ := hI X
  refine ⟨Y, ⟨fun k x hx U k₁ => ?_, fun k Z hZ V₁ k₁ x hx => ?_⟩, fun x => ?_⟩
  · rw [hY] at hx ⊢
    obtain ⟨e, he, hxe⟩ := hx
    change x = Args.map B.inner ρ k e at hxe
    subst hxe
    exact ⟨e, he, (Args.map_comp _ ρ k k₁ e).symm⟩
  · rw [hY] at hx
    obtain ⟨e, he, hxe⟩ := hx
    change x = Args.map B.inner ρ (k ≫ k₁) e at hxe
    subst hxe
    have := hZ (Args.map B.inner ρ k e) (by rw [hY]; exact ⟨e, he, rfl⟩) V₁ k₁
    rwa [← Args.map_comp] at this
  · rw [hY]
    constructor
    · intro hx
      exact ⟨x, hx, (Args.map_id _ ρ W x).symm⟩
    · rintro ⟨e, he, hx⟩
      rw [show x = e from hx.trans (Args.map_id _ ρ W e)]
      exact he

end Premodel

namespace R4Ext

variable {C : Type} [SmallCategory C] {G : Type} [Group G] (Fl : SubgroupFilter G) (De : GFun C G)
  (W₀ : C) (nonempty_e : ∀ W : C, Nonempty (De.F.obj W))
  (hDe : ∀ (W : C) (x : De.F.obj W), ∃ H ∈ Fl.mem, ∀ g ∈ H, De.act W g x = x)

include hDe in
/-- The transport profile of a supported relation's actual extension is supported. -/
theorem extSup_imageProfile {ρ : RTy} {W : C} (X : (extModel Fl De W₀ nonempty_e).Dom W (.rel ρ)) :
    ∃ Y : (extModel Fl De W₀ nonempty_e).Dom W (.rel ρ),
      (extModel Fl De W₀ nonempty_e).incl ρ W Y = Premodel.imageProfile X := by
  have hA : IsGAction (extModelAct Fl De W₀ nonempty_e) :=
    extSup_isGAction (Sig := Signature.pure) Fl De W₀ nonempty_e (fun c => nomatch c)
  obtain ⟨H, hH, hX⟩ : ∃ H ∈ Fl.mem, ∀ g ∈ H, extModelAct Fl De W₀ nonempty_e _ W g X = X :=
    extSup_supp (Sig := Signature.pure) Fl De W₀ nonempty_e _ hDe _ W X
  refine extSup_inner (Sig := Signature.pure) Fl De W₀ nonempty_e _ ρ W _ ⟨H, hH, fun g hg => ?_⟩
  have e := hA.incl _ W g X
  rw [hX g hg] at e
  ext ⟨V, a, i⟩
  simp only [mem_actI, Premodel.imageProfile, Set.mem_ofPred_eq, actTup]
  constructor
  · rintro ⟨x, hx, hxa⟩
    refine ⟨actArgs (extModelAct Fl De W₀ nonempty_e) ρ W g x, ?_, ?_⟩
    · rw [e]
      exact (actTup_mem_actI hA g _ ⟨W, x, 𝟙 W⟩).2 hx
    · rw [actArgs_map hA, ← hxa, actArgs_act_inv hA]
  · rintro ⟨x, hx, hxa⟩
    refine ⟨actArgs (extModelAct Fl De W₀ nonempty_e) ρ W g⁻¹ x, ?_, ?_⟩
    · rw [e] at hx
      exact hx
    · rw [actArgs_map hA, ← hxa]

include hDe in
/-- **Rigid Comprehension at every type, at every world.** -/
theorem extSup_holds_box_rigidComprehension (ρ : RTy) :
    (extModel Fl De W₀ nonempty_e).HoldsSentence (Term.box (P.RigidComprehension.quoted ρ)) := by
  have M : (extModel Fl De W₀ nonempty_e).IsModel := extModel_isModel Fl De W₀ nonempty_e hDe
  rw [Premodel.HoldsSentence, (extModel Fl De W₀ nonempty_e).holds_box M]
  intro V k
  exact Premodel.holds_rigidComprehension_of M (fun X => extSup_imageProfile Fl De W₀ nonempty_e hDe X) _

end R4Ext

end Classicism.Meta.Intensional
