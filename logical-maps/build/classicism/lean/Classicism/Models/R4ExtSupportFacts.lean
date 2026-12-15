import Classicism.Models.R4ExtSupport
import Classicism.Models.FrameConditions

/-!
# Verdicts in every supported model

Facts about the supported premodel `extSup` of `Models/R4ExtSupport.lean`, for any category and
any group acting from outside it (12 December 2026, Claude Opus 5.5 (Anthropic), prompted by Cian
Dorr, agent R4):

- **Propositions** (`propOf`): every set of arrows out of an object is a proposition there, the
  group acting trivially on the arguments of `t`.
- **Unions** (`extSup_hasLUBs`): the union of the instances of a supported property is supported
  by what supports the property, since the group permutes its instances; so it is their least
  upper bound, and Boolean Completeness holds at every type and every world
  (`extSup_holds_box_bcLUB`), the argument `unions-at-each-arrow`.
- **Lifts** (`extSup_map_surjective`): along an arrow `k` that is an epimorphism and onto on
  individuals, every supported intension is the transport of one, the lift prescribing the
  intension after `k` and nothing elsewhere; so with every arrow such, BF holds at every type and
  every world (`extSup_holds_box_bf`), the argument `suffix-lift-barcan`.
-/

namespace Classicism.Meta.Intensional.R4Ext

open CategoryTheory

variable {C : Type} [SmallCategory C] {G : Type} [Group G] (Fl : SubgroupFilter G) (De : GFun C G)
  (W₀ : C) (nonempty_e : ∀ W : C, Nonempty (De.F.obj W))
  (hDe : ∀ (W : C) (x : De.F.obj W), ∃ H ∈ Fl.mem, ∀ g ∈ H, De.act W g x = x)

/-- The pure supported model. -/
noncomputable abbrev extModel : Premodel Signature.pure C :=
  extSup (Sig := Signature.pure) Fl De W₀ nonempty_e (fun c => nomatch c)

include hDe in
theorem extModel_isModel : (extModel Fl De W₀ nonempty_e).IsModel :=
  extSup_isModel Fl De W₀ nonempty_e _ hDe

/-! ### Propositions -/

/-- Every set of arrows out of `W` is a proposition at `W`. -/
theorem exists_prop {W : C} (P : ∀ V : C, Set (W ⟶ V)) :
    ∃ x : (extModel Fl De W₀ nonempty_e).Dom W (.rel .t),
      ∀ (V : C) (i : W ⟶ V), (⟨V, PUnit.unit, i⟩ : Tuple (extModel Fl De W₀ nonempty_e).inner .t W) ∈
        (extModel Fl De W₀ nonempty_e).incl .t W x ↔ i ∈ P V := by
  refine ⟨⟨{p | p.2.2 ∈ P p.1}, ⊤, Fl.top_mem, fun g _ => ?_⟩, fun V i => Iff.rfl⟩
  ext ⟨V, a, i⟩
  rfl

/-! ### Least upper bounds as unions -/

/-- The action on the pure supported model. -/
noncomputable abbrev extModelAct : Act (extModel Fl De W₀ nonempty_e) G :=
  extAct (Sig := Signature.pure) Fl De W₀ nonempty_e (fun c => nomatch c)

include hDe in

/-- Every property of entities of type `ρ` at `V` has a least upper bound there: the union of
its instances, supported by what supports the property. -/
theorem extSup_hasLUBs {V : C} (ρ : RTy)
    (X : (extModel Fl De W₀ nonempty_e).Dom V (.rel (.arr (.rel ρ) .t))) :
    ∃ y : (extModel Fl De W₀ nonempty_e).Dom V (.rel ρ), ∀ z : (extModel Fl De W₀ nonempty_e).Dom V (.rel ρ),
      (∀ u : (extModel Fl De W₀ nonempty_e).Dom V (.rel ρ),
        (⟨V, (u, PUnit.unit), 𝟙 V⟩ : Tuple (extModel Fl De W₀ nonempty_e).inner (.arr (.rel ρ) .t) V) ∈
            (extModel Fl De W₀ nonempty_e).incl _ V X →
          (extModel Fl De W₀ nonempty_e).incl ρ V u ⊆ (extModel Fl De W₀ nonempty_e).incl ρ V z) ↔
        (extModel Fl De W₀ nonempty_e).incl ρ V y ⊆ (extModel Fl De W₀ nonempty_e).incl ρ V z := by
  have hA : IsGAction (extModelAct Fl De W₀ nonempty_e) :=
    extSup_isGAction (Sig := Signature.pure) Fl De W₀ nonempty_e (fun c => nomatch c)
  let inst : Set ((extModel Fl De W₀ nonempty_e).Dom V (.rel ρ)) :=
    {u | (⟨V, (u, PUnit.unit), 𝟙 V⟩ : Tuple (extModel Fl De W₀ nonempty_e).inner (.arr (.rel ρ) .t) V) ∈ (extModel Fl De W₀ nonempty_e).incl _ V X}
  let U : Intension (extModel Fl De W₀ nonempty_e).inner ρ V := ⋃ u ∈ inst, (extModel Fl De W₀ nonempty_e).incl ρ V u
  obtain ⟨H, hH, hX⟩ : ∃ H ∈ Fl.mem, ∀ g ∈ H, extModelAct Fl De W₀ nonempty_e _ V g X = X :=
    extSup_supp (Sig := Signature.pure) Fl De W₀ nonempty_e _ hDe _ V X
  -- the group permutes the instances
  have hinst : ∀ g ∈ H, ∀ u, extModelAct Fl De W₀ nonempty_e (.rel ρ) V g u ∈ inst ↔ u ∈ inst := by
    intro g hg u
    have e := hA.incl _ V g X
    rw [hX g hg] at e
    show _ ∈ (extModel Fl De W₀ nonempty_e).incl _ V X ↔ _ ∈ (extModel Fl De W₀ nonempty_e).incl _ V X
    conv_lhs => rw [e]
    rw [mem_actI]
    show (⟨V, (extModelAct Fl De W₀ nonempty_e (.rel ρ) V g⁻¹ (extModelAct Fl De W₀ nonempty_e (.rel ρ) V g u), PUnit.unit), 𝟙 V⟩ :
      Tuple (extModel Fl De W₀ nonempty_e).inner (.arr (.rel ρ) .t) V) ∈ (extModel Fl De W₀ nonempty_e).incl _ V X ↔ _
    rw [act_inv_act hA]
  have hU : ∃ H ∈ Fl.mem, ∀ g ∈ H, actI (extModelAct Fl De W₀ nonempty_e) g U = U := by
    refine ⟨H, hH, fun g hg => ?_⟩
    ext p
    simp only [mem_actI, U, Set.mem_iUnion]
    constructor
    · rintro ⟨u, hu, hp⟩
      refine ⟨extModelAct Fl De W₀ nonempty_e (.rel ρ) V g u, (hinst g hg u).2 hu, ?_⟩
      rw [hA.incl, mem_actI]
      exact hp
    · rintro ⟨u, hu, hp⟩
      refine ⟨extModelAct Fl De W₀ nonempty_e (.rel ρ) V g⁻¹ u, ?_, ?_⟩
      · rw [← hinst g hg, act_act_inv hA]; exact hu
      · rw [hA.incl, mem_actI, inv_inv]
        obtain ⟨W', a, i⟩ := p
        simpa [actTup, actArgs_act_inv hA] using hp
  obtain ⟨y, hy⟩ := extSup_inner (Sig := Signature.pure) Fl De W₀ nonempty_e _ ρ V U hU
  refine ⟨y, fun z => ?_⟩
  change (extModel Fl De W₀ nonempty_e).incl ρ V y = U at hy
  rw [hy]
  simp only [U, Set.iUnion₂_subset_iff]
  exact Iff.rfl

include hDe in
/-- **Boolean Completeness at every type, at every world**, in its least-upper-bound form. -/
theorem extSup_holds_box_bcLUB (ρ : RTy) :
    (extModel Fl De W₀ nonempty_e).HoldsSentence (Term.box (P.BooleanCompletenessLUB.quoted ρ)) := by
  have M : (extModel Fl De W₀ nonempty_e).IsModel := extModel_isModel Fl De W₀ nonempty_e hDe
  rw [Premodel.HoldsSentence, (extModel Fl De W₀ nonempty_e).holds_box M]
  intro V k
  simp only [P.BooleanCompletenessLUB.quoted, Premodel.holds_forall _ M,
    Premodel.holds_exists _ M, Premodel.holds_iff _ M, Premodel.holds_imp _ M, Premodel.holds_leR _ M]
  intro X
  obtain ⟨y, hy⟩ := extSup_hasLUBs Fl De W₀ nonempty_e hDe ρ X
  refine ⟨y, fun z => Iff.trans (forall_congr' fun u => imp_congr ?_ Iff.rfl) (hy z)⟩
  rw [(extModel Fl De W₀ nonempty_e).holds_app (a' := u) _ _ _ _ rfl]
  rfl

/-! ### Lifts along epimorphisms, and BF -/

/-- Along an epimorphism `k` onto on individuals, every inner element is a transport. -/
theorem extSup_map_surjective {W V : C} (k : W ⟶ V) [Epi k] (hk : Function.Surjective (De.F.map k)) :
    ∀ σ : Ty, Function.Surjective (((extModel Fl De W₀ nonempty_e).inner σ).map k)
  | .e => hk
  | .var _ => hk
  | .rel ρ => by
    intro b
    obtain ⟨S, H, hH, hS⟩ := b
    let T : Set (Σ U : C, (ExtArgs Fl De ρ).F.obj U × (W ⟶ U)) :=
      {p | ∃ j : V ⟶ p.1, p.2.2 = k ≫ j ∧ (⟨p.1, p.2.1, j⟩ : Σ U : C, (ExtArgs Fl De ρ).F.obj U × (V ⟶ U)) ∈ S}
    have hT : Supp Fl (ExtArgs Fl De ρ) T := by
      refine ⟨H, hH, fun g hg => ?_⟩
      ext ⟨U, a, i⟩
      show (∃ j : V ⟶ U, i = k ≫ j ∧ (⟨U, (ExtArgs Fl De ρ).act U g⁻¹ a, j⟩ : Σ U : C, _ × (V ⟶ U)) ∈ S) ↔
        ∃ j : V ⟶ U, i = k ≫ j ∧ (⟨U, a, j⟩ : Σ U : C, _ × (V ⟶ U)) ∈ S
      conv_rhs => rw [← hS g hg]
      rfl
    refine ⟨⟨T, hT⟩, Subtype.ext ?_⟩
    ext ⟨U, a, j⟩
    show (∃ j' : V ⟶ U, k ≫ j = k ≫ j' ∧ _) ↔ _
    constructor
    · rintro ⟨j', e, h⟩
      rwa [cancel_epi k |>.1 e]
    · intro h
      exact ⟨j, rfl, h⟩

include hDe in
/-- **BF at every type, at every world**, when every arrow is an epimorphism onto on
individuals. -/
theorem extSup_holds_box_bf (hE : ∀ {W V : C} (k : W ⟶ V), Epi k ∧ Function.Surjective (De.F.map k))
    (σ : Ty) : (extModel Fl De W₀ nonempty_e).HoldsSentence (Term.box (Sentence.bf σ)) := by
  have M : (extModel Fl De W₀ nonempty_e).IsModel := extModel_isModel Fl De W₀ nonempty_e hDe
  rw [Premodel.HoldsSentence, (extModel Fl De W₀ nonempty_e).holds_box M]
  intro V k
  apply (extModel Fl De W₀ nonempty_e).holds_bf_of_surjective M σ
  intro U j
  have := (hE j).1
  exact extSup_map_surjective Fl De W₀ nonempty_e j (hE j).2 σ

end Classicism.Meta.Intensional.R4Ext
