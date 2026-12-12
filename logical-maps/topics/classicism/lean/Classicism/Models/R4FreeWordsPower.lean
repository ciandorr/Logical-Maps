import Classicism.Models.R4FreeWordsAtoms
import Classicism.Models.L6Facts

/-!
# Rigid Power in the free-words models

The group argument `rigid-power` of `externally-supported-action-models`, frame `free-words`
(OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 26 November 2026): **Rigid Power holds at every
relational type and every world** (12 December 2026, Claude Opus 5.5 (Anthropic), prompted by
Cian Dorr, agent R4).

`holds_rigidPower_of_hIntIn` is L6's `Premodel.holds_rigidPower_of_hInt` (`Models/L6Facts.lean`)
with the disjunctions of haecceities `k ↦ k · E` asked to be in the domain only for `E` in a given
class of sets closed under `{s ∈ S | l · s ∈ T'}`, and every rigid relation to be one of them with
`E` in the class; the proof is L6's. In the free-words models the class is the countably supported
sets (`Supported`): a rigid relation is the transport profile of its actual extension, which is
supported, and the rigid subrelation with extension `E ∩ l⁻¹[U]` is supported by what supports `E`
and `U`, transport commuting with the flips.
-/

namespace Classicism.Meta.Intensional

open CategoryTheory GenRigid Premodel

namespace R4Ext

variable {C : Type} [SmallCategory C] {B : Premodel Signature.pure C} (M : B.IsModel)
include M

/-- **Rigid Power at an arrow into `W`**, where at `W` and every object after it the rigid
relations are the disjunctions of haecceities `k ↦ k · E` with `E` in a class `𝒮` closed under
`{s ∈ S | l · s ∈ T'}`, all of which are in the domain (the proof of
`Premodel.holds_rigidPower_of_hInt`). -/
theorem holds_rigidPower_of_hIntIn {W : C} (h : B.W₀ ⟶ W) (ρ : RTy)
    (𝒮 : ∀ V : C, Set (Set (Args B.inner ρ V)))
    (hC : ∀ {V : C} (_ : W ⟶ V),
      (∀ E ∈ 𝒮 V, hInt (A := B) E ∈ Set.range (B.incl ρ V)) ∧
      ∀ Y : B.Dom V (.rel ρ), RigidData B Y → ∃ E ∈ 𝒮 V, B.incl ρ V Y = hInt (A := B) E)
    (hT : ∀ {V U : C} (l : V ⟶ U) (S : Set (Args B.inner ρ V)) (T' : Set (Args B.inner ρ U)),
      S ∈ 𝒮 V → T' ∈ 𝒮 U → {s | s ∈ S ∧ Args.map B.inner ρ l s ∈ T'} ∈ 𝒮 V) :
    B.Holds h (P.RigidPower.quoted ρ) .nil := by
  rw [holds_rigidPower_iff M h ρ]
  intro F hF V j
  refine ⟨fun a ha U l => ?_, fun Z hZ => ?_⟩
  · obtain ⟨X, ⟨⟩⟩ := a
    rw [prof_map M, Category.comp_id, prof_rigidPowerEntity M] at ha
    rw [prof_map M, prof_rigidPowerEntity M]
    refine ⟨rigid_map M ha.1 l, ?_⟩
    have h2 := ha.2
    show B.incl ρ U ((B.inner _).map l X) ⊆ B.incl ρ U ((B.inner (.rel ρ)).map (j ≫ l) F)
    rw [B.incl_map, Functor.map_comp_apply, B.incl_map]
    rintro ⟨U', a, m⟩ ht
    exact h2 ht
  · rintro ⟨U, ⟨X', ⟨⟩⟩, l⟩ hX'
    change prof B ((B.inner _).map j (rigidPowerEntity M h F)) l (X', PUnit.unit) at hX'
    rw [prof_map M, prof_rigidPowerEntity M] at hX'
    obtain ⟨hX'R, hX'le⟩ := hX'
    obtain ⟨S, hSm, hS⟩ := (hC j).2 _ (rigid_map M hF j)
    obtain ⟨T', hT'm, hT'⟩ := (hC (j ≫ l)).2 X' hX'R
    have hFl : B.incl ρ U ((B.inner (.rel ρ)).map (j ≫ l) F) = hInt (A := B) (Args.map B.inner ρ l '' S) := by
      rw [Functor.map_comp_apply, B.incl_map, hS, map_hInt]
    have hT'S : T' ⊆ Args.map B.inner ρ l '' S := fun a ha => by
      have := hX'le (show (⟨U, a, 𝟙 U⟩ : Tuple B.inner ρ U) ∈ B.incl ρ U X' by rw [hT', mem_hInt_id]; exact ha)
      rwa [hFl, mem_hInt_id] at this
    let T : Set (Args B.inner ρ V) := {s | s ∈ S ∧ Args.map B.inner ρ l s ∈ T'}
    have hTT : Args.map B.inner ρ l '' T = T' := by
      ext a
      constructor
      · rintro ⟨s, ⟨-, hs⟩, rfl⟩; exact hs
      · intro ha
        obtain ⟨s, hs, rfl⟩ := hT'S ha
        exact ⟨s, ⟨hs, ha⟩, rfl⟩
    obtain ⟨X, hX⟩ := (hC j).1 T (hT l S T' hSm hT'm)
    have hXR : RigidData B X := rigidData_of_hInt X T hX
    have hXle : B.incl ρ V X ⊆ B.incl ρ V ((B.inner (.rel ρ)).map j F) := by
      rw [hX, hS]
      rintro ⟨U', a, m⟩ hp
      rw [mem_hInt] at hp
      obtain ⟨e, he, rfl⟩ := hp
      exact (mem_hInt _ _ _).2 ⟨e, he.1, rfl⟩
    have hXl : (B.inner (.rel ρ)).map l X = X' := by
      apply B.incl_injective ρ U
      rw [B.incl_map, hX, map_hInt, hTT, hT']
    have := hZ (X, PUnit.unit) (by
      rw [prof_map M, Category.comp_id, prof_rigidPowerEntity M]; exact ⟨hXR, hXle⟩) l
    change prof B Z l ((B.inner _).map l X, PUnit.unit) at this
    rw [hXl] at this
    exact this

end R4Ext

namespace R4Ext.FreeWords

variable {α : Type}

/-- The countably supported sets of arguments. -/
def Supported (ρ : RTy) (E : Set (Args (model α).inner ρ (star α))) : Prop :=
  ∃ S : Set Pair, S.Countable ∧ ∀ g ∈ fixS S, ∀ a, actArgs act ρ (star α) g a ∈ E ↔ a ∈ E

theorem hInt_mem {ρ : RTy} (E : Set (Args (model α).inner ρ (star α))) (hE : Supported ρ E) :
    hInt (A := model α) E ∈ Set.range ((model α).incl ρ (star α)) := by
  obtain ⟨S, hS, hfix⟩ := hE
  refine extSup_inner (Sig := Signature.pure) countableSupport (indivs α) (star α) _ (fun c => nomatch c)
    ρ (star α) _ ⟨fixS S, ⟨S, hS, le_rfl⟩, fun g hg => ?_⟩
  ext ⟨V, a, i⟩
  obtain rfl : V = star α := Subsingleton.elim _ _
  simp only [mem_actI, actTup]
  show (∃ e ∈ E, actArgs act ρ (star α) g⁻¹ a = Args.map (model α).inner ρ i e) ↔
    ∃ e ∈ E, a = Args.map (model α).inner ρ i e
  constructor
  · rintro ⟨e, he, hea⟩
    refine ⟨actArgs act ρ (star α) g e, (hfix g hg e).2 he, ?_⟩
    rw [actArgs_map act_isG, ← hea, actArgs_act_inv act_isG]
  · rintro ⟨e, he, rfl⟩
    refine ⟨actArgs act ρ (star α) g⁻¹ e, (hfix g⁻¹ ((fixS S).inv_mem hg) e).2 he, ?_⟩
    rw [actArgs_map act_isG]

theorem rigid_eq_hInt {ρ : RTy} (Y : (model α).Dom (star α) (.rel ρ)) (hY : RigidData (model α) Y) :
    ∃ E, Supported ρ E ∧ (model α).incl ρ (star α) Y = hInt (A := model α) E := by
  obtain ⟨S, hS, hfix⟩ := exists_countable_fix (α := α) (.rel ρ) Y
  have hE : Supported ρ {a | prof (model α) Y (𝟙 (star α)) a} := ⟨S, hS, fun g hg a =>
    mem_iff_of_fixed' (hfix g hg) ⟨star α, a, 𝟙 _⟩⟩
  refine ⟨_, hE, ?_⟩
  have hR : WeakData (model α) Y := by
    have e : ((model α).inner (.rel ρ)).map (𝟙 (star α)) Y = Y :=
      FunctorToTypes.map_id_apply ((model α).inner (.rel ρ)) Y
    have := hY (𝟙 (star α))
    exact e ▸ this
  obtain ⟨Z, hZ⟩ := hInt_mem _ hE
  apply Set.Subset.antisymm
  · rw [← hZ]
    refine hR.2 Z fun a ha U l => ?_
    unfold prof; rw [hZ]; exact (mem_hInt _ _ _).2 ⟨a, ha, rfl⟩
  · rintro ⟨U, a, l⟩ hp
    rw [mem_hInt] at hp
    obtain ⟨e, he, rfl⟩ := hp
    exact hR.1 e he l

theorem supported_sep {ρ : RTy} (l : star α ⟶ star α) (S T' : Set (Args (model α).inner ρ (star α)))
    (hS : Supported ρ S) (hT' : Supported ρ T') :
    Supported ρ {s | s ∈ S ∧ Args.map (model α).inner ρ l s ∈ T'} := by
  obtain ⟨A, hA, h1⟩ := hS
  obtain ⟨A', hA', h2⟩ := hT'
  refine ⟨A ∪ A', hA.union hA', fun g hg a => ?_⟩
  have hg1 : g ∈ fixS A := fun i hi => hg i (Or.inl hi)
  have hg2 : g ∈ fixS A' := fun i hi => hg i (Or.inr hi)
  show (actArgs act ρ (star α) g a ∈ S ∧ Args.map (model α).inner ρ l (actArgs act ρ (star α) g a) ∈ T') ↔
    (a ∈ S ∧ Args.map (model α).inner ρ l a ∈ T')
  rw [actArgs_map act_isG, h1 g hg1, h2 g hg2]

/-- **Rigid Power at every type, at every world.** -/
theorem holds_box_rigidPower (ρ : RTy) :
    (model α).HoldsSentence (Term.box (P.RigidPower.quoted ρ)) := by
  have M : (model α).IsModel := model_isModel α
  rw [HoldsSentence, (model α).holds_box M]
  intro V k
  obtain rfl : V = star α := Subsingleton.elim _ _
  refine holds_rigidPower_of_hIntIn M _ ρ (fun V => {E | ∃ e : V = star α, Supported ρ (e ▸ E)})
    (fun {V} _ => ?_) (fun {V U} l S T' hS hT' => ?_)
  · obtain rfl : V = star α := Subsingleton.elim _ _
    exact ⟨fun E ⟨_, hE⟩ => hInt_mem E hE, fun Y hY => by
      obtain ⟨E, hE, h⟩ := rigid_eq_hInt Y hY
      exact ⟨E, ⟨rfl, hE⟩, h⟩⟩
  · obtain rfl : V = star α := Subsingleton.elim _ _
    obtain rfl : U = star α := Subsingleton.elim _ _
    obtain ⟨_, hS⟩ := hS
    obtain ⟨_, hT'⟩ := hT'
    exact ⟨rfl, supported_sep l S T' hS hT'⟩

end R4Ext.FreeWords

end Classicism.Meta.Intensional
