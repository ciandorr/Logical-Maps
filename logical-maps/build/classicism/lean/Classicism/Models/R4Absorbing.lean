import Classicism.Models.R4ExtSupportRigid
import Classicism.Models.R4ExtSupportFinite
import Mathlib.Data.ZMod.Defs

/-!
# The absorbing entrance with swappable pairs

The member `absorbing-entrance-swappable-pairs` of `externally-supported-action-models` (GPT-6
Astra (OpenAI), prompted by Daniel Kodsi, 26 October 2026), as a supported model
(`Models/R4ExtSupport.lean`; 12 December 2026, Claude Opus 5.5 (Anthropic), prompted by Cian
Dorr, agent R4):

- two objects `r` and `s`, one arrow `a : r → s`, the integers as the arrows `s → s` (composed by
  addition), none from `s` to `r`, and `k ∘ a = a`;
- the individuals `A_n^0, A_n^1` (`ℕ × ZMod 2`) at both objects, fixed by every arrow;
- the group `{0,1}^ℕ` swapping the `n`-th pair when `γ(n) = 1`, fixing objects and arrows;
- the domains: the intensions with finite support (fixed by every `γ` vanishing on a finite set).

Of the pure language, evaluated at `1_r`. Its verdicts here: Boolean Completeness and Rigid
Comprehension at every type and world (`R4Ext.extSup_holds_box_bcLUB`,
`R4Ext.extSup_holds_box_rigidComprehension`), and the conditions `infinitely-many-individuals`
(also everywhere) and `finite-extension-properties-everywhere`.
-/

namespace Classicism.Meta.Intensional.R4Ext.Absorbing

open CategoryTheory

/-- The objects. -/
inductive Obj
  | r
  | s

/-- The arrows. -/
def Hom : Obj → Obj → Type
  | .r, .r => Unit
  | .r, .s => Unit
  | .s, .s => Multiplicative ℤ
  | .s, .r => Empty

/-- Composition of the integers. -/
def mulS (f g : Multiplicative ℤ) : Multiplicative ℤ := f * g

/-- Composition, diagrammatically. -/
def comp : ∀ {X Y Z : Obj}, Hom X Y → Hom Y Z → Hom X Z
  | .r, .r, .r, _, _ => ()
  | .r, .r, .s, _, _ => ()
  | .r, .s, .s, _, _ => ()
  | .s, .s, .s, f, g => mulS f g
  | .r, .s, .r, _, e => (e : Empty).elim
  | .s, .s, .r, _, e => (e : Empty).elim
  | .s, .r, _, e, _ => (e : Empty).elim

/-- The identities. -/
def idH : ∀ X : Obj, Hom X X
  | .r => ()
  | .s => (1 : Multiplicative ℤ)

instance : SmallCategory Obj where
  Hom := Hom
  id := idH
  comp := comp
  id_comp := by
    intro X Y f
    cases X <;> cases Y
    · rfl
    · rfl
    · exact (f : Empty).elim
    · exact one_mul (M := Multiplicative ℤ) f
  comp_id := by
    intro X Y f
    cases X <;> cases Y
    · rfl
    · rfl
    · exact (f : Empty).elim
    · exact mul_one (M := Multiplicative ℤ) f
  assoc := by
    intro W X Y Z f g h
    cases W <;> cases X <;> cases Y <;> cases Z <;>
      first
      | rfl
      | exact (f : Empty).elim
      | exact (g : Empty).elim
      | exact (h : Empty).elim
      | exact mul_assoc (G := Multiplicative ℤ) f g h

/-- The swaps of pairs. -/
abbrev Swaps : Type := Multiplicative (ℕ → ZMod 2)

/-- The individuals. -/
abbrev Indiv : Type := ℕ × ZMod 2

/-- The swaps fixing a set of pairs pointwise. -/
def fixS (S : Set ℕ) : Subgroup Swaps where
  carrier := {γ | ∀ i ∈ S, Multiplicative.toAdd γ i = 0}
  mul_mem' {a b} ha hb i hi := by
    simp only [toAdd_mul, Pi.add_apply, ha i hi, hb i hi, add_zero]
  one_mem' i _ := by simp
  inv_mem' {a} ha i hi := by simp [ha i hi]

/-- Finite support. -/
def finiteSupport : SubgroupFilter Swaps where
  mem := {H | ∃ S : Set ℕ, S.Finite ∧ fixS S ≤ H}
  top_mem := ⟨∅, Set.finite_empty, le_top⟩
  inf_mem := by
    rintro H K ⟨S, hS, hSH⟩ ⟨T, hT, hTK⟩
    refine ⟨S ∪ T, hS.union hT, le_inf (le_trans ?_ hSH) (le_trans ?_ hTK)⟩
    · exact fun γ hγ i hi => hγ i (Or.inl hi)
    · exact fun γ hγ i hi => hγ i (Or.inr hi)
  mono := by
    rintro H K ⟨S, hS, hSH⟩ hHK
    exact ⟨S, hS, hSH.trans hHK⟩
  conj := by
    rintro H g ⟨S, hS, hSH⟩
    refine ⟨S, hS, fun γ hγ => Subgroup.mem_map.2 ⟨γ, hSH hγ, ?_⟩⟩
    show g * γ * g⁻¹ = γ
    rw [mul_comm g γ, mul_inv_cancel_right]

/-- The individuals, fixed by every arrow, swapped by the group. -/
abbrev indivs : GFun Obj Swaps where
  F := { obj := fun _ => Indiv, map := fun _ => TypeCat.ofHom id }
  act _ γ x := (x.1, x.2 + Multiplicative.toAdd γ x.1)
  one _ x := by simp
  mul _ g k x := by
    simp only [toAdd_mul, Pi.add_apply, Prod.mk.injEq, true_and]
    rw [add_assoc, add_comm (Multiplicative.toAdd g _)]
  map _ _ _ := rfl

theorem indivs_supported (W : Obj) (x : indivs.F.obj W) :
    ∃ H ∈ finiteSupport.mem, ∀ g ∈ H, indivs.act W g x = x :=
  ⟨fixS {x.1}, ⟨{x.1}, Set.finite_singleton _, le_rfl⟩, fun g hg => by
    show (x.1, x.2 + Multiplicative.toAdd g x.1) = x
    rw [hg x.1 rfl, add_zero]⟩

/-- **The model**, evaluated at `1_r`. -/
noncomputable abbrev model : Premodel Signature.pure Obj :=
  extModel finiteSupport indivs .r (fun _ => ⟨(0, 0)⟩)

theorem model_isModel : model.IsModel :=
  extModel_isModel finiteSupport indivs .r _ indivs_supported

/-! ### Conditions -/

theorem infinitelyManyIndividualsEverywhere : model.InfinitelyManyIndividualsEverywhere :=
  fun {_} _ => inferInstanceAs (Infinite (ℕ × ZMod 2))

theorem infinitelyManyIndividuals : model.InfinitelyManyIndividuals :=
  inferInstanceAs (Infinite (ℕ × ZMod 2))

theorem finiteExtensionPropertiesEverywhere : model.FiniteExtensionPropertiesEverywhere :=
  extSup_finiteExtensionPropertiesEverywhere finiteSupport indivs .r _

/-! ### Verdicts -/

theorem holds_box_bcLUB (ρ : RTy) : model.HoldsSentence (Term.box (P.BooleanCompletenessLUB.quoted ρ)) :=
  extSup_holds_box_bcLUB finiteSupport indivs .r _ indivs_supported ρ

theorem holds_box_rigidComprehension (ρ : RTy) :
    model.HoldsSentence (Term.box (P.RigidComprehension.quoted ρ)) :=
  extSup_holds_box_rigidComprehension finiteSupport indivs .r _ indivs_supported ρ

/-! ### Transversal Choice fails -/

section TC

open Classical

/-- The action on the model's domains. -/
noncomputable abbrev act : Act model Swaps := extModelAct finiteSupport indivs .r _

theorem act_isG : IsGAction act :=
  extSup_isGAction (Sig := Signature.pure) finiteSupport indivs .r _ (fun c => nomatch c)

theorem mem_iff_of_fixed {ρ : RTy} {x : model.Dom .r (.rel ρ)} {g : Swaps}
    (hg : act (.rel ρ) .r g x = x) (a : Args model.inner ρ .r) :
    (⟨.r, actArgs act ρ .r g a, 𝟙 _⟩ : Tuple model.inner ρ .r) ∈ model.incl ρ .r x ↔
      (⟨.r, a, 𝟙 _⟩ : Tuple model.inner ρ .r) ∈ model.incl ρ .r x := by
  have e := act_isG.incl ρ .r g x
  rw [hg] at e
  conv_lhs => rw [e]
  exact actTup_mem_actI act_isG g _ ⟨.r, a, 𝟙 _⟩

theorem exists_finite_fix (σ : Ty) (x : model.Dom .r σ) :
    ∃ S : Set ℕ, S.Finite ∧ ∀ g ∈ fixS S, act σ .r g x = x := by
  obtain ⟨H, ⟨S, hS, hSH⟩, hx⟩ := extSup_supp (Sig := Signature.pure) finiteSupport indivs .r
    _ (fun c => nomatch c) indivs_supported σ .r x
  exact ⟨S, hS, fun g hg => hx g (hSH hg)⟩

/-- The swap of one pair. -/
noncomputable def swap (i : ℕ) : Swaps := Multiplicative.ofAdd (Pi.single i 1)

theorem swap_mem {S : Set ℕ} {i : ℕ} (hi : i ∉ S) : swap i ∈ fixS S := by
  intro j hj
  have : j ≠ i := fun e => hi (e ▸ hj)
  simp [swap, this]

theorem act_swap_ne (i : ℕ) (b : ZMod 2) : act .e .r (swap i) (i, b) ≠ (i, b) := by
  intro h
  have h2 := congrArg Prod.snd h
  change b + Multiplicative.toAdd (swap i) i = b at h2
  simp only [swap, toAdd_ofAdd, Pi.single_eq_same] at h2
  have := congrArg (· - b) h2
  simp only [add_sub_cancel_left, sub_self] at this
  exact absurd this (by decide)

/-- **Transversal Choice at `e` fails**: a transversal of being in the same pair has finite support,
and the swap of a pair outside it fixes the transversal and exchanges the pair's members. -/
theorem not_tc : ¬ model.HoldsSentence (P.TransversalChoice.quoted .e) := by
  have M : model.IsModel := model_isModel
  simp only [Premodel.HoldsSentence, P.TransversalChoice.quoted, model.holds_forall M,
    model.holds_imp M, model.holds_exists M, model.holds_conj M, Premodel.holds_app_var2,
    Premodel.holds_app_var1, Premodel.holds_eq_var M, IEnv.get]
  intro H
  obtain ⟨R, hR⟩ : ∃ R : model.Dom model.W₀ (.rel (.arr .e (.arr .e .t))),
      model.incl _ model.W₀ R = {p | p.2.1.1.1 = p.2.1.2.1.1} :=
    extSup_inner (Sig := Signature.pure) finiteSupport indivs .r _ (fun c => nomatch c)
      (.arr .e (.arr .e .t)) .r _ ⟨⊤, finiteSupport.top_mem, fun g _ => Set.ext fun p => Iff.rfl⟩
  have hRm : ∀ a b : Indiv, (a, b, PUnit.unit) ∈ Intension.ext' model.inner
      (model.incl (Ty.e ⇒ Ty.e ⇒ RTy.t) model.W₀ R) ↔ a.1 = b.1 := by
    intro a b
    show (⟨_, _, _⟩ : Tuple model.inner _ _) ∈ model.incl _ _ R ↔ _
    rw [hR]
    rfl
  obtain ⟨F, hF⟩ := H R ⟨fun a => (hRm a a).2 rfl, fun a b h => (hRm b a).2 ((hRm a b).1 h).symm,
    fun a b c h1 h2 => (hRm a c).2 (((hRm a b).1 h1).trans ((hRm b c).1 h2))⟩
  obtain ⟨S, hS, hfix⟩ := exists_finite_fix (.rel (.arr .e .t)) F
  obtain ⟨i, hi⟩ := hS.exists_notMem
  obtain ⟨y, hxy, hFy, huniq⟩ := hF (i, 0)
  have hyi : y.1 = i := ((hRm _ _).1 hxy).symm
  have hgF := hfix (swap i) (swap_mem hi)
  have hFgy : (act .e .r (swap i) y, PUnit.unit) ∈ Intension.ext' model.inner
      (model.incl (Ty.e ⇒ RTy.t) model.W₀ F) :=
    (mem_iff_of_fixed hgF (y, PUnit.unit)).2 hFy
  have e := huniq (act .e .r (swap i) y) ⟨(hRm _ _).2 hyi.symm, hFgy⟩
  obtain ⟨y1, y2⟩ := y
  simp only at hyi
  subst hyi
  exact act_swap_ne y1 y2 e.symm

end TC

end Classicism.Meta.Intensional.R4Ext.Absorbing
