import Classicism.Models.Conditions
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Algebra.Group.Subgroup.Lattice

/-!
# Support under a group acting from outside the category

The device of the group `externally-supported-action-models`: a group `G` acts on the individuals
at each object, commuting with the arrows' action, and fixes the objects and arrows; it then acts
on the entities of every type, type by type, commuting with transport, and the domains hold the
entities *supported* by the group: those fixed by every element of some subgroup in a given
filter of subgroups (for finite support, the pointwise stabilizers of finite sets of support
points; for countable support, of countable ones). This is the method of permutation models in
set theory.

This module has the general part (12 December 2026, Claude Opus 5.5 (Anthropic), prompted by Cian
Dorr, agent R4):

- **Equivariance.** For any premodel with an action of `G` on its inner domains that commutes
  with the arrows and with the inclusion into the intensions (`IsGAction`), the value of every
  term moves with the assignment (`sem_act`): `g ⋅ ⟦t⟧_v = ⟦t⟧_{g ⋅ v}` when `g` fixes the
  constants `t` mentions. The readings of the logical constants are fixed by every `g`.
- **Modelhood** (`isModel_of_supported`): if every inner element is fixed by a subgroup in the
  filter, and every intension so fixed is inner, the premodel is a model: a term's value is fixed
  by the intersection of the subgroups fixing the values of its assignment and its constants.
- **The construction** (`Premodel.extSup`): for a category, an action `De` for `e`, and a natural
  action of `G` on `De` whose individuals are all supported, the domains at each relational type
  are the supported intensions over the domains of the argument types. It is a model
  (`extSup_isModel`).
-/

namespace Classicism.Meta.Intensional.R4Ext

open CategoryTheory

/-! ### Filters of subgroups -/

/-- A filter of subgroups: the subgroups that count as supporting. It holds `⊤`, is closed
upward and under binary intersections. `conj` (closure under conjugation) is what the
construction needs for the action of `G` to preserve support. -/
structure SubgroupFilter (G : Type) [Group G] where
  mem : Set (Subgroup G)
  top_mem : ⊤ ∈ mem
  inf_mem : ∀ {H K : Subgroup G}, H ∈ mem → K ∈ mem → H ⊓ K ∈ mem
  mono : ∀ {H K : Subgroup G}, H ∈ mem → H ≤ K → K ∈ mem
  conj : ∀ {H : Subgroup G} (g : G), H ∈ mem → H.map (MulAut.conj g).toMonoidHom ∈ mem

/-! ### Equivariance in any premodel -/

section Equivariance

variable {C : Type} [SmallCategory C] {Sig : Signature} (B : Premodel Sig C) (G : Type) [Group G]

/-- An action of `G` on each inner domain. -/
abbrev Act : Type := ∀ (σ : Ty) (W : C), G → B.Dom W σ → B.Dom W σ

variable {B G}

/-- The action on arguments, componentwise. -/
def actArgs (act : Act B G) : ∀ (ρ : RTy) (V : C), G → Args B.inner ρ V → Args B.inner ρ V
  | .t, _, _, a => a
  | .arr σ ρ, V, g, a => (act σ V g a.1, actArgs act ρ V g a.2)

/-- The action on tuples: on the arguments, the arrow fixed. -/
def actTup (act : Act B G) {ρ : RTy} {W : C} (g : G) (p : Tuple B.inner ρ W) : Tuple B.inner ρ W :=
  ⟨p.1, actArgs act ρ p.1 g p.2.1, p.2.2⟩

/-- The action on intensions: `g ⋅ A = {g ⋅ p | p ∈ A}`, written as a preimage. -/
def actI (act : Act B G) {ρ : RTy} {W : C} (g : G) (A : Intension B.inner ρ W) : Intension B.inner ρ W :=
  {p | actTup act g⁻¹ p ∈ A}

/-- The action on outer elements. -/
def actO (act : Act B G) : ∀ (σ : Ty) (W : C), G → Outer B.inner σ W → Outer B.inner σ W
  | .e, W, g, x => act .e W g x
  | .rel _, _, g, A => actI act g A
  | .var i, W, g, x => act (.var i) W g x

/-- An action of `G` on the inner domains that is a group action at every type, commutes with
the arrows, and commutes with the inclusion of each relational domain into the intensions. -/
structure IsGAction (act : Act B G) : Prop where
  one : ∀ (σ : Ty) (W : C) (x : B.Dom W σ), act σ W 1 x = x
  mul : ∀ (σ : Ty) (W : C) (g k : G) (x : B.Dom W σ), act σ W (g * k) x = act σ W g (act σ W k x)
  map : ∀ (σ : Ty) {W V : C} (h : W ⟶ V) (g : G) (x : B.Dom W σ),
    (B.inner σ).map h (act σ W g x) = act σ V g ((B.inner σ).map h x)
  incl : ∀ (ρ : RTy) (W : C) (g : G) (x : B.Dom W (.rel ρ)),
    B.incl ρ W (act (.rel ρ) W g x) = actI act g (B.incl ρ W x)

variable {act : Act B G} (hA : IsGAction act)
include hA

theorem act_inv_act (σ : Ty) (W : C) (g : G) (x : B.Dom W σ) : act σ W g⁻¹ (act σ W g x) = x := by
  rw [← hA.mul, inv_mul_cancel, hA.one]

theorem act_act_inv (σ : Ty) (W : C) (g : G) (x : B.Dom W σ) : act σ W g (act σ W g⁻¹ x) = x := by
  rw [← hA.mul, mul_inv_cancel, hA.one]

theorem actArgs_one : ∀ (ρ : RTy) (V : C) (a : Args B.inner ρ V), actArgs act ρ V 1 a = a
  | .t, _, _ => rfl
  | .arr σ ρ, V, a => by
    show (act σ V 1 a.1, actArgs act ρ V 1 a.2) = a
    rw [hA.one, actArgs_one ρ]

theorem actArgs_mul : ∀ (ρ : RTy) (V : C) (g k : G) (a : Args B.inner ρ V),
    actArgs act ρ V (g * k) a = actArgs act ρ V g (actArgs act ρ V k a)
  | .t, _, _, _, _ => rfl
  | .arr σ ρ, V, g, k, a => by
    show (act σ V (g * k) a.1, actArgs act ρ V (g * k) a.2) =
      (act σ V g (act σ V k a.1), actArgs act ρ V g (actArgs act ρ V k a.2))
    rw [hA.mul, actArgs_mul ρ]

theorem actArgs_map : ∀ (ρ : RTy) {V V' : C} (j : V ⟶ V') (g : G) (a : Args B.inner ρ V),
    Args.map B.inner ρ j (actArgs act ρ V g a) = actArgs act ρ V' g (Args.map B.inner ρ j a)
  | .t, _, _, _, _, _ => rfl
  | .arr σ ρ, _, _, j, g, a => by
    show ((B.inner σ).map j (act σ _ g a.1), Args.map B.inner ρ j (actArgs act ρ _ g a.2)) =
      (act σ _ g ((B.inner σ).map j a.1), actArgs act ρ _ g (Args.map B.inner ρ j a.2))
    rw [hA.map, actArgs_map ρ]

theorem actArgs_inv_act (ρ : RTy) (V : C) (g : G) (a : Args B.inner ρ V) :
    actArgs act ρ V g⁻¹ (actArgs act ρ V g a) = a := by
  rw [← actArgs_mul hA, inv_mul_cancel, actArgs_one hA]

theorem actArgs_act_inv (ρ : RTy) (V : C) (g : G) (a : Args B.inner ρ V) :
    actArgs act ρ V g (actArgs act ρ V g⁻¹ a) = a := by
  rw [← actArgs_mul hA, mul_inv_cancel, actArgs_one hA]

omit hA in
@[simp] theorem mem_actI {ρ : RTy} {W : C} (g : G) (A : Intension B.inner ρ W) (p : Tuple B.inner ρ W) :
    p ∈ actI act g A ↔ actTup act g⁻¹ p ∈ A := Iff.rfl

theorem actTup_mem_actI {ρ : RTy} {W : C} (g : G) (A : Intension B.inner ρ W) (p : Tuple B.inner ρ W) :
    actTup act g p ∈ actI act g A ↔ p ∈ A := by
  rw [mem_actI]
  obtain ⟨V, a, i⟩ := p
  simp only [actTup, actArgs_inv_act hA]

theorem actI_one {ρ : RTy} {W : C} (A : Intension B.inner ρ W) : actI act 1 A = A := by
  ext ⟨V, a, i⟩
  simp only [mem_actI, actTup, inv_one, actArgs_one hA]

theorem actI_mul {ρ : RTy} {W : C} (g k : G) (A : Intension B.inner ρ W) :
    actI act (g * k) A = actI act g (actI act k A) := by
  ext ⟨V, a, i⟩
  simp only [mem_actI, actTup, mul_inv_rev, actArgs_mul hA]

theorem actI_inv_act {ρ : RTy} {W : C} (g : G) (A : Intension B.inner ρ W) :
    actI act g⁻¹ (actI act g A) = A := by
  rw [← actI_mul hA, inv_mul_cancel, actI_one hA]

omit hA in
theorem actI_map {ρ : RTy} {W V : C} (h : W ⟶ V) (g : G) (A : Intension B.inner ρ W) :
    Intension.map B.inner h (actI act g A) = actI act g (Intension.map B.inner h A) := by
  ext ⟨U, a, i⟩
  rfl

theorem actO_Incl : ∀ (σ : Ty) (W : C) (g : G) (x : B.Dom W σ),
    B.Incl σ W (act σ W g x) = actO act σ W g (B.Incl σ W x)
  | .e, _, _, _ => rfl
  | .rel ρ, W, g, x => hA.incl ρ W g x
  | .var _, _, _, _ => rfl

theorem actO_map : ∀ (σ : Ty) {W V : C} (h : W ⟶ V) (g : G) (x : Outer B.inner σ W),
    Outer.map B.inner σ h (actO act σ W g x) = actO act σ V g (Outer.map B.inner σ h x)
  | .e, _, _, h, g, x => hA.map .e h g x
  | .rel _, _, _, h, g, A => actI_map h g A
  | .var i, _, _, h, g, x => hA.map (.var i) h g x

theorem actO_one : ∀ (σ : Ty) (W : C) (x : Outer B.inner σ W), actO act σ W 1 x = x
  | .e, W, x => hA.one .e W x
  | .rel _, _, A => actI_one hA A
  | .var i, W, x => hA.one (.var i) W x

theorem actO_mul : ∀ (σ : Ty) (W : C) (g k : G) (x : Outer B.inner σ W),
    actO act σ W (g * k) x = actO act σ W g (actO act σ W k x)
  | .e, W, g, k, x => hA.mul .e W g k x
  | .rel _, _, g, k, A => actI_mul hA g k A
  | .var i, W, g, k, x => hA.mul (.var i) W g k x

theorem actO_inv_act (σ : Ty) (W : C) (g : G) (x : Outer B.inner σ W) :
    actO act σ W g⁻¹ (actO act σ W g x) = x := by
  rw [← actO_mul hA, inv_mul_cancel, actO_one hA]

theorem actO_injective (σ : Ty) (W : C) (g : G) : Function.Injective (actO act σ W g) := by
  intro x y e
  rw [← actO_inv_act hA σ W g x, e, actO_inv_act hA]

/-- Application commutes with the action. -/
theorem apply_act {σ : Ty} {ρ : RTy} {W : C} (g : G) (F : Intension B.inner (.arr σ ρ) W)
    (x : Outer B.inner σ W) :
    actI act g (B.apply F x) = B.apply (actI act g F) (actO act σ W g x) := by
  ext ⟨V, a, i⟩
  simp only [mem_actI, Premodel.apply, Set.mem_ofPred_eq, actTup]
  constructor
  · rintro ⟨x', hx', hF⟩
    refine ⟨act σ V g x', ?_, ?_⟩
    · rw [actO_Incl hA, hx', actO_map hA]
    · show (⟨V, (act σ V g⁻¹ (act σ V g x'), actArgs act ρ V g⁻¹ a), i⟩ : Tuple B.inner (.arr σ ρ) W) ∈ F
      rw [act_inv_act hA]
      exact hF
  · rintro ⟨y, hy, hF⟩
    refine ⟨act σ V g⁻¹ y, ?_, hF⟩
    rw [actO_Incl hA, hy, actO_map hA, actO_inv_act hA]

/-! The readings of the logical constants are fixed by the action. -/

theorem actI_constRead (ρ : RTy) (W : C) (g : G) : actI act g (B.constRead ρ W) = B.constRead ρ W := by
  ext ⟨V, a, i⟩
  simp only [mem_actI, Premodel.constRead, Set.mem_ofPred_eq, actTup]
  show (B.incl .t V (act (.rel .t) V g⁻¹ a.1)).True B.inner ↔ (B.incl .t V a.1).True B.inner
  rw [hA.incl]
  rfl

theorem actI_negRead (ρ : RTy) (W : C) (g : G) : actI act g (B.negRead ρ W) = B.negRead ρ W := by
  ext ⟨V, a, i⟩
  simp only [mem_actI, Premodel.negRead, Set.mem_ofPred_eq, actTup]
  show (⟨V, actArgs act ρ V g⁻¹ a.2, 𝟙 V⟩ : Tuple B.inner ρ V) ∉ B.incl ρ V (act (.rel ρ) V g⁻¹ a.1) ↔ _
  rw [hA.incl, mem_actI, inv_inv]
  simp only [actTup, actArgs_act_inv hA]

theorem actI_andRead (ρ : RTy) (W : C) (g : G) : actI act g (B.andRead ρ W) = B.andRead ρ W := by
  ext ⟨V, a, i⟩
  simp only [mem_actI, Premodel.andRead, Set.mem_ofPred_eq, actTup]
  show (⟨V, actArgs act ρ V g⁻¹ a.2.2, 𝟙 V⟩ : Tuple B.inner ρ V) ∈ B.incl ρ V (act (.rel ρ) V g⁻¹ a.1) ∧
      (⟨V, actArgs act ρ V g⁻¹ a.2.2, 𝟙 V⟩ : Tuple B.inner ρ V) ∈ B.incl ρ V (act (.rel ρ) V g⁻¹ a.2.1) ↔ _
  rw [hA.incl, hA.incl, mem_actI, mem_actI, inv_inv]
  simp only [actTup, actArgs_act_inv hA]

theorem actI_orRead (ρ : RTy) (W : C) (g : G) : actI act g (B.orRead ρ W) = B.orRead ρ W := by
  ext ⟨V, a, i⟩
  simp only [mem_actI, Premodel.orRead, Set.mem_ofPred_eq, actTup]
  show (⟨V, actArgs act ρ V g⁻¹ a.2.2, 𝟙 V⟩ : Tuple B.inner ρ V) ∈ B.incl ρ V (act (.rel ρ) V g⁻¹ a.1) ∨
      (⟨V, actArgs act ρ V g⁻¹ a.2.2, 𝟙 V⟩ : Tuple B.inner ρ V) ∈ B.incl ρ V (act (.rel ρ) V g⁻¹ a.2.1) ↔ _
  rw [hA.incl, hA.incl, mem_actI, mem_actI, inv_inv]
  simp only [actTup, actArgs_act_inv hA]

theorem actI_allRead (σ : Ty) (W : C) (g : G) : actI act g (B.allRead σ W) = B.allRead σ W := by
  ext ⟨V, a, i⟩
  simp only [mem_actI, Premodel.allRead, Set.mem_ofPred_eq, actTup]
  show (∀ b : B.Dom V σ, (⟨V, (b, PUnit.unit), 𝟙 V⟩ : Tuple B.inner (.arr σ .t) V) ∈
      B.incl _ V (act (.rel (.arr σ .t)) V g⁻¹ a.1)) ↔ _
  simp only [hA.incl, mem_actI, inv_inv, actTup]
  constructor
  · intro H b
    have := H (act σ V g⁻¹ b)
    simpa [actArgs, act_act_inv hA] using this
  · intro H b
    simpa [actArgs] using H (act σ V g b)

theorem actI_exRead (σ : Ty) (W : C) (g : G) : actI act g (B.exRead σ W) = B.exRead σ W := by
  ext ⟨V, a, i⟩
  simp only [mem_actI, Premodel.exRead, Set.mem_ofPred_eq, actTup]
  show (∃ b : B.Dom V σ, (⟨V, (b, PUnit.unit), 𝟙 V⟩ : Tuple B.inner (.arr σ .t) V) ∈
      B.incl _ V (act (.rel (.arr σ .t)) V g⁻¹ a.1)) ↔ _
  simp only [hA.incl, mem_actI, inv_inv, actTup]
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨act σ V g b, by simpa [actArgs] using hb⟩
  · rintro ⟨b, hb⟩
    exact ⟨act σ V g⁻¹ b, by simpa [actArgs, act_act_inv hA] using hb⟩

theorem actI_eqRead (σ : Ty) (W : C) (g : G) : actI act g (B.eqRead σ W) = B.eqRead σ W := by
  ext ⟨V, a, i⟩
  simp only [mem_actI, Premodel.eqRead, Set.mem_ofPred_eq, actTup]
  show act σ V g⁻¹ a.1 = act σ V g⁻¹ a.2.1 ↔ a.1 = a.2.1
  constructor
  · intro e
    have := congrArg (act σ V g) e
    rwa [act_act_inv hA, act_act_inv hA] at this
  · intro e; rw [e]

theorem actI_coextRead (ρ : RTy) (W : C) (g : G) : actI act g (B.coextRead ρ W) = B.coextRead ρ W := by
  ext ⟨V, a, i⟩
  simp only [mem_actI, Premodel.coextRead, Set.mem_ofPred_eq, actTup]
  show (∀ b : Args B.inner ρ V, (⟨V, b, 𝟙 V⟩ : Tuple B.inner ρ V) ∈ B.incl ρ V (act (.rel ρ) V g⁻¹ a.1) ↔
      (⟨V, b, 𝟙 V⟩ : Tuple B.inner ρ V) ∈ B.incl ρ V (act (.rel ρ) V g⁻¹ a.2.1)) ↔ _
  simp only [hA.incl, mem_actI, inv_inv, actTup]
  constructor
  · intro H b
    have := H (actArgs act ρ V g⁻¹ b)
    simpa [actArgs_act_inv hA] using this
  · intro H b
    exact H _

theorem actI_inclRead (ρ : RTy) (W : C) (g : G) : actI act g (B.inclRead ρ W) = B.inclRead ρ W := by
  ext ⟨V, a, i⟩
  simp only [mem_actI, Premodel.inclRead, Set.mem_ofPred_eq, actTup]
  show (∀ b : Args B.inner ρ V, (⟨V, b, 𝟙 V⟩ : Tuple B.inner ρ V) ∈ B.incl ρ V (act (.rel ρ) V g⁻¹ a.1) →
      (⟨V, b, 𝟙 V⟩ : Tuple B.inner ρ V) ∈ B.incl ρ V (act (.rel ρ) V g⁻¹ a.2.1)) ↔ _
  simp only [hA.incl, mem_actI, inv_inv, actTup]
  constructor
  · intro H b
    have := H (actArgs act ρ V g⁻¹ b)
    simpa [actArgs_act_inv hA] using this
  · intro H b
    exact H _

theorem actI_boxRead (ρ : RTy) (W : C) (g : G) : actI act g (B.boxRead ρ W) = B.boxRead ρ W := by
  ext ⟨V, a, i⟩
  simp only [mem_actI, Premodel.boxRead, Set.mem_ofPred_eq, actTup]
  show (∀ (U : C) (j : V ⟶ U), (⟨U, Args.map B.inner ρ j (actArgs act ρ V g⁻¹ a.2), j⟩ : Tuple B.inner ρ V) ∈
      B.incl ρ V (act (.rel ρ) V g⁻¹ a.1)) ↔ _
  simp only [hA.incl, mem_actI, inv_inv, actTup, actArgs_map hA, actArgs_act_inv hA]

/-- **Equivariance**: an element `g` fixing the constants a term mentions moves its value as it
moves the assignment. -/
theorem sem_act : ∀ {Γ : Ctx} {σ : Ty} {W : C} (h : B.W₀ ⟶ W) (t : Term Sig Γ σ)
    (env : IEnv (B.Dom W) Γ) (g : G),
    (∀ c ∈ t.consts, act _ W g ((B.inner _).map h (B.I c)) = (B.inner _).map h (B.I c)) →
    actO act σ W g (B.sem h t env) = B.sem h t (env.map fun τ => act τ W g)
  | _, _, W, _, .var v, env, g, _ => by
    simp only [Premodel.sem, IEnv.get_map, actO_Incl hA]
  | _, _, W, h, .const c, _, g, hc => by
    simp only [Premodel.sem]
    rw [← actO_Incl hA, hc c (Set.mem_singleton c)]
  | _, _, W, h, .app f a, env, g, hc => by
    show actI act g (B.apply (B.sem h f env) (B.sem h a env)) = B.apply (B.sem h f _) (B.sem h a _)
    rw [apply_act hA, ← sem_act h f env g (fun c hc' => hc c (Term.consts_app_left f a hc')),
      ← sem_act h a env g (fun c hc' => hc c (Term.consts_app_right f a hc'))]
    rfl
  | _, _, W, h, .lam (σ := σ) (ρ := ρ) b, env, g, hc => by
    show actI act g (B.sem h (.lam b) env) = B.sem h (.lam b) _
    ext ⟨V, a, j⟩
    simp only [mem_actI, Premodel.sem, Set.mem_ofPred_eq, actTup]
    show (⟨V, actArgs act ρ V g⁻¹ a.2, 𝟙 V⟩ : Tuple B.inner ρ V) ∈
        B.sem (h ≫ j) b (.cons (act σ V g⁻¹ a.1) (B.push j env)) ↔
      (⟨V, a.2, 𝟙 V⟩ : Tuple B.inner ρ V) ∈
        B.sem (h ≫ j) b (.cons a.1 (B.push j (env.map fun τ => act τ W g)))
    have hb : ∀ c ∈ b.consts, act _ V g ((B.inner _).map (h ≫ j) (B.I c)) = (B.inner _).map (h ≫ j) (B.I c) := by
      intro c hc'
      rw [Functor.map_comp, types_comp_apply, ← hA.map, hc c (by rwa [Term.consts_lam])]
    have IH := sem_act (h ≫ j) b (.cons (act σ V g⁻¹ a.1) (B.push j env)) g hb
    have henv : (IEnv.cons (act σ V g⁻¹ a.1) (B.push j env)).map (fun τ => act τ V g) =
        .cons a.1 (B.push j (env.map fun τ => act τ W g)) := by
      simp only [IEnv.map, act_act_inv hA]
      congr 1
      apply IEnv.ext
      intro τ v
      simp only [Premodel.push, IEnv.get_map, hA.map]
    rw [henv] at IH
    rw [← IH]
    show _ ↔ (⟨V, a.2, 𝟙 V⟩ : Tuple B.inner ρ V) ∈ actI act g _
    rw [mem_actI]
    rfl
  | _, _, W, _, .and, _, g, _ => actI_andRead hA .t W g
  | _, _, W, _, .or, _, g, _ => actI_orRead hA .t W g
  | _, _, W, _, .not, _, g, _ => actI_negRead hA .t W g
  | _, _, W, _, .all σ, _, g, _ => actI_allRead hA σ W g
  | _, _, W, _, .ex σ, _, g, _ => actI_exRead hA σ W g
  | _, _, W, _, .eq σ, _, g, _ => actI_eqRead hA σ W g
  | _, _, W, _, .constR ρ, _, g, _ => actI_constRead hA ρ W g
  | _, _, W, _, .negR ρ, _, g, _ => actI_negRead hA ρ W g
  | _, _, W, _, .andR ρ, _, g, _ => actI_andRead hA ρ W g
  | _, _, W, _, .orR ρ, _, g, _ => actI_orRead hA ρ W g
  | _, _, W, _, .coextR ρ, _, g, _ => actI_coextRead hA ρ W g
  | _, _, W, _, .boxR ρ, _, g, _ => actI_boxRead hA ρ W g
  | _, _, W, _, .inclR ρ, _, g, _ => actI_inclRead hA ρ W g

end Equivariance

/-! ### Modelhood from support -/

section Model

variable {G : Type} [Group G] (Fl : SubgroupFilter G)

/-- Finitely many conditions, each met by some subgroup in the filter and by every smaller
subgroup, are met together by one subgroup in the filter. -/
theorem SubgroupFilter.exists_forall {ι : Type} {s : Set ι} (hs : s.Finite) (P : ι → Subgroup G → Prop)
    (hP : ∀ i ∈ s, ∃ H ∈ Fl.mem, P i H) (hmono : ∀ i H K, P i H → K ≤ H → P i K) :
    ∃ H ∈ Fl.mem, ∀ i ∈ s, P i H := by
  classical
  have key : ∀ t : Finset ι, (∀ i ∈ t, ∃ H ∈ Fl.mem, P i H) → ∃ H ∈ Fl.mem, ∀ i ∈ t, P i H := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact fun _ => ⟨⊤, Fl.top_mem, fun i hi => absurd hi (Finset.notMem_empty i)⟩
    | insert a t _ ih =>
      intro H
      obtain ⟨K, hK, hKt⟩ := ih fun i hi => H i (Finset.mem_insert_of_mem hi)
      obtain ⟨L, hL, hLa⟩ := H a (Finset.mem_insert_self a t)
      refine ⟨L ⊓ K, Fl.inf_mem hL hK, fun i hi => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact hmono _ _ _ hLa inf_le_left
      · exact hmono _ _ _ (hKt i hi) inf_le_right
  obtain ⟨H, hH, hHs⟩ := key hs.toFinset fun i hi => hP i (hs.mem_toFinset.1 hi)
  exact ⟨H, hH, fun i hi => hHs i (hs.mem_toFinset.2 hi)⟩

variable {C : Type} [SmallCategory C] {Sig : Signature} {B : Premodel Sig C}
variable {act : Act B G} (hA : IsGAction act)
include hA

/-- A term's value is fixed by a subgroup fixing its assignment's values and its constants. -/
theorem sem_fixed {Γ : Ctx} {σ : Ty} {W : C} (h : B.W₀ ⟶ W) (t : Term Sig Γ σ)
    (env : IEnv (B.Dom W) Γ) (H : Subgroup G)
    (henv : ∀ τ (v : Var Γ τ), ∀ g ∈ H, act τ W g (env.get v) = env.get v)
    (hc : ∀ c ∈ t.consts, ∀ g ∈ H, act _ W g ((B.inner _).map h (B.I c)) = (B.inner _).map h (B.I c)) :
    ∀ g ∈ H, actO act σ W g (B.sem h t env) = B.sem h t env := by
  intro g hg
  rw [sem_act hA h t env g (fun c h' => hc c h' g hg)]
  congr 1
  apply IEnv.ext
  intro τ v
  simp [henv τ v g hg]

omit hA in
/-- The values of an assignment are fixed by one subgroup in the filter, when every inner
element is fixed by one. -/
theorem env_fixed
    (hsupp : ∀ (σ : Ty) (W : C) (x : B.Dom W σ), ∃ H ∈ Fl.mem, ∀ g ∈ H, act σ W g x = x) :
    ∀ {Γ : Ctx} {W : C} (env : IEnv (B.Dom W) Γ),
      ∃ H ∈ Fl.mem, ∀ τ (v : Var Γ τ), ∀ g ∈ H, act τ W g (env.get v) = env.get v
  | _, _, .nil => ⟨⊤, Fl.top_mem, fun _ v => nomatch v⟩
  | _, _, .cons x env => by
    obtain ⟨K, hK, hKe⟩ := env_fixed hsupp env
    obtain ⟨L, hL, hLx⟩ := hsupp _ _ x
    refine ⟨L ⊓ K, Fl.inf_mem hL hK, fun τ v g hg => ?_⟩
    cases v with
    | zero => exact hLx g (Subgroup.mem_inf.1 hg).1
    | succ v => exact hKe _ v g (Subgroup.mem_inf.1 hg).2

/-- **Modelhood from support.** A premodel whose inner elements are each fixed by a subgroup in
the filter, and whose relational domains hold every intension so fixed, is a model. -/
theorem isModel_of_supported
    (hsupp : ∀ (σ : Ty) (W : C) (x : B.Dom W σ), ∃ H ∈ Fl.mem, ∀ g ∈ H, act σ W g x = x)
    (hinner : ∀ (ρ : RTy) (W : C) (A : Intension B.inner ρ W),
      (∃ H ∈ Fl.mem, ∀ g ∈ H, actI act g A = A) → A ∈ Set.range (B.incl ρ W)) :
    B.IsModel := fun {_ σ W} h t env => by
  obtain ⟨K, hK, hKe⟩ := env_fixed Fl hsupp env
  obtain ⟨L, hL, hLc⟩ := Fl.exists_forall (Term.consts_finite t)
    (fun c H => ∀ g ∈ H, act _ W g ((B.inner _).map h (B.I c)) = (B.inner _).map h (B.I c))
    (fun c _ => hsupp _ W _) (fun _ _ _ hP hle g hg => hP g (hle hg))
  have hfix := sem_fixed hA h t env (K ⊓ L)
    (fun τ v g hg => hKe τ v g (Subgroup.mem_inf.1 hg).1)
    (fun c hc g hg => hLc c hc g (Subgroup.mem_inf.1 hg).2)
  cases σ with
  | e => exact ⟨_, rfl⟩
  | rel ρ => exact hinner ρ W _ ⟨K ⊓ L, Fl.inf_mem hK hL, hfix⟩
  | var _ => exact ⟨_, rfl⟩

end Model

/-! ### The construction -/

section Construction

variable {C : Type} [SmallCategory C] {G : Type} [Group G]

variable (C G) in
/-- An action of the category together with a natural action of `G` on it. -/
structure GFun where
  F : C ⥤ Type
  act : ∀ W : C, G → F.obj W → F.obj W
  one : ∀ (W : C) (x : F.obj W), act W 1 x = x
  mul : ∀ (W : C) (g k : G) (x : F.obj W), act W (g * k) x = act W g (act W k x)
  map : ∀ {W V : C} (h : W ⟶ V) (g : G) (x : F.obj W), F.map h (act W g x) = act V g (F.map h x)

/-- The point, fixed by `G`. -/
abbrev gPoint : GFun C G where
  F := pointAction
  act _ _ x := x
  one _ _ := rfl
  mul _ _ _ _ := rfl
  map _ _ _ := rfl

/-- The product, acted on componentwise. -/
abbrev gProd (A B : GFun C G) : GFun C G where
  F := prodAction A.F B.F
  act W g x := (A.act W g x.1, B.act W g x.2)
  one W x := by simp [A.one, B.one]
  mul W g k x := by simp [A.mul, B.mul]
  map h g x := by
    show (A.F.map h (A.act _ g x.1), B.F.map h (B.act _ g x.2)) = (A.act _ g (A.F.map h x.1), B.act _ g (B.F.map h x.2))
    rw [A.map, B.map]

/-- The action on raw intensions over the arguments `A`, as a preimage. -/
def rawAct (A : GFun C G) {W : C} (g : G) (S : Set (Σ V : C, A.F.obj V × (W ⟶ V))) :
    Set (Σ V : C, A.F.obj V × (W ⟶ V)) :=
  {p | (⟨p.1, A.act p.1 g⁻¹ p.2.1, p.2.2⟩ : Σ V : C, A.F.obj V × (W ⟶ V)) ∈ S}

theorem rawAct_one (A : GFun C G) {W : C} (S : Set (Σ V : C, A.F.obj V × (W ⟶ V))) : rawAct A 1 S = S := by
  ext ⟨V, a, i⟩; simp [rawAct, A.one]

theorem rawAct_mul (A : GFun C G) {W : C} (g k : G) (S : Set (Σ V : C, A.F.obj V × (W ⟶ V))) :
    rawAct A (g * k) S = rawAct A g (rawAct A k S) := by
  ext ⟨V, a, i⟩; simp [rawAct, A.mul]

theorem rawAct_map (A : GFun C G) {W V : C} (h : W ⟶ V) (g : G) (S : Set (Σ U : C, A.F.obj U × (W ⟶ U))) :
    (intensionAction A.F).map h (rawAct A g S) = rawAct A g ((intensionAction A.F).map h S) := by
  ext ⟨U, a, i⟩; rfl

variable (Fl : SubgroupFilter G)

/-- A raw intension is supported: fixed by every element of some subgroup in the filter. -/
def Supp (A : GFun C G) {W : C} (S : Set (Σ V : C, A.F.obj V × (W ⟶ V))) : Prop :=
  ∃ H ∈ Fl.mem, ∀ g ∈ H, rawAct A g S = S

theorem Supp.map {A : GFun C G} {W V : C} (h : W ⟶ V) {S : Set (Σ U : C, A.F.obj U × (W ⟶ U))}
    (hS : Supp Fl A S) : Supp Fl A ((intensionAction A.F).map h S) := by
  obtain ⟨H, hH, hS⟩ := hS
  exact ⟨H, hH, fun g hg => by rw [← rawAct_map, hS g hg]⟩

theorem Supp.act {A : GFun C G} {W : C} (g : G) {S : Set (Σ U : C, A.F.obj U × (W ⟶ U))}
    (hS : Supp Fl A S) : Supp Fl A (rawAct A g S) := by
  obtain ⟨H, hH, hS⟩ := hS
  refine ⟨_, Fl.conj g hH, fun k hk => ?_⟩
  obtain ⟨l, hl, rfl⟩ := Subgroup.mem_map.1 hk
  show rawAct A (g * l * g⁻¹) (rawAct A g S) = rawAct A g S
  rw [← rawAct_mul, show g * l * g⁻¹ * g = g * l by rw [inv_mul_cancel_right], rawAct_mul, hS l hl]

/-- The supported intensions over the arguments `A`. -/
abbrev supAction (A : GFun C G) : C ⥤ Type where
  obj W := {S : Set (Σ V : C, A.F.obj V × (W ⟶ V)) // Supp Fl A S}
  map {W V} h := TypeCat.ofHom fun S => ⟨(intensionAction A.F).map h S.1, S.2.map Fl h⟩
  map_id W := by
    ext ⟨S, hS⟩ : 3
    simp
  map_comp h i := by
    ext ⟨S, hS⟩ : 3
    simp

/-- The supported intensions, with the action of `G`. -/
abbrev gSup (A : GFun C G) : GFun C G where
  F := supAction Fl A
  act _ g S := ⟨rawAct A g S.1, S.2.act Fl g⟩
  one _ S := Subtype.ext (rawAct_one A S.1)
  mul _ g k S := Subtype.ext (rawAct_mul A g k S.1)
  map h g S := Subtype.ext (rawAct_map A h g S.1)

variable (De : GFun C G)

/-- The supported inner action at a type, with its action of `G`: `De` at `e` and at the type
variables; at a relational type, the supported intensions over its arguments. -/
noncomputable abbrev ExtT (σ : Ty) : GFun C G :=
  @Ty.rec (fun _ => GFun C G) (fun _ => GFun C G) De (fun _ ih => gSup Fl ih) (fun _ => De)
    gPoint (fun _ _ ihσ ihρ => gProd ihσ ihρ) σ

/-- The arguments of a relational type, with the action of `G`. -/
noncomputable abbrev ExtArgs (ρ : RTy) : GFun C G :=
  @RTy.rec (fun _ => GFun C G) (fun _ => GFun C G) De (fun _ ih => gSup Fl ih) (fun _ => De)
    gPoint (fun _ _ ihσ ihρ => gProd ihσ ihρ) ρ

example (ρ : RTy) : ExtT Fl De (.rel ρ) = gSup Fl (ExtArgs Fl De ρ) := rfl
example (σ : Ty) (ρ : RTy) : ExtArgs Fl De (.arr σ ρ) = gProd (ExtT Fl De σ) (ExtArgs Fl De ρ) := rfl

/-- The inner actions. -/
noncomputable abbrev extInner (σ : Ty) : C ⥤ Type := (ExtT Fl De σ).F

/-- The two spellings of the arguments, related. -/
def extArgs : ∀ (ρ : RTy) (V : C), Args (extInner Fl De) ρ V → (ExtArgs Fl De ρ).F.obj V
  | .t, _, _ => PUnit.unit
  | .arr _ ρ, V, a => (a.1, extArgs ρ V a.2)

/-- Its inverse. -/
def extArgs' : ∀ (ρ : RTy) (V : C), (ExtArgs Fl De ρ).F.obj V → Args (extInner Fl De) ρ V
  | .t, _, _ => PUnit.unit
  | .arr _ ρ, V, a => (a.1, extArgs' ρ V a.2)

theorem extArgs_extArgs' : ∀ (ρ : RTy) (V : C) (a : (ExtArgs Fl De ρ).F.obj V),
    extArgs Fl De ρ V (extArgs' Fl De ρ V a) = a
  | .t, _, _ => rfl
  | .arr _ ρ, V, a => by
    show (a.1, extArgs Fl De ρ V (extArgs' Fl De ρ V a.2)) = a
    exact Prod.ext rfl (extArgs_extArgs' ρ V a.2)

theorem extArgs'_extArgs : ∀ (ρ : RTy) (V : C) (a : Args (extInner Fl De) ρ V),
    extArgs' Fl De ρ V (extArgs Fl De ρ V a) = a
  | .t, _, _ => rfl
  | .arr _ ρ, V, a => by
    show (a.1, extArgs' Fl De ρ V (extArgs Fl De ρ V a.2)) = a
    exact Prod.ext rfl (extArgs'_extArgs ρ V a.2)

/-- The inclusion of the supported domain into the intensions. -/
def extIncl (ρ : RTy) (W : C) (S : (extInner Fl De (.rel ρ)).obj W) : Intension (extInner Fl De) ρ W :=
  {p | (⟨p.1, extArgs Fl De ρ p.1 p.2.1, p.2.2⟩ : Σ V : C, (ExtArgs Fl De ρ).F.obj V × (W ⟶ V)) ∈ S.1}

theorem extIncl_map (ρ : RTy) {W V : C} (h : W ⟶ V) (S : (extInner Fl De (.rel ρ)).obj W) :
    extIncl Fl De ρ V ((extInner Fl De (.rel ρ)).map h S) = Intension.map (extInner Fl De) h (extIncl Fl De ρ W S) := by
  ext ⟨U, a, i⟩
  rfl

theorem extIncl_injective (ρ : RTy) (W : C) : Function.Injective (extIncl Fl De ρ W) := by
  intro S T e
  apply Subtype.ext
  ext ⟨V, a, i⟩
  have := congrArg (fun A => (⟨V, extArgs' Fl De ρ V a, i⟩ : Tuple (extInner Fl De) ρ W) ∈ A) e
  simpa [extIncl, extArgs_extArgs'] using this

/-- The supported premodel: on the category `C` with base `W₀`, individuals `De` (nonempty at
every object) acted on by `G` naturally, its relational domains the intensions supported by a
subgroup in the filter `Fl`, and the given constants. -/
noncomputable def extSup {Sig : Signature} (W₀ : C) (nonempty_e : ∀ W : C, Nonempty (De.F.obj W))
    (I : ∀ c : Sig.Const, (extInner Fl De (Sig.typeOf c)).obj W₀) : Premodel Sig C where
  W₀ := W₀
  inner := extInner Fl De
  nonempty_e := nonempty_e
  incl := extIncl Fl De
  incl_map := extIncl_map Fl De
  incl_injective := extIncl_injective Fl De
  I := I

variable {Sig : Signature} (W₀ : C) (nonempty_e : ∀ W : C, Nonempty (De.F.obj W))
  (I : ∀ c : Sig.Const, (extInner Fl De (Sig.typeOf c)).obj W₀)

/-- The action of `G` on the supported premodel's inner domains. -/
noncomputable def extAct : Act (extSup Fl De W₀ nonempty_e I) G := fun σ W g x => (ExtT Fl De σ).act W g x

theorem extArgs_act : ∀ (ρ : RTy) (V : C) (g : G) (a : Args (extInner Fl De) ρ V),
    extArgs Fl De ρ V (actArgs (B := extSup Fl De W₀ nonempty_e I) (extAct Fl De W₀ nonempty_e I) ρ V g a) =
      (ExtArgs Fl De ρ).act V g (extArgs Fl De ρ V a)
  | .t, _, _, _ => rfl
  | .arr σ ρ, V, g, a => by
    show ((ExtT Fl De σ).act V g a.1, extArgs Fl De ρ V (actArgs (B := extSup Fl De W₀ nonempty_e I) _ ρ V g a.2)) =
      ((ExtT Fl De σ).act V g a.1, (ExtArgs Fl De ρ).act V g (extArgs Fl De ρ V a.2))
    rw [extArgs_act ρ]

theorem extSup_isGAction : IsGAction (extAct Fl De W₀ nonempty_e I) where
  one σ W x := (ExtT Fl De σ).one W x
  mul σ W g k x := (ExtT Fl De σ).mul W g k x
  map σ _ _ h g x := (ExtT Fl De σ).map h g x
  incl ρ W g x := by
    ext ⟨V, a, i⟩
    show (⟨V, (ExtArgs Fl De ρ).act V g⁻¹ (extArgs Fl De ρ V a), i⟩ : Σ U : C, (ExtArgs Fl De ρ).F.obj U × (W ⟶ U)) ∈ x.1 ↔
      (⟨V, extArgs Fl De ρ V (actArgs (B := extSup Fl De W₀ nonempty_e I) _ ρ V g⁻¹ a), i⟩ :
        Σ U : C, (ExtArgs Fl De ρ).F.obj U × (W ⟶ U)) ∈ x.1
    exact Iff.of_eq (congrArg (fun b => (⟨V, b, i⟩ : Σ U : C, (ExtArgs Fl De ρ).F.obj U × (W ⟶ U)) ∈ x.1)
      (extArgs_act Fl De W₀ nonempty_e I ρ V g⁻¹ a).symm)

/-- Every inner element of the supported premodel is supported, given that every individual is. -/
theorem extSup_supp (hDe : ∀ (W : C) (x : De.F.obj W), ∃ H ∈ Fl.mem, ∀ g ∈ H, De.act W g x = x) :
    ∀ (σ : Ty) (W : C) (x : (extSup Fl De W₀ nonempty_e I).Dom W σ),
      ∃ H ∈ Fl.mem, ∀ g ∈ H, extAct Fl De W₀ nonempty_e I σ W g x = x
  | .e, W, x => hDe W x
  | .var _, W, x => hDe W x
  | .rel ρ, W, x => by
    obtain ⟨H, hH, hx⟩ := x.2
    exact ⟨H, hH, fun g hg => Subtype.ext (hx g hg)⟩

/-- Every supported intension is inner. -/
theorem extSup_inner (ρ : RTy) (W : C) (A : Intension (extSup Fl De W₀ nonempty_e I).inner ρ W)
    (hA : ∃ H ∈ Fl.mem, ∀ g ∈ H, actI (extAct Fl De W₀ nonempty_e I) g A = A) :
    A ∈ Set.range ((extSup Fl De W₀ nonempty_e I).incl ρ W) := by
  obtain ⟨H, hH, hfix⟩ := hA
  let S : Set (Σ V : C, (ExtArgs Fl De ρ).F.obj V × (W ⟶ V)) :=
    {q | (⟨q.1, extArgs' Fl De ρ q.1 q.2.1, q.2.2⟩ : Tuple (extInner Fl De) ρ W) ∈ A}
  have hS : Supp Fl (ExtArgs Fl De ρ) S := by
    refine ⟨H, hH, fun g hg => ?_⟩
    ext ⟨V, a, i⟩
    show (⟨V, extArgs' Fl De ρ V ((ExtArgs Fl De ρ).act V g⁻¹ a), i⟩ : Tuple (extInner Fl De) ρ W) ∈ A ↔
      (⟨V, extArgs' Fl De ρ V a, i⟩ : Tuple (extInner Fl De) ρ W) ∈ A
    conv_rhs => rw [← hfix g hg]
    show _ ↔ (⟨V, actArgs (B := extSup Fl De W₀ nonempty_e I) _ ρ V g⁻¹ (extArgs' Fl De ρ V a), i⟩ :
      Tuple (extInner Fl De) ρ W) ∈ A
    have e : extArgs' Fl De ρ V ((ExtArgs Fl De ρ).act V g⁻¹ a) =
        actArgs (B := extSup Fl De W₀ nonempty_e I) (extAct Fl De W₀ nonempty_e I) ρ V g⁻¹ (extArgs' Fl De ρ V a) := by
      apply (show Function.Injective (extArgs Fl De ρ V) from
        fun x y e => by rw [← extArgs'_extArgs Fl De ρ V x, e, extArgs'_extArgs])
      rw [extArgs_act, extArgs_extArgs', extArgs_extArgs']
    rw [e]
  refine ⟨⟨S, hS⟩, ?_⟩
  ext ⟨V, a, i⟩
  exact Iff.of_eq (congrArg (fun b => (⟨V, b, i⟩ : Tuple (extInner Fl De) ρ W) ∈ A)
    (extArgs'_extArgs Fl De ρ V a))

/-- **The supported premodel is a model**, when every individual is supported. -/
theorem extSup_isModel (hDe : ∀ (W : C) (x : De.F.obj W), ∃ H ∈ Fl.mem, ∀ g ∈ H, De.act W g x = x) :
    (extSup Fl De W₀ nonempty_e I).IsModel :=
  isModel_of_supported Fl (extSup_isGAction Fl De W₀ nonempty_e I)
    (extSup_supp Fl De W₀ nonempty_e I hDe) (extSup_inner Fl De W₀ nonempty_e I)

end Construction

end Classicism.Meta.Intensional.R4Ext
