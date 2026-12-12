import Classicism.Models.L6Conditions
import Classicism.Results.SentenceSchemas.PotentialInfinity
import Classicism.Coalesced.TransferChoice

/-!
# Semantic facts behind the topic arguments of L6

Helpers for `MapL6Arguments.lean` (12 December 2026, branch `cloud/l6-topic-arguments`); none
is in `Classicism.Map.Arguments`.

- `potInf_two`: Potential Infinity at `σ` gives the possibility of two distinct entities of type
  `σ`, a theorem of `C` (`#classicism_derive`), so it fails in every model where each world has
  at most one (`not_holds_potentialInfinityE`).
- `holds_tc_at`: Transversal Choice at an arrow into an object where the model is extensionally
  full, the proof of `holds_tc` with the fullness asked only there.
-/

namespace Classicism

/-- **Potential Infinity gives possibly two entities**: the number `Suc (Suc 𝟎)` possibly holds of
some property, which then has two distinct instances. -/
theorem potInf_two {σ : Type} [Ty σ] : PotInf σ → ◇ (∃ x y : σ, x ≠ y) :=
  fun hP => dia_mono _ _
    (nec% (fun (h : ∃ X : σ → Prop, SucCard (SucCard (ZeroCard σ)) X) =>
      h.elim fun _ hX => hX.elim fun y hy => hy.2.elim fun z hz => ⟨z, y, hz.1.2⟩))
    (hP _ (finiteCardinality_suc _ (finiteCardinality_suc _ finiteCardinality_zero)))

#classicism_derive Classicism.potInf_two

end Classicism

namespace Classicism.Meta.Intensional

open CategoryTheory

namespace Premodel

section PotInf

variable {C : Type} [SmallCategory C] {B : Premodel Signature.pure C} (M : B.IsModel)
include M

/-- **Potential Infinity at `e` fails where every world after the evaluation point has at most
one individual**: it gives possibly two distinct individuals (`potInf_two`, sound). -/
theorem not_holds_potentialInfinityE
    (h1 : ∀ {V : C} (_ : B.W₀ ⟶ V), Subsingleton (B.Dom V .e)) :
    ¬ B.HoldsSentence P.PotentialInfinityE.quoted := by
  intro H
  have hT := B.theoremMinus_holds M (potInf_two.derivable .e)
  have hD := (B.holds_imp M _ _ _ _).1 hT H
  rw [B.holds_dia M] at hD
  obtain ⟨V, k, hk⟩ := hD
  have := h1 (𝟙 _ ≫ k)
  simp only [B.holds_exists M, B.holds_neg M, B.holds_eq M] at hk
  obtain ⟨x, y, hxy⟩ := hk
  exact hxy (by show B.Incl _ _ x = B.Incl _ _ y; rw [Subsingleton.elim x y])

omit M in
/-- Transversal Choice at `σ`, at an arrow into an object where the model is extensionally full:
the proof of `holds_tc`, with fullness asked at that object only. -/
theorem holds_tc_at (M : B.IsModel) {W : C}
    (hE : ∀ (ρ : RTy) (E : Set (Args B.inner ρ W)), ∃ x : B.Dom W (.rel ρ), (B.incl ρ W x).ext' B.inner = E)
    (h : B.W₀ ⟶ W) (σ : Ty) : B.Holds h (P.TransversalChoice.quoted σ) .nil := by
  simp only [P.TransversalChoice.quoted, B.holds_forall M, B.holds_imp M, B.holds_exists M,
    B.holds_conj M, holds_app_var2, holds_app_var1, holds_eq_var M, IEnv.get]
  rintro R ⟨hrefl, hsymm, htrans⟩
  let r : Setoid (B.Dom W σ) :=
    ⟨fun x y => (x, (y, PUnit.unit)) ∈ (B.incl _ W R).ext' B.inner, ⟨hrefl, hsymm _ _, htrans _ _ _⟩⟩
  obtain ⟨F, hF⟩ := hE (.arr σ .t) {a | a.1 = (Quotient.mk r a.1).out}
  refine ⟨F, fun x => ⟨(Quotient.mk r x).out, ?_, ?_, fun z ⟨hxz, hz⟩ => ?_⟩⟩
  · exact hsymm _ _ (Quotient.mk_out (s := r) x)
  · rw [hF]
    show _ = (Quotient.mk r (Quotient.mk r x).out).out
    rw [Quotient.out_eq]
  · rw [hF] at hz
    have hz : z = (Quotient.mk r z).out := hz
    rw [hz, Quotient.sound (s := r) (hsymm _ _ hxz)]

end PotInf

/-! ### Intensional Choice from a well-ordering depending on the codomain -/

section IC

variable {C : Type} [SmallCategory C] (T : Premodel Signature.pure C)

omit [SmallCategory C] in
/-- The `W`-least instance: `λx. Fx ∧ ∀y. Fy → ¬ W y x`, with `W` and `F` free. -/
def leastT (σ : Ty) : Term Signature.pure [.rel (.arr σ (.arr σ .t)), .rel (.arr σ .t)] (.rel (.arr σ .t)) :=
  .lam (Term.conj (Term.app (Term.var Var.zero.succ.succ) (Term.var .zero))
    (Term.forall' (Term.imp (Term.app (Term.var Var.zero.succ.succ.succ) (Term.var .zero))
      (Term.neg (Term.app (Term.app (Term.var Var.zero.succ.succ) (Term.var .zero))
        (Term.var Var.zero.succ))))))

theorem mem_ext_map2 {σ τ : Ty} {V : C} (k : T.W₀ ⟶ V)
    (R : T.Dom T.W₀ (.rel (.arr σ (.arr τ .t)))) (x : T.Dom V σ) (y : T.Dom V τ) :
    (x, (y, PUnit.unit)) ∈ Intension.ext' (ρ := .arr σ (.arr τ .t)) T.inner
        (T.incl (.arr σ (.arr τ .t)) V (((T.inner (.rel (.arr σ (.arr τ .t)))).map k) R)) ↔
      (⟨V, (x, (y, PUnit.unit)), k⟩ : Tuple T.inner (.arr σ (.arr τ .t)) T.W₀) ∈ T.incl _ T.W₀ R := by
  show (⟨V, (x, (y, PUnit.unit)), 𝟙 V⟩ : Tuple T.inner (.arr σ (.arr τ .t)) V) ∈ T.incl _ V _ ↔ _
  rw [T.incl_map, Intension.mem_map, Category.comp_id]

variable {T} (M : T.IsModel)
include M

/-- The value of `leastT` at the base: at `⟨U, x, k⟩`, `x` is an instance of `F` at `k` that no
instance of `F` at `k` precedes under `W` at `k`. -/
theorem mem_leastT {σ : Ty} (Wo : T.Dom T.W₀ (.rel (.arr σ (.arr σ .t))))
    (F : T.Dom T.W₀ (.rel (.arr σ .t))) {U : C} (x : T.Dom U σ) (k : T.W₀ ⟶ U) :
    (⟨U, (x, PUnit.unit), k⟩ : Tuple T.inner (.arr σ .t) T.W₀) ∈
        T.sem (𝟙 T.W₀) (leastT σ) (.cons Wo (.cons F .nil)) ↔
      (⟨U, (x, PUnit.unit), k⟩ : Tuple T.inner (.arr σ .t) T.W₀) ∈ T.incl _ T.W₀ F ∧
      ∀ y : T.Dom U σ, (⟨U, (y, PUnit.unit), k⟩ : Tuple T.inner (.arr σ .t) T.W₀) ∈ T.incl _ T.W₀ F →
        (⟨U, (y, (x, PUnit.unit)), k⟩ : Tuple T.inner (.arr σ (.arr σ .t)) T.W₀) ∉ T.incl _ T.W₀ Wo := by
  rw [leastT, mem_sem_lam]
  show T.Holds _ _ _ ↔ _
  simp only [T.holds_conj M, T.holds_forall M, T.holds_imp M, T.holds_neg M, holds_app_var1,
    holds_app_var2, IEnv.get, Premodel.push_cons, T.mem_ext_map, Category.id_comp]
  exact and_congr Iff.rfl (forall_congr' fun y => imp_congr Iff.rfl (not_congr (T.mem_ext_map2 k Wo y x)))

/-- **Intensional Choice at the base, given a relation whose extension at every arrow is a
well-ordering of the codomain's domain**: the least instance of `F` is definable from `F` and the
relation, so in the domain, entails `F`, and is uniquely instantiated wherever `F` is instantiated. -/
theorem holds_ic_of_wo (σ : Ty) (Wo : T.Dom T.W₀ (.rel (.arr σ (.arr σ .t))))
    (hWo : ∀ {U : C} (k : T.W₀ ⟶ U) (x y : T.Dom U σ),
      (⟨U, (y, (x, PUnit.unit)), k⟩ : Tuple T.inner (.arr σ (.arr σ .t)) T.W₀) ∈ T.incl _ T.W₀ Wo ↔
        WellOrderingRel y x) :
    T.HoldsSentence (P.IntensionalChoice.quoted σ) := by
  rw [T.holds_ic_iff M]
  intro F hF
  obtain ⟨G, hG⟩ := M (𝟙 T.W₀) (leastT σ) (.cons Wo (.cons F .nil))
  have hG' : ∀ {U : C} (x : T.Dom U σ) (k : T.W₀ ⟶ U),
      (⟨U, (x, PUnit.unit), k⟩ : Tuple T.inner (.arr σ .t) T.W₀) ∈ T.incl _ T.W₀ G ↔
        (⟨U, (x, PUnit.unit), k⟩ : Tuple T.inner (.arr σ .t) T.W₀) ∈ T.incl _ T.W₀ F ∧
        ∀ y : T.Dom U σ, (⟨U, (y, PUnit.unit), k⟩ : Tuple T.inner (.arr σ .t) T.W₀) ∈ T.incl _ T.W₀ F →
          ¬ WellOrderingRel y x := fun {U} x k => by
    have e : T.incl _ T.W₀ G = T.sem (𝟙 T.W₀) (leastT σ) (.cons Wo (.cons F .nil)) := hG
    rw [e, mem_leastT M]
    simp only [hWo]
  refine ⟨G, ?_, fun {V} k => ?_⟩
  · rintro ⟨U, ⟨x, ⟨⟩⟩, k⟩ hx
    exact ((hG' x k).1 hx).1
  · let S : Set (T.Dom V σ) := {y | (⟨V, (y, PUnit.unit), k⟩ : Tuple T.inner (.arr σ .t) T.W₀) ∈ T.incl _ T.W₀ F}
    have hS : S.Nonempty := hF k
    have wf := (WellOrderingRel.isWellOrder (α := T.Dom V σ)).wf
    let x := wf.min S hS
    have hxm : ∀ y ∈ S, ¬ WellOrderingRel y x := fun y hy => wf.not_lt_min S hy
    refine ⟨x, (hG' x k).2 ⟨wf.min_mem S hS, hxm⟩, fun y hy => ?_⟩
    obtain ⟨hyS, hym⟩ := (hG' y k).1 hy
    rcases trichotomous_of WellOrderingRel x y with h | h | h
    · exact absurd h (hym x (wf.min_mem S hS))
    · exact h.symm
    · exact absurd h (hxm y hyS)

end IC


/-! ### B relative to `Σ` from Pure B, under definitions of the constants -/

/-- **Pure B gives B relative to `Σ`** where each constant of closed type has a definition in the
paper's language: a sentence of `Σ` holds iff the pure sentence with the definitions substituted
does, at every arrow, so its instance of B is that sentence's instance of Pure B. -/
theorem holdsAx_b_of_definitions {C : Type} [SmallCategory C] {B : Premodel Signature.pure C}
    {Sig : Signature} {I : ∀ c : Sig.Const, B.Dom B.W₀ (Sig.typeOf c)}
    {f : ∀ c : Sig.Const, Term Signature.pure [] (Sig.typeOf c)} (hD : B.Definitions I f)
    (hf : ∀ c, (Sig.typeOf c).Closed → (f c).closedTypes = true)
    (hB : B.HoldsAx (AxiomSet.signatureB Signature.pure)) :
    (B.interp Sig I).HoldsAx (AxiomSet.signatureB Sig) := by
  rintro _ ⟨hc, p, rfl⟩
  rw [holdsSentence_substConsts hD]
  exact hB _ ⟨Term.closedTypes_substConsts f hf _ hc, _, rfl⟩


/-! ### Rigid Power where the rigid relations are the disjunctions of haecceities -/

section RigidPower

open GenRigid

variable {C : Type} [SmallCategory C] {B : Premodel Signature.pure C}

theorem mem_hInt {ρ : RTy} {W : C} (E : Set (Args B.inner ρ W)) {U : C} (a : Args B.inner ρ U)
    (k : W ⟶ U) : (⟨U, a, k⟩ : Tuple B.inner ρ W) ∈ hInt (A := B) E ↔ ∃ e ∈ E, a = Args.map B.inner ρ k e :=
  Iff.rfl

theorem mem_hInt_id {ρ : RTy} {W : C} (E : Set (Args B.inner ρ W)) (a : Args B.inner ρ W) :
    (⟨W, a, 𝟙 W⟩ : Tuple B.inner ρ W) ∈ hInt (A := B) E ↔ a ∈ E := by
  rw [mem_hInt]
  constructor
  · rintro ⟨e, he, rfl⟩; rwa [Args.map_id]
  · intro ha; exact ⟨a, ha, (Args.map_id _ ρ W a).symm⟩

/-- Transporting `k ↦ k · E` along `l` gives `k ↦ k · (l · E)`. -/
theorem map_hInt {ρ : RTy} {W V : C} (E : Set (Args B.inner ρ W)) (l : W ⟶ V) :
    Intension.map B.inner l (hInt (A := B) E) = hInt (A := B) (Args.map B.inner ρ l '' E) := by
  ext ⟨U, a, m⟩
  simp only [Intension.mem_map, mem_hInt, Set.mem_image]
  constructor
  · rintro ⟨e, he, rfl⟩
    exact ⟨_, ⟨e, he, rfl⟩, Args.map_comp _ ρ l m e⟩
  · rintro ⟨_, ⟨e, he, rfl⟩, rfl⟩
    exact ⟨e, he, (Args.map_comp _ ρ l m e).symm⟩

theorem weakData_of_hInt {ρ : RTy} {V : C} (Y : B.Dom V (.rel ρ)) (E : Set (Args B.inner ρ V))
    (hY : B.incl ρ V Y = hInt (A := B) E) : WeakData B Y := by
  refine ⟨fun a ha U l => ?_, fun Z hZ => ?_⟩
  · unfold prof at ha ⊢
    rw [hY, mem_hInt_id] at ha
    rw [hY]; exact (mem_hInt _ _ _).2 ⟨a, ha, rfl⟩
  · rintro ⟨U, a, l⟩ hp
    rw [hY, mem_hInt] at hp
    obtain ⟨e, he, rfl⟩ := hp
    exact hZ e (by unfold prof; rw [hY, mem_hInt_id]; exact he) l

/-- **`k ↦ k · E` in the domain is rigid**: so is its transport along every arrow, again of that
form (`map_hInt`). -/
theorem rigidData_of_hInt {ρ : RTy} {V : C} (Y : B.Dom V (.rel ρ)) (E : Set (Args B.inner ρ V))
    (hY : B.incl ρ V Y = hInt (A := B) E) : RigidData B Y := fun {U} l =>
  weakData_of_hInt _ _ (by rw [B.incl_map, hY, map_hInt])

/-- Where every `k ↦ k · E` is in the domain at an object, every rigid relation there is one of
them: persistence gives `k · E ⊆ Y_k` for `E` its extension, and inextensibility, tested against
`k ↦ k · E` itself, the converse. -/
theorem eq_hInt_of_rigid {ρ : RTy} {V : C}
    (hmem : ∀ E : Set (Args B.inner ρ V), hInt (A := B) E ∈ Set.range (B.incl ρ V))
    (Y : B.Dom V (.rel ρ)) (hR : WeakData B Y) :
    B.incl ρ V Y = hInt (A := B) {a | prof B Y (𝟙 V) a} := by
  obtain ⟨Z, hZ⟩ := hmem {a | prof B Y (𝟙 V) a}
  apply Set.Subset.antisymm
  · rw [← hZ]
    refine hR.2 Z fun a ha U l => ?_
    unfold prof; rw [hZ]; exact (mem_hInt _ _ _).2 ⟨a, ha, rfl⟩
  · rintro ⟨U, a, l⟩ hp
    rw [mem_hInt] at hp
    obtain ⟨e, he, rfl⟩ := hp
    exact hR.1 e he l

variable (M : B.IsModel)
include M

/-- **Rigid Power at an arrow into `W`**, where at `W` and every object after it the rigid relations
are the disjunctions of haecceities: the power property of a rigid `F` holds at `k` of the rigid
`X ≤ k · F`, persistently (transport preserves inclusion), and inextensibly (a rigid `X' ≤ (j ≫ l) · F`
at `l` after `j` is the transport along `l` of the rigid `X ≤ j · F` whose members are those of `j · F`
that `l` carries into `X'`). -/
theorem holds_rigidPower_of_hInt {W : C} (h : B.W₀ ⟶ W) (ρ : RTy)
    (hC : ∀ {V : C} (_ : W ⟶ V),
      (∀ E : Set (Args B.inner ρ V), hInt (A := B) E ∈ Set.range (B.incl ρ V)) ∧
      ∀ Y : B.Dom V (.rel ρ), RigidData B Y → ∃ E, B.incl ρ V Y = hInt (A := B) E) :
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
    -- the transported `F` at `V` is `k ↦ k · S`; `X'` at `U` is `k ↦ k · T'`
    obtain ⟨S, hS⟩ := (hC j).2 _ (rigid_map M hF j)
    obtain ⟨T', hT'⟩ := (hC (j ≫ l)).2 X' hX'R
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
    obtain ⟨X, hX⟩ := (hC j).1 T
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

omit M in
/-- **A full model meets `rigid-haecceity-disjunctions`**: every `k ↦ k · E` is in the domain, so
every rigid relation is one of them (`eq_hInt_of_rigid`). -/
theorem Full.rigidHaecceityDisjunctions {Sig : Signature} {A : Premodel Sig C} (hF : A.Full) :
    A.RigidHaecceityDisjunctions := fun {W} _ ρ =>
  ⟨fun E => hF ρ W _, fun Y hY => ⟨_, eq_hInt_of_rigid (B := A.reduct) (fun E => hF ρ W _) Y (by
    have e : (A.inner (.rel ρ)).map (𝟙 W) Y = Y := FunctorToTypes.map_id_apply (A.inner (.rel ρ)) Y
    have := hY (𝟙 W)
    exact e ▸ this)⟩⟩

end RigidPower


/-! ### From the finite-extension properties to the property of finite cardinalities -/

section FinCards

variable {C : Type} [SmallCategory C] {B : Premodel Signature.pure C} (M : B.IsModel)
include M

omit M [SmallCategory C] in
/-- `λZ. ∀P. Z P → Φ P`, with `Φ` free: holding only of properties with `Φ`. -/
def finCardsT (σ : Ty) : Term Signature.pure [tC σ] (.rel (.arr (tC σ) .t)) :=
  .lam (Term.forall' (σ := tP σ) (Term.imp (Term.app (Term.var Var.zero.succ) (Term.var .zero))
    (Term.app (Term.var Var.zero.succ.succ) (Term.var .zero))))

/-- **The property of holding only of finite properties is definable** from the property of being
finite, so in the domain where that is. -/
theorem exists_finCards {W : C} (h : B.W₀ ⟶ W) (σ : Ty) (Φ : B.Dom W (tC σ))
    (hΦ : (B.incl _ W Φ).ext' B.inner = {a | (pext a.1).Finite}) :
    ∃ X : B.Dom W (.rel (.arr (tC σ) .t)),
      (B.incl _ W X).ext' B.inner = {a | ∀ P, holdsOf a.1 P → (pext P).Finite} := by
  obtain ⟨X, hX⟩ := M h (finCardsT σ) (.cons Φ .nil)
  refine ⟨X, ?_⟩
  ext ⟨Z, ⟨⟩⟩
  have hX' : B.incl _ W X = B.sem h (finCardsT σ) (.cons Φ .nil) := hX
  show (⟨W, (Z, PUnit.unit), 𝟙 W⟩ : Tuple B.inner (.arr (tC σ) .t) W) ∈ B.incl _ W X ↔ _
  rw [hX', finCardsT, mem_sem_lam, Category.comp_id, B.push_id]
  show B.Holds _ _ _ ↔ _
  simp only [B.holds_forall M, B.holds_imp M, holds_app_var1, IEnv.get]
  refine forall_congr' fun P => imp_congr Iff.rfl ?_
  rw [hΦ]
  rfl

end FinCards

end Premodel

end Classicism.Meta.Intensional
