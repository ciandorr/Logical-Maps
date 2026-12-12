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

end Premodel

end Classicism.Meta.Intensional
