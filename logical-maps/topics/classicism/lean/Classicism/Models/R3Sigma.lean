import Classicism.Coalesced.Parameters
import Classicism.Semantics.Interpretations
import Classicism.Semantics.FullModels
import Classicism.Semantics.Glued
import Classicism.Semantics.Arrows

/-!
# Interpreting `Σ` by inner values: the true atom and the independent pair

`Semantics/Interpretations.lean` interprets the signature of a model of the pure language by
**tops** only, each constant having a pure definition (`⊤_τ`). The map's other two
interpretations of `Σ` (`Background`, "interpreting the signature") give the constants values
that no closed pure term denotes:

- **`sigma: true-atom`**: one designated constant `c` denotes `λx̄. a`, `a` the actual-world
  proposition, the strongest truth; a second `d` denotes `λx̄. ¬a`; the others denote top
  (condition `sigma-true-atom`);
- **`sigma: independent-pair`**: `Σ` is two propositional constants denoting propositions `p`,
  `q` meeting the conditions `independent-pair` (condition `sigma-independent-pair`).

What makes both work is that **a premodel whose pure reduct is a model is a model, whatever
the inner values of its constants** (`Premodel.isModel_of_reductAt`,
`Coalesced/Parameters.lean`: the constants of a term behave as parameters). So the
reinterpretation `B.interp Sig I` of a model `B` of the pure language by *any* inner values
`I` is a model (`interp_isModel`), and its verdicts on the principles at every signature are
`B`'s (`Premodel.holdsAx_interp_ofPure`).

The constructions `withTrueAtom` and `withPair` take a model of the pure language and choose
the values from it, by choice when they exist; the map's conditions `sigma-true-atom` and
`sigma-independent-pair` are stated (`SigmaTrueAtom`, `SigmaIndependentPair`) as: the
designated constants denote *such* values, for every choice of them the model offers. With the
conditions `actuality-contingent` and `independent-pair`, which the arguments also require and
which say that the model offers one, this is the conditions' text.

The arguments:

- `sigma-true-atom` (Independence relative to `Σ` fails, through a constant denoting top);
- `sigma-true-atom-modal-freedom` (Modal Freedom relative to `Σ` fails: `∀x̄. c x̄` and
  `∀x̄. d x̄` are each possible and jointly impossible);
- `sigma-true-atom-b` (B relative to `Σ` fails at an irreversible arrow);
- `independent-pair` (Independence relative to `Σ` holds, Modal Freedom relative to `Σ`
  fails).

Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 12 December 2026 (branch
`cloud/r3-sigma-interpretations`).
-/

namespace Classicism.Meta.Intensional.R3

open CategoryTheory Premodel

variable {Sig : Signature} {C : Type} [SmallCategory C]

/-! ### Reinterpretation by arbitrary inner values -/

/-- The pure reduct of a reinterpretation is the model reinterpreted. -/
theorem interp_reductAt (B : Premodel Signature.pure C) (Sig : Signature)
    (I : ∀ c : Sig.Const, B.Dom B.W₀ (Sig.typeOf c)) : (B.interp Sig I).reductAt B.W₀ = B :=
  B.reduct_pure

/-- **The reinterpretation of a model of the pure language by any inner values of the
constants is a model.** -/
theorem interp_isModel {B : Premodel Signature.pure C} (M : B.IsModel) (Sig : Signature)
    (I : ∀ c : Sig.Const, B.Dom B.W₀ (Sig.typeOf c)) : (B.interp Sig I).IsModel :=
  (B.interp Sig I).isModel_of_reductAt (by rw [interp_reductAt]; exact M)

/-! ### Casts along an equation of types -/

/-- An inner element, read at an equal type. -/
def castDom (A : Premodel Sig C) {W : C} {τ τ' : Ty} (e : τ = τ') (x : A.Dom W τ) : A.Dom W τ' :=
  e ▸ x

/-- A term, read at an equal type, in a context not mentioning it. -/
def castTerm {S : Signature} {Γ : Ctx} {τ τ' : Ty} (e : τ = τ') (t : Term S Γ τ) : Term S Γ τ' :=
  e ▸ t

theorem castDom_map (A : Premodel Sig C) {W V : C} {τ τ' : Ty} (e : τ = τ') (k : W ⟶ V)
    (x : A.Dom W τ) : (A.inner τ').map k (castDom A e x) = castDom A e ((A.inner τ).map k x) := by
  subst e; rfl

theorem sem_castTerm (A : Premodel Sig C) {Γ : Ctx} {W : C} {τ : Ty} {ρ : RTy} (e : τ = .rel ρ)
    (h : A.W₀ ⟶ W) (t : Term Sig Γ τ) (g : IEnv (A.Dom W) Γ) (x : A.Dom W τ)
    (hx : A.sem h t g = A.Incl τ W x) :
    A.sem h (castTerm e t) g = A.incl ρ W (castDom A e x) := by
  subst e; exact hx

theorem closedTypes_castTerm {S : Signature} {Γ : Ctx} {τ τ' : Ty} (e : τ = τ') (t : Term S Γ τ) :
    (castTerm e t).closedTypes = t.closedTypes := by
  subst e; rfl

/-- The constant `c` read at its relational type: the form Independence's instances use. -/
theorem sem_cast_const (A : Premodel Sig C) {W : C} (c : Sig.Const) {ρ : RTy}
    (e : Sig.typeOf c = .rel ρ) (h : A.W₀ ⟶ W) :
    A.sem h (e ▸ Term.const c : Term Sig [] (.rel ρ)) .nil
      = A.incl ρ W ((A.inner _).map h (castDom A e (A.I c))) := by
  have key : ∀ {τ : Ty} (e : τ = .rel ρ) (t : Term Sig [] τ) (x : A.Dom W τ),
      A.sem h t .nil = A.Incl τ W x → A.sem h (e ▸ t : Term Sig [] (.rel ρ)) .nil = A.incl ρ W (castDom A e x) := by
    intro τ e t x hx; subst e; exact hx
  rw [castDom_map]
  exact key e _ _ rfl

/-! ### Facts about models -/

section model

variable {A : Premodel Sig C}

/-- `⊤_ρ` denotes the top intension. -/
theorem sem_topR (M : A.IsModel) {Γ : Ctx} {W : C} (h : A.W₀ ⟶ W) (g : IEnv (A.Dom W) Γ) (ρ : RTy) :
    A.sem h (Term.topR ρ) g = Set.univ := by
  obtain ⟨q, hq⟩ := Set.mem_range.mp (M h (Term.top : Formula Sig Γ) g)
  show A.apply (A.constRead ρ W) (A.sem h Term.top g) = _
  rw [← hq, A.apply_Incl, A.app_constRead]
  ext ⟨U, a, j⟩
  simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  have : A.Incl (.rel .t) W q = A.incl .t W q := rfl
  rw [← this, hq, A.sem_top M]
  trivial

/-- Every closed type is inhabited at every world. -/
theorem dom_nonempty (M : A.IsModel) {V : C} (h : A.W₀ ⟶ V) : ∀ σ : Ty, σ.Closed → Nonempty (A.Dom V σ)
  | .e, _ => A.nonempty_e V
  | .rel ρ, _ => ⟨(Set.mem_range.mp (M h (Term.topR ρ : Term Sig [] _) .nil)).choose⟩
  | .var _, hc => absurd hc (Ty.not_closed_var _)

/-- So is the argument type of every closed relational type. -/
theorem args_nonempty (M : A.IsModel) {V : C} (h : A.W₀ ⟶ V) :
    ∀ ρ : RTy, ρ.Closed → Nonempty (Args A.inner ρ V)
  | .t, _ => ⟨PUnit.unit⟩
  | .arr σ ρ, hc => ⟨((dom_nonempty M h σ hc.1).some, (args_nonempty M h ρ hc.2).some)⟩

end model

/-! ### The actual-world proposition and the conditions about it -/

/-- `a` is **the actual-world proposition**: true at the evaluation point, and entailing every
true proposition in the domain there, the strongest truth. -/
def IsActualProp (A : Premodel Sig C) (a : A.Dom A.W₀ (.rel .t)) : Prop :=
  (A.incl .t A.W₀ a).True A.inner ∧
    ∀ p : A.Dom A.W₀ (.rel .t), (A.incl .t A.W₀ p).True A.inner → A.incl .t A.W₀ a ⊆ A.incl .t A.W₀ p

/-- There is at most one. -/
theorem IsActualProp.unique {A : Premodel Sig C} {a b : A.Dom A.W₀ (.rel .t)}
    (ha : IsActualProp A a) (hb : IsActualProp A b) : a = b :=
  A.incl_injective _ _ (Set.Subset.antisymm (ha.2 b hb.1) (hb.2 a ha.1))

/-- **`actuality-contingent`**: the actual-world proposition `a` is in the domain; it is
necessary at no world (every world sees one outside it); and some arrow `k` does not fix it,
read, as the records' proofs of this clause read it, as: `k·a` is not true at `k`'s target
(`1 ∉ k·a`). -/
def ActualityContingent (A : Premodel Sig C) : Prop :=
  ∃ a : A.Dom A.W₀ (.rel .t), IsActualProp A a ∧
    (∀ {V : C} (h : A.W₀ ⟶ V), ∃ (U : C) (k : V ⟶ U),
      (⟨U, PUnit.unit, h ≫ k⟩ : Tuple A.inner .t A.W₀) ∉ A.incl .t A.W₀ a) ∧
    ∃ (V : C) (k : A.W₀ ⟶ V), ¬ (Intension.map A.inner k (A.incl .t A.W₀ a)).True A.inner

/-- **`irreversible-arrow`**: some world sees no world at which the actual-world proposition is
true. -/
def IrreversibleArrow (A : Premodel Sig C) : Prop :=
  ∃ a : A.Dom A.W₀ (.rel .t), IsActualProp A a ∧ ∃ (V : C) (h : A.W₀ ⟶ V), ∀ (U : C) (k : V ⟶ U),
    (⟨U, PUnit.unit, h ≫ k⟩ : Tuple A.inner .t A.W₀) ∉ A.incl .t A.W₀ a

/-- The constant relation `λx̄. q` of type `ρ`, for a proposition `q`. -/
def constInt (inner : Ty → C ⥤ Type) (ρ : RTy) {W : C} (q : Intension inner .t W) : Intension inner ρ W :=
  {p | (⟨p.1, PUnit.unit, p.2.2⟩ : Tuple inner .t W) ∈ q}

/-- **`sigma-true-atom`**: `Σ` has designated distinct relational constants `c`, `d` of one type
`τ = σ̄ t`, `c` denoting `λx̄. a` and `d` denoting `λx̄. ¬a`, `a` the actual-world proposition (for
the one the model has, whenever it has one); every other constant, of which there is at least
one, is relational and denotes the top element of its type. -/
def SigmaTrueAtom (A : Premodel Sig C) : Prop :=
  ∃ (c d : Sig.Const) (ρ : RTy) (hc : Sig.typeOf c = .rel ρ) (hd : Sig.typeOf d = .rel ρ), c ≠ d ∧
    (∀ a, IsActualProp A a →
      A.incl ρ A.W₀ (castDom A hc (A.I c)) = constInt A.inner ρ (A.incl .t A.W₀ a) ∧
      A.incl ρ A.W₀ (castDom A hd (A.I d)) = constInt A.inner ρ (A.incl .t A.W₀ a)ᶜ) ∧
    (∃ e, e ≠ c ∧ e ≠ d) ∧
    ∀ e, e ≠ c → e ≠ d → ∃ (ρ' : RTy) (he : Sig.typeOf e = .rel ρ'),
      A.incl ρ' A.W₀ (castDom A he (A.I e)) = Set.univ

/-! ### The construction -/

/-- The signature of the true-atom interpretation: three propositional constants, `0` the
true atom, `1` its negation, `2` top. -/
@[reducible] def trueAtomSig : Signature := ⟨Fin 3, fun _ => .rel .t⟩

theorem trueAtomSig_admitted : trueAtomSig.Admitted :=
  ⟨fun _ => trivial, ⟨0, fun h => nomatch h⟩⟩

section construction

variable {B : Premodel Signature.pure C} (M : B.IsModel)

/-- The actual-world proposition of `B`, when it has one (else top). -/
noncomputable def trueAtom : B.Dom B.W₀ (.rel .t) := by
  classical
  exact if h : ∃ a, IsActualProp B a then h.choose else topProp M

theorem trueAtom_eq {a : B.Dom B.W₀ (.rel .t)} (ha : IsActualProp B a) : trueAtom M = a := by
  have h : ∃ a, IsActualProp B a := ⟨a, ha⟩
  unfold trueAtom
  rw [dif_pos h]
  exact h.choose_spec.unique ha

/-- The negation of a proposition, in the domain of a model. -/
noncomputable def negProp (x : B.Dom B.W₀ (.rel .t)) : B.Dom B.W₀ (.rel .t) :=
  (Set.mem_range.mp (M (𝟙 B.W₀) (Term.neg (Term.var .zero) : Formula Signature.pure [.rel .t])
    (.cons x .nil))).choose

theorem incl_negProp (x : B.Dom B.W₀ (.rel .t)) :
    B.incl .t B.W₀ (negProp M x) = (B.incl .t B.W₀ x)ᶜ := by
  have H := (Set.mem_range.mp (M (𝟙 B.W₀) (Term.neg (Term.var .zero) : Formula Signature.pure [.rel .t])
    (.cons x .nil))).choose_spec
  show B.Incl (.rel .t) B.W₀ (negProp M x) = _
  unfold negProp
  rw [H, B.sem_neg M]
  rfl

theorem incl_topProp_univ : B.incl .t B.W₀ (topProp M) = Set.univ := by
  show B.Incl (.rel .t) B.W₀ (topProp M) = _
  rw [Premodel.incl_topProp M, sem_topR M]

/-- The values of the three constants. -/
noncomputable def trueAtomVals : ∀ c : trueAtomSig.Const, B.Dom B.W₀ (trueAtomSig.typeOf c) :=
  fun i => if i.val = 0 then trueAtom M else if i.val = 1 then negProp M (trueAtom M) else topProp M

/-- **A model of the pure language, with `Σ` interpreted by the true atom.** -/
noncomputable abbrev withTrueAtom (B : Premodel Signature.pure C) (M : B.IsModel) :
    Premodel trueAtomSig C :=
  B.interp trueAtomSig (trueAtomVals M)

theorem withTrueAtom_isModel : (withTrueAtom B M).IsModel := interp_isModel M _ _

theorem withTrueAtom_sigmaTrueAtom : SigmaTrueAtom (withTrueAtom B M) := by
  refine ⟨0, 1, .t, rfl, rfl, by decide, fun a ha => ?_, ⟨2, by decide, by decide⟩, fun e h0 h1 => ?_⟩
  · have ha' : IsActualProp B a := ha
    have e0 : (withTrueAtom B M).I 0 = a := (trueAtom_eq M ha')
    have e1 : (withTrueAtom B M).I 1 = negProp M a := by
      show negProp M (trueAtom M) = _
      rw [trueAtom_eq M ha']
    constructor
    · show B.incl .t B.W₀ ((withTrueAtom B M).I 0) = _
      rw [e0]
      ext ⟨V, ⟨⟩, k⟩; rfl
    · show B.incl .t B.W₀ ((withTrueAtom B M).I 1) = _
      rw [e1, incl_negProp]
      ext ⟨V, ⟨⟩, k⟩; rfl
  · have : e = 2 := by
      revert e; decide
    subst this
    exact ⟨.t, rfl, incl_topProp_univ M⟩

end construction

/-! ### The arguments `sigma-true-atom`, `sigma-true-atom-modal-freedom`, `sigma-true-atom-b` -/

section trueAtom

variable {A : Premodel Sig C} (M : A.IsModel)
include M

/-- The pure formula `∀x̄. X x̄` for `X` of type `τ = ρ`, written `X ≡_ρ ⊤_ρ`. -/
def allP {τ : Ty} {ρ : RTy} (e : τ = .rel ρ) : Formula Signature.pure [τ] :=
  .app (.app (.coextR ρ) (castTerm e (Term.var .zero))) (Term.topR ρ)

omit M in
theorem allP_closedTypes {τ : Ty} {ρ : RTy} (e : τ = .rel ρ) (hρ : ρ.Closed) :
    (allP e).closedTypes = true := by
  have hτ : τ.Closed := by rw [e]; exact hρ
  simp [allP, Term.closedTypes, closedTypes_castTerm, hρ, hτ]

omit M in
/-- In a model of the pure language, `∀x̄. X x̄` holds of `y` iff `y` holds of every tuple. -/
theorem pure_holds_allP {B : Premodel Signature.pure C} (MB : B.IsModel) {τ : Ty} {ρ : RTy}
    (e : τ = .rel ρ) {V : C} (h : B.W₀ ⟶ V) (y : B.Dom V τ) :
    B.Holds h (allP e) (.cons y .nil) ↔
      ∀ x : Args B.inner ρ V, (⟨V, x, 𝟙 V⟩ : Tuple B.inner ρ V) ∈ B.incl ρ V (castDom B e y) := by
  unfold allP
  rw [B.holds_coextR MB, sem_castTerm B e h (Term.var .zero) (.cons y .nil) y rfl, sem_topR MB]
  simp only [Set.mem_univ, iff_true]

/-- `(∀x̄. X x̄)[c/X]` holds at a world `h` iff `h` is in `q`, when `c` denotes `λx̄. q`. -/
theorem holds_allP (c : Sig.Const) {ρ : RTy} (hc : Sig.typeOf c = .rel ρ) (hρ : ρ.Closed)
    (q : Intension A.inner .t A.W₀) (hq : A.incl ρ A.W₀ (castDom A hc (A.I c)) = constInt A.inner ρ q)
    {V : C} (h : A.W₀ ⟶ V) :
    A.Holds h (Term.atConsts [c] (allP hc)) .nil ↔ (⟨V, PUnit.unit, h⟩ : Tuple A.inner .t A.W₀) ∈ q := by
  have MR : A.reduct.IsModel := A.reduct_isModel M
  refine (A.holds_atConsts M h [c] (allP hc)).trans ?_
  refine (pure_holds_allP MR hc h ((A.inner _).map h (A.I c))).trans ?_
  have h2 : A.reduct.incl ρ V (castDom A.reduct hc ((A.inner _).map h (A.I c)))
      = Intension.map A.inner h (constInt A.inner ρ q) := by
    show A.incl ρ V (castDom A hc ((A.inner _).map h (A.I c))) = _
    rw [← castDom_map A hc h (A.I c), A.incl_map, hq]
  obtain ⟨x⟩ := args_nonempty MR h ρ hρ
  constructor
  · intro H
    have h3 := H x
    rw [h2] at h3
    have h4 : (⟨V, PUnit.unit, h ≫ 𝟙 V⟩ : Tuple A.inner .t A.W₀) ∈ q := h3
    rwa [Category.comp_id] at h4
  · intro H x'
    rw [h2]
    show (⟨V, PUnit.unit, h ≫ 𝟙 V⟩ : Tuple A.inner .t A.W₀) ∈ q
    rwa [Category.comp_id]

/-- **`sigma-true-atom`: Independence relative to `Σ` fails**, at a constant `e` denoting top:
`e ≠ ⊤_ρ` is an instance, and `e = ⊤_ρ` holds. -/
theorem not_holdsAx_independence_of_sigmaTrueAtom (hS : Sig.Admitted) (hT : SigmaTrueAtom A) :
    ¬ A.HoldsAx (AxiomSet.independence Sig) := by
  obtain ⟨c, d, -, -, -, -, -, ⟨e, hec, hed⟩, htop⟩ := hT
  obtain ⟨ρ, he, H⟩ := htop e hec hed
  have hc : (Sig.typeOf e).Closed := hS.1 e
  have hρ : ρ.Closed := by rw [he] at hc; exact hc
  have Heq : A.HoldsSentence (Term.eq' (he ▸ Term.const e : Term Sig [] (.rel ρ)) (Term.topR ρ)) := by
    rw [HoldsSentence, A.holds_eq M, sem_cast_const, sem_topR M, CategoryTheory.Functor.map_id]
    exact H
  intro hI
  have := hI (Term.neg (Term.eq' (he ▸ Term.const e) (Term.appBlock (Term.ofPure (Term.topR ρ))
    (Terms.consts [])))) ⟨by
      have h1 : (he ▸ Term.const e : Term Sig [] (.rel ρ)).closedTypes = true := by
        rw [Term.cast_closedTypes_const e he]; simpa using hρ
      have h2 : (Term.ofPure (Sig := Sig) (Γ := []) (Term.topR ρ)).closedTypes = true := by
        rw [Term.closedTypes_ofPure]; simp [Term.closedTypes, hρ]
      show (Term.neg (Term.eq' (he ▸ Term.const e : Term Sig [] (.rel ρ))
        (Term.ofPure (Term.topR ρ)))).closedTypes = true
      simp only [Term.closedTypes, h1, h2, Bool.and_true, Bool.true_and,
        decide_eq_true_eq]
      exact hρ,
    e, [], ρ, he, Term.topR ρ, List.nodup_singleton e, rfl⟩
  exact (A.holds_neg M _ _ _).1 this Heq

/-- **`sigma-true-atom-modal-freedom`: Modal Freedom relative to `Σ` fails**: with `P(X)` the
pure formula `∀x̄. X x̄`, `P(c)` denotes `a`, possible, `P(d)` denotes `¬a`, possible since `a`
is not necessary, and `P(c) ∧ P(d)` is impossible. -/
theorem not_holdsAx_modalFreedom_of_sigmaTrueAtom (hS : Sig.Admitted) (hT : SigmaTrueAtom A)
    (hAC : ActualityContingent A) : ¬ A.HoldsAx (AxiomSet.modalFreedom Sig) := by
  obtain ⟨c, d, ρ, hc, hd, hcd, hval, -⟩ := hT
  obtain ⟨a, ha, hnec, -⟩ := hAC
  obtain ⟨hca, hda⟩ := hval a ha
  have hcl : (Sig.typeOf c).Closed := hS.1 c
  have hρ : ρ.Closed := by rw [hc] at hcl; exact hcl
  intro H
  have hmem := AxiomSet.modalFreedom_mem (Sig := Sig) (cs := [c]) (ds := [d]) (P := allP hc) (Q := allP hd)
    (by simpa using hcd) (allP_closedTypes hc hρ) (allP_closedTypes hd hρ)
  have := H _ hmem
  rw [HoldsSentence, A.holds_imp M, A.holds_conj M, A.holds_dia M, A.holds_dia M, A.holds_dia M] at this
  obtain ⟨U, k, hk⟩ := hnec (𝟙 A.W₀)
  obtain ⟨V, j, hj⟩ := this ⟨⟨A.W₀, 𝟙 _, by
      rw [IEnv.nil_eq (A.push _ _), holds_allP M c hc hρ _ hca, Category.comp_id]; exact ha.1⟩,
    ⟨U, k, by rw [IEnv.nil_eq (A.push _ _), holds_allP M d hd hρ _ hda]; exact hk⟩⟩
  rw [IEnv.nil_eq (A.push _ _), A.holds_conj M, holds_allP M c hc hρ _ hca,
    holds_allP M d hd hρ _ hda] at hj
  exact hj.2 hj.1

/-- **`sigma-true-atom-b`: B relative to `Σ` fails** where some world sees no world in `a`:
`P(c)`, denoting `a`, is true, and `◇P(c)` fails at that world. -/
theorem not_holdsAx_signatureB_of_sigmaTrueAtom (hS : Sig.Admitted) (hT : SigmaTrueAtom A)
    (hIrr : IrreversibleArrow A) : ¬ A.HoldsAx (AxiomSet.signatureB Sig) := by
  obtain ⟨c, d, ρ, hc, hd, hcd, hval, -⟩ := hT
  obtain ⟨a, ha, V, h, hirr⟩ := hIrr
  obtain ⟨hca, -⟩ := hval a ha
  have hcl : (Sig.typeOf c).Closed := hS.1 c
  have hρ : ρ.Closed := by rw [hc] at hcl; exact hcl
  intro H
  have := H (Term.imp (Term.atConsts [c] (allP hc)) (Term.box (Term.dia (Term.atConsts [c] (allP hc)))))
    ⟨by simp [Term.closedTypes_atConsts, allP_closedTypes hc hρ], _, rfl⟩
  rw [HoldsSentence, A.holds_imp M, A.holds_box M] at this
  have h0 := this (by rw [holds_allP M c hc hρ _ hca]; exact ha.1) h
  rw [IEnv.nil_eq (A.push _ _), A.holds_dia M] at h0
  obtain ⟨U, k, hk⟩ := h0
  rw [IEnv.nil_eq (A.push _ _), holds_allP M c hc hρ _ hca, Category.id_comp] at hk
  exact hirr U k hk

end trueAtom

/-! ### Full models: their actual-world proposition is the singleton of the identity -/

section full

variable {A : Premodel Sig C}

theorem tuple_ne_id_of_unretracted {V U : C} (k : A.W₀ ⟶ V) (hk : ∀ m : V ⟶ A.W₀, k ≫ m ≠ 𝟙 A.W₀)
    (j : V ⟶ U) : (⟨U, PUnit.unit, k ≫ j⟩ : Tuple A.inner .t A.W₀) ≠ ⟨A.W₀, PUnit.unit, 𝟙 A.W₀⟩ := by
  intro H
  obtain ⟨rfl, H2⟩ := Sigma.mk.inj_iff.mp H
  exact hk j (Prod.mk.inj (eq_of_heq H2)).2

/-- In a full model the singleton of the identity arrow is the actual-world proposition. -/
theorem Full.isActualProp (hF : A.Full) :
    ∃ a, A.incl .t A.W₀ a = {(⟨A.W₀, PUnit.unit, 𝟙 A.W₀⟩ : Tuple A.inner .t A.W₀)} ∧ IsActualProp A a := by
  obtain ⟨a, ha⟩ := hF .t A.W₀ {(⟨A.W₀, PUnit.unit, 𝟙 A.W₀⟩ : Tuple A.inner .t A.W₀)}
  refine ⟨a, ha, ?_, fun p hp => ?_⟩
  · show _ ∈ A.incl .t A.W₀ a
    rw [ha]; rfl
  · rw [ha, Set.singleton_subset_iff]; exact hp

/-- **`actuality-contingent` in a full model with a non-identity arrow** out of the evaluation
object: a world other than the identity lies outside `{1}`, and the identity sees the other
arrow. -/
theorem actualityContingent_of_full {A : Premodel Signature.pure C} (hF : A.Full) (hN : A.NonidentityArrow) :
    ActualityContingent A := by
  obtain ⟨a, ha, hact⟩ := Full.isActualProp hF
  obtain ⟨V₁, k₁, hk₁⟩ := hN
  have hnec : ∀ {V : C} (h : A.W₀ ⟶ V), ∃ (U : C) (k : V ⟶ U),
      (⟨U, PUnit.unit, h ≫ k⟩ : Tuple A.inner .t A.W₀) ∉ A.incl .t A.W₀ a := by
    intro V h
    rw [ha]
    by_cases e : (⟨V, PUnit.unit, h⟩ : Tuple A.inner .t A.W₀) = ⟨A.W₀, PUnit.unit, 𝟙 A.W₀⟩
    · obtain ⟨rfl, e2⟩ := Sigma.mk.inj_iff.mp e
      have : h = 𝟙 A.W₀ := (Prod.mk.inj (eq_of_heq e2)).2
      subst this
      exact ⟨V₁, k₁, by rw [Category.id_comp]; exact hk₁⟩
    · exact ⟨V, 𝟙 V, by rw [Category.comp_id]; exact e⟩
  refine ⟨a, hact, hnec, ?_⟩
  obtain ⟨U, k, hk⟩ := hnec (𝟙 A.W₀)
  refine ⟨U, 𝟙 A.W₀ ≫ k, fun H => hk ?_⟩
  simpa [Intension.True, Intension.mem_map] using H

/-- **`irreversible-arrow` in a full model with an unretracted arrow**: from its target no
composite is the identity, the only member of `{1}`. -/
theorem irreversibleArrow_of_full {A : Premodel Signature.pure C} (hF : A.Full) (hU : A.UnretractedArrow) :
    IrreversibleArrow A := by
  obtain ⟨a, ha, hact⟩ := Full.isActualProp hF
  obtain ⟨V, k, hk⟩ := hU
  exact ⟨a, hact, V, k, fun U j => by rw [ha]; exact tuple_ne_id_of_unretracted k hk j⟩

end full

end Classicism.Meta.Intensional.R3
