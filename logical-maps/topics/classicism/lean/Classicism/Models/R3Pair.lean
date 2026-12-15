import Classicism.Models.R3Sigma

/-!
# `Σ` as an independent pair

The map's interpretation `sigma: independent-pair`: `Σ` is two propositional constants `c`, `d`
denoting propositions `p`, `q` that meet the conditions of `independent-pair`: each possible,
jointly impossible, and each transported alike by two arrows (with a common target) that
transport the other differently.

- `IsIndependentPair`, `IndependentPair`: the condition `independent-pair`;
- `SigmaIndependentPair`: the condition `sigma-independent-pair`, for the pair the model
  offers whenever it offers one (with `independent-pair`, which the argument also requires,
  this is the condition's text);
- `withPair`: the construction, from any model of the pure language;
- the argument `independent-pair`: Independence relative to `Σ` holds
  (`holdsAx_independence_of_pair`), since closed pure terms, and closed terms whose constants
  two arrows transport alike, are transported alike by them (`sem_congr_consts`); Modal
  Freedom relative to `Σ` fails (`not_holdsAx_modalFreedom_of_pair`).

Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 12 December 2026 (branch
`cloud/r3-sigma-interpretations`).
-/

namespace Classicism.Meta.Intensional.R3

open CategoryTheory Premodel

variable {Sig : Signature} {C : Type} [SmallCategory C]

/-! ### Terms whose constants two arrows transport alike -/

theorem ofConsts_congr {Dom : Ty → Type} (val val' : ∀ c : Sig.Const, Dom (Sig.typeOf c)) :
    ∀ cs : List Sig.Const, (∀ c ∈ cs, val c = val' c) → IEnv.ofConsts val cs = IEnv.ofConsts val' cs
  | [], _ => rfl
  | c :: cs, h => by
    show IEnv.cons (val c) (IEnv.ofConsts val cs) = IEnv.cons (val' c) (IEnv.ofConsts val' cs)
    rw [h c List.mem_cons_self, ofConsts_congr val val' cs fun d hd => h d (List.mem_cons_of_mem c hd)]

/-- **Two arrows with a common target that transport alike the constants of a term give it
the same value**: with variables for the constants, it is pure, and a pure term does not see
the arrow (`sem_pure`). -/
theorem sem_congr_consts (A : Premodel Sig C) (cs : List Sig.Const) {Γ : Ctx} {σ : Ty} {W : C}
    (t : Term Sig Γ σ) (ht : t.consts ⊆ {c | c ∈ cs}) (h h' : A.W₀ ⟶ W) (g : IEnv (A.Dom W) Γ)
    (hag : ∀ c ∈ cs, (A.inner _).map h (A.I c) = (A.inner _).map h' (A.I c)) :
    A.sem h t g = A.sem h' t g := by
  rw [sem_abstractConsts A cs h t ht g, sem_abstractConsts A cs h' t ht g,
    (A.reductAt A.W₀).sem_pure _ (Term.pure_of_pureSig _) h h', ofConsts_congr _ _ cs hag]

theorem consts_appBlock_consts {ρ : RTy} :
    ∀ (ds : List Sig.Const) (f : Term Sig [] (ds.map Sig.typeOf ⇒* ρ)),
      (Term.appBlock f (Terms.consts ds)).consts ⊆ f.consts ∪ {c | c ∈ ds}
  | [], f => Set.subset_union_left
  | d :: ds, f => by
    show (Term.appBlock (Term.app f (Term.const d)) (Terms.consts ds)).consts ⊆ _
    refine (consts_appBlock_consts ds _).trans ?_
    rintro x ((hx | hx) | hx)
    · exact Or.inl hx
    · exact Or.inr (by rw [Set.mem_singleton_iff.1 hx]; exact List.mem_cons_self)
    · exact Or.inr (List.mem_cons_of_mem d hx)

theorem castDom_injective (A : Premodel Sig C) {W : C} {τ τ' : Ty} (e : τ = τ') :
    Function.Injective (castDom A (W := W) e) := by
  subst e; exact fun _ _ h => h

/-! ### The conditions -/

/-- **`independent-pair`**, of two propositions at the evaluation object: each is possible
(nonempty) and they are jointly impossible; some arrows `k`, `k'` with a common target
transport `p` alike and `q` differently; and some arrows `l`, `l'` with a common target
transport `q` alike and `p` differently. -/
def IsIndependentPair (A : Premodel Sig C) (p q : A.Dom A.W₀ (.rel .t)) : Prop :=
  (A.incl .t A.W₀ p).Nonempty ∧ (A.incl .t A.W₀ q).Nonempty ∧
    Disjoint (A.incl .t A.W₀ p) (A.incl .t A.W₀ q) ∧
    (∃ (V : C) (k k' : A.W₀ ⟶ V),
      Intension.map A.inner k (A.incl .t A.W₀ p) = Intension.map A.inner k' (A.incl .t A.W₀ p) ∧
      Intension.map A.inner k (A.incl .t A.W₀ q) ≠ Intension.map A.inner k' (A.incl .t A.W₀ q)) ∧
    ∃ (V : C) (l l' : A.W₀ ⟶ V),
      Intension.map A.inner l (A.incl .t A.W₀ q) = Intension.map A.inner l' (A.incl .t A.W₀ q) ∧
      Intension.map A.inner l (A.incl .t A.W₀ p) ≠ Intension.map A.inner l' (A.incl .t A.W₀ p)

/-- **`independent-pair`**: there are propositions `p`, `q` in the domain at the evaluation
object meeting its three conditions. (Named for this branch; the condition may also be
defined elsewhere.) -/
def IndependentPair (A : Premodel Sig C) : Prop := ∃ p q, IsIndependentPair A p q

/-- **`sigma-independent-pair`**: `Σ` consists of exactly two propositional constants `c`, `d`,
denoting propositions that meet the conditions of `independent-pair` (whenever the model has
such propositions). -/
def SigmaIndependentPair (A : Premodel Sig C) : Prop :=
  ∃ (c d : Sig.Const) (hc : Sig.typeOf c = .rel .t) (hd : Sig.typeOf d = .rel .t), c ≠ d ∧
    (∀ e, e = c ∨ e = d) ∧
    (IndependentPair A → IsIndependentPair A (castDom A hc (A.I c)) (castDom A hd (A.I d)))

theorem IsIndependentPair.symm {A : Premodel Sig C} {p q : A.Dom A.W₀ (.rel .t)}
    (h : IsIndependentPair A p q) : IsIndependentPair A q p :=
  ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.2, h.2.2.2.1⟩

/-! ### The construction -/

/-- The signature of two propositional constants. -/
@[reducible] def pairSig : Signature := ⟨Fin 2, fun _ => .rel .t⟩

theorem pairSig_admitted : pairSig.Admitted :=
  ⟨fun _ => trivial, ⟨0, fun h => nomatch h⟩⟩

section construction

variable {B : Premodel Signature.pure C} (M : B.IsModel)

open Classical in
/-- An independent pair of `B`, when it has one (else top twice). -/
noncomputable def pairVals : B.Dom B.W₀ (.rel .t) × B.Dom B.W₀ (.rel .t) :=
  if h : IndependentPair B then (h.choose, h.choose_spec.choose) else (topProp M, topProp M)

/-- **A model of the pure language, with `Σ` two propositional constants denoting an
independent pair.** -/
noncomputable abbrev withPair (B : Premodel Signature.pure C) (M : B.IsModel) : Premodel pairSig C :=
  B.interp pairSig fun i => if i.val = 0 then (pairVals M).1 else (pairVals M).2

theorem withPair_isModel : (withPair B M).IsModel := interp_isModel M _ _

theorem withPair_sigmaIndependentPair : SigmaIndependentPair (withPair B M) := by
  refine ⟨0, 1, rfl, rfl, by decide, fun e => ?_, fun h => ?_⟩
  · revert e; decide
  · have h' : IndependentPair B := h
    show IsIndependentPair B (pairVals M).1 (pairVals M).2
    unfold pairVals
    rw [dif_pos h']
    exact h'.choose_spec.choose_spec

end construction

/-! ### The argument `independent-pair` -/

section argument

variable {A : Premodel Sig C} (M : A.IsModel)
include M

omit M in
/-- Two arrows transporting a constant's value alike, read at its relational type. -/
theorem map_castDom_iff (c : Sig.Const) {τ : Ty} (hc : Sig.typeOf c = τ) {V : C} (k k' : A.W₀ ⟶ V) :
    (A.inner τ).map k (castDom A hc (A.I c)) = (A.inner τ).map k' (castDom A hc (A.I c)) ↔
      (A.inner _).map k (A.I c) = (A.inner _).map k' (A.I c) := by
  rw [castDom_map, castDom_map]
  exact (castDom_injective A hc).eq_iff

omit M in
theorem map_incl_iff {V : C} (k k' : A.W₀ ⟶ V) (x : A.Dom A.W₀ (.rel .t)) :
    Intension.map A.inner k (A.incl .t A.W₀ x) = Intension.map A.inner k' (A.incl .t A.W₀ x) ↔
      (A.inner _).map k x = (A.inner _).map k' x := by
  rw [← A.incl_map, ← A.incl_map]
  exact (A.incl_injective _ _).eq_iff

/-- One half of Independence: for constants `e₀ ≠ o` exhausting `Σ`, if two arrows transport
`o` alike and `e₀` differently, `e₀ ≠ A d̄` holds for every closed pure `A` and every list `d̄`
of constants other than `e₀`. -/
theorem holds_independence_instance (e₀ o : Sig.Const) (hall : ∀ e, e = e₀ ∨ e = o)
    {V : C} (k k' : A.W₀ ⟶ V) (hko : (A.inner _).map k (A.I o) = (A.inner _).map k' (A.I o))
    (hke : (A.inner _).map k (A.I e₀) ≠ (A.inner _).map k' (A.I e₀))
    (ds : List Sig.Const) (ρ : RTy) (he : Sig.typeOf e₀ = .rel ρ)
    (F : Term Signature.pure [] (ds.map Sig.typeOf ⇒* ρ)) (hnd : (e₀ :: ds).Nodup) :
    A.HoldsSentence (Term.neg (Term.eq' (he ▸ Term.const e₀)
      (Term.appBlock (Term.ofPure F) (Terms.consts ds)))) := by
  rw [HoldsSentence, A.holds_neg M, A.holds_eq M]
  intro H
  have hpush : ∀ (j : A.W₀ ⟶ V) {σ : Ty} (t : Term Sig [] σ),
      A.sem j t .nil = Outer.map A.inner σ j (A.sem (𝟙 A.W₀) t .nil) := by
    intro j σ t
    have := A.sem_push (𝟙 A.W₀) t .nil j
    rwa [IEnv.nil_eq (A.push j .nil), Category.id_comp] at this
  set R := Term.appBlock (Term.ofPure F) (Terms.consts ds)
  have hR : A.sem k R .nil = A.sem k' R .nil := by
    refine sem_congr_consts A [o] R ?_ k k' .nil ?_
    · intro x hx
      rcases consts_appBlock_consts ds _ hx with h0 | hd
      · rw [Term.consts_eq_empty_of_pure _ (Term.pure_ofPure F)] at h0; exact absurd h0 id
      · have hxe : x ≠ e₀ := fun e => (List.nodup_cons.1 hnd).1 (e ▸ hd)
        rcases hall x with rfl | rfl
        · exact absurd rfl hxe
        · exact List.mem_singleton_self _
    · intro x hx; rw [List.mem_singleton.1 hx]; exact hko
  have Hk := congrArg (Outer.map A.inner (.rel ρ) k) H
  have Hk' := congrArg (Outer.map A.inner (.rel ρ) k') H
  rw [← hpush, ← hpush] at Hk Hk'
  rw [sem_cast_const] at Hk Hk'
  exact hke ((map_castDom_iff e₀ he k k').1 (A.incl_injective _ _ (Hk.trans (hR.trans Hk'.symm))))

/-- **`independent-pair`: Independence relative to `Σ` holds.** With `Σ = {c, d}`, an instance
is `c ≠ A d̄` or `d ≠ A d̄`, `d̄` among the other constant; the arrows of the pair's second
(third) condition transport the other constant alike and this one differently. -/
theorem holdsAx_independence_of_pair (hP : IndependentPair A) (hS : SigmaIndependentPair A) :
    A.HoldsAx (AxiomSet.independence Sig) := by
  obtain ⟨c, d, hc, hd, hcd, hall, hval⟩ := hS
  obtain ⟨-, -, -, ⟨V, k, k', hkp, hkq⟩, ⟨U, l, l', hlq, hlp⟩⟩ := hval hP
  simp only [ne_eq, map_incl_iff, map_castDom_iff] at hkp hkq hlq hlp
  rintro _ ⟨-, e₀, ds, ρ, he, F, hnd, rfl⟩
  rcases hall e₀ with rfl | rfl
  · exact holds_independence_instance M e₀ d (fun e => hall e) l l' hlq hlp ds ρ he F hnd
  · exact holds_independence_instance M e₀ c (fun e => (hall e).symm) k k' hkp hkq ds ρ he F hnd

/-- The pure formula `X`, for `X` of type `τ = t`. -/
def atomP {τ : Ty} (e : τ = .rel .t) : Formula Signature.pure [τ] := castTerm e (Term.var .zero)

omit M in
theorem pure_holds_atomP {B : Premodel Signature.pure C} {τ : Ty} (e : τ = .rel .t) {V : C}
    (h : B.W₀ ⟶ V) (y : B.Dom V τ) :
    B.Holds h (atomP e) (.cons y .nil) ↔
      (⟨V, PUnit.unit, 𝟙 V⟩ : Tuple B.inner .t V) ∈ B.incl .t V (castDom B e y) := by
  unfold Holds atomP
  rw [sem_castTerm B e h _ _ y rfl]

/-- `X[c/X]` holds at a world `h` iff `h` is in the proposition `c` denotes. -/
theorem holds_atomP (c : Sig.Const) (hc : Sig.typeOf c = .rel .t) {V : C} (h : A.W₀ ⟶ V) :
    A.Holds h (Term.atConsts [c] (atomP hc)) .nil ↔
      (⟨V, PUnit.unit, h⟩ : Tuple A.inner .t A.W₀) ∈ A.incl .t A.W₀ (castDom A hc (A.I c)) := by
  refine (A.holds_atConsts M h [c] (atomP hc)).trans
    ((pure_holds_atomP (B := A.reduct) hc h ((A.inner _).map h (A.I c))).trans ?_)
  show (⟨V, PUnit.unit, 𝟙 V⟩ : Tuple A.inner .t V) ∈ A.incl .t V (castDom A hc ((A.inner _).map h (A.I c))) ↔ _
  rw [← castDom_map A hc h (A.I c), A.incl_map, Intension.mem_map, Category.comp_id]

/-- **`independent-pair`: Modal Freedom relative to `Σ` fails**, at `P(x) := x`, `Q(y) := y`:
`◇c` and `◇d` hold, `p` and `q` being nonempty, and `◇(c ∧ d)` fails, being disjoint. -/
theorem not_holdsAx_modalFreedom_of_pair (hS : Sig.Admitted) (hP : IndependentPair A)
    (hSP : SigmaIndependentPair A) : ¬ A.HoldsAx (AxiomSet.modalFreedom Sig) := by
  obtain ⟨c, d, hc, hd, hcd, -, hval⟩ := hSP
  obtain ⟨⟨⟨V, ⟨⟩, k⟩, hk⟩, ⟨⟨U, ⟨⟩, j⟩, hj⟩, hdisj, -⟩ := hval hP
  have cl : ∀ (e : Sig.Const) (he : Sig.typeOf e = .rel .t), (atomP he).closedTypes = true := by
    intro e he
    unfold atomP
    rw [closedTypes_castTerm]
    simpa [Term.closedTypes] using hS.1 e
  intro H
  have := H _ (AxiomSet.modalFreedom_mem (Sig := Sig) (cs := [c]) (ds := [d]) (P := atomP hc)
    (Q := atomP hd) (by simpa using hcd) (cl c hc) (cl d hd))
  rw [HoldsSentence, A.holds_imp M, A.holds_conj M, A.holds_dia M, A.holds_dia M, A.holds_dia M] at this
  obtain ⟨W, m, hm⟩ := this ⟨⟨V, k, by rw [IEnv.nil_eq (A.push _ _), holds_atomP M, Category.id_comp]; exact hk⟩,
    ⟨U, j, by rw [IEnv.nil_eq (A.push _ _), holds_atomP M, Category.id_comp]; exact hj⟩⟩
  rw [IEnv.nil_eq (A.push _ _), A.holds_conj M, holds_atomP M, holds_atomP M] at hm
  exact Set.disjoint_left.1 hdisj hm.1 hm.2

end argument

end Classicism.Meta.Intensional.R3
