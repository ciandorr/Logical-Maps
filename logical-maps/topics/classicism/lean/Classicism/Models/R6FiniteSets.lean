import Classicism.Semantics.Numerals
import Classicism.Models.SmallFull.Base

/-!
# Every positive number of individuals is possible (R6, 12 December 2026)

The sentence `Π := ∀Z. FiniteCardinality_e(Z) → ◇(Suc_e Z)(λx. ⊤)` of the record
`pure-possibility-implies-axiom-of-infinity-t` (`piT`, the quotation of
`P.R6PositiveSizesPossible`), evaluated semantically.

- **In any extensionally full model, at the base**, a finite cardinality `Z` counts some fixed
  `n` at every world: it holds, at an arrow `l`, of exactly the properties with `n` instances
  there (`r6_counts_of_finCard`). The property of cardinalities "counting some `n` at every
  world" is in the domain by extensional fullness; `𝟎` counts `0` everywhere and `Suc` of what
  counts `n` everywhere counts `n + 1` (`r6_counts_zero`, `r6_counts_suc`), by the identity-level
  lemmas of `Semantics/Numerals.lean` transported along the arrow (`sem_push`).
- So **`Π` holds at the base when worlds with every positive finite number of individuals are
  reachable** (`r6_holds_piT`): `Suc Z` holds of `λx. ⊤` at a world with `n + 1` individuals.
- The full model on all maps between the nonempty finite sets `Fin (n + 1)`, based at `Fin 1`,
  is such a model (`sizesModel`, `r6_sizes_holds_piT`). The map's record cites the coalesced
  sum over all finite individual domains; any model of `Π` gives its consistency.

Claude Opus 5.5 (Anthropic), prompted by Cian Dorr (branch `cloud/r6-result-models`).
-/

namespace Classicism.Meta.Intensional

open CategoryTheory

/-- `Π`, with its numeral terms named as in `axInf`: for every finite cardinality `Z`, possibly
`∃y. ⊤ ∧ Z(λu. ⊤ ∧ u ≠ y)`. -/
def r6PiT : Formula Signature.pure [] :=
  Term.forall' (σ := tC .e) (Term.imp
    (Term.forall' (σ := .rel (.arr (tC .e) .t)) (Term.imp
      (Term.conj (Term.app (Term.var .zero) ((zeroT .e).rename Ren.ofEmpty))
        (Term.forall' (σ := tC .e) (Term.imp (Term.app (Term.var Var.zero.succ) (Term.var .zero))
          (Term.app (Term.var Var.zero.succ) ((sucT .e).rename (Ren.lift Ren.ofEmpty))))))
      (Term.app (Term.var .zero) (Term.var Var.zero.succ))))
    (Term.dia (Term.exists' (σ := .e) (Term.conj Term.top
      (Term.app (Term.var Var.zero.succ) (Term.lam (σ := .e) (Term.conj Term.top
        (Term.neg (Term.eq' (Term.var .zero) (Term.var Var.zero.succ))))))))))

namespace Premodel

variable {C : Type} [SmallCategory C] {B : Premodel Signature.pure C} (M : B.IsModel)

/-- A cardinality at `W` counts `n` at every world: after every arrow `l`, it holds of exactly the
properties with `n` instances. -/
def R6Counts {W : C} (a : B.Dom W (tC .e)) (n : ℕ) : Prop :=
  ∀ {U : C} (l : W ⟶ U) (P : B.Dom U (tP .e)), holdsOf ((B.inner (tC .e)).map l a) P ↔ (pext P).encard = n

omit M in
theorem r6_map_spec {Γ : Ctx} {W : C} (h : B.W₀ ⟶ W) {σ : Ty} (t : Term Signature.pure Γ σ)
    (g : IEnv (B.Dom W) Γ) (a : B.Dom W σ) (ha : B.Incl σ W a = B.sem h t g) {U : C} (l : W ⟶ U) :
    B.Incl σ U ((B.inner σ).map l a) = B.sem (h ≫ l) t (B.push l g) := by
  rw [B.Incl_map, ha, B.sem_push]

include M

/-- `𝟎` counts `0` at every world. -/
theorem r6_counts_zero {W : C} (h : B.W₀ ⟶ W) (z : B.Dom W (tC .e))
    (hz : B.Incl _ W z = B.sem h (zeroT .e) .nil) : R6Counts z 0 := fun l P => by
  rw [holdsOf_zero M (h ≫ l) _ (r6_map_spec h _ _ z hz l) P, Nat.cast_zero, Set.encard_eq_zero]

/-- `Suc Y` counts `n + 1` at every world where `Y` counts `n`. -/
theorem r6_counts_suc {W : C} (h : B.W₀ ⟶ W) (Y s : B.Dom W (tC .e)) (n : ℕ) (hY : R6Counts Y n)
    (hs : B.Incl _ W s = B.sem h (sucT .e) (.cons Y .nil)) : R6Counts s (n + 1) := fun {U} l P => by
  rw [holdsOf_suc M (h ≫ l) ((B.inner (tC .e)).map l Y) _ (r6_map_spec h _ _ s hs l) P]
  constructor
  · rintro ⟨x, hx, hY'⟩
    rw [hY l, pext_minus] at hY'
    rw [← Set.encard_sdiff_singleton_add_one hx, hY']
    rfl
  · intro hP
    obtain ⟨x, hx⟩ : (pext P).Nonempty := Set.nonempty_of_encard_ne_zero (by rw [hP]; simp)
    refine ⟨x, hx, ?_⟩
    rw [hY l, pext_minus]
    have h2 : (pext P \ {x}).encard + 1 = (n : ℕ∞) + 1 := by
      rw [Set.encard_sdiff_singleton_add_one hx, hP]
      norm_cast
    exact WithTop.add_right_cancel ENat.one_ne_top h2

/-- **In an extensionally full model a finite cardinality counts some `n` at every world.** -/
theorem r6_counts_of_finCard (hE : B.ExtFull) {W : C} (h : B.W₀ ⟶ W) (Z : B.Dom W (tC .e))
    (hFC : B.Holds h (Term.forall' (σ := .rel (.arr (tC .e) .t)) (Term.imp
      (Term.conj (Term.app (Term.var .zero) ((zeroT .e).rename Ren.ofEmpty))
        (Term.forall' (σ := tC .e) (Term.imp (Term.app (Term.var Var.zero.succ) (Term.var .zero))
          (Term.app (Term.var Var.zero.succ) ((sucT .e).rename (Ren.lift Ren.ofEmpty))))))
      (Term.app (Term.var .zero) (Term.var Var.zero.succ)))) (.cons Z .nil)) :
    ∃ n, R6Counts Z n := by
  obtain ⟨X, hX⟩ := hE (.arr (tC .e) .t) W {a | ∃ n, R6Counts a.1 n}
  rw [B.holds_forall M] at hFC
  have hXZ := (B.holds_imp M _ _ _ _).1 (hFC X) ?_
  · rw [B.holds_app h _ (Term.var .zero) (Term.var Var.zero.succ) (a' := Z) rfl] at hXZ
    have hZX : (Z, PUnit.unit) ∈ (B.incl _ W X).ext' B.inner := hXZ
    rw [hX] at hZX
    exact hZX
  · rw [B.holds_conj M, B.holds_forall M]
    obtain ⟨z0, hz0⟩ := M h (zeroT .e) .nil
    refine ⟨?_, fun Y => ?_⟩
    · rw [B.holds_app h _ _ _ (a' := z0) (by rw [B.sem_rename, IEnv.nil_eq (IEnv.ren _ _)]; exact hz0)]
      show (z0, PUnit.unit) ∈ (B.incl _ W X).ext' B.inner
      rw [hX]
      exact ⟨0, r6_counts_zero M h z0 hz0⟩
    · rw [B.holds_imp M]
      intro hY
      rw [B.holds_app h _ (Term.var Var.zero.succ) (Term.var .zero) (a' := Y) rfl] at hY
      obtain ⟨s, hs⟩ := M h (sucT .e) (.cons Y .nil)
      rw [B.holds_app h _ _ _ (a' := s)
        (by rw [B.sem_rename]; exact hs.trans (congrArg _ (IEnv.ext fun _ v => by cases v <;> rfl)))]
      show (s, PUnit.unit) ∈ (B.incl _ W X).ext' B.inner
      have hY' : (Y, PUnit.unit) ∈ (B.incl _ W X).ext' B.inner := hY
      rw [hX] at hY' ⊢
      obtain ⟨n, hn⟩ := hY'
      exact ⟨n + 1, r6_counts_suc M h Y s n hn hs⟩

/-- **`Π` holds at the base of an extensionally full model from which worlds with every positive
finite number of individuals are reachable.** -/
theorem r6_holds_piT (hE : B.ExtFull)
    (hsizes : ∀ n : ℕ, ∃ (V : C) (_ : B.W₀ ⟶ V), (Set.univ : Set (B.Dom V .e)).encard = n + 1) :
    B.HoldsSentence r6PiT := by
  rw [HoldsSentence, r6PiT, B.holds_forall M]
  intro Z
  rw [B.holds_imp M]
  intro hFC
  obtain ⟨n, hn⟩ := r6_counts_of_finCard M hE (𝟙 _) Z hFC
  obtain ⟨V, k, hk⟩ := hsizes n
  rw [B.holds_dia M]
  refine ⟨V, k, ?_⟩
  rw [B.holds_exists M]
  obtain ⟨y⟩ : Nonempty (B.Dom V .e) := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    rw [Set.univ_eq_empty_iff.2 hne, Set.encard_empty] at hk
    exact absurd hk (by norm_cast)
  refine ⟨y, ?_⟩
  rw [B.holds_conj M]
  refine ⟨B.holds_top M _ _, ?_⟩
  obtain ⟨u, hu⟩ := M (𝟙 _ ≫ k) (Term.lam (σ := .e) (Term.conj Term.top
      (Term.neg (Term.eq' (Term.var .zero) (Term.var Var.zero.succ)))) : Term Signature.pure
        [.e, tC .e] (tP .e)) (.cons y (B.push k (.cons Z .nil)))
  rw [B.holds_app _ _ _ _ (a' := u) hu]
  show holdsOf ((B.inner (tC .e)).map k Z) u
  have hpu : pext u = Set.univ \ {y} := by
    ext x
    show _ ∈ B.Incl (tP .e) V u ↔ _
    rw [hu, mem_sem_lam, Category.comp_id, B.push_id]
    show B.Holds _ _ _ ↔ _
    rw [B.holds_conj M, B.holds_neg M, holds_eq_var M]
    exact ⟨fun h => ⟨trivial, h.2⟩, fun h => ⟨B.holds_top M _ _, h.2⟩⟩
  rw [hn k u, hpu]
  have h2 : (Set.univ \ {y} : Set (B.Dom V .e)).encard + 1 = (n : ℕ∞) + 1 := by
    rw [Set.encard_sdiff_singleton_add_one (Set.mem_univ y), hk]
  exact WithTop.add_right_cancel ENat.one_ne_top h2

end Premodel

/-! ### The model: all maps between the nonempty finite sets -/

namespace R6Sizes

/-- The nonempty finite sets `Fin (n + 1)` and all maps between them. -/
def sizesCat : FunCat where
  Obj := ℕ
  X n := Fin (n + 1)
  Arr _ := True
  arr_id _ := trivial
  arr_comp _ _ := trivial

/-- Every object has an individual. -/
theorem sizesNe : ∀ n : ℕ, Nonempty (Fin (n + 1)) := fun _ => ⟨0⟩

/-- **The full model on all maps between nonempty finite sets**, based at `Fin 1`. -/
noncomputable abbrev sizesModel : Premodel Signature.pure sizesCat.Ob :=
  SmallFull.fullModel sizesCat.De (0 : ℕ) sizesNe

theorem sizesModel_isModel : sizesModel.IsModel := SmallFull.fullModel_isModel _ _ _

/-- **`Π` holds in it.** -/
theorem r6_sizes_holds_piT : sizesModel.HoldsSentence r6PiT :=
  Premodel.r6_holds_piT sizesModel_isModel (Premodel.Full.extFull _ (SmallFull.fullModel_full _ _ _))
    fun n => ⟨(n : ℕ), FunCat.arr (F := sizesCat) (i := (0 : ℕ)) (j := n) (fun _ => (0 : Fin (n + 1))) trivial, by
      show (Set.univ : Set (Fin (n + 1))).encard = n + 1
      rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
      norm_cast⟩

end R6Sizes

end Classicism.Meta.Intensional
