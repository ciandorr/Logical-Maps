import Classicism.Models.R3Pair
import Classicism.Models.SymmetricIdeal
import Classicism.Models.SymmetricIdealMeets
import Classicism.Models.SymmetricCollapsePoint
import Classicism.Models.SymmetricFull
import Classicism.Models.QualitativeLinksMeets

/-!
# `independent-pair` in the symmetric ideally full models on one object

The records' pair (`models/symmetric-*.yaml`, under `independent-pair`): for four distinct points
`a, b, c, d`, `p := {h : h a = h b = h c ≠ h d}` and `q := {h : h a = h c = h d ≠ h b}`, symmetric
(a symmetry is injective), pinned down by `{a, b, c, d}`, and disjoint; `k, l := 1`, `k' := (a b)`,
`l' := (c d)`. A base gives it when the two transpositions are arrows and some arrows have the two
patterns (`symIdeal_independentPair`).

Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 12 December 2026 (branch
`cloud/r3-sigma-interpretations`).
-/

namespace Classicism.Meta.Intensional.R3

open CategoryTheory SymIdeal

section

variable (B : SymIdeal.Base)

/-- The pattern `h a = h b = h c ≠ h d`. -/
def patP (a b c d : ℕ) (f : ℕ → ℕ) : Prop := f a = f b ∧ f b = f c ∧ f c ≠ f d

/-- The proposition of the arrows with a pattern. -/
def patProp (R : (ℕ → ℕ) → Prop) : Intension (SymT B.cat.De (syms B) (PinIdeal.fin _)) .t (star B) :=
  {t | R (FunCat.fn t.2.2)}

theorem patP_comp_iff (j g : ℕ → ℕ) {w x y z w' x' y' z' : ℕ} (hw : g w = w') (hx : g x = x')
    (hy : g y = y') (hz : g z = z') : patP w x y z (j ∘ g) ↔ patP w' x' y' z' j := by
  simp only [patP, Function.comp_apply, hw, hx, hy, hz]

theorem patProp_mem (R : (ℕ → ℕ) → Prop) (N : Set ℕ) (hN : N.Finite)
    (hpin : ∀ f g : ℕ → ℕ, (∀ x ∈ N, f x = g x) → ∀ j : ℕ → ℕ, (R (j ∘ f) ↔ R (j ∘ g)))
    (hsym : ∀ f g : ℕ → ℕ, Function.Injective g → R f → R (g ∘ f)) :
    patProp B R ∈ Set.range ((model B).incl .t (star B)) := by
  refine (SymBase.mem_range_iff (S := B.toSym) .t (patProp B R)).2 ⟨⟨N, hN, ?_⟩, ?_⟩
  · intro V h i hhi
    ext ⟨U, ⟨⟩, j⟩
    simp only [Intension.mem_map, patProp, Set.mem_ofPred_eq]
    exact hpin (FunCat.fn h) (FunCat.fn i) (fun x hx => hhi x hx) (FunCat.fn j)
  · intro V a k g hg hk
    exact hsym (FunCat.fn k) (FunCat.fn g) (B.sym_bij hg).1 hk

theorem map_patProp (R : (ℕ → ℕ) → Prop) (k : star B ⟶ star B) (U : B.cat.Ob) (j : star B ⟶ U) :
    (⟨U, PUnit.unit, j⟩ : Tuple (SymT B.cat.De (syms B) (PinIdeal.fin _)) .t (star B)) ∈
      Intension.map _ k (patProp B R) ↔ R (FunCat.fn j ∘ FunCat.fn k) := Iff.rfl

/-- **`independent-pair` in the model of a one-object base** whose transpositions `(a b)` and
`(c d)` are arrows, with arrows of the patterns of `p` and of `q`. -/
theorem symIdeal_independentPair (a b c d : ℕ) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hσ : B.Arr (Equiv.swap a b)) (hτ : B.Arr (Equiv.swap c d))
    (f₁ : ℕ → ℕ) (hf₁ : B.Arr f₁) (h₁ : patP a b c d f₁)
    (f₂ : ℕ → ℕ) (hf₂ : B.Arr f₂) (h₂ : patP a c d b f₂) :
    IndependentPair (model B) := by
  have pin : ∀ (w x y z : ℕ), ∀ f g : ℕ → ℕ, (∀ v ∈ ({w, x, y, z} : Set ℕ), f v = g v) →
      ∀ j : ℕ → ℕ, (patP w x y z (j ∘ f) ↔ patP w x y z (j ∘ g)) := by
    intro w x y z f g h j
    simp only [patP, Function.comp, h w (by simp), h x (by simp), h y (by simp), h z (by simp)]
  have sym : ∀ (w x y z : ℕ), ∀ f g : ℕ → ℕ, Function.Injective g → patP w x y z f →
      patP w x y z (g ∘ f) := by
    rintro w x y z f g hg ⟨e1, e2, e3⟩
    exact ⟨congrArg g e1, congrArg g e2, fun e => e3 (hg e)⟩
  obtain ⟨p, hp⟩ := patProp_mem B (patP a b c d) _ (Set.toFinite {a, b, c, d}) (pin a b c d) (sym a b c d)
  obtain ⟨q, hq⟩ := patProp_mem B (patP a c d b) _ (Set.toFinite {a, c, d, b}) (pin a c d b) (sym a c d b)
  have hp' : (model B).incl .t (model B).W₀ p = patProp B (patP a b c d) := hp
  have hq' : (model B).incl .t (model B).W₀ q = patProp B (patP a c d b) := hq
  let σ : star B ⟶ star B := FunCat.arr (F := B.cat) (Equiv.swap a b) hσ
  let τ : star B ⟶ star B := FunCat.arr (F := B.cat) (Equiv.swap c d) hτ
  have hσa : (FunCat.fn σ : ℕ → ℕ) a = b := Equiv.swap_apply_left a b
  have hσb : (FunCat.fn σ : ℕ → ℕ) b = a := Equiv.swap_apply_right a b
  have hσc : (FunCat.fn σ : ℕ → ℕ) c = c := Equiv.swap_apply_of_ne_of_ne (α := ℕ) hac.symm hbc.symm
  have hσd : (FunCat.fn σ : ℕ → ℕ) d = d := Equiv.swap_apply_of_ne_of_ne (α := ℕ) had.symm hbd.symm
  have hτa : (FunCat.fn τ : ℕ → ℕ) a = a := Equiv.swap_apply_of_ne_of_ne (α := ℕ) hac had
  have hτb : (FunCat.fn τ : ℕ → ℕ) b = b := Equiv.swap_apply_of_ne_of_ne (α := ℕ) hbc hbd
  have hτc : (FunCat.fn τ : ℕ → ℕ) c = d := Equiv.swap_apply_left c d
  have hτd : (FunCat.fn τ : ℕ → ℕ) d = c := Equiv.swap_apply_right c d
  refine ⟨p, q, ?_, ?_, ?_, ⟨star B, 𝟙 _, σ, ?_, ?_⟩, ⟨star B, 𝟙 _, τ, ?_, ?_⟩⟩
  · rw [hp']; exact ⟨⟨star B, PUnit.unit, FunCat.arr (F := B.cat) f₁ hf₁⟩, h₁⟩
  · rw [hq']; exact ⟨⟨star B, PUnit.unit, FunCat.arr (F := B.cat) f₂ hf₂⟩, h₂⟩
  · rw [hp', hq']
    exact Set.disjoint_left.2 fun t h1 h2 => h1.2.2 h2.2.1
  · rw [hp']
    ext ⟨U, ⟨⟩, j⟩
    have key : ∀ f : ℕ → ℕ, patP a b c d f ↔ patP a b c d (f ∘ (FunCat.fn σ : ℕ → ℕ)) := fun f => by
      rw [patP_comp_iff f _ hσa hσb hσc hσd]
      unfold patP
      constructor <;> rintro ⟨e1, e2, e3⟩ <;> exact ⟨by omega, by omega, by omega⟩
    exact key (FunCat.fn j)
  · rw [hq']
    intro e
    have := congrArg (fun S => (⟨star B, PUnit.unit, FunCat.arr (F := B.cat) f₂ hf₂⟩ :
      Tuple (SymT B.cat.De (syms B) (PinIdeal.fin _)) .t (star B)) ∈ S) e
    simp only [eq_iff_iff] at this
    change patP a c d b (f₂ ∘ id) ↔ patP a c d b (f₂ ∘ FunCat.fn σ) at this
    replace this := (Iff.rfl : patP a c d b (f₂ ∘ id) ↔ patP a c d b f₂).symm.trans
      (this.trans (patP_comp_iff f₂ (FunCat.fn σ) hσa hσc hσd hσb))
    obtain ⟨e1, -, -⟩ := this.1 h₂
    exact h₂.2.2 (h₂.2.1.symm.trans e1.symm)
  · rw [hq']
    ext ⟨U, ⟨⟩, j⟩
    have key : ∀ f : ℕ → ℕ, patP a c d b f ↔ patP a c d b (f ∘ (FunCat.fn τ : ℕ → ℕ)) := fun f => by
      rw [patP_comp_iff f _ hτa hτc hτd hτb]
      unfold patP
      constructor <;> rintro ⟨e1, e2, e3⟩ <;> exact ⟨by omega, by omega, by omega⟩
    exact key (FunCat.fn j)
  · rw [hp']
    intro e
    have := congrArg (fun S => (⟨star B, PUnit.unit, FunCat.arr (F := B.cat) f₁ hf₁⟩ :
      Tuple (SymT B.cat.De (syms B) (PinIdeal.fin _)) .t (star B)) ∈ S) e
    simp only [eq_iff_iff] at this
    change patP a b c d (f₁ ∘ id) ↔ patP a b c d (f₁ ∘ FunCat.fn τ) at this
    replace this := (Iff.rfl : patP a b c d (f₁ ∘ id) ↔ patP a b c d f₁).symm.trans
      (this.trans (patP_comp_iff f₁ (FunCat.fn τ) hτa hτb hτc hτd))
    obtain ⟨-, e2, -⟩ := this.1 h₁
    exact h₁.2.2 (h₁.2.1.symm.trans e2)

end

/-! ### The bases -/

theorem swap_bij (a b : ℕ) : Function.Bijective (Equiv.swap a b) := (Equiv.swap a b).bijective

/-- `symmetric-all-surjections`: the points `0, 1, 2, 3`. -/
theorem allSurj_independentPair : IndependentPair (model allSurj) :=
  symIdeal_independentPair allSurj 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (Equiv.swap 0 1).surjective (Equiv.swap 2 3).surjective
    (fun x => if x ≤ 2 then 0 else x - 2) (fun y => ⟨y + 2, by simp only; split_ifs <;> omega⟩)
    ⟨rfl, rfl, by decide⟩
    (fun x => if x = 1 then 1 else if x ≤ 3 then 0 else x - 2)
    (fun y => ⟨if y ≤ 1 then y else y + 2, by simp only; split_ifs <;> omega⟩)
    ⟨rfl, rfl, by decide⟩

/-- `symmetric-infinite-classes`: as for all surjections. -/
theorem infClasses_independentPair : IndependentPair (model infClasses) :=
  symIdeal_independentPair infClasses 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (Equiv.swap 0 1).surjective (Equiv.swap 2 3).surjective
    (fun x => if x ≤ 2 then 0 else x - 2) (fun y => ⟨y + 2, by simp only; split_ifs <;> omega⟩)
    ⟨rfl, rfl, by decide⟩
    (fun x => if x = 1 then 1 else if x ≤ 3 then 0 else x - 2)
    (fun y => ⟨if y ≤ 1 then y else y + 2, by simp only; split_ifs <;> omega⟩)
    ⟨rfl, rfl, by decide⟩

/-- `symmetric-collapse-pair`: the points `2, 3, 4, 5`, outside the fixed pair. -/
theorem collapsePair_independentPair : IndependentPair (model collapsePair) :=
  symIdeal_independentPair collapsePair 2 3 4 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)
    (Or.inl ⟨swap_bij 2 3, Or.inl ⟨Equiv.swap_apply_of_ne_of_ne (by decide) (by decide),
      Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)⟩⟩)
    (Or.inl ⟨swap_bij 4 5, Or.inl ⟨Equiv.swap_apply_of_ne_of_ne (by decide) (by decide),
      Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)⟩⟩)
    (fun x => if x ≤ 4 then 0 else x - 4)
    (Or.inr ⟨fun y => ⟨y + 4, by simp only; split_ifs <;> omega⟩, rfl⟩)
    ⟨rfl, rfl, by decide⟩
    (fun x => if x = 3 then 1 else if x ≤ 5 then 0 else x - 4)
    (Or.inr ⟨fun y => by
      rcases y with _ | _ | y
      · exact ⟨0, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨y + 6, by simp only; split_ifs <;> omega⟩, rfl⟩)
    ⟨rfl, rfl, by decide⟩

/-- `symmetric-range-gap`: the points `1, 2, 3, 4`, other than `0`. -/
theorem rangeGap_independentPair : IndependentPair (model rangeGap) :=
  symIdeal_independentPair rangeGap 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)
    (Or.inl ⟨swap_bij 1 2, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)⟩)
    (Or.inl ⟨swap_bij 3 4, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)⟩)
    (fun x => if x ≤ 3 then 1 else 2) (Or.inr fun x => by simp only; split_ifs <;> omega)
    ⟨rfl, rfl, by decide⟩
    (fun x => if x = 2 then 2 else 1) (Or.inr fun x => by simp only; split_ifs <;> omega)
    ⟨rfl, rfl, by decide⟩

theorem swap_zero_iff {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (x : ℕ) : Equiv.swap a b x = 0 ↔ x = 0 := by
  constructor
  · intro h
    by_contra hx
    have : Equiv.swap a b x ≠ 0 := by
      rw [Equiv.swap_apply_def]; split_ifs <;> omega
    exact this h
  · rintro rfl; exact Equiv.swap_apply_of_ne_of_ne (Ne.symm ha) (Ne.symm hb)

/-- `symmetric-range-gap-without-actuality`: as for the range gap. -/
theorem rangeGapNoAct_independentPair : IndependentPair (model rangeGapNoAct) :=
  symIdeal_independentPair rangeGapNoAct 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)
    (Or.inl ⟨(Equiv.swap 1 2).surjective, swap_zero_iff (by decide) (by decide)⟩)
    (Or.inl ⟨(Equiv.swap 3 4).surjective, swap_zero_iff (by decide) (by decide)⟩)
    (fun x => if x ≤ 3 then 1 else 2) (Or.inr fun x => by simp only; split_ifs <;> omega)
    ⟨rfl, rfl, by decide⟩
    (fun x => if x = 2 then 2 else 1) (Or.inr fun x => by simp only; split_ifs <;> omega)
    ⟨rfl, rfl, by decide⟩

/-! ### `actuality-contingent` in the one-object bases -/

/-- **`actuality-contingent`** in the model of a one-object base whose symmetry group is pinned
down by a finite set, with an arrow `k` after which no arrow is a symmetry: the symmetry group is
the actual-world proposition (true, and below every truth, a true proposition containing every
symmetry), and every world `h` sees `h ≫ k`, outside it. -/
theorem symIdeal_actualityContingent (B : SymIdeal.Base) (hpin : B.toSym.SymmetryGroupPinned)
    (k : ℕ → ℕ) (hk : B.Arr k) (hks : ∀ h : ℕ → ℕ, B.Arr h → ¬ B.Sym (k ∘ h)) :
    ActualityContingent (model B) := by
  obtain ⟨a, ha⟩ := (SymBase.mem_range_iff (S := B.toSym) .t B.toSym.groupProp).2
    ⟨hpin, SymBase.groupProp_sym⟩
  have ha' : (model B).incl .t (model B).W₀ a = B.toSym.groupProp := ha
  have hact : IsActualProp (model B) a := by
    refine ⟨?_, fun p hp => ?_⟩
    · show (⟨star B, PUnit.unit, 𝟙 (star B)⟩ : Tuple (model B).inner .t (star B)) ∈ (model B).incl .t (model B).W₀ a
      rw [ha']; exact ⟨𝟙 _, B.toSym.G_id _, rfl⟩
    · rw [ha']
      rintro _ ⟨g, hg, rfl⟩
      exact Premodel.Sym.at_id (symIdeal_domSym .t (star B) p) PUnit.unit hg hp
  have hnec : ∀ {V : B.cat.Ob} (h : (model B).W₀ ⟶ V), ∃ (U : B.cat.Ob) (k' : V ⟶ U),
      (⟨U, PUnit.unit, h ≫ k'⟩ : Tuple (model B).inner .t (model B).W₀) ∉ (model B).incl .t (model B).W₀ a := by
    intro V h
    refine ⟨star B, FunCat.arr (F := B.cat) (i := V) (j := star B) k hk, ?_⟩
    rw [ha']
    rintro ⟨g, hg, he⟩
    have he2 : h ≫ FunCat.arr (F := B.cat) (i := V) (j := star B) k hk = g :=
      (Prod.mk.inj (eq_of_heq (Sigma.mk.inj_iff.1 he).2)).2
    have : FunCat.fn g = k ∘ FunCat.fn h := by rw [← he2]; rfl
    exact hks (FunCat.fn h) h.2 (this ▸ hg)
  refine ⟨a, hact, hnec, ?_⟩
  obtain ⟨U, k', hk'⟩ := hnec (𝟙 (model B).W₀)
  exact ⟨U, 𝟙 _ ≫ k', fun H => hk' (by simpa [Intension.True, Intension.mem_map] using H)⟩

/-- `symmetric-collapse-pair`: after `x ↦ x - 1`, which collapses `0` and `1`, no arrow is a
symmetry (a pair-preserving permutation sends `0, 1` into `{0, 1}`). -/
theorem collapsePair_actualityContingent : ActualityContingent (model collapsePair) :=
  symIdeal_actualityContingent collapsePair collapsePair_symmetryGroupPinned (fun x => x - 1)
    (Or.inr ⟨fun y => ⟨y + 1, by simp⟩, rfl⟩) (fun h hh hs => by
      have hinj := hs.1.1
      rcases hh with ⟨-, h01⟩ | ⟨-, h01⟩
      · have e : (fun x => x - 1) (h 0) = (fun x => x - 1) (h 1) := by
          rcases h01 with ⟨e0, e1⟩ | ⟨e0, e1⟩ <;> simp [e0, e1]
        exact absurd (hinj e) (by decide)
      · exact absurd (hinj (show (fun x => x - 1) (h 0) = (fun x => x - 1) (h 1) by rw [h01])) (by decide))

/-- `symmetric-range-gap`: after the constant `1`, which omits `0`, no arrow is a symmetry. -/
theorem rangeGap_actualityContingent : ActualityContingent (model rangeGap) :=
  symIdeal_actualityContingent rangeGap rangeGap_symmetryGroupPinned (fun _ => 1)
    (Or.inr fun _ => one_ne_zero) (fun h _ hs => absurd (hs.1.1 (a₁ := 0) (a₂ := 1) rfl) (by decide))

/-- **`irreversible-arrow`** in the model of a one-object base whose symmetry group is pinned down
by a finite set, at a non-injective arrow `k`: no composite with it is injective, so none is a
symmetry. -/
theorem symIdeal_irreversibleArrow (B : SymIdeal.Base) (hpin : B.toSym.SymmetryGroupPinned)
    (k : ℕ → ℕ) (hk : B.Arr k) (hni : ¬ Function.Injective k) : IrreversibleArrow (model B) := by
  obtain ⟨a, ha⟩ := (SymBase.mem_range_iff (S := B.toSym) .t B.toSym.groupProp).2
    ⟨hpin, SymBase.groupProp_sym⟩
  have ha' : (model B).incl .t (model B).W₀ a = B.toSym.groupProp := ha
  refine ⟨a, ?_, star B, FunCat.arr (F := B.cat) (i := star B) (j := star B) k hk, fun U j => ?_⟩
  · refine ⟨?_, fun p hp => ?_⟩
    · show (⟨star B, PUnit.unit, 𝟙 (star B)⟩ : Tuple (model B).inner .t (star B)) ∈ (model B).incl .t (model B).W₀ a
      rw [ha']; exact ⟨𝟙 _, B.toSym.G_id _, rfl⟩
    · rw [ha']
      rintro _ ⟨g, hg, rfl⟩
      exact Premodel.Sym.at_id (symIdeal_domSym .t (star B) p) PUnit.unit hg hp
  · rw [ha']
    rintro ⟨g, hg, he⟩
    have he2 : FunCat.arr (F := B.cat) (i := star B) (j := star B) k hk ≫ j = g :=
      (Prod.mk.inj (eq_of_heq (Sigma.mk.inj_iff.1 he).2)).2
    have : FunCat.fn g = FunCat.fn j ∘ k := by rw [← he2]; rfl
    exact hni (Function.Injective.of_comp (f := FunCat.fn j) (this ▸ (B.sym_bij hg).1))

theorem collapsePair_irreversibleArrow : IrreversibleArrow (model collapsePair) :=
  symIdeal_irreversibleArrow collapsePair collapsePair_symmetryGroupPinned (fun x => x - 1)
    (Or.inr ⟨fun y => ⟨y + 1, by simp⟩, rfl⟩) (fun h => absurd (@h 0 1 rfl) (by decide))

theorem rangeGap_irreversibleArrow : IrreversibleArrow (model rangeGap) :=
  symIdeal_irreversibleArrow rangeGap rangeGap_symmetryGroupPinned (fun _ => 1)
    (Or.inr fun _ => one_ne_zero) (fun h => absurd (@h 0 1 rfl) (by decide))

/-! ### Bases with several objects -/

section several

variable (S : SymBase)

/-- The pattern `f a = f b = f c ≠ f d`, for a function between any two sets. -/
def patX {X Y : Type} (a b c d : X) (f : X → Y) : Prop := f a = f b ∧ f b = f c ∧ f c ≠ f d

/-- The proposition of the arrows out of the base with a pattern. -/
def patPropX (a b c d : S.F.X S.W₀) : Intension (SymT S.F.De S.G S.J) .t S.W₀ :=
  {t | patX a b c d (FunCat.fn t.2.2)}

theorem symBase_injective {V : S.F.Ob} {g : V ⟶ V} (hg : g ∈ S.G V) : Function.Injective (FunCat.fn g) := by
  obtain ⟨g', -, e, -⟩ := S.G_inv V g hg
  intro x y hxy
  have h := congrArg FunCat.fn e
  have hx : FunCat.fn g' (FunCat.fn g x) = x := congrFun h x
  have hy : FunCat.fn g' (FunCat.fn g y) = y := congrFun h y
  rw [← hx, ← hy, hxy]

theorem patPropX_mem (a b c d : S.F.X S.W₀) :
    patPropX S a b c d ∈ Set.range (S.model.incl .t S.W₀) := by
  refine (SymBase.mem_range_iff (S := S) .t (patPropX S a b c d)).2 ⟨⟨{a, b, c, d},
    (((Set.finite_singleton d).insert c).insert b).insert a, ?_⟩, ?_⟩
  · intro V h i hhi
    ext ⟨U, ⟨⟩, j⟩
    show patX a b c d (FunCat.fn j ∘ FunCat.fn h) ↔ patX a b c d (FunCat.fn j ∘ FunCat.fn i)
    have ea : FunCat.fn h a = FunCat.fn i a := hhi a (by simp)
    have eb : FunCat.fn h b = FunCat.fn i b := hhi b (by simp)
    have ec : FunCat.fn h c = FunCat.fn i c := hhi c (by simp)
    have ed : FunCat.fn h d = FunCat.fn i d := hhi d (by simp)
    simp only [patX, Function.comp_apply, ea, eb, ec, ed]
  · rintro V ⟨⟩ k g hg ⟨e1, e2, e3⟩
    show patX a b c d (FunCat.fn g ∘ FunCat.fn k)
    exact ⟨congrArg (FunCat.fn g) e1, congrArg (FunCat.fn g) e2,
      fun e => e3 (symBase_injective S hg e)⟩

/-- **`independent-pair` in the model of a base**, from four points of the base object, two
arrows from it to itself acting there as the transpositions `(a b)` and `(c d)`, and arrows out
of it with the patterns of `p` and of `q`. -/
theorem symBase_independentPair (a b c d : S.F.X S.W₀) (σ τ : S.W₀ ⟶ S.W₀)
    (hσa : FunCat.fn σ a = b) (hσb : FunCat.fn σ b = a) (hσc : FunCat.fn σ c = c) (hσd : FunCat.fn σ d = d)
    (hτa : FunCat.fn τ a = a) (hτb : FunCat.fn τ b = b) (hτc : FunCat.fn τ c = d) (hτd : FunCat.fn τ d = c)
    {V₁ : S.F.Ob} (f₁ : S.W₀ ⟶ V₁) (h₁ : patX a b c d (FunCat.fn f₁))
    {V₂ : S.F.Ob} (f₂ : S.W₀ ⟶ V₂) (h₂ : patX a c d b (FunCat.fn f₂)) :
    IndependentPair S.model := by
  obtain ⟨p, hp⟩ := patPropX_mem S a b c d
  obtain ⟨q, hq⟩ := patPropX_mem S a c d b
  have hp' : S.model.incl .t S.model.W₀ p = patPropX S a b c d := hp
  have hq' : S.model.incl .t S.model.W₀ q = patPropX S a c d b := hq
  refine ⟨p, q, ?_, ?_, ?_, ⟨S.W₀, 𝟙 _, σ, ?_, ?_⟩, ⟨S.W₀, 𝟙 _, τ, ?_, ?_⟩⟩
  · rw [hp']; exact ⟨⟨V₁, PUnit.unit, f₁⟩, h₁⟩
  · rw [hq']; exact ⟨⟨V₂, PUnit.unit, f₂⟩, h₂⟩
  · rw [hp', hq']
    exact Set.disjoint_left.2 fun t h1 h2 => h1.2.2 h2.2.1
  · rw [hp']
    ext ⟨U, ⟨⟩, j⟩
    show patX a b c d (FunCat.fn j ∘ id) ↔ patX a b c d (FunCat.fn j ∘ FunCat.fn σ)
    simp only [patX, Function.comp_apply, id_eq, hσa, hσb, hσc, hσd]
    exact ⟨fun ⟨e1, e2, e3⟩ => ⟨e1.symm, e1.trans e2, e3⟩, fun ⟨e1, e2, e3⟩ => ⟨e1.symm, e1.trans e2, e3⟩⟩
  · rw [hq']
    intro e
    have := congrArg (fun T => (⟨V₂, PUnit.unit, f₂⟩ : Tuple (SymT S.F.De S.G S.J) .t S.W₀) ∈ T) e
    simp only [eq_iff_iff] at this
    change patX a c d b (FunCat.fn f₂ ∘ id) ↔ patX a c d b (FunCat.fn f₂ ∘ FunCat.fn σ) at this
    obtain ⟨e1, -, -⟩ := this.1 h₂
    simp only [Function.comp_apply, hσa, hσc] at e1
    exact h₂.2.2 (h₂.2.1.symm.trans e1.symm)
  · rw [hq']
    ext ⟨U, ⟨⟩, j⟩
    show patX a c d b (FunCat.fn j ∘ id) ↔ patX a c d b (FunCat.fn j ∘ FunCat.fn τ)
    simp only [patX, Function.comp_apply, id_eq, hτa, hτb, hτc, hτd]
    exact ⟨fun ⟨e1, e2, e3⟩ => ⟨e1.trans e2, e2.symm, by rwa [← e2] at e3⟩,
      fun ⟨e1, e2, e3⟩ => ⟨e1.trans e2, e2.symm, by rw [e2]; exact e3⟩⟩
  · rw [hp']
    intro e
    have := congrArg (fun T => (⟨V₁, PUnit.unit, f₁⟩ : Tuple (SymT S.F.De S.G S.J) .t S.W₀) ∈ T) e
    simp only [eq_iff_iff] at this
    change patX a b c d (FunCat.fn f₁ ∘ id) ↔ patX a b c d (FunCat.fn f₁ ∘ FunCat.fn τ) at this
    obtain ⟨-, e2, -⟩ := this.1 h₁
    simp only [Function.comp_apply, hτb, hτc] at e2
    exact h₁.2.2 (h₁.2.1.symm.trans e2)

end several

/-- `symmetric-two-object-unpinned`: the points `0, 1, 2, 3` of the first object, the
transpositions there, and functions into the second object, every function being an arrow. -/
theorem twoBase_independentPair : IndependentPair twoBase.model :=
  symBase_independentPair twoBase (0 : ℕ) (1 : ℕ) (2 : ℕ) (3 : ℕ)
    (FunCat.arr (F := twoCat) (i := false) (j := false) (Equiv.swap (0 : ℕ) 1) (Equiv.swap (0 : ℕ) 1).bijective)
    (FunCat.arr (F := twoCat) (i := false) (j := false) (Equiv.swap (2 : ℕ) 3) (Equiv.swap (2 : ℕ) 3).bijective)
    (Equiv.swap_apply_left (0 : ℕ) 1) (Equiv.swap_apply_right (0 : ℕ) 1)
    (Equiv.swap_apply_of_ne_of_ne (α := ℕ) (by decide) (by decide))
    (Equiv.swap_apply_of_ne_of_ne (α := ℕ) (by decide) (by decide))
    (Equiv.swap_apply_of_ne_of_ne (α := ℕ) (by decide) (by decide))
    (Equiv.swap_apply_of_ne_of_ne (α := ℕ) (by decide) (by decide))
    (Equiv.swap_apply_left (2 : ℕ) 3) (Equiv.swap_apply_right (2 : ℕ) 3)
    (FunCat.arr (F := twoCat) (i := false) (j := true) (fun x : ℕ => (if x ≤ 2 then 0 else 1 : ℕ)) trivial)
    (show (0 : ℕ) = 0 ∧ (0 : ℕ) = 0 ∧ (0 : ℕ) ≠ 1 from ⟨rfl, rfl, by decide⟩)
    (FunCat.arr (F := twoCat) (i := false) (j := true) (fun x : ℕ => (if x = 1 then 1 else 0 : ℕ)) trivial)
    (show (0 : ℕ) = 0 ∧ (0 : ℕ) = 0 ∧ (0 : ℕ) ≠ 1 from ⟨rfl, rfl, by decide⟩)

/-- `symmetric-two-object-all-maps`: the points `0, 1, 2, 3`, every map being an arrow. -/
theorem allMapsBase_independentPair : IndependentPair allMapsBase.model :=
  symBase_independentPair allMapsBase (0 : ℕ) (1 : ℕ) (2 : ℕ) (3 : ℕ)
    (FunCat.arr (F := allMapsCat) (i := false) (j := false) (Equiv.swap (0 : ℕ) 1) trivial)
    (FunCat.arr (F := allMapsCat) (i := false) (j := false) (Equiv.swap (2 : ℕ) 3) trivial)
    (Equiv.swap_apply_left (0 : ℕ) 1) (Equiv.swap_apply_right (0 : ℕ) 1)
    (Equiv.swap_apply_of_ne_of_ne (α := ℕ) (by decide) (by decide))
    (Equiv.swap_apply_of_ne_of_ne (α := ℕ) (by decide) (by decide))
    (Equiv.swap_apply_of_ne_of_ne (α := ℕ) (by decide) (by decide))
    (Equiv.swap_apply_of_ne_of_ne (α := ℕ) (by decide) (by decide))
    (Equiv.swap_apply_left (2 : ℕ) 3) (Equiv.swap_apply_right (2 : ℕ) 3)
    (FunCat.arr (F := allMapsCat) (i := false) (j := false) (fun x : ℕ => (if x ≤ 2 then 0 else 1 : ℕ)) trivial)
    (show (0 : ℕ) = 0 ∧ (0 : ℕ) = 0 ∧ (0 : ℕ) ≠ 1 from ⟨rfl, rfl, by decide⟩)
    (FunCat.arr (F := allMapsCat) (i := false) (j := false) (fun x : ℕ => (if x = 1 then 1 else 0 : ℕ)) trivial)
    (show (0 : ℕ) = 0 ∧ (0 : ℕ) = 0 ∧ (0 : ℕ) ≠ 1 from ⟨rfl, rfl, by decide⟩)

theorem colour_swap_arr {y z : ℕ} (hy : 0 < y) (hz : 0 < z) :
    colourCat.Arr (i := (some 0 : Option ℕ)) (j := (some 0 : Option ℕ)) (Equiv.swap y z) :=
  ⟨(Equiv.swap y z).surjective, fun x hx => by
    have : x = 0 := Nat.le_zero.1 hx
    subst this
    show Equiv.swap y z 0 ≤ 0
    rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]⟩

/-- `symmetric-recurrent-colours`: the uncoloured points `1, 2, 3, 4` of the base object, whose
only coloured point is `0`. -/
theorem colourBase_independentPair : IndependentPair colourBase.model :=
  symBase_independentPair colourBase (1 : ℕ) (2 : ℕ) (3 : ℕ) (4 : ℕ)
    (FunCat.arr (F := colourCat) (i := some 0) (j := some 0) (Equiv.swap (1 : ℕ) 2) (colour_swap_arr (by omega) (by omega)))
    (FunCat.arr (F := colourCat) (i := some 0) (j := some 0) (Equiv.swap (3 : ℕ) 4) (colour_swap_arr (by omega) (by omega)))
    (Equiv.swap_apply_left (1 : ℕ) 2) (Equiv.swap_apply_right (1 : ℕ) 2)
    (Equiv.swap_apply_of_ne_of_ne (α := ℕ) (by decide) (by decide))
    (Equiv.swap_apply_of_ne_of_ne (α := ℕ) (by decide) (by decide))
    (Equiv.swap_apply_of_ne_of_ne (α := ℕ) (by decide) (by decide))
    (Equiv.swap_apply_of_ne_of_ne (α := ℕ) (by decide) (by decide))
    (Equiv.swap_apply_left (3 : ℕ) 4) (Equiv.swap_apply_right (3 : ℕ) 4)
    (FunCat.arr (F := colourCat) (i := some 0) (j := some 0)
      (fun x : ℕ => (if x = 0 then 0 else if x ≤ 3 then 1 else x - 2 : ℕ))
      ⟨fun y => by
        rcases y with _ | _ | y
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨y + 4, by simp only; split_ifs <;> omega⟩,
       fun x hx => by
        have : x = 0 := Nat.le_zero.1 hx
        subst this; show (0 : ℕ) ≤ 0; exact le_rfl⟩)
    (show (1 : ℕ) = 1 ∧ (1 : ℕ) = 1 ∧ (1 : ℕ) ≠ 2 from ⟨rfl, rfl, by decide⟩)
    (FunCat.arr (F := colourCat) (i := some 0) (j := some 0)
      (fun x : ℕ => (if x = 0 then 0 else if x = 2 then 2 else if x ≤ 4 then 1 else x - 2 : ℕ))
      ⟨fun y => by
        rcases y with _ | _ | _ | y
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨y + 5, by simp only; split_ifs <;> omega⟩,
       fun x hx => by
        have : x = 0 := Nat.le_zero.1 hx
        subst this; show (0 : ℕ) ≤ 0; exact le_rfl⟩)
    (show (1 : ℕ) = 1 ∧ (1 : ℕ) = 1 ∧ (1 : ℕ) ≠ 2 from ⟨rfl, rfl, by decide⟩)

/-! ### `actuality-contingent` in bases with several objects -/

/-- **`actuality-contingent`** in the model of a base whose symmetry group (at the base object) is
pinned down by a finite set, where every world `h` sees a world outside the group: the group is
the actual-world proposition. -/
theorem symBase_actualityContingent (S : SymBase) (hpin : S.SymmetryGroupPinned)
    (hnec : ∀ {V : S.F.Ob} (h : S.W₀ ⟶ V), ∃ (U : S.F.Ob) (k : V ⟶ U), ∀ g ∈ S.G S.W₀,
      (⟨U, PUnit.unit, h ≫ k⟩ : Tuple (SymT S.F.De S.G S.J) .t S.W₀) ≠ ⟨S.W₀, PUnit.unit, g⟩) :
    ActualityContingent S.model := by
  obtain ⟨a, ha⟩ := (SymBase.mem_range_iff (S := S) .t S.groupProp).2 ⟨hpin, SymBase.groupProp_sym⟩
  have ha' : S.model.incl .t S.model.W₀ a = S.groupProp := ha
  have hact : IsActualProp S.model a := by
    refine ⟨?_, fun p hp => ?_⟩
    · show (⟨S.W₀, PUnit.unit, 𝟙 S.W₀⟩ : Tuple S.model.inner .t S.W₀) ∈ S.model.incl .t S.model.W₀ a
      rw [ha']; exact ⟨𝟙 _, S.G_id _, rfl⟩
    · rw [ha']
      rintro _ ⟨g, hg, rfl⟩
      exact Premodel.Sym.at_id (symIdeal_domSym .t S.W₀ p) PUnit.unit hg hp
  have hnec' : ∀ {V : S.F.Ob} (h : S.model.W₀ ⟶ V), ∃ (U : S.F.Ob) (k : V ⟶ U),
      (⟨U, PUnit.unit, h ≫ k⟩ : Tuple S.model.inner .t S.model.W₀) ∉ S.model.incl .t S.model.W₀ a := by
    intro V h
    obtain ⟨U, k, hk⟩ := hnec h
    refine ⟨U, k, ?_⟩
    rw [ha']
    rintro ⟨g, hg, he⟩
    exact hk g hg he
  refine ⟨a, hact, hnec', ?_⟩
  obtain ⟨U, k, hk⟩ := hnec' (𝟙 S.model.W₀)
  exact ⟨U, 𝟙 _ ≫ k, fun H => hk (by simpa [Intension.True, Intension.mem_map] using H)⟩

/-- `symmetric-two-object-unpinned`: every world sees one at the second object. -/
theorem twoBase_actualityContingent : ActualityContingent twoBase.model :=
  symBase_actualityContingent twoBase two_symmetryGroupPinned fun {V} h =>
    ⟨true, FunCat.arr (F := twoCat) (i := V) (j := true) (fun _ => (0 : ℕ)) (by cases V <;> trivial),
      fun g _ e => by cases congrArg Sigma.fst e⟩

/-- `symmetric-collapse-pair-and-point`: every world sees the point. -/
theorem ptBase_actualityContingent : ActualityContingent ptBase.model :=
  symBase_actualityContingent ptBase pt_symmetryGroupPinned fun {V} h =>
    ⟨true, FunCat.arr (F := ptCat) (i := V) (j := true) (fun _ => ()) (by cases V <;> trivial),
      fun g _ e => by cases congrArg Sigma.fst e⟩

/-! ### The symmetry-constrained full models -/

section symFull

open SymFull

variable {M : Maps3}

/-- The permutations, as a proposition: the orbit of the identity. -/
abbrev permsProp (M : Maps3) := orbit (M := M) (ρ := .t) {PUnit.unit}

theorem permsProp_actual (a : (SymFull.model M).Dom (SymFull.model M).W₀ (.rel .t))
    (ha : (SymFull.model M).incl .t (SymFull.model M).W₀ a = permsProp M) : IsActualProp (SymFull.model M) a := by
  refine ⟨?_, fun p hp => ?_⟩
  · show (⟨star M, PUnit.unit, 𝟙 (star M)⟩ : Tuple (SymFull.model M).inner .t (star M)) ∈
      (SymFull.model M).incl .t (SymFull.model M).W₀ a
    rw [ha]; exact (mem_orbit_id (M := M) (ρ := .t) {PUnit.unit} PUnit.unit).2 rfl
  · rw [ha]
    rintro _ ⟨g, hg, ⟨⟩, -, rfl⟩
    exact Premodel.Sym.at_id (symIdeal_domSym .t (star M) p) PUnit.unit hg hp

theorem not_mem_permsProp {U : M.cat.Ob} (j : star M ⟶ U) (hj : ¬ Function.Bijective (FunCat.fn j)) :
    (⟨U, PUnit.unit, j⟩ : Tuple (SymFull.model M).inner .t (star M)) ∉ permsProp M := by
  rintro ⟨g, hg, ⟨⟩, -, he⟩
  obtain ⟨rfl, he⟩ := Sigma.mk.inj_iff.1 he
  have := (Prod.mk.inj (eq_of_heq he)).2
  subst this
  exact hj hg

/-- **`actuality-contingent`** in a symmetry-constrained full model with a constant arrow: the
permutations are the actual-world proposition, and every world sees the constant. -/
theorem symFull_actualityContingent (c : Fin 3) (hc : M.Arr (fun _ => c)) :
    ActualityContingent (SymFull.model M) := by
  obtain ⟨a, ha⟩ := orbit_mem (M := M) (ρ := .t) {PUnit.unit}
  have hnec : ∀ {V : M.cat.Ob} (h : (SymFull.model M).W₀ ⟶ V), ∃ (U : M.cat.Ob) (k : V ⟶ U),
      (⟨U, PUnit.unit, h ≫ k⟩ : Tuple (SymFull.model M).inner .t (SymFull.model M).W₀) ∉
        (SymFull.model M).incl .t (SymFull.model M).W₀ a := by
    intro V h
    refine ⟨star M, FunCat.arr (F := M.cat) (i := V) (j := star M) (fun _ => c) hc, ?_⟩
    rw [show (SymFull.model M).incl .t (SymFull.model M).W₀ a = permsProp M from ha]
    exact not_mem_permsProp _ fun hb => absurd (hb.1 (a₁ := (0 : Fin 3)) (a₂ := (1 : Fin 3)) rfl) (show (0 : Fin 3) ≠ 1 by decide)
  refine ⟨a, permsProp_actual a ha, hnec, ?_⟩
  obtain ⟨U, k, hk⟩ := hnec (𝟙 (SymFull.model M).W₀)
  exact ⟨U, 𝟙 _ ≫ k, fun H => hk (by simpa [Intension.True, Intension.mem_map] using H)⟩

/-- **`irreversible-arrow`** there: no composite with the constant is a permutation. -/
theorem symFull_irreversibleArrow (c : Fin 3) (hc : M.Arr (fun _ => c)) :
    IrreversibleArrow (SymFull.model M) := by
  obtain ⟨a, ha⟩ := orbit_mem (M := M) (ρ := .t) {PUnit.unit}
  refine ⟨a, permsProp_actual a ha, star M, FunCat.arr (F := M.cat) (i := star M) (j := star M) (fun _ => c) hc,
    fun U k => ?_⟩
  rw [show (SymFull.model M).incl .t (SymFull.model M).W₀ a = permsProp M from ha]
  exact not_mem_permsProp _ fun hb => absurd (hb.1 (a₁ := (0 : Fin 3)) (a₂ := (1 : Fin 3)) rfl) (show (0 : Fin 3) ≠ 1 by decide)

theorem allMaps_actualityContingent : ActualityContingent (SymFull.model allMaps) :=
  symFull_actualityContingent 0 trivial

theorem permsCollapses_actualityContingent : ActualityContingent (SymFull.model permsCollapses) :=
  symFull_actualityContingent 0 (Or.inr ⟨0, fun _ => rfl⟩)

theorem allMaps_irreversibleArrow : IrreversibleArrow (SymFull.model allMaps) :=
  symFull_irreversibleArrow 0 trivial

theorem permsCollapses_irreversibleArrow : IrreversibleArrow (SymFull.model permsCollapses) :=
  symFull_irreversibleArrow 0 (Or.inr ⟨0, fun _ => rfl⟩)

end symFull

section symFullPair

open SymFull

/-- The kernel pattern `f x = f y ≠ f z`. -/
abbrev ker3 (x y z : Fin 3) (f : Fin 3 → Fin 3) : Prop := f x = f y ∧ f y ≠ f z

/-- The arrows with a kernel pattern, as a proposition of a symmetry-constrained full model. -/
def kerProp (M : Maps3) (x y z : Fin 3) : Intension (SymT M.cat.De (perms M) (PinIdeal.fin _)) .t (star M) :=
  {t | ker3 x y z (FunCat.fn t.2.2)}

theorem kerProp_mem (M : Maps3) (x y z : Fin 3) : kerProp M x y z ∈ Set.range ((SymFull.model M).incl .t (star M)) :=
  (mem_range_symIncl M.cat.De (perms M) (PinIdeal.fin _) .t (star M) _).2 ⟨pinned_univ _, by
    rintro V ⟨⟩ k g hg ⟨e1, e2⟩
    exact ⟨congrArg (FunCat.fn g) e1, fun e => e2 (hg.1 e)⟩⟩

theorem ker3_swap01 (f : Fin 3 → Fin 3) : ker3 0 1 2 f ↔ ker3 0 1 2 (f ∘ Equiv.swap 0 1) := by
  unfold ker3
  simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne (show (2 : Fin 3) ≠ 0 by decide) (show (2 : Fin 3) ≠ 1 by decide)]
  exact ⟨fun ⟨e1, e2⟩ => ⟨e1.symm, e1 ▸ e2⟩, fun ⟨e1, e2⟩ => ⟨e1.symm, e1 ▸ e2⟩⟩

theorem ker3_swap02 (f : Fin 3 → Fin 3) : ker3 0 2 1 f ↔ ker3 0 2 1 (f ∘ Equiv.swap 0 2) := by
  unfold ker3
  simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne (show (1 : Fin 3) ≠ 0 by decide) (show (1 : Fin 3) ≠ 2 by decide)]
  exact ⟨fun ⟨e1, e2⟩ => ⟨e1.symm, e1 ▸ e2⟩, fun ⟨e1, e2⟩ => ⟨e1.symm, e1 ▸ e2⟩⟩

/-- `symmetry-constrained-full-all-maps`: `p` the maps with kernel `{{0, 1}, {2}}`, `q` those with
kernel `{{0, 2}, {1}}`; `k, l := 1`, `k' := (0 1)`, `l' := (0 2)`. -/
theorem allMaps_independentPair : IndependentPair (SymFull.model allMaps) := by
  obtain ⟨p, hp⟩ := kerProp_mem allMaps 0 1 2
  obtain ⟨q, hq⟩ := kerProp_mem allMaps 0 2 1
  have hp' : (SymFull.model allMaps).incl .t (SymFull.model allMaps).W₀ p = kerProp allMaps 0 1 2 := hp
  have hq' : (SymFull.model allMaps).incl .t (SymFull.model allMaps).W₀ q = kerProp allMaps 0 2 1 := hq
  let A : (Fin 3 → Fin 3) → (star allMaps ⟶ star allMaps) := fun f => FunCat.arr (F := allMaps.cat) f trivial
  let g₁ : Fin 3 → Fin 3 := fun i => if i = 2 then 1 else 0
  let g₂ : Fin 3 → Fin 3 := fun i => if i = 1 then 1 else 0
  refine ⟨p, q, ?_, ?_, ?_, ⟨star allMaps, 𝟙 _, A (Equiv.swap 0 1), ?_, ?_⟩,
    ⟨star allMaps, 𝟙 _, A (Equiv.swap 0 2), ?_, ?_⟩⟩
  · rw [hp']; exact ⟨⟨star allMaps, PUnit.unit, A g₁⟩, show ker3 0 1 2 g₁ by decide⟩
  · rw [hq']; exact ⟨⟨star allMaps, PUnit.unit, A g₂⟩, show ker3 0 2 1 g₂ by decide⟩
  · rw [hp', hq']
    exact Set.disjoint_left.2 fun t h1 h2 => h1.2 (h1.1.symm.trans h2.1)
  · rw [hp']
    ext ⟨U, ⟨⟩, j⟩
    exact ker3_swap01 (FunCat.fn j)
  · rw [hq']
    intro e
    have := congrArg (fun T => (⟨star allMaps, PUnit.unit, A g₂⟩ :
      Tuple (SymT allMaps.cat.De (perms allMaps) (PinIdeal.fin _)) .t (star allMaps)) ∈ T) e
    simp only [eq_iff_iff] at this
    change ker3 0 2 1 g₂ ↔ ker3 0 2 1 (g₂ ∘ Equiv.swap 0 1) at this
    exact absurd (this.1 (by decide)) (by decide)
  · rw [hq']
    ext ⟨U, ⟨⟩, j⟩
    exact ker3_swap02 (FunCat.fn j)
  · rw [hp']
    intro e
    have := congrArg (fun T => (⟨star allMaps, PUnit.unit, A g₁⟩ :
      Tuple (SymT allMaps.cat.De (perms allMaps) (PinIdeal.fin _)) .t (star allMaps)) ∈ T) e
    simp only [eq_iff_iff] at this
    change ker3 0 1 2 g₁ ↔ ker3 0 1 2 (g₁ ∘ Equiv.swap 0 2) at this
    exact absurd (this.1 (by decide)) (by decide)

end symFullPair

/-- `symmetric-collapse-pair-and-point`: as for the collapse pair, at `W₀`: the points
`2, 3, 4, 5`, the pair-preserving transpositions and collapsers, arrows `W₀ → W₀`. -/
theorem ptBase_independentPair : IndependentPair ptBase.model :=
  symBase_independentPair ptBase (2 : ℕ) (3 : ℕ) (4 : ℕ) (5 : ℕ)
    (FunCat.arr (F := ptCat) (i := false) (j := false) (Equiv.swap (2 : ℕ) 3)
      (Or.inl (Or.inl ⟨swap_bij 2 3, Or.inl ⟨Equiv.swap_apply_of_ne_of_ne (by decide) (by decide),
        Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)⟩⟩)))
    (FunCat.arr (F := ptCat) (i := false) (j := false) (Equiv.swap (4 : ℕ) 5)
      (Or.inl (Or.inl ⟨swap_bij 4 5, Or.inl ⟨Equiv.swap_apply_of_ne_of_ne (by decide) (by decide),
        Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)⟩⟩)))
    (Equiv.swap_apply_left (2 : ℕ) 3) (Equiv.swap_apply_right (2 : ℕ) 3)
    (Equiv.swap_apply_of_ne_of_ne (α := ℕ) (by decide) (by decide))
    (Equiv.swap_apply_of_ne_of_ne (α := ℕ) (by decide) (by decide))
    (Equiv.swap_apply_of_ne_of_ne (α := ℕ) (by decide) (by decide))
    (Equiv.swap_apply_of_ne_of_ne (α := ℕ) (by decide) (by decide))
    (Equiv.swap_apply_left (4 : ℕ) 5) (Equiv.swap_apply_right (4 : ℕ) 5)
    (FunCat.arr (F := ptCat) (i := false) (j := false) (fun x : ℕ => (if x ≤ 4 then 0 else x - 4 : ℕ))
      (Or.inl (Or.inr ⟨fun y => ⟨y + 4, by simp only; split_ifs <;> omega⟩, rfl⟩)))
    (show (0 : ℕ) = 0 ∧ (0 : ℕ) = 0 ∧ (0 : ℕ) ≠ 1 from ⟨rfl, rfl, by decide⟩)
    (FunCat.arr (F := ptCat) (i := false) (j := false)
      (fun x : ℕ => (if x = 3 then 1 else if x ≤ 5 then 0 else x - 4 : ℕ))
      (Or.inl (Or.inr ⟨fun y => by
        rcases y with _ | _ | y
        · exact ⟨0, rfl⟩
        · exact ⟨3, rfl⟩
        · exact ⟨y + 6, by simp only; split_ifs <;> omega⟩, rfl⟩)))
    (show (0 : ℕ) = 0 ∧ (0 : ℕ) = 0 ∧ (0 : ℕ) ≠ 1 from ⟨rfl, rfl, by decide⟩)

/-! ### The qualitative contrast -/

/-- At `W₀` every arrow is a symmetry, so the symmetry group is the arrows into `W₀`, pinned
down by the empty set. -/
theorem contrast_symmetryGroupPinned : contrastBase.SymmetryGroupPinned := by
  refine ⟨∅, Set.finite_empty, fun V h i _ => ?_⟩
  have key : ∀ (h : contrastBase.W₀ ⟶ V) {U : contrastCat.Ob} (j : V ⟶ U),
      (⟨U, PUnit.unit, h ≫ j⟩ : Tuple (SymT contrastBase.F.De contrastBase.G contrastBase.J) .t contrastBase.W₀) ∈
        contrastBase.groupProp ↔ U = W₀ := by
    intro h U j
    constructor
    · rintro ⟨g, -, he⟩
      exact congrArg Sigma.fst he
    · rintro rfl
      exact ⟨h ≫ j, trivial, rfl⟩
  ext ⟨U, ⟨⟩, j⟩
  simp only [Intension.mem_map]
  rw [key h j, key i j]

/-- `symmetric-qualitative-contrast`: every world sees one at `W₁`, outside the symmetries. -/
theorem contrast_actualityContingent : ActualityContingent contrast :=
  symBase_actualityContingent contrastBase contrast_symmetryGroupPinned fun {V} h =>
    ⟨W₁, FunCat.arr (F := contrastCat) (i := V) (j := W₁) id Function.bijective_id,
      fun g _ e => by cases congrArg Sigma.fst e⟩

/-- "The world is at `W₁` and its arrow sends `n` to `0`", in the qualitative contrast. -/
def contrastProp (n : ℕ) : Intension (SymT contrastBase.F.De contrastBase.G contrastBase.J) .t contrastBase.W₀ :=
  {t | t.1 = W₁ ∧ FunCat.fn t.2.2 n = (0 : ℕ)}

theorem contrastProp_mem (n : ℕ) : contrastProp n ∈ Set.range (contrast.incl .t contrastBase.W₀) := by
  refine (SymBase.mem_range_iff (S := contrastBase) .t (contrastProp n)).2 ⟨⟨{n}, Set.finite_singleton n, ?_⟩, ?_⟩
  · intro V h i hhi
    ext ⟨U, ⟨⟩, j⟩
    have e : FunCat.fn h n = FunCat.fn i n := hhi n rfl
    show (U = W₁ ∧ FunCat.fn j (FunCat.fn h n) = (0 : ℕ)) ↔ (U = W₁ ∧ FunCat.fn j (FunCat.fn i n) = (0 : ℕ))
    rw [e]
  · rintro V ⟨⟩ k g hg ⟨rfl, hk⟩
    have : g = 𝟙 _ := Set.mem_singleton_iff.1 hg
    subst this
    exact ⟨rfl, hk⟩

/-- `symmetric-qualitative-contrast`: among the arrows into `W₁`, `p := {h : h 0 = 0}` and
`q := {h : h 1 = 0}`; `k := (0 1)`, `k' := (0 1 2)`, `l := 1`, `l' := (0 2)`, arrows `W₀ → W₀`. -/
theorem contrast_independentPair : IndependentPair contrast := by
  obtain ⟨p, hp⟩ := contrastProp_mem 0
  obtain ⟨q, hq⟩ := contrastProp_mem 1
  have hp' : contrast.incl .t contrast.W₀ p = contrastProp 0 := hp
  have hq' : contrast.incl .t contrast.W₀ q = contrastProp 1 := hq
  let A : ∀ {V U : contrastCat.Ob}, Equiv.Perm ℕ → (V ⟶ U) := fun e =>
    FunCat.arr (F := contrastCat) e e.bijective
  let toW₁ : contrastBase.W₀ ⟶ W₁ := A (Equiv.refl ℕ)
  have alike : ∀ (n : ℕ) (k k' : contrastBase.W₀ ⟶ contrastBase.W₀), FunCat.fn k n = FunCat.fn k' n →
      Intension.map contrast.inner k (contrastProp n) = Intension.map contrast.inner k' (contrastProp n) := by
    intro n k k' e
    ext ⟨U, ⟨⟩, j⟩
    show (U = W₁ ∧ FunCat.fn j (FunCat.fn k n) = (0 : ℕ)) ↔ (U = W₁ ∧ FunCat.fn j (FunCat.fn k' n) = (0 : ℕ))
    rw [e]
  have unlike : ∀ (n : ℕ) (k k' : contrastBase.W₀ ⟶ contrastBase.W₀), FunCat.fn k n = (0 : ℕ) →
      FunCat.fn k' n ≠ (0 : ℕ) →
      Intension.map contrast.inner k (contrastProp n) ≠ Intension.map contrast.inner k' (contrastProp n) := by
    intro n k k' hk hk' e
    have := congrArg (fun T => (⟨W₁, PUnit.unit, toW₁⟩ : Tuple contrast.inner .t contrastBase.W₀) ∈ T) e
    simp only [eq_iff_iff] at this
    change (W₁ = W₁ ∧ FunCat.fn k n = (0 : ℕ)) ↔ (W₁ = W₁ ∧ FunCat.fn k' n = (0 : ℕ)) at this
    exact hk' (this.1 ⟨rfl, hk⟩).2
  refine ⟨p, q, ?_, ?_, ?_, ⟨contrastBase.W₀, A (Equiv.swap 0 1), A (Equiv.swap (0 : ℕ) 1 * Equiv.swap 1 2), ?_, ?_⟩,
    ⟨contrastBase.W₀, 𝟙 _, A (Equiv.swap 0 2), ?_, ?_⟩⟩
  · rw [hp']; exact ⟨⟨W₁, PUnit.unit, toW₁⟩, rfl, rfl⟩
  · rw [hq']; exact ⟨⟨W₁, PUnit.unit, A (Equiv.swap 0 1)⟩, rfl, Equiv.swap_apply_right (0 : ℕ) 1⟩
  · rw [hp', hq']
    exact Set.disjoint_left.2 fun t h1 h2 =>
      absurd (t.2.2.2 |> fun hb => hb.1 (h1.2.trans h2.2.symm)) (by decide)
  · rw [hp']
    exact alike 0 _ _ (show Equiv.swap (0 : ℕ) 1 0 = (Equiv.swap (0 : ℕ) 1 * Equiv.swap 1 2 : Equiv.Perm ℕ) 0 by decide)
  · rw [hq']
    exact unlike 1 _ _ (show Equiv.swap (0 : ℕ) 1 1 = 0 by decide)
      (show (Equiv.swap (0 : ℕ) 1 * Equiv.swap 1 2 : Equiv.Perm ℕ) 1 ≠ 0 by decide)
  · rw [hq']
    exact alike 1 _ _ (show (1 : ℕ) = Equiv.swap (0 : ℕ) 2 1 by decide)
  · rw [hp']
    exact unlike 0 _ _ rfl (show Equiv.swap (0 : ℕ) 2 0 ≠ 0 by decide)

/-- "The world is at `W₁` and its arrow sends `n` to `0`", in the qualitative contrast. -/
def contrastPropW1 (n : ℕ) : Intension (SymT contrastBaseW₁.F.De contrastBaseW₁.G contrastBaseW₁.J) .t contrastBaseW₁.W₀ :=
  {t | t.1 = W₁ ∧ FunCat.fn t.2.2 n = (0 : ℕ)}

theorem contrastPropW1_mem (n : ℕ) : contrastPropW1 n ∈ Set.range (contrastBaseW₁.model.incl .t contrastBaseW₁.W₀) := by
  refine (SymBase.mem_range_iff (S := contrastBaseW₁) .t (contrastPropW1 n)).2 ⟨⟨{n}, Set.finite_singleton n, ?_⟩, ?_⟩
  · intro V h i hhi
    ext ⟨U, ⟨⟩, j⟩
    have e : FunCat.fn h n = FunCat.fn i n := hhi n rfl
    show (U = W₁ ∧ FunCat.fn j (FunCat.fn h n) = (0 : ℕ)) ↔ (U = W₁ ∧ FunCat.fn j (FunCat.fn i n) = (0 : ℕ))
    rw [e]
  · rintro V ⟨⟩ k g hg ⟨rfl, hk⟩
    have : g = 𝟙 _ := Set.mem_singleton_iff.1 hg
    subst this
    exact ⟨rfl, hk⟩

/-- `symmetric-qualitative-contrast-at-w1`: based at `W₁`, among the arrows into `W₁`, `p := {h : h 0 = 0}` and
`q := {h : h 1 = 0}`; `k := (0 1)`, `k' := (0 1 2)`, `l := 1`, `l' := (0 2)`, arrows `W₁ → W₁`. -/
theorem contrastW1_independentPair : IndependentPair contrastBaseW₁.model := by
  obtain ⟨p, hp⟩ := contrastPropW1_mem 0
  obtain ⟨q, hq⟩ := contrastPropW1_mem 1
  have hp' : contrastBaseW₁.model.incl .t contrastBaseW₁.model.W₀ p = contrastPropW1 0 := hp
  have hq' : contrastBaseW₁.model.incl .t contrastBaseW₁.model.W₀ q = contrastPropW1 1 := hq
  let A : ∀ {V U : contrastCat.Ob}, Equiv.Perm ℕ → (V ⟶ U) := fun e =>
    FunCat.arr (F := contrastCat) e e.bijective
  let toW₁ : contrastBaseW₁.W₀ ⟶ W₁ := A (Equiv.refl ℕ)
  have alike : ∀ (n : ℕ) (k k' : contrastBaseW₁.W₀ ⟶ contrastBaseW₁.W₀), FunCat.fn k n = FunCat.fn k' n →
      Intension.map contrastBaseW₁.model.inner k (contrastPropW1 n) = Intension.map contrastBaseW₁.model.inner k' (contrastPropW1 n) := by
    intro n k k' e
    ext ⟨U, ⟨⟩, j⟩
    show (U = W₁ ∧ FunCat.fn j (FunCat.fn k n) = (0 : ℕ)) ↔ (U = W₁ ∧ FunCat.fn j (FunCat.fn k' n) = (0 : ℕ))
    rw [e]
  have unlike : ∀ (n : ℕ) (k k' : contrastBaseW₁.W₀ ⟶ contrastBaseW₁.W₀), FunCat.fn k n = (0 : ℕ) →
      FunCat.fn k' n ≠ (0 : ℕ) →
      Intension.map contrastBaseW₁.model.inner k (contrastPropW1 n) ≠ Intension.map contrastBaseW₁.model.inner k' (contrastPropW1 n) := by
    intro n k k' hk hk' e
    have := congrArg (fun T => (⟨W₁, PUnit.unit, toW₁⟩ : Tuple contrastBaseW₁.model.inner .t contrastBaseW₁.W₀) ∈ T) e
    simp only [eq_iff_iff] at this
    change (W₁ = W₁ ∧ FunCat.fn k n = (0 : ℕ)) ↔ (W₁ = W₁ ∧ FunCat.fn k' n = (0 : ℕ)) at this
    exact hk' (this.1 ⟨rfl, hk⟩).2
  refine ⟨p, q, ?_, ?_, ?_, ⟨contrastBaseW₁.W₀, A (Equiv.swap 0 1), A (Equiv.swap (0 : ℕ) 1 * Equiv.swap 1 2), ?_, ?_⟩,
    ⟨contrastBaseW₁.W₀, 𝟙 _, A (Equiv.swap 0 2), ?_, ?_⟩⟩
  · rw [hp']; exact ⟨⟨W₁, PUnit.unit, toW₁⟩, rfl, rfl⟩
  · rw [hq']; exact ⟨⟨W₁, PUnit.unit, A (Equiv.swap 0 1)⟩, rfl, Equiv.swap_apply_right (0 : ℕ) 1⟩
  · rw [hp', hq']
    exact Set.disjoint_left.2 fun t h1 h2 =>
      absurd (t.2.2.2 |> fun hb => hb.1 (h1.2.trans h2.2.symm)) (by decide)
  · rw [hp']
    exact alike 0 _ _ (show Equiv.swap (0 : ℕ) 1 0 = (Equiv.swap (0 : ℕ) 1 * Equiv.swap 1 2 : Equiv.Perm ℕ) 0 by decide)
  · rw [hq']
    exact unlike 1 _ _ (show Equiv.swap (0 : ℕ) 1 1 = 0 by decide)
      (show (Equiv.swap (0 : ℕ) 1 * Equiv.swap 1 2 : Equiv.Perm ℕ) 1 ≠ 0 by decide)
  · rw [hq']
    exact alike 1 _ _ (show (1 : ℕ) = Equiv.swap (0 : ℕ) 2 1 by decide)
  · rw [hp']
    exact unlike 0 _ _ rfl (show Equiv.swap (0 : ℕ) 2 0 ≠ 0 by decide)

/-! ### The qualitative links -/

section links

open QualitativeLinks

/-- After the explicit collapse, no arrow is a symmetry: a symmetry or a collapser sends the
distinguished points `0`, `1` into `{0, 1}` or to one point, and the collapse merges `0` and `1`. -/
theorem links_collapse_after (h : QualitativeLinks.star ⟶ QualitativeLinks.star) : ¬ Sym (collapseFn ∘ FunCat.fn h) := by
  intro hs
  have e : collapseFn (FunCat.fn h (.point 0)) = collapseFn (FunCat.fn h (.point 1)) := by
    rcases h.2 with ⟨-, -, hp⟩ | ⟨-, -, hc⟩
    · rcases hp with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [a, b, collapseFn]
    · exact congrArg collapseFn hc
  exact absurd (hs.1.1 e) (by simp)

theorem links_actualityContingent : ActualityContingent base.model :=
  symBase_actualityContingent base symmetryGroupPinned fun {V} h => by
    obtain rfl : V = QualitativeLinks.star := Subsingleton.elim _ _
    refine ⟨QualitativeLinks.star, collapse, fun g hg e => ?_⟩
    have he2 : h ≫ collapse = g := (Prod.mk.inj (eq_of_heq (Sigma.mk.inj_iff.1 e).2)).2
    have : FunCat.fn g = collapseFn ∘ FunCat.fn h := by rw [← he2]; rfl
    exact links_collapse_after h (this ▸ hg)

theorem links_irreversibleArrow : IrreversibleArrow base.model := by
  obtain ⟨a, ha⟩ := (SymBase.mem_range_iff (S := base) .t base.groupProp).2 ⟨symmetryGroupPinned, SymBase.groupProp_sym⟩
  have ha' : base.model.incl .t base.model.W₀ a = base.groupProp := ha
  refine ⟨a, ?_, QualitativeLinks.star, collapse, fun U k => ?_⟩
  · refine ⟨?_, fun p hp => ?_⟩
    · show (⟨QualitativeLinks.star, PUnit.unit, 𝟙 QualitativeLinks.star⟩ : Tuple base.model.inner .t QualitativeLinks.star) ∈ base.model.incl .t base.model.W₀ a
      rw [ha']; exact ⟨𝟙 _, base.G_id _, rfl⟩
    · rw [ha']
      rintro _ ⟨g, hg, rfl⟩
      exact Premodel.Sym.at_id (symIdeal_domSym .t QualitativeLinks.star p) PUnit.unit hg hp
  · rw [ha']
    rintro ⟨g, hg, he⟩
    obtain rfl : U = QualitativeLinks.star := Subsingleton.elim _ _
    have he2 : collapse ≫ k = g := (Prod.mk.inj (eq_of_heq (Sigma.mk.inj_iff.1 he).2)).2
    have : FunCat.fn g = FunCat.fn k ∘ collapseFn := by rw [← he2]; rfl
    exact collapse_not_injective (Function.Injective.of_comp (f := FunCat.fn k) (this ▸ hg.1.1))

end links

end Classicism.Meta.Intensional.R3
