import Classicism.Models.R3Pair
import Classicism.Models.SymmetricIdeal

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

end Classicism.Meta.Intensional.R3
