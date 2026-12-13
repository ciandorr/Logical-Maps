import Classicism.Models.FrameMeets
import Classicism.Models.L6Meets
import Classicism.Models.QualitativeLinksMeets
import Classicism.Models.R5OldNewEntrances

/-!
# Topic conditions met by members of `symmetric-ideally-full` that had Lean models

Proofs, for members whose Lean model existed before this round, of topic conditions their records
say they meet and whose Lean proofs were missing:

* `infinitely-many-propositions-everywhere`: at every reachable object the propositions that an
  arrow collapses `aᵢ` and `bᵢ` are pairwise distinct when arrows separate the pairs
  (`infinite_props_at`, the argument of `SymBase.infinite_props_of_separable` at any object); for
  the qualitative contrast, the propositions `{h : cod h = W₁, h(0) = n}` (the record's), `W₁`'s
  symmetry group being trivial; for one-object members, `separable-collapses` at the base;
* `infinitely-many-individuals-everywhere`: every object's base is infinite;
* `finite-extension-properties-everywhere` (`SymBase.finiteExtensionPropertiesEverywhere`) and
  `finite-pinning` (finite pins everywhere);
* `directed-arrows-everywhere` for `symmetric-old-new-individuals`: every arrow leads to an injection
  into `E`, and two such have a common later world (`R5OldNew.common_after`).

cloud/r5-coalesced-symmetric (12 December 2026); Claude Opus 5.5 (Anthropic), prompted by Cian Dorr.
-/

namespace Classicism.Meta.Intensional.R5SymMeets

open CategoryTheory

/-! ### Collapse propositions at any object -/

section Generic

variable (S : SymBase)

/-- That an arrow out of `V` collapses `x` and `y`. -/
def collapseAt (V : S.F.Ob) (x y : S.F.X V) : Intension (SymT S.F.De S.G S.J) .t V :=
  {p | FunCat.fn p.2.2 x = FunCat.fn p.2.2 y}

theorem collapseAt_mem (V : S.F.Ob) (x y : S.F.X V) :
    collapseAt S V x y ∈ Set.range (S.model.incl .t V) := by
  refine (mem_range_symIncl S.F.De S.G S.J .t V _).2
    ⟨⟨{x, y}, S.J.finite (Set.toFinite _), fun U h i ha => ?_⟩, ?_⟩
  · have ex : FunCat.fn h x = FunCat.fn i x := ha x (by simp)
    have ey : FunCat.fn h y = FunCat.fn i y := ha y (by simp)
    ext ⟨T, ⟨⟩, k⟩
    show FunCat.fn k (FunCat.fn h x) = FunCat.fn k (FunCat.fn h y) ↔
      FunCat.fn k (FunCat.fn i x) = FunCat.fn k (FunCat.fn i y)
    rw [ex, ey]
  · rintro U ⟨⟩ k g _ (hk : FunCat.fn k x = FunCat.fn k y)
    show FunCat.fn g (FunCat.fn k x) = FunCat.fn g (FunCat.fn k y)
    rw [hk]

/-- **Separable collapses at an object give infinitely many propositions there.** -/
theorem infinite_props_at (V : S.F.Ob) (a b : ℕ → S.F.X V)
    (hab : ∀ i j, i ≠ j → ∃ U, ∃ k : V ⟶ U,
      FunCat.fn k (a i) = FunCat.fn k (b i) ∧ FunCat.fn k (a j) ≠ FunCat.fn k (b j)) :
    Infinite (S.model.Dom V (.rel .t)) := by
  choose f hf using fun i => collapseAt_mem S V (a i) (b i)
  refine Infinite.of_injective f fun i j e => ?_
  by_contra hij
  obtain ⟨U, k, h1, h2⟩ := hab i j hij
  have e' := congrArg (S.model.incl .t V) e
  rw [hf i, hf j] at e'
  have key := congrArg (fun A : Intension (SymT S.F.De S.G S.J) .t V => (⟨U, PUnit.unit, k⟩ : Tuple _ _ _) ∈ A) e'
  exact h2 ((Iff.of_eq key).1 h1)

end Generic

/-! ### `symmetric-two-object-unpinned` -/

namespace Two

open SymIdeal

theorem infinitelyManyIndividualsEverywhere : twoBase.model.InfinitelyManyIndividualsEverywhere :=
  fun {V} _ => by cases V <;> exact inferInstanceAs (Infinite ℕ)

/-- At the first object, the separable collapses; at the second, the pairs `2i, 2i + 1`, the
loops there being all functions, `twoCollapse i` among them. -/
theorem infinitelyManyPropositionsEverywhere : twoBase.model.InfinitelyManyPropositionsEverywhere := by
  intro V _
  cases V
  · exact SymBase.infinite_props_of_separable two_separable
  · refine infinite_props_at twoBase (true : Bool) (fun i => (2 * i : ℕ)) (fun i => (2 * i + 1 : ℕ))
      fun i j hij => ⟨(true : Bool), FunCat.arr (F := twoCat) (i := true) (j := true) (twoCollapse i) trivial,
        ?_, ?_⟩
    · show twoCollapse i (2 * i) = twoCollapse i (2 * i + 1)
      simp only [twoCollapse]; split_ifs <;> omega
    · show twoCollapse i (2 * j) ≠ twoCollapse i (2 * j + 1)
      simp only [twoCollapse]; split_ifs <;> omega

theorem finiteExtensionPropertiesEverywhere : twoBase.model.FiniteExtensionPropertiesEverywhere :=
  SymBase.finiteExtensionPropertiesEverywhere twoBase

end Two

/-! ### `symmetric-qualitative-contrast` and its evaluation at `W₁` -/

namespace Contrast

open SymIdeal

/-- The arrows out of `V` into `W₁` sending `0` to `n`. -/
def toW₁ (V : contrastCat.Ob) (n : ℕ) : Intension (SymT contrastCat.De contrastSyms (PinIdeal.fin _)) .t V :=
  {p | p.1 = W₁ ∧ FunCat.fn p.2.2 (0 : ℕ) = n}

theorem toW₁_mem (V : contrastCat.Ob) (n : ℕ) : toW₁ V n ∈ Set.range (contrastBase.model.incl .t V) := by
  refine (mem_range_symIncl contrastCat.De contrastSyms (PinIdeal.fin _) .t V _).2
    ⟨⟨{(0 : ℕ)}, Set.finite_singleton _, fun U h i ha => ?_⟩, ?_⟩
  · have e0 : FunCat.fn h (0 : ℕ) = FunCat.fn i (0 : ℕ) := ha (0 : ℕ) rfl
    ext ⟨T, ⟨⟩, k⟩
    show (T = W₁ ∧ FunCat.fn k (FunCat.fn h (0 : ℕ)) = n) ↔ (T = W₁ ∧ FunCat.fn k (FunCat.fn i (0 : ℕ)) = n)
    rw [e0]
  · rintro U ⟨⟩ k g hg ⟨hU, hk⟩
    subst hU
    have hg' : g = 𝟙 _ := Set.mem_singleton_iff.1 hg
    subst hg'
    exact ⟨rfl, hk⟩

/-- **Infinitely many propositions at either object.** -/
theorem infinite_props (V : contrastCat.Ob) : Infinite (contrastBase.model.Dom V (.rel .t)) := by
  choose f hf using toW₁_mem V
  refine Infinite.of_injective f fun i j e => ?_
  have e' := congrArg (contrastBase.model.incl .t V) e
  rw [hf i, hf j] at e'
  let k : V ⟶ W₁ := FunCat.arr (F := contrastCat) (i := V) (j := W₁) (Equiv.swap (0 : ℕ) i)
    (Equiv.swap (0 : ℕ) i).bijective
  have key := congrArg (fun A : Intension (SymT contrastCat.De contrastSyms (PinIdeal.fin _)) .t V =>
    (⟨W₁, PUnit.unit, k⟩ : Tuple _ _ _) ∈ A) e'
  have hk : FunCat.fn k (0 : ℕ) = i := Equiv.swap_apply_left (α := ℕ) 0 i
  have h1 : (⟨W₁, PUnit.unit, k⟩ : Tuple (SymT contrastCat.De contrastSyms (PinIdeal.fin _)) .t V) ∈ toW₁ V i :=
    ⟨rfl, hk⟩
  have h2 : FunCat.fn k (0 : ℕ) = j := ((Iff.of_eq key).1 h1).2
  exact hk.symm.trans h2

theorem infinitelyManyIndividualsEverywhere : contrastBase.model.InfinitelyManyIndividualsEverywhere :=
  fun {_} _ => inferInstanceAs (Infinite ℕ)

theorem infinitelyManyPropositionsEverywhere : contrastBase.model.InfinitelyManyPropositionsEverywhere :=
  fun {V} _ => infinite_props V

theorem finiteExtensionPropertiesEverywhere : contrastBase.model.FiniteExtensionPropertiesEverywhere :=
  SymBase.finiteExtensionPropertiesEverywhere contrastBase

theorem infinitelyManyIndividualsEverywhere_W₁ : contrastBaseW₁.model.InfinitelyManyIndividualsEverywhere :=
  fun {_} _ => inferInstanceAs (Infinite ℕ)

theorem infinitelyManyPropositionsEverywhere_W₁ : contrastBaseW₁.model.InfinitelyManyPropositionsEverywhere :=
  fun {V} _ => infinite_props V

theorem finiteExtensionPropertiesEverywhere_W₁ : contrastBaseW₁.model.FiniteExtensionPropertiesEverywhere :=
  SymBase.finiteExtensionPropertiesEverywhere contrastBaseW₁

end Contrast

/-! ### One-object members with separable collapses -/

theorem collapsePair_infinitelyManyPropositionsEverywhere :
    (SymIdeal.Base.toSym SymIdeal.collapsePair).model.InfinitelyManyPropositionsEverywhere :=
  Premodel.InfinitelyManyPropositions.everywhere (Premodel.oneObject_of_subsingleton _)
    (SymBase.infinite_props_of_separable SymIdeal.collapsePair_separable)

theorem rangeGap_infinitelyManyPropositionsEverywhere :
    (SymIdeal.Base.toSym SymIdeal.rangeGap).model.InfinitelyManyPropositionsEverywhere :=
  Premodel.InfinitelyManyPropositions.everywhere (Premodel.oneObject_of_subsingleton _)
    (SymBase.infinite_props_of_separable SymIdeal.rangeGap_separable)

theorem qualitativeLinks_infinitelyManyPropositionsEverywhere :
    QualitativeLinks.base.model.InfinitelyManyPropositionsEverywhere :=
  Premodel.InfinitelyManyPropositions.everywhere QualitativeLinks.oneObject
    (SymBase.infinite_props_of_separable QualitativeLinks.separable)

/-! ### `symmetric-recurrent-colours` -/

theorem colour_infinitelyManyIndividualsEverywhere :
    SymIdeal.colourBase.model.InfinitelyManyIndividualsEverywhere :=
  fun {_} _ => inferInstanceAs (Infinite ℕ)

theorem colour_finiteExtensionPropertiesEverywhere :
    SymIdeal.colourBase.model.FiniteExtensionPropertiesEverywhere :=
  SymBase.finiteExtensionPropertiesEverywhere SymIdeal.colourBase

/-! ### `symmetric-finite-compression-entrance` -/

theorem compression_infinitelyManyIndividualsEverywhere :
    (FiniteCompression.base FiniteCompression.A).model.InfinitelyManyIndividualsEverywhere :=
  fun {V} _ => by
    cases V
    · exact inferInstanceAs (Infinite (ℕ × ℕ))
    · exact inferInstanceAs (Infinite ((ℕ × ℕ) ⊕ FiniteCompression.Label))

theorem compression_finitePinning : (FiniteCompression.base FiniteCompression.A).FinitePinning :=
  fun _ _ h => h

theorem compression_finiteExtensionPropertiesEverywhere :
    (FiniteCompression.base FiniteCompression.A).model.FiniteExtensionPropertiesEverywhere :=
  SymBase.finiteExtensionPropertiesEverywhere _

/-! ### `symmetric-old-new-individuals` -/

namespace OldNewMeets

open OldNew

theorem infinitelyManyIndividualsEverywhere : OldNew.base.model.InfinitelyManyIndividualsEverywhere :=
  fun {V} _ => by
    cases V
    · exact inferInstanceAs (Infinite ℕ)
    · exact inferInstanceAs (Infinite (ℕ ⊕ ℕ))

theorem finiteExtensionPropertiesEverywhere : OldNew.base.model.FiniteExtensionPropertiesEverywhere :=
  SymBase.finiteExtensionPropertiesEverywhere OldNew.base

/-- An injection of each object into `ℕ`. -/
def toNat : ∀ V : Bool, OldNew.X V → ℕ
  | false => id
  | true => Sum.elim (fun n => 2 * n) (fun n => 2 * n + 1)

theorem toNat_injective : ∀ V : Bool, Function.Injective (toNat V)
  | false => Function.injective_id
  | true => by
    intro a b e
    cases a <;> cases b <;> simp only [toNat, Sum.elim_inl, Sum.elim_inr] at e <;>
      first | (congr 1; omega) | omega

/-- **`directed-arrows-everywhere`**: every arrow leads to an injection into `E`, and two such
have a common later world. -/
theorem directed_everywhere : OldNew.base.model.DirectedArrowsEverywhere := by
  intro V _ s t
  let aS : s.1 ⟶ OldNew.E := FunCat.arr (F := OldNew.cat) (i := s.1) (j := OldNew.E) (toNat s.1)
    ⟨toNat_injective s.1, by cases h : s.1 <;> trivial⟩
  let aT : t.1 ⟶ OldNew.E := FunCat.arr (F := OldNew.cat) (i := t.1) (j := OldNew.E) (toNat t.1)
    ⟨toNat_injective t.1, by cases h : t.1 <;> trivial⟩
  let s' : V ⟶ OldNew.E := s.2 ≫ aS
  let t' : V ⟶ OldNew.E := t.2 ≫ aT
  obtain ⟨c, d, hc, hd, e⟩ := R5OldNew.common_after (FunCat.fn s') (FunCat.fn t') s'.2.1 t'.2.1
  let cA : OldNew.E ⟶ OldNew.E := FunCat.arr (F := OldNew.cat) (i := OldNew.E) (j := OldNew.E) c ⟨hc, trivial⟩
  let dA : OldNew.E ⟶ OldNew.E := FunCat.arr (F := OldNew.cat) (i := OldNew.E) (j := OldNew.E) d ⟨hd, trivial⟩
  refine ⟨⟨OldNew.E, s' ≫ cA⟩, ⟨aS ≫ cA, (Category.assoc _ _ _).symm⟩, ⟨aT ≫ dA, ?_⟩⟩
  rw [← Category.assoc]
  exact FunCat.hom_ext e.symm

end OldNewMeets

end Classicism.Meta.Intensional.R5SymMeets
