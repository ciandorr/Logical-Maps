import Classicism.Models.R1Conditions
import Classicism.Models.R2Conditions
import Classicism.Models.R2Arrows
import Classicism.Models.L6Meets
import Classicism.Models.GluedFreeProduct
import Classicism.Models.ContingentBarcan
import Classicism.Models.FrameMeets
import Classicism.Models.R3Meets
import Classicism.Models.R3MeetsSym
import Classicism.Models.R5FiniteImageTarget
import Classicism.Models.R5PairedSites
import Classicism.Models.R6PointThree
import Classicism.Models.R6PointThreeForward
import Classicism.Models.SymTransposable

/-!
# Integration of round 3: models of one agent meeting conditions of another

Integration audit of round 3, 12 December 2026. Claude Opus 5.5 (Anthropic), prompted by Cian
Dorr. Each agent of round 3 wired its own models to the conditions it knew of; this file proves
conditions defined by one agent (R1, R2, R3) for models built by another (R4, R5, R6) or for older
models, preferring general lemmas.

- `Premodel.ideal_finitelyPinnedDomains`: **every ideally full model meets
  `finitely-pinned-domains`** (R1's predicate), with the individuals as the points. This covers the
  finite-support models (one object over a monoid on `ℕ`, and the two-object all-maps model).
- `irreversibleArrow_of_isolated`: `actual-world-isolated` and `actuality-contingent` give
  `irreversible-arrow` (R3's predicates): the actual-world propositions of the two are the same, and
  a world outside it sees only worlds outside it.
- `irreversibleArrow_monoid`: in the finite-support model over a monoid whose `{1}` is finitely
  pinned, a non-injective arrow is irreversible (nothing composed after it is the identity).
- `groupProp_pinned_of_all`: where every arrow from the base object to itself is a symmetry, the
  symmetry group is pinned down by `∅`.
- R2's arrow conditions for the full retract and the retract with two retractions, by cases on
  their few arrows (`comparable-free-arrows`, its `-everywhere` form,
  `uniquely-factored-free-arrows-everywhere`).
- `SymBase` with finitely many objects and individuals: R2's counting conditions
  (`finitely-many-arrows-everywhere`, `finitely-many-individuals-everywhere`,
  `boundedly-many-individuals`, `boundedly-many-propositions`).

None of these is in the namespace `Classicism.Map.Arguments`.
-/

namespace Classicism.Meta.Intensional

open CategoryTheory

/-! ### `finitely-pinned-domains` in every ideally full model -/

/-- **Every ideally full model meets `finitely-pinned-domains`**, with the individuals as the
points: every inner element is pinned down by a finite set (`ideal_inner_finPinned`), and every
intension pinned down by a finite set is inner (`ideal_pinned_inner`), symmetric or not. -/
theorem Premodel.ideal_finitelyPinnedDomains {C : Type} [SmallCategory C] {Sig : Signature}
    (De : C ⥤ Type) (W₀ : C) (ne : ∀ W : C, Nonempty (De.obj W))
    (I : ∀ c : Sig.Const, (IdealT De (Sig.typeOf c)).obj W₀) :
    (Premodel.ideal De W₀ ne I).FinitelyPinnedDomains := by
  refine ⟨De, fun ρ x => ?_, fun ρ F hF _ => Premodel.ideal_pinned_inner De ρ W₀ F hF⟩
  obtain ⟨N, hN, hp⟩ := Premodel.ideal_inner_finPinned De (.rel ρ) W₀ x
  refine ⟨N, hN, fun V h i ha => ?_⟩
  apply (Premodel.ideal De W₀ ne I).Incl_injective (.rel ρ) V
  rw [Premodel.Incl_map, Premodel.Incl_map]
  exact hp V h i ha

namespace IntegrationR3

open R3

/-! ### `irreversible-arrow` -/

section isolated

variable {Sig : Signature} {C : Type} [SmallCategory C] {A : Premodel Sig C}

/-- **`actual-world-isolated` and `actuality-contingent` give `irreversible-arrow`**: the actual-world
proposition is unique, so the two conditions speak of the same `a`; the evaluation point sees a
world outside `a`, and by isolation every world it sees lies outside `a` too. -/
theorem irreversibleArrow_of_isolated (hI : A.ActualWorldIsolated) (hC : ActualityContingent A) :
    IrreversibleArrow A := by
  obtain ⟨a, ha1, ha2, hiso⟩ := hI
  obtain ⟨b, hb, hnec, -⟩ := hC
  have hab : a = b := IsActualProp.unique ⟨ha1, ha2⟩ hb
  subst hab
  obtain ⟨U, k, hk⟩ := hnec (𝟙 A.W₀)
  refine ⟨a, hb, U, 𝟙 A.W₀ ≫ k, fun U' k' => hiso _ k' hk⟩

end isolated

section monoid

open MonoidModel

variable {M : Type} [Monoid M] [MulAction M ℕ]

/-- **`irreversible-arrow`** in the finite-support model over a monoid whose `{1}` is finitely
pinned, from a non-injective arrow `g`: `{1}` is the actual-world proposition, and `k * g = 1`
would make `g` injective. -/
@[elab_without_expected_type]
theorem irreversibleArrow_monoid (hpin : ActualWorldPinned M) (g : M)
    (hg : ¬ Function.Injective fun n : ℕ => g • n) : IrreversibleArrow (model M) := by
  obtain ⟨a, ha⟩ := exists_inner hpin
  have ha' : (model M).incl .t (model M).W₀ a = ({tup (1 : M)} : Prop' M) := ha
  have hact : IsActualProp (model M) a := by
    refine ⟨?_, fun p hp => ?_⟩
    · show (⟨star M, PUnit.unit, 𝟙 (star M)⟩ : Tuple (model M).inner .t (star M)) ∈ (model M).incl .t (model M).W₀ a
      rw [ha', tup_id]; rfl
    · rw [ha', Set.singleton_subset_iff, ← tup_id]; exact hp
  refine ⟨a, hact, star M, (g : star M ⟶ star M), fun U k hm => hg ?_⟩
  obtain rfl := monoid_obj_eq U
  rw [ha'] at hm
  have e := tup_injective (Set.mem_singleton_iff.1 hm)
  rw [SingleObj.comp_as_mul] at e
  have hk : ∀ z : ℕ, arrow k • (g • z) = z := fun z => by
    rw [← mul_smul]
    show (arrow k * g) • z = z
    rw [show arrow k * g = 1 from e, one_smul]
  intro x y hxy
  rw [← hk x, ← hk y]
  exact congrArg (arrow k • ·) hxy

end monoid

/-! ### Symmetric ideally full models -/

section symBase

variable (S : SymBase)

/-- A tuple at an arrow out of the base is in the symmetry group (as a proposition) only at the
base object. -/
theorem mem_groupProp_obj {U : S.F.Ob} {m : S.W₀ ⟶ U}
    (h : (⟨U, PUnit.unit, m⟩ : Tuple (SymT S.F.De S.G S.J) .t S.W₀) ∈ S.groupProp) : U = S.W₀ := by
  obtain ⟨g, -, he⟩ := h
  exact congrArg Sigma.fst he

/-- **Where every arrow from the base object to itself is a symmetry, the symmetry group is
pinned down by `∅`**: a tuple is in it just when its arrow ends at the base object. -/
theorem groupProp_pinned_of_all (hall : ∀ g : S.W₀ ⟶ S.W₀, g ∈ S.G S.W₀) :
    S.SymmetryGroupPinned := by
  have key : ∀ {U : S.F.Ob} (m : S.W₀ ⟶ U),
      (⟨U, PUnit.unit, m⟩ : Tuple (SymT S.F.De S.G S.J) .t S.W₀) ∈ S.groupProp ↔ U = S.W₀ := by
    intro U m
    refine ⟨mem_groupProp_obj S, fun e => ?_⟩
    subst e
    exact ⟨m, hall m, rfl⟩
  refine ⟨∅, Set.finite_empty, fun V h i _ => ?_⟩
  ext ⟨U, ⟨⟩, k⟩
  show (⟨U, PUnit.unit, h ≫ k⟩ : Tuple (SymT S.F.De S.G S.J) .t S.W₀) ∈ S.groupProp ↔
    (⟨U, PUnit.unit, i ≫ k⟩ : Tuple (SymT S.F.De S.G S.J) .t S.W₀) ∈ S.groupProp
  rw [key, key]

end symBase

/-! ### Counting in a symmetric ideally full model with finitely many objects and individuals -/

section finiteBase

variable (S : SymBase) [Finite S.F.Ob] (hX : ∀ i, Finite (S.F.X i))
include hX

omit [Finite S.F.Ob] in
theorem symBase_finite_hom (V U : S.F.Ob) : Finite (V ⟶ U) := by
  have := hX V
  have := hX U
  have : Finite (S.F.X V → S.F.X U) := inferInstance
  exact Subtype.finite

/-- `finitely-many-arrows-everywhere`. -/
theorem symBase_finitelyManyArrowsEverywhere : S.model.FinitelyManyArrowsEverywhere :=
  Premodel.finitelyManyArrowsEverywhere_of_finite _ inferInstance (symBase_finite_hom S hX)

omit [Finite S.F.Ob] in
/-- `finitely-many-individuals-everywhere`. -/
theorem symBase_finitelyManyIndividualsEverywhere : S.model.FinitelyManyIndividualsEverywhere :=
  Premodel.finitelyManyIndividualsEverywhere_of S.model fun V : S.F.Ob => hX V

/-- `boundedly-many-propositions`. -/
theorem symBase_boundedlyManyPropositions : S.model.BoundedlyManyPropositions :=
  Premodel.boundedlyManyPropositions_of_finitelyManyArrows _ (symBase_finitelyManyArrowsEverywhere S hX)

/-- `boundedly-many-individuals`: the largest of the finitely many objects' numbers of
individuals. -/
theorem symBase_boundedlyManyIndividuals : S.model.BoundedlyManyIndividuals := by
  have := Fintype.ofFinite S.F.Ob
  refine ⟨Finset.univ.sup fun V : S.F.Ob => Nat.card (S.F.X V), fun {V} (_ : S.W₀ ⟶ V) => ⟨hX V, ?_⟩⟩
  exact Finset.le_sup (f := fun V : S.F.Ob => Nat.card (S.F.X V)) (Finset.mem_univ V)

end finiteBase

/-! ### Instances -/

section instances

/-- `symmetry-constrained-full-point-and-three`: finitely many arrows everywhere. -/
theorem pointThree_finitelyManyArrowsEverywhere :
    R6PointThree.model.FinitelyManyArrowsEverywhere :=
  symBase_finitelyManyArrowsEverywhere R6PointThree.ptBase R6PointThree.r6_finite_X

theorem pointThree_finitelyManyIndividualsEverywhere :
    R6PointThree.model.FinitelyManyIndividualsEverywhere :=
  symBase_finitelyManyIndividualsEverywhere R6PointThree.ptBase R6PointThree.r6_finite_X

theorem pointThree_boundedlyManyIndividuals : R6PointThree.model.BoundedlyManyIndividuals :=
  symBase_boundedlyManyIndividuals R6PointThree.ptBase R6PointThree.r6_finite_X

theorem pointThree_boundedlyManyPropositions : R6PointThree.model.BoundedlyManyPropositions :=
  symBase_boundedlyManyPropositions R6PointThree.ptBase R6PointThree.r6_finite_X

/-- The forward form: the same, on the same sets. -/
theorem pointThreeForward_finitelyManyArrowsEverywhere :
    R6PointThreeForward.model.FinitelyManyArrowsEverywhere :=
  symBase_finitelyManyArrowsEverywhere R6PointThreeForward.fwdBase R6PointThreeForward.fwd_finite_X

theorem pointThreeForward_finitelyManyIndividualsEverywhere :
    R6PointThreeForward.model.FinitelyManyIndividualsEverywhere :=
  symBase_finitelyManyIndividualsEverywhere R6PointThreeForward.fwdBase R6PointThreeForward.fwd_finite_X

theorem pointThreeForward_boundedlyManyIndividuals :
    R6PointThreeForward.model.BoundedlyManyIndividuals :=
  symBase_boundedlyManyIndividuals R6PointThreeForward.fwdBase R6PointThreeForward.fwd_finite_X

theorem pointThreeForward_boundedlyManyPropositions :
    R6PointThreeForward.model.BoundedlyManyPropositions :=
  symBase_boundedlyManyPropositions R6PointThreeForward.fwdBase R6PointThreeForward.fwd_finite_X

/-- `symmetric-two-object-unpinned`: `irreversible-arrow`. -/
theorem twoBase_irreversibleArrow : IrreversibleArrow SymIdeal.twoBase.model :=
  irreversibleArrow_of_isolated SymIdeal.two_actualWorldIsolated twoBase_actualityContingent

/-- `symmetric-collapse-pair-and-point`: `irreversible-arrow`. -/
theorem ptBase_irreversibleArrow : IrreversibleArrow SymIdeal.ptBase.model :=
  irreversibleArrow_of_isolated SymIdeal.pt_actualWorldIsolated ptBase_actualityContingent

/-- `symmetric-collapse-pair-and-point`: the point has one individual. -/
theorem ptBase_finitelyManyIndividualsSomewhere :
    SymIdeal.ptBase.model.FinitelyManyIndividualsSomewhere :=
  ⟨true, FunCat.arr (F := SymIdeal.ptCat) (i := false) (j := true) (fun _ => ()) trivial,
    inferInstanceAs (Finite Unit)⟩

/-- `symmetric-two-object-all-maps`: the point has one individual. -/
theorem allMapsBase_finitelyManyIndividualsSomewhere :
    SymIdeal.allMapsBase.model.FinitelyManyIndividualsSomewhere :=
  ⟨true, FunCat.arr (F := SymIdeal.allMapsCat) (i := false) (j := true) (fun _ => ()) trivial,
    inferInstanceAs (Finite Unit)⟩

/-- The finite-support models over `mono01`, `monoSurj01`, `pow2`, `shifts`: `irreversible-arrow`. -/
theorem mono01_irreversibleArrow : IrreversibleArrow (MonoidModel.model Monoids.mono01) :=
  irreversibleArrow_monoid (MonoidModel.actualWorldPinned_of_onePinned _ Monoids.Mono01.onePinned)
    Monoids.Mono01.zero Monoids.Mono01.zero_not_injective

theorem monoSurj01_irreversibleArrow : IrreversibleArrow (MonoidModel.model Monoids.monoSurj01) :=
  irreversibleArrow_monoid (MonoidModel.actualWorldPinned_of_onePinned _ Monoids.MonoSurj01.onePinned)
    Monoids.MonoSurj01.half Monoids.MonoSurj01.half_not_injective

theorem pow2_irreversibleArrow : IrreversibleArrow (MonoidModel.model Monoids.pow2) :=
  irreversibleArrow_monoid (MonoidModel.actualWorldPinned_of_onePinned _ Monoids.Pow2.onePinned)
    (Monoids.Pow2.f 1) Monoids.Pow2.f_one_not_injective

theorem shifts_irreversibleArrow : IrreversibleArrow (MonoidModel.model Monoids.shifts) :=
  irreversibleArrow_monoid (MonoidModel.actualWorldPinned_of_onePinned _ Monoids.Shifts.onePinned)
    (Monoids.Shifts.k 1) Monoids.Shifts.k_one_not_injective

/-- `symmetric-finite-image-target`: every arrow from the first object to itself is a symmetry, so
the group is pinned down by `∅`; every world sees the constant map into the second object. -/
theorem fit_actualityContingent : ActualityContingent R5FIT.base.model :=
  symBase_actualityContingent R5FIT.base
    (groupProp_pinned_of_all R5FIT.base fun g => (g.2 : Function.Bijective (FunCat.fn g)))
    fun {V} _ => ⟨true, FunCat.arr (F := R5FIT.cat) (i := V) (j := true) (fun _ => (0 : ℕ))
      (R5FIT.const_arr V), fun _ _ e => by cases congrArg Sigma.fst e⟩

/-- `symmetric-finite-image-target`: `independent-pair`, as for `symmetric-two-object-unpinned`:
the points `0, 1, 2, 3`, the transpositions, and maps into the second object. -/
theorem fit_independentPair : IndependentPair R5FIT.base.model :=
  symBase_independentPair R5FIT.base (0 : ℕ) (1 : ℕ) (2 : ℕ) (3 : ℕ)
    (FunCat.arr (F := R5FIT.cat) (i := false) (j := false) (Equiv.swap (0 : ℕ) 1) (Equiv.swap (0 : ℕ) 1).bijective)
    (FunCat.arr (F := R5FIT.cat) (i := false) (j := false) (Equiv.swap (2 : ℕ) 3) (Equiv.swap (2 : ℕ) 3).bijective)
    (Equiv.swap_apply_left (0 : ℕ) 1) (Equiv.swap_apply_right (0 : ℕ) 1)
    (Equiv.swap_apply_of_ne_of_ne (α := ℕ) (by decide) (by decide))
    (Equiv.swap_apply_of_ne_of_ne (α := ℕ) (by decide) (by decide))
    (Equiv.swap_apply_of_ne_of_ne (α := ℕ) (by decide) (by decide))
    (Equiv.swap_apply_of_ne_of_ne (α := ℕ) (by decide) (by decide))
    (Equiv.swap_apply_left (2 : ℕ) 3) (Equiv.swap_apply_right (2 : ℕ) 3)
    (FunCat.arr (F := R5FIT.cat) (i := false) (j := true) (fun x : ℕ => (if x ≤ 2 then 0 else 1 : ℕ)) trivial)
    (show (0 : ℕ) = 0 ∧ (0 : ℕ) = 0 ∧ (0 : ℕ) ≠ 1 from ⟨rfl, rfl, by decide⟩)
    (FunCat.arr (F := R5FIT.cat) (i := false) (j := true) (fun x : ℕ => (if x = 1 then 1 else 0 : ℕ)) trivial)
    (show (0 : ℕ) = 0 ∧ (0 : ℕ) = 0 ∧ (0 : ℕ) ≠ 1 from ⟨rfl, rfl, by decide⟩)

end instances

/-! ### Paired sites: `independent-pair` -/

section paired

open R5Paired

/-- The transposition of `0` and `1`, a block permutation. -/
def sw01 (n : ℕ) : ℕ := if n = 0 then 1 else if n = 1 then 0 else n

/-- The transposition of `2` and `3`, a block permutation. -/
def sw23 (n : ℕ) : ℕ := if n = 2 then 3 else if n = 3 then 2 else n

/-- `0, 1, 2 ↦ 0`, `3 ↦ 1`: the blocks `{0, 1}`, `{2, 3}` into the block `{0, 1}`. -/
def pat1 (n : ℕ) : ℕ := if n = 3 then 1 else 0

/-- `1 ↦ 1`, all else `↦ 0`. -/
def pat2 (n : ℕ) : ℕ := if n = 1 then 1 else 0

theorem sw01_comm (n : ℕ) : sw01 (piN n) = piN (sw01 n) := by
  unfold sw01 piN; split_ifs <;> first | omega | (exfalso; assumption)

theorem sw23_comm (n : ℕ) : sw23 (piN n) = piN (sw23 n) := by
  unfold sw23 piN; split_ifs <;> first | omega | (exfalso; assumption)

theorem pat1_arr (n : ℕ) : pat1 (piN n) = pat1 n ∨ pat1 (piN n) = piN (pat1 n) := by
  unfold pat1 piN; split_ifs <;> first | omega | (exfalso; assumption)

theorem pat2_arr (n : ℕ) : pat2 (piN n) = pat2 n ∨ pat2 (piN n) = piN (pat2 n) := by
  unfold pat2 piN; split_ifs <;> first | omega | (exfalso; assumption)

/-- `symmetric-paired-sites-at-w`: `independent-pair`, with the points `0, 1` (one block) and
`2, 3` (another), the transpositions within each block, and maps into `W`. -/
theorem pairedW_independentPair : IndependentPair baseW.model :=
  symBase_independentPair baseW (0 : ℕ) (1 : ℕ) (2 : ℕ) (3 : ℕ)
    (FunCat.arr (F := cat) (i := false) (j := false) sw01 fun c => Or.inr (sw01_comm c))
    (FunCat.arr (F := cat) (i := false) (j := false) sw23 fun c => Or.inr (sw23_comm c))
    rfl rfl rfl rfl rfl rfl rfl rfl
    (FunCat.arr (F := cat) (i := false) (j := false) pat1 pat1_arr)
    (show pat1 0 = pat1 1 ∧ pat1 1 = pat1 2 ∧ pat1 2 ≠ pat1 3 by decide)
    (FunCat.arr (F := cat) (i := false) (j := false) pat2 pat2_arr)
    (show pat2 0 = pat2 2 ∧ pat2 2 = pat2 3 ∧ pat2 3 ≠ pat2 1 by decide)

/-- A map of `ℕ`, extended to `V` by `⋆ ↦ 0`. -/
def extV (f : ℕ → ℕ) : Option ℕ → ℕ
  | none => 0
  | some n => f n

/-- `symmetric-paired-sites-at-v`: `independent-pair`, as at `W`, on the points `0, 1, 2, 3` of
`V` other than `⋆`. -/
theorem pairedV_independentPair : IndependentPair baseV.model :=
  symBase_independentPair baseV (some 0 : Option ℕ) (some 1) (some 2) (some 3)
    (FunCat.arr (F := cat) (i := true) (j := true) (Option.map sw01) fun c => by
      cases c with
      | none => exact Or.inl rfl
      | some n => exact Or.inr (congrArg some (sw01_comm n)))
    (FunCat.arr (F := cat) (i := true) (j := true) (Option.map sw23) fun c => by
      cases c with
      | none => exact Or.inl rfl
      | some n => exact Or.inr (congrArg some (sw23_comm n)))
    rfl rfl rfl rfl rfl rfl rfl rfl
    (FunCat.arr (F := cat) (i := true) (j := false) (extV pat1) fun c => by
      cases c with
      | none => exact Or.inl rfl
      | some n => exact pat1_arr n)
    (show pat1 0 = pat1 1 ∧ pat1 1 = pat1 2 ∧ pat1 2 ≠ pat1 3 by decide)
    (FunCat.arr (F := cat) (i := true) (j := false) (extV pat2) fun c => by
      cases c with
      | none => exact Or.inl rfl
      | some n => exact pat2_arr n)
    (show pat2 0 = pat2 2 ∧ pat2 2 = pat2 3 ∧ pat2 3 ≠ pat2 1 by decide)

end paired

/-! ### Infinitely many, eventually everywhere, from a return to the evaluation object -/

section eventually

variable {Sig : Signature} {C : Type} [SmallCategory C] {A : Premodel Sig C}

/-- Where every object has an arrow back to the evaluation object, infinitely many individuals
there give `infinitely-many-individuals-eventually-everywhere`. -/
theorem individualsEventuallyEverywhere_of_return (hret : ∀ V : C, Nonempty (V ⟶ A.W₀))
    (hI : Infinite (A.Dom A.W₀ .e)) : A.InfinitelyManyIndividualsEventuallyEverywhere :=
  fun {V} _ => ⟨A.W₀, Classical.choice (hret V), hI⟩

/-- The same for propositions: `infinitely-many-propositions-eventually-everywhere`. -/
theorem propositionsEventuallyEverywhere_of_return (hret : ∀ V : C, Nonempty (V ⟶ A.W₀))
    (hP : Infinite (A.Dom A.W₀ (.rel .t))) : A.InfinitelyManyPropositionsEventuallyEverywhere :=
  fun {V} _ => ⟨A.W₀, Classical.choice (hret V), hP⟩

/-- `symmetric-two-object-all-maps`: every map is an arrow, so a constant map returns to the base. -/
theorem allMaps_return : ∀ V : SymIdeal.allMapsCat.Ob, Nonempty (V ⟶ SymIdeal.allMapsBase.W₀) :=
  fun V => ⟨FunCat.arr (F := SymIdeal.allMapsCat) (i := V) (j := false) (fun _ => (0 : ℕ)) trivial⟩

/-- `symmetric-collapse-pair-and-point`: from the point every map back is an arrow. -/
theorem pt_return : ∀ V : SymIdeal.ptCat.Ob, Nonempty (V ⟶ SymIdeal.ptBase.W₀)
  | false => ⟨𝟙 _⟩
  | true => ⟨FunCat.arr (F := SymIdeal.ptCat) (i := true) (j := false) (fun _ => (0 : ℕ)) trivial⟩

theorem allMaps_individualsEventuallyEverywhere :
    SymIdeal.allMapsBase.model.InfinitelyManyIndividualsEventuallyEverywhere :=
  individualsEventuallyEverywhere_of_return allMaps_return SymIdeal.allMaps_infinitelyManyIndividuals

theorem allMaps_propositionsEventuallyEverywhere :
    SymIdeal.allMapsBase.model.InfinitelyManyPropositionsEventuallyEverywhere :=
  propositionsEventuallyEverywhere_of_return allMaps_return
    (SymBase.infinite_props_of_separable SymIdeal.allMaps_separable)

theorem pt_individualsEventuallyEverywhere :
    SymIdeal.ptBase.model.InfinitelyManyIndividualsEventuallyEverywhere :=
  individualsEventuallyEverywhere_of_return pt_return SymIdeal.pt_infinitelyManyIndividuals

theorem pt_propositionsEventuallyEverywhere :
    SymIdeal.ptBase.model.InfinitelyManyPropositionsEventuallyEverywhere :=
  propositionsEventuallyEverywhere_of_return pt_return
    (SymBase.infinite_props_of_separable SymIdeal.pt_separable)

end eventually

/-! ### `full-free-product-glued-constants`: `fixed-arrow` -/

/-- The idempotent `e` is fixed by itself: `e ≫ e = e * e = e`, and `e ≠ 1`. -/
theorem freeProduct_fixedArrow : fpModel.FixedArrow :=
  ⟨.star, (FreeProd.e : FreeProd FPS), (FreeProd.e : FreeProd FPS), FreeProd.e_mul_e, FreeProd.e_ne_one⟩

/-! ### `finite-support-two-object-all-maps`: the point -/

/-- The point `W₁` has one individual. -/
theorem contingentBarcan_finitelyManyIndividualsSomewhere :
    ContingentBarcan.model.FinitelyManyIndividualsSomewhere :=
  ⟨ContingentBarcan.W₁, FunCat.arr (F := ContingentBarcan.cat) (i := ContingentBarcan.W₀)
    (j := ContingentBarcan.W₁) (fun _ => ()) trivial, inferInstanceAs (Finite Unit)⟩

/-! ### R2's arrow conditions for the retracts -/

section retracts

open FullActionModels

/-- Arrows into `W₀` (a point) are unique. -/
theorem retract_hom_W₀ {V : retractCat.Ob} (f g : V ⟶ W₀) : f = g :=
  FunCat.hom_ext (funext fun _ => rfl)

/-- An arrow into `W₁` is fixed by `k` unless it is the identity function on `W₁`. -/
theorem retract_free_into_W₁ {V : retractCat.Ob} (k : V ⟶ W₁)
    (hk : Premodel.FreeArrow k) : ∃ e : V = W₁, ∀ x, FunCat.fn k x = cast (congrArg retractCat.X e) x := by
  cases V with
  | false =>
    exfalso
    refine rk_ne_id (hk rk (FunCat.hom_ext (funext fun u => ?_)))
    show false = FunCat.fn k u
    exact (k.2 : FunCat.fn k () = false).symm
  | true =>
    refine ⟨rfl, ?_⟩
    rcases (k.2 : FunCat.fn k = id ∨ FunCat.fn k = fun _ => false) with h | h
    · intro x; exact congrFun h x
    · exfalso
      refine rk_ne_id (hk rk (FunCat.hom_ext (funext fun u => ?_)))
      show false = FunCat.fn k u
      exact (congrFun h u).symm

theorem retract_free_eq_id {k : W₁ ⟶ W₁} (hk : Premodel.FreeArrow k) : k = 𝟙 W₁ := by
  obtain ⟨_, h⟩ := retract_free_into_W₁ k hk
  exact FunCat.hom_ext (funext fun x => h x)

/-- `comparable-free-arrows-everywhere` for the retract. -/
theorem retract_comparableFreeArrowsEverywhere : retract.ComparableFreeArrowsEverywhere := by
  intro V _ U U' k k' hk hk'
  cases U' with
  | false => exact Or.inl ⟨toW₀ U, retract_hom_W₀ _ _⟩
  | true =>
    cases U with
    | false => exact Or.inr ⟨toW₀ _, retract_hom_W₀ _ _⟩
    | true =>
      obtain ⟨e, h⟩ := retract_free_into_W₁ k hk
      obtain ⟨_, h'⟩ := retract_free_into_W₁ k' hk'
      exact Or.inl ⟨𝟙 _, FunCat.hom_ext (funext fun x => (h x).trans (h' x).symm)⟩

theorem retract_comparableFreeArrows : retract.ComparableFreeArrows :=
  retract_comparableFreeArrowsEverywhere (𝟙 _)

/-- `uniquely-factored-free-arrows-everywhere` for the retract. -/
theorem retract_uniquelyFactoredFreeArrowsEverywhere : retract.UniquelyFactoredFreeArrowsEverywhere := by
  intro V _ U T h k hk m m' hm hm'
  cases T with
  | false => exact retract_hom_W₀ _ _
  | true =>
    obtain ⟨e, hke⟩ := retract_free_into_W₁ k hk
    subst e
    cases U with
    | false => exact FunCat.hom_ext (funext fun u => (m.2 : FunCat.fn m () = false).trans (m'.2 : FunCat.fn m' () = false).symm)
    | true =>
      rcases (h.2 : FunCat.fn h = id ∨ FunCat.fn h = fun _ => false) with hh | hh
      · have h1 : h = 𝟙 _ := FunCat.hom_ext hh
        subst h1
        exact FunCat.hom_ext (funext fun x =>
          (congrArg (fun f => FunCat.fn f x) hm).trans (congrArg (fun f => FunCat.fn f x) hm').symm)
      · exfalso
        have e1 : FunCat.fn h true = false := congrFun hh true
        have e2 : FunCat.fn h false = false := congrFun hh false
        have a : FunCat.fn m (FunCat.fn h true) = FunCat.fn k true := congrFun (congrArg FunCat.fn hm) true
        have b : FunCat.fn m (FunCat.fn h false) = FunCat.fn k false := congrFun (congrArg FunCat.fn hm) false
        have kt : FunCat.fn k true = true := hke true
        have kf : FunCat.fn k false = false := hke false
        rw [e1, kt] at a
        rw [e2, kf] at b
        exact Bool.false_ne_true (b.symm.trans a)

/-- `comparable-free-arrows` for the retract with two retractions: every arrow out of `W₀` is
determined by its target, so any two are comparable (freeness is not needed). -/
theorem doubleRetraction_comparableFreeArrows : doubleRetraction.ComparableFreeArrows := by
  intro U U' k k' _ _
  cases U <;> cases U'
  · exact Or.inl ⟨𝟙 _, rfl⟩
  · exact Or.inl ⟨drh, rfl⟩
  · exact Or.inr ⟨drh, rfl⟩
  · exact Or.inl ⟨𝟙 _, rfl⟩

end retracts

end IntegrationR3

end Classicism.Meta.Intensional
