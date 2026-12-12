import Classicism.Models.FrameMeets
import Classicism.Models.L6Meets

/-!
# `symmetric-finite-image-target`

The map's model `symmetric-finite-image-target` (group `symmetric-ideally-full`, frame `finite-pins`):
two copies of `ℕ`; the loops at the first object are the permutations, every function is an
entrance from the first object to the second, which has no arrows back, and the loops at the second
object are the permutations and the functions with finite image. Both symmetry groups are the
permutations; the first object carries the ideal of finite sets, the second the improper ideal.
Evaluation at the identity of the first object. It differs from `symmetric-two-object-unpinned`
(`SymIdeal.twoBase`) only in the loops at the second object, so the proofs of the conditions follow
those for `twoBase`.

The base is `R5FIT.base`; the conditions it meets, for the map's record:
`infinitely-many-individuals`, `crossing-persistent-propositions` (and `-somewhere`), `directed-arrows`
(and `-everywhere`: every arrow leads to a constant map into the second object, constant maps having
finite image), `symmetric-dead-end` (and `-everywhere`: a constant map into the second object, every
later arrow being another constant, its image under a transposition) and `hull-conditions` (with
`M₀ = ∅`, as for `twoBase`: splicing is into the second object, where every function from the first
is an entrance).

cloud/r5-coalesced-symmetric (12 December 2026); Claude Opus 5.5 (Anthropic), prompted by Cian Dorr.
-/

namespace Classicism.Meta.Intensional.R5FIT

open CategoryTheory Classicism.Meta.Intensional.SymIdeal

/-- The arrows: permutations of the first object, every function from the first to the second,
the permutations and the functions with finite image at the second, nothing back. -/
def Arr : ∀ {i j : Bool}, (ℕ → ℕ) → Prop
  | false, false, f => Function.Bijective f
  | false, true, _ => True
  | true, true, f => Function.Bijective f ∨ (Set.range f).Finite
  | true, false, _ => False

theorem arr_comp {i j k : Bool} {f g : ℕ → ℕ} (hf : Arr (i := i) (j := j) f) (hg : Arr (i := j) (j := k) g) :
    Arr (i := i) (j := k) (g ∘ f) := by
  cases i <;> cases j <;> cases k
  · exact hg.comp hf
  · trivial
  · exact hg.elim
  · trivial
  · exact hf.elim
  · exact hf.elim
  · exact hg.elim
  · rcases hg with hg | hg
    · rcases hf with hf | hf
      · exact Or.inl (hg.comp hf)
      · exact Or.inr (by rw [Set.range_comp]; exact hf.image g)
    · exact Or.inr (hg.subset (Set.range_comp_subset_range f g))

/-- The category. -/
def cat : FunCat where
  Obj := Bool
  X _ := ℕ
  Arr := fun {i j} f => Arr (i := i) (j := j) f
  arr_id i := by
    cases i
    · exact Function.bijective_id
    · exact Or.inl Function.bijective_id
  arr_comp hf hg := arr_comp hf hg

/-- The symmetries: all permutations, at both objects. -/
def syms (V : cat.Ob) : Set (V ⟶ V) := {g | Function.Bijective (FunCat.fn g)}

theorem sym_arr {V : cat.Ob} {f : ℕ → ℕ} (hf : Function.Bijective f) : cat.Arr (i := V) (j := V) f := by
  cases V
  · exact hf
  · exact Or.inl hf

theorem syms_symGroup : SymGroup syms := by
  intro V g hg
  let e := Equiv.ofBijective _ hg
  refine ⟨FunCat.arr (F := cat) (i := V) (j := V) e.symm (sym_arr e.symm.bijective), e.symm.bijective, ?_, ?_⟩
  · exact FunCat.hom_ext (funext fun x => e.symm_apply_apply x)
  · exact FunCat.hom_ext (funext fun x => e.apply_symm_apply x)

/-- The ideal of finite sets at the first object, the improper ideal at the second. -/
def ideal : PinIdeal cat.De where
  mem W := match W with
    | false => {N | N.Finite}
    | true => Set.univ
  finite {W} {_} h := by
    cases W
    · exact h
    · trivial
  union {W} {_ _} h₁ h₂ := by
    cases W
    · exact Set.Finite.union h₁ h₂
    · trivial
  image {W V} k {_} h := by
    cases W <;> cases V
    · exact Set.Finite.image _ h
    · trivial
    · exact k.2.elim
    · trivial

/-- **The base**, at the first object. -/
def base : SymBase where
  F := cat
  G := syms
  G_id _ := Function.bijective_id
  G_comp hg hs := hs.comp hg
  G_inv := syms_symGroup
  W₀ := (false : Bool)
  ne _ := ⟨(0 : ℕ)⟩
  J := ideal
  J_base _ h := h

/-- The constant map at `0` into the second object, an arrow from either object. -/
theorem const_arr (U : cat.Ob) : cat.Arr (i := U) (j := true) (fun _ : ℕ => (0 : ℕ)) := by
  cases U
  · trivial
  · exact Or.inr (Set.finite_range_const)

/-- `infinitely-many-individuals`. -/
theorem infinitelyManyIndividuals : base.model.InfinitelyManyIndividuals :=
  inferInstanceAs (Infinite ℕ)

/-- `directed-arrows-everywhere`: every arrow leads to the constant map at `0` into the second
object. -/
theorem directed_everywhere : base.model.DirectedArrowsEverywhere := fun _ =>
  FunCat.directedAt_of_const (F := cat) true (0 : ℕ) const_arr

theorem directed : base.model.DirectedArrows := directed_everywhere (𝟙 _)

/-- `symmetric-dead-end-everywhere`: the constant map into the second object; every later arrow
is a loop there, and sends `0` where a transposition does. -/
theorem symmetricDeadEnd_everywhere : base.model.SymmetricDeadEndEverywhere := by
  intro V _
  refine FunCat.symmetricDeadEndAt (F := cat) syms_symGroup (SymBase.model_domSym (S := base))
    (W := V) (T := true)
    (FunCat.arr (F := cat) (i := V) (j := true) (fun _ => (0 : ℕ)) (const_arr V))
    (0 : ℕ) (fun _ => rfl) (fun U m => ?_) fun m => ?_
  · cases U
    · exact m.2.elim
    · rfl
  · exact ⟨FunCat.arr (F := cat) (i := true) (j := true) (Equiv.swap (α := ℕ) 0 (FunCat.fn m (0 : ℕ)))
      (Or.inl (Equiv.swap (α := ℕ) _ _).bijective), (Equiv.swap (α := ℕ) _ _).bijective,
      Equiv.swap_apply_left (α := ℕ) _ _⟩

theorem symmetricDeadEnd : base.model.SymmetricDeadEnd :=
  symmetricDeadEnd_everywhere (𝟙 _)

/-- `crossing-persistent-propositions`: entrances merging `0, 1` and `1, 2`. -/
theorem crossing : base.model.CrossingPersistentPropositions :=
  symIdeal_crossing (De := cat.De) (W₀ := (false : Bool)) (0 : ℕ) (1 : ℕ) (2 : ℕ)
    ⟨true, FunCat.arr (F := cat) (i := false) (j := true) mergeLow trivial⟩
    ⟨true, FunCat.arr (F := cat) (i := false) (j := true) mergeMid trivial⟩
    ⟨rfl, by show ¬ (mergeLow 1 = mergeLow 2); decide⟩
    ⟨rfl, by show ¬ (mergeMid 0 = mergeMid 1); decide⟩

theorem crossing_somewhere : base.model.CrossingPersistentPropositionsSomewhere :=
  Premodel.CrossingPersistentPropositions.somewhere crossing

/-- `hull-conditions`, with `M₀ = ∅`: a loop at the first object is a permutation, so separated
by any set; into the second object splicing is free, every function being an entrance; and the
permutations move points. As for `twoBase`. -/
theorem hullConditions : base.HullConditions := by
  classical
  refine ⟨∅, Set.finite_empty, fun M _ _ V h hsep h' hag (P Q : Set ℕ) _ _ hPQ => ?_,
    fun N (P Q : Set ℕ) hN hP hQ _ => ?_⟩
  · cases V
    · exact absurd (SymBase.separates_of_mem fun k _ => k.2) hsep
    · let f : ℕ → ℕ := FunCat.fn h
      let f' : ℕ → ℕ := FunCat.fn h'
      let j : ℕ → ℕ := fun x => if x ∈ P then f' x else if x ∈ Q then f x else 0
      refine ⟨FunCat.arr (F := cat) (i := false) (j := true) j trivial, fun (x : ℕ) hx => ?_,
        fun (x : ℕ) hx => ?_⟩
      · show j x = f' x
        simp only [j]; split_ifs <;> first | rfl | contradiction
      · show j x = f x
        have hagx : x ∈ P → f x = f' x := fun hxP => hag x (hPQ ⟨hxP, hx⟩)
        simp only [j]; split_ifs with hxP <;> first | rfl | contradiction | exact (hagx hxP).symm
  · obtain ⟨g, hg, hfix, hmove⟩ := move_points (B := allSurj) ∅
      (fun K hK y _ => let ⟨z, hz, _⟩ := exists_fresh hK y; ⟨z, hz, (Equiv.swap y z).bijective⟩)
      ((hP.diff (t := N)).toFinset) N Q hN hQ (Set.empty_subset _)
      fun s hs => ((Set.Finite.mem_toFinset _).1 hs).2
    exact ⟨FunCat.arr (F := cat) (i := false) (j := false) g hg, hg, hfix,
      fun x hx hxN => hmove x ((Set.Finite.mem_toFinset _).2 ⟨hx, hxN⟩)⟩

/-- `finite-extension-properties-everywhere`, as for every base. -/
theorem finiteExtensionPropertiesEverywhere : base.model.FiniteExtensionPropertiesEverywhere :=
  SymBase.finiteExtensionPropertiesEverywhere base

end Classicism.Meta.Intensional.R5FIT
