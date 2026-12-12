import Classicism.Models.FrameMeets
import Classicism.Models.L6Meets

/-!
# Symmetric paired sites, evaluated at `V` and at `W`

The map's models `symmetric-paired-sites-at-v` and `symmetric-paired-sites-at-w` (group
`symmetric-ideally-full`, frame `finite-pins`): `W` has countably many two-element blocks (`ℕ`, the
blocks `{2k, 2k+1}`, swapped by `π`), and `V` adds a singleton block `⋆` (`Option ℕ`, `none` the
singleton); between either pair of objects the arrows are all block-respecting functions
(`f (π c) ∈ {f c, π (f c)}`); the symmetry group at each object is the block permutations
(bijections commuting with `π`); finite pins at both objects. The two models are this base
evaluated at `V` (`baseV`) and at `W` (`baseW`).

Conditions, for the records: `infinitely-many-individuals`; `crossing-persistent-propositions` (and
`-somewhere`): the arrows identifying `0` and `2`, and those identifying `2` and `4`, separated by
arrows mapping two blocks identically onto one; `directed-arrows` (and `-everywhere`): every arrow
leads to the constant map at `0` into `W`; `split-by-a-point`: the arrows sending the point `a` to
`⋆` (`a = ⋆` at `V`, `a = 0` at `W`), every world being followed by a constant map at `⋆` and by one
into `W`.

cloud/r5-coalesced-symmetric (12 December 2026); Claude Opus 5.5 (Anthropic), prompted by Cian Dorr.
-/

namespace Classicism.Meta.Intensional.R5Paired

open CategoryTheory

/-- The individuals: `ℕ` at `W` (`false`), `ℕ ⊔ {⋆}` at `V` (`true`). -/
abbrev X : Bool → Type
  | false => ℕ
  | true => Option ℕ

/-- The block involution on `ℕ`. -/
def piN (n : ℕ) : ℕ := if n % 2 = 0 then n + 1 else n - 1

theorem piN_piN (n : ℕ) : piN (piN n) = n := by
  unfold piN; split_ifs <;> omega

theorem piN_ne (n : ℕ) : piN n ≠ n := by
  unfold piN; split_ifs <;> omega

/-- The block involution at each object. -/
def pi : ∀ b, X b → X b
  | false => piN
  | true => Option.map piN

theorem pi_pi : ∀ (b : Bool) (c : X b), pi b (pi b c) = c
  | false, c => piN_piN c
  | true, none => rfl
  | true, some n => by simp [pi, piN_piN]

/-- Block-respecting: a block maps into a block, injectively or onto a point. -/
def Arr {i j : Bool} (f : X i → X j) : Prop := ∀ c, f (pi i c) = f c ∨ f (pi i c) = pi j (f c)

theorem arr_comp {i j k : Bool} {f : X i → X j} {g : X j → X k} (hf : Arr f) (hg : Arr g) :
    Arr (g ∘ f) := by
  intro c
  rcases hf c with h | h
  · exact Or.inl (by simp only [Function.comp, h])
  · simp only [Function.comp, h]
    exact hg (f c)

/-- The category. -/
def cat : FunCat where
  Obj := Bool
  X := X
  Arr := fun {i j} f => Arr (i := i) (j := j) f
  arr_id _ _ := Or.inr rfl
  arr_comp hf hg := arr_comp hf hg

/-- The block permutations. -/
def SymP (V : Bool) (f : X V → X V) : Prop := Function.Bijective f ∧ ∀ c, f (pi V c) = pi V (f c)

theorem symP_comp {V : Bool} {f g : X V → X V} (hf : SymP V f) (hg : SymP V g) : SymP V (g ∘ f) :=
  ⟨hg.1.comp hf.1, fun c => by simp only [Function.comp, hf.2, hg.2]⟩

def syms (V : cat.Ob) : Set (V ⟶ V) := {g | SymP V (FunCat.fn g)}

theorem syms_symGroup : SymGroup syms := by
  intro V g hg
  let e := Equiv.ofBijective _ hg.1
  have hc : ∀ d, e.symm (pi V d) = pi V (e.symm d) := fun d => by
    rw [Equiv.symm_apply_eq]
    show pi V d = FunCat.fn g (pi V (e.symm d))
    rw [hg.2]
    exact congrArg (pi V) (e.apply_symm_apply d).symm
  refine ⟨FunCat.arr (F := cat) (i := V) (j := V) e.symm (fun c => Or.inr (hc c)), ⟨e.symm.bijective, hc⟩, ?_, ?_⟩
  · exact FunCat.hom_ext (funext fun x => e.symm_apply_apply x)
  · exact FunCat.hom_ext (funext fun x => e.apply_symm_apply x)

/-- The base at an object. -/
def baseAt (W₀ : Bool) : SymBase where
  F := cat
  G := syms
  G_id V := ⟨Function.bijective_id, fun _ => rfl⟩
  G_comp {V} {g s} hg hs := symP_comp (V := V) (f := FunCat.fn g) (g := FunCat.fn s) hg hs
  G_inv := syms_symGroup
  W₀ := W₀
  ne V := by cases V; exact ⟨(0 : ℕ)⟩; exact ⟨(none : Option ℕ)⟩
  J := PinIdeal.fin _
  J_base _ h := h

/-- **`symmetric-paired-sites-at-v`**: evaluated at `V`. -/
abbrev baseV : SymBase := baseAt true

/-- **`symmetric-paired-sites-at-w`**: evaluated at `W`. -/
abbrev baseW : SymBase := baseAt false

theorem infinitelyManyIndividuals_V : baseV.model.InfinitelyManyIndividuals :=
  inferInstanceAs (Infinite (Option ℕ))

theorem infinitelyManyIndividuals_W : baseW.model.InfinitelyManyIndividuals :=
  inferInstanceAs (Infinite ℕ)

/-- The constant map at `0` into `W`, an arrow out of either object. -/
theorem const_arr (U : cat.Ob) (v : X false) : cat.Arr (i := U) (j := false) (fun _ => v) :=
  fun _ => Or.inl rfl

theorem directed_everywhere (W₀ : Bool) : (baseAt W₀).model.DirectedArrowsEverywhere := fun _ =>
  FunCat.directedAt_of_const (F := cat) false (0 : ℕ) fun U => const_arr U 0

theorem directed (W₀ : Bool) : (baseAt W₀).model.DirectedArrows := directed_everywhere W₀ (𝟙 _)

/-- The map sending the blocks of `0` and `2` identically onto `{0, 1}`, fixing the others. -/
def merge02 (n : ℕ) : ℕ := if n < 4 then n % 2 else n

/-- The map sending the blocks of `2` and `4` identically onto `{2, 3}`, fixing the others. -/
def merge24 (n : ℕ) : ℕ := if 2 ≤ n ∧ n < 6 then n % 2 + 2 else n

theorem merge02_arr : cat.Arr (i := false) (j := false) merge02 := fun c => Or.inr (by
  show merge02 (piN c) = piN (merge02 c)
  unfold merge02 piN; split_ifs <;> omega)

theorem merge24_arr : cat.Arr (i := false) (j := false) merge24 := fun c => Or.inr (by
  show merge24 (piN c) = piN (merge24 c)
  unfold merge24 piN; split_ifs <;> omega)

/-- Extend a map of `ℕ` to `V`, sending `⋆` to `0`. -/
def ext (f : ℕ → ℕ) : Option ℕ → ℕ
  | none => 0
  | some n => f n

theorem ext_arr {f : ℕ → ℕ} (hf : cat.Arr (i := false) (j := false) f) :
    cat.Arr (i := true) (j := false) (ext f) := fun c => match c with
  | none => Or.inl rfl
  | some n => hf n

theorem crossing_W : baseW.model.CrossingPersistentPropositions :=
  symIdeal_crossing (De := cat.De) (W₀ := (false : Bool)) (0 : ℕ) (2 : ℕ) (4 : ℕ)
    ⟨false, FunCat.arr (F := cat) (i := false) (j := false) merge02 merge02_arr⟩
    ⟨false, FunCat.arr (F := cat) (i := false) (j := false) merge24 merge24_arr⟩
    ⟨rfl, by show ¬ (merge02 2 = merge02 4); decide⟩
    ⟨rfl, by show ¬ (merge24 0 = merge24 2); decide⟩

theorem crossing_V : baseV.model.CrossingPersistentPropositions :=
  symIdeal_crossing (De := cat.De) (W₀ := (true : Bool)) (some 0 : Option ℕ) (some 2) (some 4)
    ⟨false, FunCat.arr (F := cat) (i := true) (j := false) (ext merge02) (ext_arr merge02_arr)⟩
    ⟨false, FunCat.arr (F := cat) (i := true) (j := false) (ext merge24) (ext_arr merge24_arr)⟩
    ⟨rfl, by show ¬ (merge02 2 = merge02 4); decide⟩
    ⟨rfl, by show ¬ (merge24 0 = merge24 2); decide⟩

theorem crossing_somewhere_W : baseW.model.CrossingPersistentPropositionsSomewhere :=
  Premodel.CrossingPersistentPropositions.somewhere crossing_W

theorem crossing_somewhere_V : baseV.model.CrossingPersistentPropositionsSomewhere :=
  Premodel.CrossingPersistentPropositions.somewhere crossing_V

/-- `⋆` at `V`, nothing at `W`. -/
def star : ∀ V : cat.Ob, Set (cat.De.obj V)
  | false => ∅
  | true => {v : Option ℕ | v = none}

/-- A block permutation fixes `⋆`. -/
theorem star_sym (V : cat.Ob) (g : V ⟶ V) (hg : g ∈ syms V) (y : cat.De.obj V) (hy : y ∈ star V) :
    cat.De.map g y ∈ star V := by
  cases V
  · exact hy.elim
  · have hy' : y = none := hy
    subst hy'
    show FunCat.fn g none = none
    have h := hg.2 none
    change FunCat.fn g none = Option.map piN (FunCat.fn g none) at h
    cases e : FunCat.fn g none with
    | none => rfl
    | some n =>
      rw [e] at h
      exact absurd (Option.some.inj h) (fun h' => piN_ne n h'.symm)

theorem splitByAPoint_at (W₀ : Bool) (a : X W₀) : (baseAt W₀).model.SplitByAPoint := by
  refine symIdeal_splitByAPoint (De := cat.De) (G := syms) (J := PinIdeal.fin _) (W₀ := W₀)
    (ne := (baseAt W₀).ne) (Sig := Signature.pure) (I := fun c => nomatch c) a star star_sym fun s => ⟨?_, ?_⟩
  · refine ⟨⟨true, s.2 ≫ FunCat.arr (F := cat) (i := s.1) (j := true) (fun _ => (none : Option ℕ))
      (fun _ => Or.inl rfl)⟩, ⟨_, rfl⟩, ?_⟩
    show (none : Option ℕ) = none
    rfl
  · refine ⟨⟨false, s.2 ≫ FunCat.arr (F := cat) (i := s.1) (j := false) (fun _ => (0 : ℕ))
      (const_arr s.1 0)⟩, ⟨_, rfl⟩, ?_⟩
    exact fun h => h

theorem splitByAPoint_V : baseV.model.SplitByAPoint := splitByAPoint_at true none

theorem splitByAPoint_W : baseW.model.SplitByAPoint := splitByAPoint_at false 0

end Classicism.Meta.Intensional.R5Paired
