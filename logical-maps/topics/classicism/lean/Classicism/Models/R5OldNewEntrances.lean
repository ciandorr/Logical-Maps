import Classicism.Models.FrameMeets
import Classicism.Models.L6Meets

/-!
# One new individual, and injective entrances to old and new individuals

Two members of the map's group `symmetric-ideally-full` (frame `finite-pins`), with objects drawn from
`E` (individuals `ℕ`), `O` (individuals `ℕ ⊔ {*}`, here `Option ℕ` with `none` the new point `*`)
and a root `R` (individuals `ℕ`):

* `one-new-individual-upper-point` (`oneNewBase`): the objects `E` and `O`, the arrows all
  injections into `E` (from either object), all injections into the old part of `O`, and the
  permutations of `O` fixing `*`; the symmetry groups all permutations of `ℕ` at `E` and the
  permutations of `O` fixing `*` at `O`; finite pins at both; evaluation at the identity of `E`.
* `injective-entrances-to-old-and-new-individuals` (`entrancesBase`): `E` and `O` as there, and the
  root `R` with only its identity loop and every injection into `E` and into `O` (including those
  whose range contains `*`), no arrow back; the symmetry group at `R` trivial; finite pins
  everywhere; evaluation at the identity of `R`.

The arrows of both are the restrictions of one class of injections on the three objects (`Arr3`).

Conditions, for the records:

* `infinitely-many-individuals`, `finite-pinning`, `finite-extension-properties-everywhere`;
* `directed-arrows-everywhere` (`directed_everywhere_*`): every arrow leads to an injection into `E`,
  and two injections `f, g` into `E` have a common later world, `c ∘ f = d ∘ g` with `d` doubling
  and `c` sending `f x` to `2 g(x)` and every other number to an odd one (`common_after`);
* for the entrances, `crossing-persistent-propositions` (`entrances_crossing`): the arrows sending
  `1`, resp. `0`, to an old point of `E` or `O`. The record's propositions
  `{k : k(y) ≠ *}` also contain the root's identity, after which every injection into `O` comes,
  some sending `y` to `*`; so they are not persistent, and the propositions used here leave out the
  identity (the arrows into `E` or `O` with `k(y) ≠ *`). Arrows out of `E` and `O` send old points to
  old points, so these are persistent, and an injection into `O` sending `0` (resp. `1`) to `*` and
  nothing else there separates them.

cloud/r5-coalesced-symmetric (12 December 2026); Claude Opus 5.5 (Anthropic), prompted by Cian Dorr.
-/

namespace Classicism.Meta.Intensional.R5OldNew

open CategoryTheory

/-- The three objects. -/
inductive Ob3 | R | E | O
  deriving DecidableEq

/-- Their individuals. -/
abbrev X3 : Ob3 → Type
  | .R => ℕ
  | .E => ℕ
  | .O => Option ℕ

/-- The arrows. -/
def Arr3 : ∀ {i j : Ob3}, (X3 i → X3 j) → Prop
  | .R, .R, f => f = id
  | .R, .E, f => Function.Injective f
  | .R, .O, f => Function.Injective f
  | .E, .E, f => Function.Injective f
  | .O, .E, f => Function.Injective f
  | .E, .O, f => Function.Injective f ∧ ∀ x, f x ≠ none
  | .O, .O, f => Function.Injective f ∧ ((Function.Surjective f ∧ f none = none) ∨ ∀ x, f x ≠ none)
  | .E, .R, _ => False
  | .O, .R, _ => False

theorem arr3_injective : ∀ {i j : Ob3} {f : X3 i → X3 j}, Arr3 f → Function.Injective f
  | .R, .R, _, h => by rw [h]; exact Function.injective_id
  | .R, .E, _, h => h
  | .R, .O, _, h => h
  | .E, .E, _, h => h
  | .O, .E, _, h => h
  | .E, .O, _, h => h.1
  | .O, .O, _, h => h.1
  | .E, .R, _, h => h.elim
  | .O, .R, _, h => h.elim

theorem arr3_id : ∀ i : Ob3, Arr3 (id : X3 i → X3 i)
  | .R => rfl
  | .E => Function.injective_id
  | .O => ⟨Function.injective_id, Or.inl ⟨Function.surjective_id, rfl⟩⟩

/-- An arrow into `O` out of `O` keeps old points old. -/
theorem old_of_OO {f : Option ℕ → Option ℕ} (h : Arr3 (i := .O) (j := .O) f) {v : Option ℕ} (hv : v ≠ none) :
    f v ≠ none := by
  rcases h.2 with ⟨-, h0⟩ | h'
  · exact fun e => hv (h.1 (e.trans h0.symm))
  · exact h' v

theorem arr3_comp : ∀ {i j k : Ob3} {f : X3 i → X3 j} {g : X3 j → X3 k}, Arr3 f → Arr3 g → Arr3 (g ∘ f)
  | .R, .R, .R, _, _, hf, hg => by subst hf; subst hg; rfl
  | .R, .R, .E, _, _, hf, hg => by subst hf; exact hg
  | .R, .R, .O, _, _, hf, hg => by subst hf; exact hg
  | .R, .E, .E, _, _, hf, hg => hg.comp hf
  | .R, .E, .O, _, _, hf, hg => hg.1.comp hf
  | .R, .O, .E, _, _, hf, hg => hg.comp hf
  | .R, .O, .O, _, _, hf, hg => hg.1.comp hf
  | .E, .E, .E, _, _, hf, hg => hg.comp hf
  | .E, .E, .O, _, _, hf, hg => ⟨hg.1.comp hf, fun x => hg.2 _⟩
  | .E, .O, .E, _, _, hf, hg => hg.comp hf.1
  | .E, .O, .O, _, _, hf, hg => ⟨hg.1.comp hf.1, fun x => old_of_OO hg (hf.2 x)⟩
  | .O, .E, .E, _, _, hf, hg => hg.comp hf
  | .O, .E, .O, _, _, hf, hg => ⟨hg.1.comp hf, Or.inr fun x => hg.2 _⟩
  | .O, .O, .E, _, _, hf, hg => hg.comp hf.1
  | .O, .O, .O, f, g, hf, hg => by
    refine ⟨hg.1.comp hf.1, ?_⟩
    rcases hf.2 with ⟨hfs, hf0⟩ | hfo
    · rcases hg.2 with ⟨hgs, hg0⟩ | hgo
      · exact Or.inl ⟨hgs.comp hfs, by simp [hf0, hg0]⟩
      · exact Or.inr fun x => hgo (f x)
    · exact Or.inr fun x => old_of_OO hg (hfo x)
  | .R, .E, .R, _, _, _, hg => hg.elim
  | .R, .O, .R, _, _, _, hg => hg.elim
  | .E, .E, .R, _, _, _, hg => hg.elim
  | .E, .O, .R, _, _, _, hg => hg.elim
  | .O, .E, .R, _, _, _, hg => hg.elim
  | .O, .O, .R, _, _, _, hg => hg.elim
  | .E, .R, _, _, _, hf, _ => hf.elim
  | .O, .R, _, _, _, hf, _ => hf.elim

/-- The symmetries: the identity at `R`, the permutations at `E`, those fixing `*` at `O`. -/
def SymP : ∀ V : Ob3, (X3 V → X3 V) → Prop
  | .R, f => f = id
  | .E, f => Function.Bijective f
  | .O, f => Function.Bijective f ∧ f none = none

theorem symP_arr : ∀ {V : Ob3} {f : X3 V → X3 V}, SymP V f → Arr3 f
  | .R, _, h => h
  | .E, _, h => h.1
  | .O, _, h => ⟨h.1.1, Or.inl ⟨h.1.2, h.2⟩⟩

theorem symP_id : ∀ V : Ob3, SymP V id
  | .R => rfl
  | .E => Function.bijective_id
  | .O => ⟨Function.bijective_id, rfl⟩

theorem symP_comp : ∀ {V : Ob3} {f g : X3 V → X3 V}, SymP V f → SymP V g → SymP V (g ∘ f)
  | .R, _, _, hf, hg => by subst hf; subst hg; rfl
  | .E, _, _, hf, hg => hg.comp hf
  | .O, _, _, hf, hg => ⟨hg.1.comp hf.1, by simp [hf.2, hg.2]⟩

theorem symP_inv : ∀ {V : Ob3} {f : X3 V → X3 V}, SymP V f →
    ∃ f', SymP V f' ∧ f' ∘ f = id ∧ f ∘ f' = id
  | .R, _, h => ⟨id, rfl, by subst h; rfl, by subst h; rfl⟩
  | .E, f, h => by
    let e := Equiv.ofBijective f h
    exact ⟨e.symm, e.symm.bijective, funext e.symm_apply_apply, funext e.apply_symm_apply⟩
  | .O, f, h => by
    let e := Equiv.ofBijective f h.1
    refine ⟨e.symm, ⟨e.symm.bijective, ?_⟩, funext e.symm_apply_apply, funext e.apply_symm_apply⟩
    rw [Equiv.symm_apply_eq]
    exact h.2.symm

/-- Two injections into `ℕ` have a common later world: injections `c, d` with `c ∘ f = d ∘ g`. -/
theorem common_after {α : Type} (f g : α → ℕ) (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ c d : ℕ → ℕ, Function.Injective c ∧ Function.Injective d ∧ c ∘ f = d ∘ g := by
  classical
  let c : ℕ → ℕ := fun y => if h : ∃ x, f x = y then 2 * g h.choose else 2 * y + 1
  have hc : ∀ x, c (f x) = 2 * g x := fun x => by
    have h : ∃ x', f x' = f x := ⟨x, rfl⟩
    simp only [c, dif_pos h]
    rw [hf h.choose_spec]
  refine ⟨c, fun y => 2 * y, ?_, fun a b e => by simpa using e, funext hc⟩
  intro y y' e
  by_cases h : ∃ x, f x = y <;> by_cases h' : ∃ x, f x = y'
  · obtain ⟨x, rfl⟩ := h
    obtain ⟨x', rfl⟩ := h'
    rw [hc, hc] at e
    exact congrArg f (hg (by omega))
  · obtain ⟨x, rfl⟩ := h
    have e2 : c y' = 2 * y' + 1 := by simp only [c, dif_neg h']
    rw [hc, e2] at e
    omega
  · obtain ⟨x', rfl⟩ := h'
    have e1 : c y = 2 * y + 1 := by simp only [c, dif_neg h]
    rw [hc, e1] at e
    omega
  · have e1 : c y = 2 * y + 1 := by simp only [c, dif_neg h]
    have e2 : c y' = 2 * y' + 1 := by simp only [c, dif_neg h']
    rw [e1, e2] at e
    omega

/-- An injection of each object into `ℕ`. -/
def toNat : ∀ V : Ob3, X3 V → ℕ
  | .R => id
  | .E => id
  | .O => fun v => match v with
    | none => 0
    | some n => n + 1

theorem toNat_injective : ∀ V : Ob3, Function.Injective (toNat V)
  | .R => Function.injective_id
  | .E => Function.injective_id
  | .O => by
    intro a b e
    cases a <;> cases b <;> simp_all [toNat]

theorem toNat_arr : ∀ V : Ob3, Arr3 (i := V) (j := .E) (toNat V)
  | .R => Function.injective_id
  | .E => Function.injective_id
  | .O => toNat_injective .O

/-! ### The entrances: three objects, at `R` -/

/-- The three-object category. -/
def cat3 : FunCat where
  Obj := Ob3
  X := X3
  Arr := fun {i j} f => Arr3 (i := i) (j := j) f
  arr_id := arr3_id
  arr_comp := arr3_comp

abbrev R3 : cat3.Ob := Ob3.R
abbrev E3 : cat3.Ob := Ob3.E
abbrev O3 : cat3.Ob := Ob3.O

def syms3 (V : cat3.Ob) : Set (V ⟶ V) := {g | SymP V (FunCat.fn g)}

theorem syms3_symGroup : SymGroup syms3 := by
  intro V g hg
  obtain ⟨f', hf', e₁, e₂⟩ := symP_inv hg
  exact ⟨FunCat.arr (F := cat3) (i := V) (j := V) f' (symP_arr hf'), hf',
    FunCat.hom_ext e₁, FunCat.hom_ext e₂⟩

/-- **The base of `injective-entrances-to-old-and-new-individuals`**, at the root. -/
def entrancesBase : SymBase where
  F := cat3
  G := syms3
  G_id V := symP_id V
  G_comp {V} {g s} hg hs := symP_comp (V := V) (f := FunCat.fn g) (g := FunCat.fn s) hg hs
  G_inv := syms3_symGroup
  W₀ := R3
  ne V := by cases V; exact ⟨(0 : ℕ)⟩; exact ⟨(0 : ℕ)⟩; exact ⟨(none : Option ℕ)⟩
  J := PinIdeal.fin _
  J_base _ h := h

theorem entrances_infinitelyManyIndividuals : entrancesBase.model.InfinitelyManyIndividuals :=
  inferInstanceAs (Infinite ℕ)

theorem entrances_finitePinning : entrancesBase.FinitePinning := fun _ _ h => h

theorem entrances_finiteExtensionPropertiesEverywhere :
    entrancesBase.model.FiniteExtensionPropertiesEverywhere :=
  SymBase.finiteExtensionPropertiesEverywhere entrancesBase

/-- Every arrow leads to an injection into `E`, and two such have a common later world. -/
theorem cat3_directedAt (V : cat3.Ob) : DirectedAt V := by
  intro s t
  let aS : s.1 ⟶ E3 := FunCat.arr (F := cat3) (i := s.1) (j := E3) (toNat s.1) (toNat_arr s.1)
  let aT : t.1 ⟶ E3 := FunCat.arr (F := cat3) (i := t.1) (j := E3) (toNat t.1) (toNat_arr t.1)
  let s' : V ⟶ E3 := s.2 ≫ aS
  let t' : V ⟶ E3 := t.2 ≫ aT
  obtain ⟨c, d, hc, hd, e⟩ := common_after (FunCat.fn s') (FunCat.fn t')
    (arr3_injective s'.2) (arr3_injective t'.2)
  let cA : E3 ⟶ E3 := FunCat.arr (F := cat3) (i := E3) (j := E3) c hc
  let dA : E3 ⟶ E3 := FunCat.arr (F := cat3) (i := E3) (j := E3) d hd
  refine ⟨⟨E3, s' ≫ cA⟩, ⟨aS ≫ cA, (Category.assoc _ _ _).symm⟩, ⟨aT ≫ dA, ?_⟩⟩
  rw [← Category.assoc]
  exact FunCat.hom_ext e.symm

theorem entrances_directed_everywhere : entrancesBase.model.DirectedArrowsEverywhere :=
  fun _ => cat3_directedAt _

theorem entrances_directed : entrancesBase.model.DirectedArrows := entrances_directed_everywhere (𝟙 _)

/-- The old points of `E` and `O`; none at `R`. -/
def good : ∀ V : cat3.Ob, Set (cat3.De.obj V)
  | .R => ∅
  | .E => Set.univ
  | .O => {v : Option ℕ | v ≠ none}

/-- Every arrow sends old points to old points (and no arrow out of `E` or `O` returns to `R`). -/
theorem good_map : ∀ {U U' : cat3.Ob} (m : U ⟶ U') {v : cat3.De.obj U}, v ∈ good U → cat3.De.map m v ∈ good U'
  | .R, _, _, _, h => h.elim
  | .E, .E, _, _, _ => trivial
  | .O, .E, _, _, _ => trivial
  | .E, .O, m, _, _ => m.2.2 _
  | .O, .O, m, _, h => old_of_OO m.2 h
  | .E, .R, m, _, _ => m.2.elim
  | .O, .R, m, _, _ => m.2.elim

theorem good_sym (V : cat3.Ob) (g : V ⟶ V) (hg : g ∈ syms3 V) (y : cat3.De.obj V) (hy : y ∈ good V) :
    cat3.De.map g y ∈ good V :=
  good_map g hy

/-- The injection into `O` sending `a` to `*` and every other `n` to the old `n`. -/
def hitStar (a : ℕ) : ℕ → Option ℕ := fun n => if n = a then none else some n

theorem hitStar_injective (a : ℕ) : Function.Injective (hitStar a) := by
  intro x y e
  simp only [hitStar] at e
  split_ifs at e with hx hy <;> simp_all

/-- `crossing-persistent-propositions` at the root: the arrows sending `1`, resp. `0`, to an old
point of `E` or `O`. -/
theorem entrances_crossing : entrancesBase.model.CrossingPersistentPropositions := by
  have hp := symIdeal_exists_byAPoint (De := cat3.De) (G := syms3) (J := PinIdeal.fin _)
    (W₀ := R3) (ne := entrancesBase.ne) (Sig := Signature.pure) (I := fun c => nomatch c) (1 : ℕ) good good_sym
  have hq := symIdeal_exists_byAPoint (De := cat3.De) (G := syms3) (J := PinIdeal.fin _)
    (W₀ := R3) (ne := entrancesBase.ne) (Sig := Signature.pure) (I := fun c => nomatch c) (0 : ℕ) good good_sym
  obtain ⟨x, hx⟩ := hp
  obtain ⟨y, hy⟩ := hq
  have pers : ∀ (z : entrancesBase.model.Dom entrancesBase.W₀ (.rel .t)) (a : ℕ),
      entrancesBase.model.ByAPoint z a good → entrancesBase.model.PersistentProp z := by
    intro z a hz s t hst hs
    rcases t with ⟨T, k⟩
    obtain ⟨m, hm⟩ := hst
    refine (hz ⟨T, k⟩).2 ?_
    have h1 := (hz s).1 hs
    have hm' : s.2 ≫ m = k := hm
    show (entrancesBase.model.inner .e).map k a ∈ good T
    rw [← hm']
    exact good_map (U := s.1) (U' := T) m h1
  let s0 : FrameWorld R3 :=
    ⟨O3, FunCat.arr (F := cat3) (i := R3) (j := O3) (hitStar 0) (hitStar_injective 0)⟩
  let s1 : FrameWorld R3 :=
    ⟨O3, FunCat.arr (F := cat3) (i := R3) (j := O3) (hitStar 1) (hitStar_injective 1)⟩
  refine ⟨x, y, pers x 1 hx, pers y 0 hy, ⟨s0, ?_, ?_⟩, ⟨s1, ?_, ?_⟩⟩
  · exact (hx s0).2 (show hitStar 0 1 ≠ none by simp [hitStar])
  · exact fun h => absurd (show hitStar 0 0 = none by simp [hitStar]) ((hy s0).1 h)
  · exact (hy s1).2 (show hitStar 1 0 ≠ none by simp [hitStar])
  · exact fun h => absurd (show hitStar 1 1 = none by simp [hitStar]) ((hx s1).1 h)

theorem entrances_crossing_somewhere : entrancesBase.model.CrossingPersistentPropositionsSomewhere :=
  Premodel.CrossingPersistentPropositions.somewhere entrances_crossing

/-! ### One new individual: the objects `E` and `O`, at `E` -/

/-- `E` and `O` as objects of `Ob3`. -/
abbrev emb : Bool → Ob3
  | false => .E
  | true => .O

/-- The two-object category. -/
def cat2 : FunCat where
  Obj := Bool
  X b := X3 (emb b)
  Arr := fun {i j} f => Arr3 (i := emb i) (j := emb j) f
  arr_id i := arr3_id (emb i)
  arr_comp hf hg := arr3_comp hf hg

abbrev E2 : cat2.Ob := false

def syms2 (V : cat2.Ob) : Set (V ⟶ V) := {g | SymP (emb V) (FunCat.fn g)}

theorem syms2_symGroup : SymGroup syms2 := by
  intro V g hg
  obtain ⟨f', hf', e₁, e₂⟩ := symP_inv hg
  exact ⟨FunCat.arr (F := cat2) (i := V) (j := V) f' (symP_arr hf'), hf',
    FunCat.hom_ext e₁, FunCat.hom_ext e₂⟩

/-- **The base of `one-new-individual-upper-point`**, at `E`. -/
def oneNewBase : SymBase where
  F := cat2
  G := syms2
  G_id V := symP_id (emb V)
  G_comp {V} {g s} hg hs := symP_comp (V := emb V) (f := FunCat.fn g) (g := FunCat.fn s) hg hs
  G_inv := syms2_symGroup
  W₀ := false
  ne V := by cases V; exact ⟨(0 : ℕ)⟩; exact ⟨(none : Option ℕ)⟩
  J := PinIdeal.fin _
  J_base _ h := h

theorem oneNew_infinitelyManyIndividuals : oneNewBase.model.InfinitelyManyIndividuals :=
  inferInstanceAs (Infinite ℕ)

theorem oneNew_finitePinning : oneNewBase.FinitePinning := fun _ _ h => h

theorem oneNew_finiteExtensionPropertiesEverywhere :
    oneNewBase.model.FiniteExtensionPropertiesEverywhere :=
  SymBase.finiteExtensionPropertiesEverywhere oneNewBase

theorem cat2_directedAt (V : cat2.Ob) : DirectedAt V := by
  intro s t
  let aS : s.1 ⟶ E2 := FunCat.arr (F := cat2) (i := s.1) (j := E2) (toNat (emb s.1)) (toNat_arr (emb s.1))
  let aT : t.1 ⟶ E2 := FunCat.arr (F := cat2) (i := t.1) (j := E2) (toNat (emb t.1)) (toNat_arr (emb t.1))
  let s' : V ⟶ E2 := s.2 ≫ aS
  let t' : V ⟶ E2 := t.2 ≫ aT
  obtain ⟨c, d, hc, hd, e⟩ := common_after (FunCat.fn s') (FunCat.fn t')
    (arr3_injective s'.2) (arr3_injective t'.2)
  let cA : E2 ⟶ E2 := FunCat.arr (F := cat2) (i := E2) (j := E2) c hc
  let dA : E2 ⟶ E2 := FunCat.arr (F := cat2) (i := E2) (j := E2) d hd
  refine ⟨⟨E2, s' ≫ cA⟩, ⟨aS ≫ cA, (Category.assoc _ _ _).symm⟩, ⟨aT ≫ dA, ?_⟩⟩
  rw [← Category.assoc]
  exact FunCat.hom_ext e.symm

theorem oneNew_directed_everywhere : oneNewBase.model.DirectedArrowsEverywhere :=
  fun _ => cat2_directedAt _

end Classicism.Meta.Intensional.R5OldNew
