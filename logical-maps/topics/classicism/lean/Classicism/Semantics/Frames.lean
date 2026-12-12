import Classicism.Semantics.Arrows
import Classicism.Semantics.Symmetric
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The frame of worlds after an object

The map's arguments for the advanced modal principles (Grz, McKinsey, .2, .3) read them off the
frame of an intensional action model: the worlds after an object `W` are the arrows out of it,
`s : FrameWorld W`, and `s` sees `t` when `t` is a later arrow, `t = s ≫ m`. A proposition `x`
at `W` holds at the world `s` when its intension contains `s` (`Premodel.Mem`). A principle
quoted with one quantified proposition holds at a world `h : W₀ ⟶ W` exactly when its Kripke
reading holds at the identity of `W` for every proposition in the domain at `W`.

Here are the frame vocabulary, the readings of Grz (`holds_grz_iff`), and the semantic halves of
the topic's Grz arguments: on a frame with maximal members Grz holds (`holds_grz_of_maxPO`); a
true proposition that is lost and regained after each of its worlds refutes it
(`not_holds_grz_of_recurrent`). The conditions on models built from these are in
`Models/FrameConditions.lean`.

Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 12 December 2026.
-/

namespace Classicism.Meta.Intensional

open CategoryTheory

/-- A world after `W`: an arrow out of `W`, with its target. -/
abbrev FrameWorld {C : Type} [SmallCategory C] (W : C) : Type := Σ V : C, W ⟶ V

namespace FrameWorld

variable {C : Type} [SmallCategory C] {W : C}

/-- The world `W` itself, its identity. -/
abbrev here (W : C) : FrameWorld W := ⟨W, 𝟙 W⟩

/-- `s` sees `t`: `t` is a later arrow `s ≫ m`. -/
def Sees (s t : FrameWorld W) : Prop := ∃ m : s.1 ⟶ t.1, s.2 ≫ m = t.2

/-- The world after `s` along `m`. -/
abbrev after (s : FrameWorld W) {U : C} (m : s.1 ⟶ U) : FrameWorld W := ⟨U, s.2 ≫ m⟩

theorem Sees.refl (s : FrameWorld W) : s.Sees s := ⟨𝟙 _, Category.comp_id _⟩

theorem Sees.trans {s t u : FrameWorld W} : s.Sees t → t.Sees u → s.Sees u
  | ⟨m, hm⟩, ⟨m', hm'⟩ => ⟨m ≫ m', by rw [← Category.assoc, hm, hm']⟩

theorem sees_after (s : FrameWorld W) {U : C} (m : s.1 ⟶ U) : s.Sees (s.after m) := ⟨m, rfl⟩

theorem here_sees (s : FrameWorld W) : (here W).Sees s := ⟨s.2, Category.id_comp _⟩

/-- Every world `t` seen by `s` is `s` after some arrow. -/
theorem Sees.eq_after {s t : FrameWorld W} (h : s.Sees t) : ∃ m : s.1 ⟶ t.1, t = s.after m := by
  obtain ⟨m, hm⟩ := h
  exact ⟨m, by rcases t with ⟨T, t⟩; simp only [after] at hm ⊢; rw [hm]⟩

/-- Induction on seeing: a property of every world after `s` holds of every world `s` sees. -/
theorem Sees.induction {s : FrameWorld W} {P : FrameWorld W → Prop}
    (H : ∀ {U : C} (m : s.1 ⟶ U), P (s.after m)) {t : FrameWorld W} (h : s.Sees t) : P t := by
  obtain ⟨T, t⟩ := t
  obtain ⟨S, s⟩ := s
  obtain ⟨m, hm⟩ := h
  change S ⟶ T at m
  change s ≫ m = t at hm
  subst hm
  exact H m

end FrameWorld

/-! ### Conditions on the frame at an object -/

section Frame

variable {C : Type} [SmallCategory C]

/-- Any two worlds after `W` have a common later world. -/
def DirectedAt (W : C) : Prop := ∀ s t : FrameWorld W, ∃ u, s.Sees u ∧ t.Sees u

/-- Two worlds after `W` have no common later world. -/
def UndirectedAt (W : C) : Prop := ∃ s t : FrameWorld W, ∀ u, s.Sees u → ¬ t.Sees u

/-- Any two worlds after `W` are comparable. -/
def ComparableAt (W : C) : Prop := ∀ s t : FrameWorld W, s.Sees t ∨ t.Sees s

/-- Two worlds after `W` are incomparable. -/
def IncomparableAt (W : C) : Prop := ∃ s t : FrameWorld W, ¬ s.Sees t ∧ ¬ t.Sees s

/-- Some world after `W` is a dead end: it sees only itself. -/
def DeadEndAt (W : C) : Prop := ∃ s : FrameWorld W, ∀ t, s.Sees t → t = s

/-- The worlds after `W` form a partial order in which every nonempty set has a maximal
member. -/
def MaximalPartialOrderAt (W : C) : Prop :=
  (∀ s t : FrameWorld W, s.Sees t → t.Sees s → s = t) ∧
    ∀ S : Set (FrameWorld W), S.Nonempty → ∃ s ∈ S, ∀ t ∈ S, s.Sees t → t = s

/-- A world seen from every world makes the frame directed. -/
theorem directedAt_of_sink {W : C} (u : FrameWorld W) (hu : ∀ s : FrameWorld W, s.Sees u) :
    DirectedAt W :=
  fun s t => ⟨u, hu s, hu t⟩

/-- A world seen from every world, seeing only itself, is a dead end. -/
theorem deadEndAt_of {W : C} (u : FrameWorld W) (hu : ∀ t : FrameWorld W, u.Sees t → t = u) :
    DeadEndAt W :=
  ⟨u, hu⟩

/-- Two worlds with no common later world are incomparable. -/
theorem UndirectedAt.incomparableAt {W : C} (h : UndirectedAt W) : IncomparableAt W := by
  obtain ⟨s, t, hst⟩ := h
  exact ⟨s, t, fun h => hst t h (FrameWorld.Sees.refl t), fun h => hst s (FrameWorld.Sees.refl s) h⟩

theorem FrameWorld.sees_mk {W V T : C} (k : W ⟶ V) (t : W ⟶ T) :
    FrameWorld.Sees (⟨V, k⟩ : FrameWorld W) ⟨T, t⟩ ↔ ∃ m : V ⟶ T, k ≫ m = t := Iff.rfl

end Frame

/-! ### Thin categories and monoids -/

section Thin

variable {α : Type} [PartialOrder α]

/-- In a partial order, a world sees exactly the worlds at later objects. -/
theorem FrameWorld.sees_iff_le {W : α} (s t : FrameWorld W) : s.Sees t ↔ s.1 ≤ t.1 :=
  ⟨fun ⟨m, _⟩ => leOfHom m, fun h => ⟨homOfLE h, Subsingleton.elim _ _⟩⟩

/-- In a partial order, a world is its object. -/
theorem FrameWorld.ext_of_fst {W : α} {s t : FrameWorld W} (h : s.1 = t.1) : s = t := by
  obtain ⟨S, s⟩ := s
  obtain ⟨T, t⟩ := t
  dsimp only at h
  subst h
  rw [Subsingleton.elim s t]

/-- A partial order is comparable when it is linear. -/
theorem comparableAt_of_linear {β : Type} [LinearOrder β] (W : β) : ComparableAt W := fun s t =>
  (le_total s.1 t.1).imp (FrameWorld.sees_iff_le s t).2 (FrameWorld.sees_iff_le t s).2

/-- A partial order with a top is directed, and its top a dead end. -/
theorem directedAt_of_top {W : α} (T : α) (hT : ∀ x, x ≤ T) : DirectedAt W :=
  directedAt_of_sink ⟨T, homOfLE (hT W)⟩ fun _ => (FrameWorld.sees_iff_le _ _).2 (hT _)

theorem deadEndAt_of_top {W : α} (T : α) (hT : ∀ x, x ≤ T) : DeadEndAt W :=
  deadEndAt_of ⟨T, homOfLE (hT W)⟩ fun _ ht =>
    FrameWorld.ext_of_fst (le_antisymm (hT _) ((FrameWorld.sees_iff_le _ _).1 ht))

end Thin

section Monoid

variable {M : Type} [Monoid M]

/-- The world of a monoid element. -/
abbrev monoidWorld (a : M) : FrameWorld (SingleObj.star M) := ⟨SingleObj.star M, a⟩

/-- Every world of a monoid is the world of its element. -/
theorem eq_monoidWorld (s : FrameWorld (SingleObj.star M)) : ∃ a : M, s = monoidWorld a := by
  obtain ⟨U, a⟩ := s
  obtain rfl : U = SingleObj.star M := Subsingleton.elim _ _
  exact ⟨a, rfl⟩

theorem monoidWorld_sees_iff (a b : M) :
    (monoidWorld a).Sees (monoidWorld b) ↔ ∃ m : M, m * a = b := Iff.rfl

omit [Monoid M] in
/-- On one object, a property of the frame at every reachable object is the property at the
evaluation object. -/
theorem SingleObj.everywhere {P : SingleObj M → Prop} (h : P (SingleObj.star M)) :
    ∀ {V : SingleObj M} (_ : SingleObj.star M ⟶ V), P V := by
  intro V _
  obtain rfl : V = SingleObj.star M := Subsingleton.elim _ _
  exact h

end Monoid

namespace Premodel

variable {Sig : Signature} {C : Type} [SmallCategory C] (A : Premodel Sig C)

/-- The proposition `x` at `W` holds at the world `s` after `W`. -/
def Mem {W : C} (x : A.Dom W (.rel .t)) (s : FrameWorld W) : Prop :=
  (⟨s.1, PUnit.unit, s.2⟩ : Tuple A.inner .t W) ∈ A.incl .t W x

/-- `x` is persistent: once true at a world, true at every later one. -/
def PersistentProp {W : C} (x : A.Dom W (.rel .t)) : Prop :=
  ∀ s t : FrameWorld W, s.Sees t → A.Mem x s → A.Mem x t

/-- `x` is split: after every world there are a later `x`-world and a later `¬x`-world. -/
def SplitProp {W : C} (x : A.Dom W (.rel .t)) : Prop :=
  ∀ s : FrameWorld W, (∃ t, s.Sees t ∧ A.Mem x t) ∧ ∃ t, s.Sees t ∧ ¬ A.Mem x t

/-- Some proposition at `W` is split. -/
def SplitPropositionAt (W : C) : Prop := ∃ x : A.Dom W (.rel .t), A.SplitProp x

/-- Some proposition at `W` is settled true after one world and settled false after another. -/
def SeparatedPropositionAt (W : C) : Prop :=
  ∃ x : A.Dom W (.rel .t), (∃ s : FrameWorld W, ∀ t, s.Sees t → A.Mem x t) ∧
    ∃ s : FrameWorld W, ∀ t, s.Sees t → ¬ A.Mem x t

/-- Two nonempty disjoint persistent propositions at `W`. -/
def DisjointPersistentAt (W : C) : Prop :=
  ∃ x y : A.Dom W (.rel .t), A.PersistentProp x ∧ A.PersistentProp y ∧
    (∃ s, A.Mem x s) ∧ (∃ s, A.Mem y s) ∧ ∀ s, A.Mem x s → ¬ A.Mem y s

/-- Two persistent propositions at `W`, neither including the other. -/
def CrossingPersistentAt (W : C) : Prop :=
  ∃ x y : A.Dom W (.rel .t), A.PersistentProp x ∧ A.PersistentProp y ∧
    (∃ s, A.Mem x s ∧ ¬ A.Mem y s) ∧ ∃ s, A.Mem y s ∧ ¬ A.Mem x s

/-- A proposition at `W`, true at `W`, recurs: after each of its worlds it is lost and then
regained. -/
def RecurrentPropositionAt (W : C) : Prop :=
  ∃ x : A.Dom W (.rel .t), A.Mem x (FrameWorld.here W) ∧
    ∀ s, A.Mem x s → ∃ t, s.Sees t ∧ ¬ A.Mem x t ∧ ∃ u, t.Sees u ∧ A.Mem x u

/-- `t` is the image of `s` under a symmetry `g ∈ G` at the target of `s`. -/
def SymImage (G : ∀ V : C, Set (V ⟶ V)) {W : C} (s t : FrameWorld W) : Prop :=
  ∃ g ∈ G s.1, t = s.after g

/-- The arrows out of `W` form a preorder with maximal members up to symmetry, for a family `G`
of symmetries closed under inverses: the propositions at `W` are symmetric; of two worlds each
later than the other, one is an image of the other under a symmetry; and every nonempty set of
worlds closed under symmetries has a member every later member of which is an image of it under
a symmetry. -/
def MaximalPreorderUpToSymmetryAt (W : C) : Prop :=
  ∃ G : ∀ V : C, Set (V ⟶ V), SymGroup G ∧
    (∀ (x : A.Dom W (.rel .t)) (s : FrameWorld W), A.Mem x s → ∀ g ∈ G s.1, A.Mem x (s.after g)) ∧
    (∀ s t : FrameWorld W, s.Sees t → t.Sees s → SymImage G s t ∨ SymImage G t s) ∧
    ∀ S : Set (FrameWorld W), S.Nonempty → (∀ s ∈ S, ∀ g ∈ G s.1, s.after g ∈ S) →
      ∃ s ∈ S, ∀ t ∈ S, s.Sees t → SymImage G s t

/-- Some world after `W` is a dead end up to symmetry, for a family `G` of symmetries closed
under inverses under which the propositions at `W` are symmetric: every world it sees is its
image under a symmetry. -/
def SymmetricDeadEndAt (W : C) : Prop :=
  ∃ G : ∀ V : C, Set (V ⟶ V), SymGroup G ∧
    (∀ (x : A.Dom W (.rel .t)) (s : FrameWorld W), A.Mem x s → ∀ g ∈ G s.1, A.Mem x (s.after g)) ∧
    ∃ s : FrameWorld W, ∀ t, s.Sees t → SymImage G s t

/-- The propositions at `W` are pinned down by finite sets of points, numbered by `ι`: for each
there is a finite set `N` such that two worlds sending the points of `N` to points with the same
numbers are in it together. -/
def PinnedByNumbers (W : C) (ι : ∀ V : C, A.Dom V .e → ℕ) : Prop :=
  ∀ x : A.Dom W (.rel .t), ∃ N : Finset (A.Dom W .e), ∀ s t : FrameWorld W,
    (∀ n ∈ N, ι s.1 ((A.inner .e).map s.2 n) = ι t.1 ((A.inner .e).map t.2 n)) →
      (A.Mem x s ↔ A.Mem x t)

/-- For every finite set `N` of points there is an assignment `v` of numbers to it that every
world sees a world agreeing with, and every world after one agreeing with it agrees with. -/
def EventuallyFixedAt (W : C) (ι : ∀ V : C, A.Dom V .e → ℕ) : Prop :=
  ∀ N : Finset (A.Dom W .e), ∃ v : A.Dom W .e → ℕ,
    (∀ s : FrameWorld W, ∃ t, s.Sees t ∧ ∀ n ∈ N, ι t.1 ((A.inner .e).map t.2 n) = v n) ∧
    ∀ s t : FrameWorld W, (∀ n ∈ N, ι s.1 ((A.inner .e).map s.2 n) = v n) → s.Sees t →
      ∀ n ∈ N, ι t.1 ((A.inner .e).map t.2 n) = v n

/-- For every finite set `N` of points some world `h` after `W` is settled on `N` up to the
symmetries `G`: every world it sees sends the points of `N` to points with the numbers of their
images under `h` followed by a symmetry. -/
def SettledAt (W : C) (ι : ∀ V : C, A.Dom V .e → ℕ) (G : ∀ V : C, Set (V ⟶ V)) : Prop :=
  ∀ N : Finset (A.Dom W .e), ∃ h : FrameWorld W, ∀ t, h.Sees t → ∃ g ∈ G h.1, ∀ n ∈ N,
    ι t.1 ((A.inner .e).map t.2 n) = ι h.1 ((A.inner .e).map (h.after g).2 n)

/-! ### Reading a proposition after an arrow -/

/-- A proposition variable pushed along arrows: its membership at the identity is membership of
the composite. -/
theorem mem_map_iff {W V : C} (k : W ⟶ V) (x : A.Dom W (.rel .t)) (s : FrameWorld V) :
    A.Mem ((A.inner (.rel .t)).map k x) s ↔ A.Mem x ⟨s.1, k ≫ s.2⟩ := by
  unfold Mem
  rw [A.incl_map]
  rfl

/-- In a full model every set of worlds after `W` is a proposition there. -/
theorem Full.exists_mem {A : Premodel Sig C} (hF : A.Full) (W : C) (S : Set (FrameWorld W)) :
    ∃ x : A.Dom W (.rel .t), ∀ s, A.Mem x s ↔ s ∈ S := by
  obtain ⟨x, hx⟩ := hF .t W {p | (⟨p.1, p.2.2⟩ : FrameWorld W) ∈ S}
  exact ⟨x, fun s => by unfold Mem; rw [hx]; rfl⟩

/-! ### McKinsey, .2 and .3 on the frame

Their Kripke readings at the evaluation point of the frame after `W`, for the propositions in
the domain at `W`, and the arguments of the topic on the frame alone. -/

/-- .2 at `W`: what is possibly necessary is necessarily possible. -/
def Dot2At (W : C) : Prop :=
  ∀ x : A.Dom W (.rel .t), (∃ s : FrameWorld W, ∀ t, s.Sees t → A.Mem x t) →
    ∀ s : FrameWorld W, ∃ t, s.Sees t ∧ A.Mem x t

/-- McKinsey at `W`: what is necessarily possible is possibly necessary. -/
def McKinseyAt (W : C) : Prop :=
  ∀ x : A.Dom W (.rel .t), (∀ s : FrameWorld W, ∃ t, s.Sees t ∧ A.Mem x t) →
    ∃ s : FrameWorld W, ∀ t, s.Sees t → A.Mem x t

/-- .3 at `W`: of any two propositions, necessarily the first is false unless the second is
necessary, or conversely. -/
def Dot3At (W : C) : Prop :=
  ∀ x y : A.Dom W (.rel .t),
    (∀ s : FrameWorld W, (∀ t, s.Sees t → A.Mem x t) → A.Mem y s) ∨
      (∀ s : FrameWorld W, (∀ t, s.Sees t → A.Mem y t) → A.Mem x s)

variable {A}

/-- `directed-dot-two`: a world where `p` is necessary and any world have a common later world,
where `p` holds. -/
theorem dot2At_of_directed {W : C} (hD : DirectedAt W) : A.Dot2At W := by
  rintro x ⟨s, hs⟩ t
  obtain ⟨u, hsu, htu⟩ := hD s t
  exact ⟨u, htu, hs u hsu⟩

/-- `undirected-dot-two`: in a full model, the worlds after `s` are a proposition, necessary at
`s` and not possible at `t`. -/
theorem not_dot2At_of_undirected {W : C} (hF : A.Full) (hU : UndirectedAt W) : ¬ A.Dot2At W := by
  obtain ⟨s, t, hst⟩ := hU
  obtain ⟨x, hx⟩ := hF.exists_mem W {u | s.Sees u}
  intro H
  obtain ⟨u, htu, hu⟩ := H x ⟨s, fun u hu => (hx u).2 hu⟩ t
  exact hst u ((hx u).1 hu) htu

/-- `disjoint-persistent-dot-two`: a persistent proposition is necessary at each of its worlds,
and impossible at the worlds of a disjoint persistent one. -/
theorem not_dot2At_of_disjointPersistent {W : C} (h : A.DisjointPersistentAt W) :
    ¬ A.Dot2At W := by
  obtain ⟨x, y, hx, hy, ⟨s, hs⟩, ⟨t, ht⟩, hxy⟩ := h
  intro H
  obtain ⟨u, htu, hu⟩ := H x ⟨s, fun u hsu => hx s u hsu hs⟩ t
  exact hxy u hu (hy t u htu ht)

/-- `separated-by-a-point-dot-two`: a proposition necessary after one world and impossible after
another. -/
theorem not_dot2At_of_separated {W : C} (h : A.SeparatedPropositionAt W) : ¬ A.Dot2At W := by
  obtain ⟨x, ⟨s, hs⟩, ⟨t, ht⟩⟩ := h
  intro H
  obtain ⟨u, htu, hu⟩ := H x ⟨s, hs⟩ t
  exact ht u htu hu

/-- `dead-end-mckinsey`: at a dead end, a proposition possible from there holds there and is
necessary there. -/
theorem mcKinseyAt_of_deadEnd {W : C} (hD : DeadEndAt W) : A.McKinseyAt W := by
  obtain ⟨d, hd⟩ := hD
  intro x hx
  obtain ⟨u, hdu, hu⟩ := hx d
  rw [hd u hdu] at hu
  exact ⟨d, fun t hdt => hd t hdt ▸ hu⟩

/-- `symmetric-dead-end-mckinsey`: at a dead end up to symmetry, a proposition possible from
there holds at an image of it, so there, and at every image, so necessarily there. -/
theorem mcKinseyAt_of_symmetricDeadEnd {W : C} (hD : A.SymmetricDeadEndAt W) : A.McKinseyAt W := by
  obtain ⟨G, hG, hsym, d, hd⟩ := hD
  intro x hx
  obtain ⟨u, hdu, hu⟩ := hx d
  obtain ⟨g, hg, rfl⟩ := hd u hdu
  obtain ⟨g', hg', hgg', -⟩ := hG _ g hg
  have hdx : A.Mem x d := by
    have := hsym x _ hu g' hg'
    obtain ⟨D, d⟩ := d
    simp only [FrameWorld.after, Category.assoc, hgg', Category.comp_id] at this
    exact this
  refine ⟨d, fun t hdt => ?_⟩
  obtain ⟨g₂, hg₂, rfl⟩ := hd t hdt
  exact hsym x d hdx g₂ hg₂

/-- `returning-worlds-mckinsey`: in a full model in which every arrow out of `W` has a retraction
and some arrow is not the identity, the singleton of the identity is possible from every world,
since every world returns to `W`, and necessary at none, since every world sees itself and the
evaluation point sees the other arrow. -/
theorem not_mcKinseyAt_of_returning {W : C} (hF : A.Full)
    (hR : ∀ s : FrameWorld W, ∃ r : s.1 ⟶ W, s.2 ≫ r = 𝟙 W)
    (hN : ∃ s : FrameWorld W, s ≠ FrameWorld.here W) : ¬ A.McKinseyAt W := by
  obtain ⟨x, hx⟩ := hF.exists_mem W {FrameWorld.here W}
  intro H
  obtain ⟨s, hs⟩ := H x fun s => by
    obtain ⟨r, hr⟩ := hR s
    exact ⟨FrameWorld.here W, ⟨r, hr⟩, (hx _).2 rfl⟩
  obtain ⟨k, hk⟩ := hN
  have hs1 : s = FrameWorld.here W := (hx s).1 (hs s (FrameWorld.Sees.refl s))
  subst hs1
  exact hk ((hx k).1 (hs k (FrameWorld.here_sees k)))

/-- `eventually-fixed-mckinsey-dot-two`, McKinsey: a proposition pinned down by `N` is
constant on the worlds agreeing with `v` on `N`, which every world sees and which are closed
under later worlds; so at one of them it is necessary or impossible. -/
theorem mcKinseyAt_of_eventuallyFixed {W : C} {ι : ∀ V : C, A.Dom V .e → ℕ}
    (hP : A.PinnedByNumbers W ι) (hE : A.EventuallyFixedAt W ι) : A.McKinseyAt W := by
  intro x hx
  obtain ⟨N, hN⟩ := hP x
  obtain ⟨v, hsee, hclosed⟩ := hE N
  obtain ⟨s, -, hs⟩ := hsee (FrameWorld.here W)
  obtain ⟨t, hst, ht⟩ := hx s
  have hvt := hclosed s t hs hst
  exact ⟨s, fun u hsu => (hN u t fun n hn => (hclosed s u hs hsu n hn).trans (hvt n hn).symm).2 ht⟩

/-- `eventually-fixed-mckinsey-dot-two`, .2: if `p` is necessary at a world, it holds at a world
agreeing with `v`, so at all of them, and every world sees one. -/
theorem dot2At_of_eventuallyFixed {W : C} {ι : ∀ V : C, A.Dom V .e → ℕ}
    (hP : A.PinnedByNumbers W ι) (hE : A.EventuallyFixedAt W ι) : A.Dot2At W := by
  rintro x ⟨s, hs⟩ s'
  obtain ⟨N, hN⟩ := hP x
  obtain ⟨v, hsee, -⟩ := hE N
  obtain ⟨t, hst, ht⟩ := hsee s
  obtain ⟨t', hst', ht'⟩ := hsee s'
  exact ⟨t', hst', (hN t' t fun n hn => (ht' n hn).trans (ht n hn).symm).2 (hs t hst)⟩

/-- Under a family of symmetries closed under inverses, a symmetric proposition holds at the
image of a world under a symmetry iff it holds at the world. -/
theorem mem_after_sym_iff {G : ∀ V : C, Set (V ⟶ V)} (hG : SymGroup G) {W : C}
    {x : A.Dom W (.rel .t)} (hsym : ∀ s : FrameWorld W, A.Mem x s → ∀ g ∈ G s.1, A.Mem x (s.after g))
    (s : FrameWorld W) {g : s.1 ⟶ s.1} (hg : g ∈ G s.1) : A.Mem x (s.after g) ↔ A.Mem x s := by
  refine ⟨fun h => ?_, fun h => hsym s h g hg⟩
  obtain ⟨g', hg', hgg', -⟩ := hG _ g hg
  have := hsym _ h g' hg'
  obtain ⟨S, s⟩ := s
  simp only [FrameWorld.after, Category.assoc, hgg', Category.comp_id] at this
  exact this

/-- `settling-arrows-mckinsey`: a proposition pinned down by `N` holds at every world after an
arrow settled on `N` iff at that arrow, so it is necessary or impossible there. -/
theorem mcKinseyAt_of_settling {W : C} {ι : ∀ V : C, A.Dom V .e → ℕ} {G : ∀ V : C, Set (V ⟶ V)}
    (hG : SymGroup G)
    (hsym : ∀ (x : A.Dom W (.rel .t)) (s : FrameWorld W), A.Mem x s → ∀ g ∈ G s.1, A.Mem x (s.after g))
    (hP : A.PinnedByNumbers W ι) (hS : A.SettledAt W ι G) : A.McKinseyAt W := by
  intro x hx
  obtain ⟨N, hN⟩ := hP x
  obtain ⟨h, hh⟩ := hS N
  have key : ∀ t, h.Sees t → (A.Mem x t ↔ A.Mem x h) := fun t ht => by
    obtain ⟨g, hg, hag⟩ := hh t ht
    exact (hN t (h.after g) hag).trans (mem_after_sym_iff hG (hsym x) h hg)
  obtain ⟨t, hht, ht⟩ := hx h
  exact ⟨h, fun u hu => (key u hu).2 ((key t hht).1 ht)⟩

/-- `split-proposition-mckinsey`: a split proposition is necessarily possible and nowhere
necessary. -/
theorem not_mcKinseyAt_of_split {W : C} (h : A.SplitPropositionAt W) : ¬ A.McKinseyAt W := by
  obtain ⟨x, hx⟩ := h
  intro H
  obtain ⟨s, hs⟩ := H x fun s => (hx s).1
  obtain ⟨t, hst, ht⟩ := (hx s).2
  exact ht (hs t hst)

/-- `comparable-dot-three`: if `□p ∧ ¬q` at `s` and `□q ∧ ¬p` at `t`, then neither of `s`, `t`
sees the other. -/
theorem dot3At_of_comparable {W : C} (hC : ComparableAt W) : A.Dot3At W := by
  intro x y
  by_contra H
  rw [not_or] at H
  obtain ⟨H₁, H₂⟩ := H
  push Not at H₁ H₂
  obtain ⟨s, hs, hys⟩ := H₁
  obtain ⟨t, ht, hxt⟩ := H₂
  rcases hC s t with hst | hts
  · exact hxt (hs t hst)
  · exact hys (ht s hts)

/-- `incomparable-dot-three`: in a full model, the worlds after each of two incomparable worlds
are propositions, each necessary at its world and false at the other. -/
theorem not_dot3At_of_incomparable {W : C} (hF : A.Full) (hI : IncomparableAt W) :
    ¬ A.Dot3At W := by
  obtain ⟨s, t, hst, hts⟩ := hI
  obtain ⟨x, hx⟩ := hF.exists_mem W {u | s.Sees u}
  obtain ⟨y, hy⟩ := hF.exists_mem W {u | t.Sees u}
  intro H
  rcases H x y with H | H
  · exact hts ((hy s).1 (H s fun u hu => (hx u).2 hu))
  · exact hst ((hx t).1 (H t fun u hu => (hy u).2 hu))

/-- `crossing-persistent-dot-three`: two persistent propositions, neither including the
other. -/
theorem not_dot3At_of_crossing {W : C} (h : A.CrossingPersistentAt W) : ¬ A.Dot3At W := by
  obtain ⟨x, y, hx, hy, ⟨s, hxs, hys⟩, ⟨t, hyt, hxt⟩⟩ := h
  intro H
  rcases H x y with H | H
  · exact hys (H s fun u hu => hx s u hu hxs)
  · exact hxt (H t fun u hu => hy t u hu hyt)

variable (A)

/-! ### Grz on the frame -/

section Grz

variable {B : Premodel Signature.pure C} (M : B.IsModel)
include M

/-- **Grz at a world**, read on the frame after its object: every proposition true there holds
at some later world after which it is never lost and regained. -/
theorem holds_grz_iff {W : C} (h : B.W₀ ⟶ W) :
    B.Holds h P.Grz.quoted .nil ↔ ∀ x : B.Dom W (.rel .t), B.Mem x (FrameWorld.here W) →
      ∃ s : FrameWorld W, B.Mem x s ∧
        ∀ t, s.Sees t → ¬ B.Mem x t → ∀ u, t.Sees u → ¬ B.Mem x u := by
  simp only [P.Grz.quoted, B.holds_forall M, B.holds_imp M, B.holds_dia M, B.holds_conj M,
    B.holds_box M, B.holds_neg M, holds_var, IEnv.get, IEnv.get_map, B.incl_map,
    Intension.mem_map, Category.comp_id, Category.assoc]
  constructor
  · intro H x hx
    obtain ⟨V, k, hk, H2⟩ := H x hx
    refine ⟨⟨V, k⟩, hk, ?_⟩
    rintro ⟨T, t⟩ ⟨m, hm⟩ ht ⟨U, u⟩ ⟨m', hm'⟩
    change V ⟶ T at m
    change T ⟶ U at m'
    change k ≫ m = t at hm
    change t ≫ m' = u at hm'
    subst hm hm'
    have := H2 m ht m'
    unfold Mem
    rwa [Category.assoc]
  · intro H x hx
    obtain ⟨⟨V, k⟩, hk, H2⟩ := H x hx
    exact ⟨V, k, hk, fun {V₁} m hm {V₂} m' =>
      H2 ⟨V₁, k ≫ m⟩ ⟨m, rfl⟩ hm ⟨V₂, k ≫ m ≫ m'⟩ ⟨m', Category.assoc _ _ _⟩⟩

/-- **Grz holds on a frame with maximal members** (`maximal-partial-order-grz`): a maximal world
of a true proposition sees no world where it is lost and regained, by maximality and
antisymmetry. -/
theorem holds_grz_of_maxPO {W : C} (h : B.W₀ ⟶ W) (hP : MaximalPartialOrderAt W) :
    B.Holds h P.Grz.quoted .nil := by
  rw [holds_grz_iff M]
  intro x hx
  obtain ⟨s, hs, hmax⟩ := hP.2 {s | B.Mem x s} ⟨_, hx⟩
  refine ⟨s, hs, fun t hst ht u htu hu => ht ?_⟩
  have hus : u = s := hmax u hu (hst.trans htu)
  rw [hus] at htu
  rw [← hP.1 s t hst htu]
  exact hs

/-- **Grz fails where a true proposition recurs** (`recurrent-proposition-grz`): at each of its
worlds it is lost and then regained. -/
theorem not_holds_grz_of_recurrent {W : C} (h : B.W₀ ⟶ W) (hR : B.RecurrentPropositionAt W) :
    ¬ B.Holds h P.Grz.quoted .nil := by
  rw [holds_grz_iff M]
  intro H
  obtain ⟨x, hx, hrec⟩ := hR
  obtain ⟨s, hs, hno⟩ := H x hx
  obtain ⟨t, hst, ht, u, htu, hu⟩ := hrec s hs
  exact hno t hst ht u htu hu

/-- **Grz holds on a frame with maximal members up to symmetry**
(`maximal-preorder-up-to-symmetry-grz`): at a maximal world `s` of a true proposition, a later
world `t` from which the proposition is regained, at an image of `s`, sees `s` back through the
inverse symmetry; so `t` is an image of `s`, or `s` of `t`, and the proposition holds at `t`. -/
theorem holds_grz_of_maxPreorderSym {W : C} (h : B.W₀ ⟶ W)
    (hP : B.MaximalPreorderUpToSymmetryAt W) : B.Holds h P.Grz.quoted .nil := by
  obtain ⟨G, hG, hsym, hanti, hmax⟩ := hP
  rw [holds_grz_iff M]
  intro x hx
  obtain ⟨s, hs, hsmax⟩ := hmax {s | B.Mem x s} ⟨_, hx⟩ fun s hs g hg => hsym x s hs g hg
  refine ⟨s, hs, fun t hst ht u htu hu => ht ?_⟩
  obtain ⟨g, hg, rfl⟩ := hsmax u hu (hst.trans htu)
  obtain ⟨g', -, hgg', -⟩ := hG _ g hg
  have hts : t.Sees s := htu.trans ⟨g', by simp only [FrameWorld.after]; rw [Category.assoc, hgg',
    Category.comp_id]⟩
  rcases hanti s t hst hts with ⟨g₂, hg₂, rfl⟩ | ⟨g₂, hg₂, rfl⟩
  · exact hsym x s hs g₂ hg₂
  · obtain ⟨g₂', hg₂', hg₂g₂', -⟩ := hG _ g₂ hg₂
    have := hsym x _ hs g₂' hg₂'
    obtain ⟨T, t⟩ := t
    simp only [FrameWorld.after, Category.assoc, hg₂g₂', Category.comp_id] at this
    exact this

/-- **Grz holds where the points never increase** (`non-increasing-grz`): with the points
numbered by `ι`, every arrow after `W` lowering their numbers, and a true proposition pinned down
by the numbers of the images of a finite set `N` of points, a world of the proposition minimizing
the sum of those numbers sees no world where it is lost and then regained: every world between it
and a later world of the proposition agrees with it on `N`. -/
theorem holds_grz_of_nonIncreasing {W : C} (h : B.W₀ ⟶ W) (ι : ∀ V : C, B.Dom V .e → ℕ)
    (hle : ∀ (s : FrameWorld W) {U : C} (m : s.1 ⟶ U) (y : B.Dom s.1 .e),
      ι U ((B.inner .e).map m y) ≤ ι s.1 y)
    (hpin : ∀ x : B.Dom W (.rel .t), ∃ N : Finset (B.Dom W .e), ∀ s t : FrameWorld W,
      (∀ n ∈ N, ι s.1 ((B.inner .e).map s.2 n) = ι t.1 ((B.inner .e).map t.2 n)) →
        (B.Mem x s ↔ B.Mem x t)) :
    B.Holds h P.Grz.quoted .nil := by
  classical
  rw [holds_grz_iff M]
  intro x hx
  obtain ⟨N, hN⟩ := hpin x
  let σ : FrameWorld W → ℕ := fun s => ∑ n ∈ N, ι s.1 ((B.inner .e).map s.2 n)
  have hex : ∃ k, ∃ s, B.Mem x s ∧ σ s = k := ⟨_, _, hx, rfl⟩
  obtain ⟨s, hs, hsk⟩ := Nat.find_spec hex
  have step : ∀ a b : FrameWorld W, a.Sees b → ∀ n,
      ι b.1 ((B.inner .e).map b.2 n) ≤ ι a.1 ((B.inner .e).map a.2 n) := by
    intro a b hab n
    apply hab.induction
    intro U m
    show ι U ((B.inner .e).map (a.2 ≫ m) n) ≤ _
    rw [Functor.map_comp_apply]
    exact hle a m _
  refine ⟨s, hs, fun t hst ht u htu hu => ht ?_⟩
  have hmin : σ s ≤ σ u := by
    rw [hsk]
    exact Nat.find_min' hex ⟨u, hu, rfl⟩
  have hut : σ u ≤ σ t := Finset.sum_le_sum fun n _ => step t u htu n
  have hts : ∀ n ∈ N, ι t.1 ((B.inner .e).map t.2 n) ≤ ι s.1 ((B.inner .e).map s.2 n) :=
    fun n _ => step s t hst n
  have heq : σ t = σ s := le_antisymm (Finset.sum_le_sum hts) (hmin.trans hut)
  exact (hN t s ((Finset.sum_eq_sum_iff_of_le hts).1 heq)).2 hs

end Grz

/-! ### McKinsey, .2 and .3, read on the frame -/

section Readings

variable {B : Premodel Signature.pure C} (M : B.IsModel)
include M

/-- **McKinsey at a world**, read on the frame after its object. -/
theorem holds_mcKinsey_iff {W : C} (h : B.W₀ ⟶ W) :
    B.Holds h P.McKinsey.quoted .nil ↔ B.McKinseyAt W := by
  simp only [P.McKinsey.quoted, B.holds_forall M, B.holds_imp M, B.holds_dia M, B.holds_box M,
    holds_var, IEnv.get, IEnv.get_map, B.incl_map, Intension.mem_map, Category.comp_id,
    Category.assoc]
  constructor
  · intro H x hx
    obtain ⟨V, k, hk⟩ := H x fun {V} k => by
      obtain ⟨t, hst, ht⟩ := hx ⟨V, k⟩
      revert ht
      apply hst.induction
      intro U m ht
      exact ⟨U, m, ht⟩
    exact ⟨⟨V, k⟩, fun t hst => hst.induction fun m => hk m⟩
  · intro H x hx
    obtain ⟨s, hs⟩ := H x fun s => by
      obtain ⟨U, m, hm⟩ := hx s.2
      exact ⟨s.after m, s.sees_after m, hm⟩
    exact ⟨s.1, s.2, fun m => hs _ (s.sees_after m)⟩

/-- **.2 at a world**, read on the frame after its object. -/
theorem holds_dotTwo_iff {W : C} (h : B.W₀ ⟶ W) :
    B.Holds h P.DotTwo.quoted .nil ↔ B.Dot2At W := by
  simp only [P.DotTwo.quoted, B.holds_forall M, B.holds_imp M, B.holds_dia M, B.holds_box M,
    holds_var, IEnv.get, IEnv.get_map, B.incl_map, Intension.mem_map, Category.comp_id,
    Category.assoc]
  constructor
  · intro H x ⟨s, hs⟩ t
    obtain ⟨U, m, hm⟩ := H x ⟨s.1, s.2, fun m => hs _ (s.sees_after m)⟩ t.2
    exact ⟨t.after m, t.sees_after m, hm⟩
  · rintro H x ⟨V, k, hk⟩ V' k'
    obtain ⟨u, htu, hu⟩ := H x ⟨⟨V, k⟩, fun t hst => hst.induction fun m => hk m⟩ ⟨V', k'⟩
    revert hu
    apply htu.induction
    intro U m hu
    exact ⟨U, m, hu⟩

/-- **.3 at a world**, read on the frame after its object. -/
theorem holds_dotThree_iff {W : C} (h : B.W₀ ⟶ W) :
    B.Holds h P.DotThree.quoted .nil ↔ B.Dot3At W := by
  simp only [P.DotThree.quoted, B.holds_forall M, B.holds_imp M, B.holds_box M,
    B.holds_disj M, holds_var, IEnv.get, IEnv.get_map, B.incl_map, Intension.mem_map,
    Category.comp_id, Category.assoc]
  have key : ∀ (x y : B.Dom W (.rel .t)),
      (∀ {V : C} (k : W ⟶ V), (∀ {U : C} (m : V ⟶ U),
        (⟨U, PUnit.unit, k ≫ m⟩ : Tuple B.inner .t W) ∈ B.incl .t W x) →
          (⟨V, PUnit.unit, k⟩ : Tuple B.inner .t W) ∈ B.incl .t W y) ↔
      ∀ s : FrameWorld W, (∀ t, s.Sees t → B.Mem x t) → B.Mem y s := fun x y =>
    ⟨fun H s hs => H s.2 fun m => hs _ (s.sees_after m),
      fun H V k hk => H ⟨V, k⟩ fun t hst => hst.induction fun m => hk m⟩
  exact forall₂_congr fun x y => or_congr (key x y) (key y x)

end Readings

/-! ### Necessitation on the frame -/

section Box

variable {B : Premodel Signature.pure C} (M : B.IsModel)
include M

/-- A sentence holding at every world holds necessarily. -/
theorem holdsSentence_box_of_forall {φ : Sentence Signature.pure}
    (H : ∀ {V : C} (k : B.W₀ ⟶ V), B.Holds k φ .nil) : B.HoldsSentence (Term.box φ) := by
  rw [HoldsSentence, B.holds_box M]
  intro V k
  exact H _

/-- A sentence failing at some world fails to hold necessarily. -/
theorem not_holdsSentence_box_of_exists {φ : Sentence Signature.pure} {V : C} (k : B.W₀ ⟶ V)
    (H : ¬ B.Holds k φ .nil) : ¬ B.HoldsSentence (Term.box φ) := by
  rw [HoldsSentence, B.holds_box M]
  intro H'
  have := @H' V k
  rw [Category.id_comp] at this
  exact H this

end Box

end Premodel

end Classicism.Meta.Intensional
