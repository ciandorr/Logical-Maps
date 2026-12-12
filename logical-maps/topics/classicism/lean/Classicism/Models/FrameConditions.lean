import Classicism.Semantics.Frames

/-!
# The map's conditions on the frame of a model

The conditions of `conditions.yaml` about the arrows of an intensional action model, which the
topic's arguments for Grz, McKinsey, .2 and .3 use (`arguments/*-grz.yaml`, `*-mckinsey.yaml`,
`*-dot-two.yaml`, `*-dot-three.yaml`). Each is the Lean reading of the condition's prose,
named in its `lean` field; the frame vocabulary is in `Semantics/Frames.lean`. A condition at
"the evaluation object" is the frame condition at `A.W₀`; one "everywhere" is that condition at
every object reachable from it, the target of an arrow out of `A.W₀` (the identity included);
one "somewhere" is that condition at some such object.

The points of a model are its individuals, and an arrow `h` acts on them by the inner action at
`e`. The conditions by a point (`split-by-a-point`, `separated-by-a-point`) take, for a point `a`
at the evaluation object, a set `E V` of points at each object `V`: on one object, a single set.

Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 12 December 2026.
-/

namespace Classicism.Meta.Intensional

open CategoryTheory

namespace Premodel

variable {Sig : Signature} {C : Type} [SmallCategory C] (A : Premodel Sig C)

/-- `directed-arrows`: any two arrows out of the evaluation object have a common later world. -/
def DirectedArrows : Prop := DirectedAt A.W₀

/-- `directed-arrows-everywhere`: at every object reachable from the evaluation point, any two
arrows out of it have a common later world. -/
def DirectedArrowsEverywhere : Prop := ∀ {V : C} (_ : A.W₀ ⟶ V), DirectedAt V

/-- `undirected-arrows`: two arrows out of the evaluation object have no common later world. -/
def UndirectedArrows : Prop := UndirectedAt A.W₀

/-- `undirected-arrows-somewhere`: at some object reachable from the evaluation point, two arrows
out of it have no common later world. -/
def UndirectedArrowsSomewhere : Prop := ∃ (V : C) (_ : A.W₀ ⟶ V), UndirectedAt V

/-- `comparable-arrows`: any two arrows out of the evaluation object are comparable. -/
def ComparableArrows : Prop := ComparableAt A.W₀

/-- `comparable-arrows-everywhere`: at every object reachable from the evaluation point, any two
arrows out of it are comparable. -/
def ComparableArrowsEverywhere : Prop := ∀ {V : C} (_ : A.W₀ ⟶ V), ComparableAt V

/-- `incomparable-arrows`: two arrows out of the evaluation object are incomparable. -/
def IncomparableArrows : Prop := IncomparableAt A.W₀

/-- `incomparable-arrows-somewhere`: at some object reachable from the evaluation point, two
arrows out of it are incomparable. -/
def IncomparableArrowsSomewhere : Prop := ∃ (V : C) (_ : A.W₀ ⟶ V), IncomparableAt V

/-- `dead-end-arrow`: some arrow out of the evaluation object is a dead end, a world that sees
only itself. -/
def DeadEndArrow : Prop := DeadEndAt A.W₀

/-- `dead-end-arrows-everywhere`: out of every object reachable from the evaluation point there is
a dead-end arrow. -/
def DeadEndArrowsEverywhere : Prop := ∀ {V : C} (_ : A.W₀ ⟶ V), DeadEndAt V

/-- `maximal-partial-order`: the arrows out of the evaluation object form a partial order in
which every nonempty set has a maximal member. -/
def MaximalPartialOrder : Prop := MaximalPartialOrderAt A.W₀

/-- `maximal-partial-order-everywhere`: so at every object reachable from the evaluation
point. -/
def MaximalPartialOrderEverywhere : Prop := ∀ {V : C} (_ : A.W₀ ⟶ V), MaximalPartialOrderAt V

/-- `split-proposition`: some proposition at the evaluation object is split. -/
def SplitProposition : Prop := A.SplitPropositionAt A.W₀

/-- `split-proposition-somewhere`: at some object reachable from the evaluation point, some
proposition is split. -/
def SplitPropositionSomewhere : Prop := ∃ (V : C) (_ : A.W₀ ⟶ V), A.SplitPropositionAt V

/-- The proposition `x` at the evaluation object is the set of arrows `h` with `h(a) ∈ E`. -/
def ByAPoint (x : A.Dom A.W₀ (.rel .t)) (a : A.Dom A.W₀ .e) (E : ∀ V : C, Set (A.Dom V .e)) :
    Prop :=
  ∀ s : FrameWorld A.W₀, A.Mem x s ↔ (A.inner .e).map s.2 a ∈ E s.1

/-- `split-by-a-point`: for some point `a` and set `E` of points, the set of arrows `h` out of
the evaluation object with `h(a) ∈ E` is in the domain and split. -/
def SplitByAPoint : Prop :=
  ∃ (x : A.Dom A.W₀ (.rel .t)) (a : A.Dom A.W₀ .e) (E : ∀ V : C, Set (A.Dom V .e)),
    A.ByAPoint x a E ∧ A.SplitProp x

/-- `separated-by-a-point`: for some point `a` and set `E` of points, the set `p` of arrows `h`
out of the evaluation object with `h(a) ∈ E` is in the domain, some arrow has all its later
arrows in `p`, and some arrow has all its later arrows outside `p`. -/
def SeparatedByAPoint : Prop :=
  ∃ (x : A.Dom A.W₀ (.rel .t)) (a : A.Dom A.W₀ .e) (E : ∀ V : C, Set (A.Dom V .e)),
    A.ByAPoint x a E ∧ (∃ s : FrameWorld A.W₀, ∀ t, s.Sees t → A.Mem x t) ∧
      ∃ s : FrameWorld A.W₀, ∀ t, s.Sees t → ¬ A.Mem x t

/-- `recurrent-proposition`: some proposition at the evaluation object contains the identity and
recurs: after every arrow in it there are a later arrow outside it and a later arrow in it after
that. -/
def RecurrentProposition : Prop := A.RecurrentPropositionAt A.W₀

/-- `disjoint-persistent-propositions`: two nonempty disjoint persistent propositions at the
evaluation object. -/
def DisjointPersistentPropositions : Prop := A.DisjointPersistentAt A.W₀

/-- `disjoint-persistent-propositions-somewhere`: so at some object reachable from the evaluation
point. -/
def DisjointPersistentPropositionsSomewhere : Prop :=
  ∃ (V : C) (_ : A.W₀ ⟶ V), A.DisjointPersistentAt V

/-- `crossing-persistent-propositions`: two persistent propositions at the evaluation object,
neither including the other. -/
def CrossingPersistentPropositions : Prop := A.CrossingPersistentAt A.W₀

/-- `crossing-persistent-propositions-somewhere`: so at some object reachable from the evaluation
point. -/
def CrossingPersistentPropositionsSomewhere : Prop :=
  ∃ (V : C) (_ : A.W₀ ⟶ V), A.CrossingPersistentAt V

/-- `maximal-preorder-up-to-symmetry`: the propositions at the evaluation object are symmetric,
two arrows each later than the other are images of one another under a symmetry, and every
nonempty set of arrows closed under symmetries has a member every later member of which is its
image under a symmetry (`MaximalPreorderUpToSymmetryAt`, with the symmetries a family closed
under inverses). -/
def MaximalPreorderUpToSymmetry : Prop := A.MaximalPreorderUpToSymmetryAt A.W₀

/-- `maximal-preorder-up-to-symmetry-everywhere`: so at every object reachable from the
evaluation point. -/
def MaximalPreorderUpToSymmetryEverywhere : Prop :=
  ∀ {V : C} (_ : A.W₀ ⟶ V), A.MaximalPreorderUpToSymmetryAt V

/-- `symmetric-dead-end`: the propositions at the evaluation object are symmetric and some arrow
out of it is a dead end up to symmetry (`SymmetricDeadEndAt`, with the symmetries a family closed
under inverses). -/
def SymmetricDeadEnd : Prop := A.SymmetricDeadEndAt A.W₀

/-- `symmetric-dead-end-everywhere`: so at every object reachable from the evaluation point. -/
def SymmetricDeadEndEverywhere : Prop := ∀ {V : C} (_ : A.W₀ ⟶ V), A.SymmetricDeadEndAt V

/-- `non-increasing-arrows`: the points are natural numbers, numbered by `ι` (in the
finite-support models on `ℕ`, the identity); every arrow out of the evaluation object, and every
later arrow, sends each point to one with no greater number; and every proposition at the
evaluation object is pinned down by a finite set `N` of points: two arrows sending the points of
`N` to points with the same numbers are in it together. -/
def NonIncreasingArrows : Prop :=
  ∃ ι : ∀ V : C, A.Dom V .e → ℕ,
    (∀ (s : FrameWorld A.W₀) {U : C} (m : s.1 ⟶ U) (y : A.Dom s.1 .e),
      ι U ((A.inner .e).map m y) ≤ ι s.1 y) ∧
    ∀ x : A.Dom A.W₀ (.rel .t), ∃ N : Finset (A.Dom A.W₀ .e), ∀ s t : FrameWorld A.W₀,
      (∀ n ∈ N, ι s.1 ((A.inner .e).map s.2 n) = ι t.1 ((A.inner .e).map t.2 n)) →
        (A.Mem x s ↔ A.Mem x t)

/-- `eventually-fixed-on-finite-sets`: with the points numbered by `ι` (in the finite-support
models on `ℕ`, the identity), every proposition at the evaluation object is pinned down by a finite
set of points, and for every finite set `N` of points there is an assignment `v` of numbers to `N`
such that every arrow out of the evaluation object has a later arrow agreeing with `v` on `N`, and
every arrow later than one agreeing with `v` on `N` agrees with `v` on `N`. -/
def EventuallyFixedOnFiniteSets : Prop :=
  ∃ ι : ∀ V : C, A.Dom V .e → ℕ, A.PinnedByNumbers A.W₀ ι ∧ A.EventuallyFixedAt A.W₀ ι

/-- `settling-arrows`: with the points numbered by `ι` and symmetries `G` closed under inverses,
every proposition at the evaluation object is symmetric and pinned down by a finite set of points,
and for every finite set `N` of points some arrow `h` out of the evaluation object is settled on
`N`: every later arrow agrees on `N` with `g ∘ h` for some symmetry `g` (`SettledAt`). -/
def SettlingArrows : Prop :=
  ∃ (ι : ∀ V : C, A.Dom V .e → ℕ) (G : ∀ V : C, Set (V ⟶ V)), SymGroup G ∧
    (∀ (x : A.Dom A.W₀ (.rel .t)) (s : FrameWorld A.W₀), A.Mem x s → ∀ g ∈ G s.1,
      A.Mem x (s.after g)) ∧
    A.PinnedByNumbers A.W₀ ι ∧ A.SettledAt A.W₀ ι G

/-! ### Relations between the conditions -/

variable {A}

theorem SplitByAPoint.splitProposition (h : A.SplitByAPoint) : A.SplitProposition := by
  obtain ⟨x, -, -, -, hx⟩ := h
  exact ⟨x, hx⟩

theorem SeparatedByAPoint.separatedProposition (h : A.SeparatedByAPoint) :
    A.SeparatedPropositionAt A.W₀ := by
  obtain ⟨x, -, -, -, h₁, h₂⟩ := h
  exact ⟨x, h₁, h₂⟩

theorem DirectedArrowsEverywhere.directedArrows (h : A.DirectedArrowsEverywhere) :
    A.DirectedArrows := h (𝟙 _)

theorem ComparableArrowsEverywhere.comparableArrows (h : A.ComparableArrowsEverywhere) :
    A.ComparableArrows := h (𝟙 _)

theorem DeadEndArrowsEverywhere.deadEndArrow (h : A.DeadEndArrowsEverywhere) :
    A.DeadEndArrow := h (𝟙 _)

theorem MaximalPartialOrderEverywhere.maximalPartialOrder (h : A.MaximalPartialOrderEverywhere) :
    A.MaximalPartialOrder := h (𝟙 _)

/-- A condition at the evaluation object holds somewhere. -/
theorem CrossingPersistentPropositions.somewhere (h : A.CrossingPersistentPropositions) :
    A.CrossingPersistentPropositionsSomewhere := ⟨_, 𝟙 _, h⟩

theorem DisjointPersistentPropositions.somewhere (h : A.DisjointPersistentPropositions) :
    A.DisjointPersistentPropositionsSomewhere := ⟨_, 𝟙 _, h⟩

theorem SplitProposition.somewhere (h : A.SplitProposition) : A.SplitPropositionSomewhere :=
  ⟨_, 𝟙 _, h⟩

theorem UndirectedArrows.somewhere (h : A.UndirectedArrows) : A.UndirectedArrowsSomewhere :=
  ⟨_, 𝟙 _, h⟩

theorem IncomparableArrows.somewhere (h : A.IncomparableArrows) : A.IncomparableArrowsSomewhere :=
  ⟨_, 𝟙 _, h⟩

theorem UndirectedArrows.incomparableArrows (h : A.UndirectedArrows) : A.IncomparableArrows :=
  UndirectedAt.incomparableAt h

end Premodel

end Classicism.Meta.Intensional
