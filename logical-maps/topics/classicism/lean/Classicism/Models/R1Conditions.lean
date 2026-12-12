import Classicism.Models.Conditions
import Classicism.Semantics.IdeallyFull

/-!
# The condition `finitely-pinned-domains`, as a predicate on intensional action premodels

Branch `cloud/r1-arithmetic-models`, Claude Opus 5.5 (Anthropic), prompted by Cian Dorr,
12 December 2026.

The condition: write an entity of relational type at the evaluation object as its intension over the
arrows out of it; it is pinned down by a finite set `N` of the points the arrows act on when its
values at arrows agreeing on `N` coincide. Every entity in a domain is pinned down by a finite set, and
the domain of each relational type at the evaluation object holds every intension pinned down by a
finite set (in a symmetric model, every symmetric one).

`FinitelyPinnedDomains`: there is an action `P` of the category, the points; every element of a
relational domain at the evaluation object is pinned down by a finite set of points; and the
relational domains there hold every intension pinned down by a finite set of points that is
symmetric under every symmetry of the domains there (`DomSymmetric`). "Symmetric" is read, as
the map's other conditions are, as symmetric under each arrow `g : V ⟶ V` that preserves every
element of every relational domain at the evaluation object in the sense of `symmetric-domains`
(a tuple `⟨ā, k⟩` in it gives `⟨g·ā, k ≫ g⟩` in it). In a model with no symmetry constraint this
asks no more than the condition; in a symmetric model, whose group's members are such arrows, a
pinned intension symmetric under all of them is symmetric under the group, so the condition
implies the predicate.
-/

namespace Classicism.Meta.Intensional

open CategoryTheory

namespace Premodel

variable {Sig : Signature} {C : Type} [SmallCategory C]

/-- An intension at the evaluation object is symmetric under the arrow `g : V ⟶ V`: a tuple
`⟨ā, k⟩` with `k : W₀ ⟶ V` in it gives `⟨g·ā, k ≫ g⟩` in it. -/
def SymUnder (A : Premodel Sig C) {ρ : RTy} {V : C} (g : V ⟶ V) (F : Intension A.inner ρ A.W₀) :
    Prop :=
  ∀ (a : Args A.inner ρ V) (k : A.W₀ ⟶ V),
    (⟨V, a, k⟩ : Tuple A.inner ρ A.W₀) ∈ F → (⟨V, Args.map A.inner ρ g a, k ≫ g⟩ : Tuple A.inner ρ A.W₀) ∈ F

/-- An intension at the evaluation object is symmetric under every arrow under which every element
of every relational domain there is symmetric. -/
def DomSymmetric (A : Premodel Sig C) {ρ : RTy} (F : Intension A.inner ρ A.W₀) : Prop :=
  ∀ (V : C) (g : V ⟶ V), (∀ (ρ' : RTy) (x : A.Dom A.W₀ (.rel ρ')), A.SymUnder g (A.incl ρ' A.W₀ x)) →
    A.SymUnder g F

/-- **`finitely-pinned-domains`**: some action `P` of the category gives the points; every element of
a relational domain at the evaluation object is pinned down by a finite set of points, and the
relational domains there hold every intension pinned down by a finite set of points and symmetric
under the symmetries of the domains. -/
def FinitelyPinnedDomains (A : Premodel Sig C) : Prop :=
  ∃ P : C ⥤ Type,
    (∀ (ρ : RTy) (x : A.Dom A.W₀ (.rel ρ)), ∃ N : Set (P.obj A.W₀), N.Finite ∧
      ∀ (V : C) (h i : A.W₀ ⟶ V), AgreeOn P N h i →
        (A.inner (.rel ρ)).map h x = (A.inner (.rel ρ)).map i x) ∧
    (∀ (ρ : RTy) (F : Intension A.inner ρ A.W₀),
      (∃ N : Set (P.obj A.W₀), N.Finite ∧ ∀ (V : C) (h i : A.W₀ ⟶ V), AgreeOn P N h i →
        Intension.map A.inner h F = Intension.map A.inner i F) →
      A.DomSymmetric F → F ∈ Set.range (A.incl ρ A.W₀))

end Premodel

end Classicism.Meta.Intensional
