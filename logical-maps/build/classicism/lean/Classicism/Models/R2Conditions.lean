import Classicism.Models.L6Conditions
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Prod
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Counting conditions, as predicates (R2, 12 December 2026)

Conditions of `conditions.yaml` that count arrows, individuals or propositions, each a predicate on
intensional premodels named in the condition's `lean` field (branch `cloud/r2-finite-counting`,
Claude Opus 5.5 (Anthropic), prompted by Cian Dorr):

- `finitely-many-arrows-everywhere` (`FinitelyManyArrowsEverywhere`): out of every object `V`
  reachable from the evaluation point there are finitely many arrows, `Σ U, V ⟶ U` finite;
- `finitely-many-individuals-everywhere`, `-somewhere`: finitely many individuals at every
  (some) object reachable from the evaluation point;
- `finitely-many-propositions-somewhere`: finitely many propositions at some reachable object;
- `boundedly-many-individuals`, `boundedly-many-propositions`: a natural number `n` bounds the
  number of individuals (propositions) at every reachable object;
- `countably-many-arrows`: the arrows out of the evaluation object are in bijection with `ℕ`;
- `infinitely-many-propositions-eventually-everywhere`: every reachable object has an arrow to an
  object with infinitely many propositions.

A reachable object is the target of an arrow out of the evaluation object `W₀`.

The general fact proved here: with finitely many arrows out of, and finitely many individuals at,
every reachable object, every closed type has finitely many entities at every reachable object
(`Premodel.finite_dom_of_finitelyMany`), by induction on types: an entity of a relational type is
an intension, a set of tuples over the finitely many arrows out of the object, each with finitely
many arguments at a reachable target.
-/

namespace Classicism.Meta.Intensional

open CategoryTheory

namespace Premodel

variable {Sig : Signature} {C : Type} [SmallCategory C]

/-- `finitely-many-arrows-everywhere`: out of every object reachable from the evaluation point
there are finitely many arrows. -/
def FinitelyManyArrowsEverywhere (A : Premodel Sig C) : Prop :=
  ∀ {V : C} (_ : A.W₀ ⟶ V), Finite (Σ U : C, V ⟶ U)

/-- `finitely-many-individuals-everywhere`: finitely many individuals at every object reachable
from the evaluation point. -/
def FinitelyManyIndividualsEverywhere (A : Premodel Sig C) : Prop :=
  ∀ {V : C} (_ : A.W₀ ⟶ V), Finite (A.Dom V .e)

/-- `finitely-many-individuals-somewhere`: some object reachable from the evaluation point has
finitely many individuals. -/
def FinitelyManyIndividualsSomewhere (A : Premodel Sig C) : Prop :=
  ∃ (V : C) (_ : A.W₀ ⟶ V), Finite (A.Dom V .e)

/-- `finitely-many-propositions-somewhere`: some object reachable from the evaluation point has
finitely many propositions. -/
def FinitelyManyPropositionsSomewhere (A : Premodel Sig C) : Prop :=
  ∃ (V : C) (_ : A.W₀ ⟶ V), Finite (A.Dom V (.rel .t))

/-- `boundedly-many-individuals`: some `n` bounds the individuals at every reachable object. -/
def BoundedlyManyIndividuals (A : Premodel Sig C) : Prop :=
  ∃ n : ℕ, ∀ {V : C} (_ : A.W₀ ⟶ V), Finite (A.Dom V .e) ∧ Nat.card (A.Dom V .e) ≤ n

/-- `boundedly-many-propositions`: some `n` bounds the propositions at every reachable object. -/
def BoundedlyManyPropositions (A : Premodel Sig C) : Prop :=
  ∃ n : ℕ, ∀ {V : C} (_ : A.W₀ ⟶ V), Finite (A.Dom V (.rel .t)) ∧ Nat.card (A.Dom V (.rel .t)) ≤ n

/-- `countably-many-arrows`: the arrows out of the evaluation object are in bijection with `ℕ`. -/
def CountablyManyArrows (A : Premodel Sig C) : Prop :=
  Nonempty ((Σ U : C, A.W₀ ⟶ U) ≃ ℕ)

/-- `infinitely-many-propositions-eventually-everywhere`: every object reachable from the
evaluation point has an arrow to an object with infinitely many propositions. -/
def InfinitelyManyPropositionsEventuallyEverywhere (A : Premodel Sig C) : Prop :=
  ∀ {V : C} (_ : A.W₀ ⟶ V), ∃ (U : C) (_ : V ⟶ U), Infinite (A.Dom U (.rel .t))

/-- Everywhere gives somewhere (at the evaluation object). -/
theorem FinitelyManyIndividualsEverywhere.somewhere {A : Premodel Sig C}
    (h : A.FinitelyManyIndividualsEverywhere) : A.FinitelyManyIndividualsSomewhere :=
  ⟨A.W₀, 𝟙 _, h (𝟙 _)⟩

/-- Everywhere gives somewhere (at the evaluation object). -/
theorem FinitelyManyPropositionsEverywhere.somewhere {A : Premodel Sig C}
    (h : A.FinitelyManyPropositionsEverywhere) : A.FinitelyManyPropositionsSomewhere :=
  ⟨A.W₀, 𝟙 _, h (𝟙 _)⟩

/-- A bound everywhere from a bound on a finite set of sizes: with finitely many individuals at every
reachable object and finitely many objects, the individuals are boundedly many. -/
theorem BoundedlyManyIndividuals.of_subsingleton {A : Premodel Sig C}
    (h : ∀ V : C, Subsingleton (A.Dom V .e)) : A.BoundedlyManyIndividuals :=
  ⟨1, fun {V} _ => ⟨inferInstance, Finite.card_le_one_iff_subsingleton.2 (h V)⟩⟩

/-- On a category with finitely many objects and arrows, finitely many arrows leave every object. -/
theorem finitelyManyArrowsEverywhere_of_finite (A : Premodel Sig C) (hC : Finite C)
    (hH : ∀ V U : C, Finite (V ⟶ U)) : A.FinitelyManyArrowsEverywhere := fun _ => inferInstance

/-- One individual at every world is finitely many. -/
theorem OneIndividual.finitelyManyIndividualsEverywhere {A : Premodel Sig C}
    (h : A.OneIndividual) : A.FinitelyManyIndividualsEverywhere := fun {V} _ =>
  @Finite.of_subsingleton _ (h V)

/-- One individual at every world is boundedly many. -/
theorem OneIndividual.boundedlyManyIndividuals {A : Premodel Sig C}
    (h : A.OneIndividual) : A.BoundedlyManyIndividuals :=
  BoundedlyManyIndividuals.of_subsingleton h

/-- Finitely many individuals at every object of a category with finitely many individuals
everywhere. -/
theorem finitelyManyIndividualsEverywhere_of (A : Premodel Sig C)
    (h : ∀ V : C, Finite (A.Dom V .e)) : A.FinitelyManyIndividualsEverywhere := fun {V} _ => h V

/-! ### Every type is finite at every reachable object -/

section FiniteTypes

variable (A : Premodel Sig C)

/-- The tuples of a relational type from `V`, as a family over the arrows out of `V`. -/
def tupleEquivSigma (ρ : RTy) (V : C) :
    Tuple A.inner ρ V ≃ Σ p : (Σ U : C, V ⟶ U), Args A.inner ρ p.1 where
  toFun x := ⟨⟨x.1, x.2.2⟩, x.2.1⟩
  invFun y := ⟨y.1.1, y.2, y.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **With finitely many arrows out of, and finitely many individuals at, every reachable object,
every closed type has finitely many entities at every reachable object**, and every closed
relational type finitely many argument tuples there. -/
theorem finite_dom_of_finitelyMany (hA : A.FinitelyManyArrowsEverywhere)
    (hI : A.FinitelyManyIndividualsEverywhere) :
    ∀ σ : Ty, σ.Closed → ∀ {V : C} (_ : A.W₀ ⟶ V), Finite (A.Dom V σ) := by
  refine Ty.rec
    (motive_1 := fun σ => σ.Closed → ∀ {V : C} (_ : A.W₀ ⟶ V), Finite (A.Dom V σ))
    (motive_2 := fun ρ => ρ.Closed → ∀ {V : C} (_ : A.W₀ ⟶ V), Finite (Args A.inner ρ V))
    (fun _ _ h => hI h) ?_ (fun _ hc => absurd hc (Ty.not_closed_var _))
    (fun _ _ _ => inferInstanceAs (Finite PUnit)) ?_
  · intro ρ ih hc V h
    have hfin : Finite (Tuple A.inner ρ V) := by
      have := hA h
      have : ∀ p : (Σ U : C, V ⟶ U), Finite (Args A.inner ρ p.1) := fun p => ih hc (h ≫ p.2)
      have : Finite (Σ p : (Σ U : C, V ⟶ U), Args A.inner ρ p.1) := inferInstance
      exact Finite.of_equiv _ (tupleEquivSigma A ρ V).symm
    exact Finite.of_injective _ (A.incl_injective ρ V)
  · intro σ ρ ihσ ihρ hc V h
    have := ihσ hc.1 h
    have := ihρ hc.2 h
    exact inferInstanceAs (Finite ((A.inner σ).obj V × Args A.inner ρ V))

/-- With finitely many arrows out of an object, finitely many propositions there: sets of the
arrows out of it. -/
theorem finite_prop_at {V : C} (hV : Finite (Σ U : C, V ⟶ U)) : Finite (A.Dom V (.rel .t)) := by
  have hfin : Finite (Tuple A.inner .t V) := by
    have : Finite (Σ p : (Σ U : C, V ⟶ U), Args A.inner .t p.1) := inferInstance
    exact Finite.of_equiv _ (tupleEquivSigma A .t V).symm
  exact Finite.of_injective _ (A.incl_injective .t V)

theorem finite_prop_of_finitelyManyArrows (hA : A.FinitelyManyArrowsEverywhere) {V : C}
    (h : A.W₀ ⟶ V) : Finite (A.Dom V (.rel .t)) :=
  finite_prop_at A (hA h)

/-- **Finitely many arrows everywhere bound the propositions**: the reachable objects are the targets
of the finitely many arrows out of the evaluation object, each with finitely many propositions; the
bound is the largest of their numbers. -/
theorem boundedlyManyPropositions_of_finitelyManyArrows (hA : A.FinitelyManyArrowsEverywhere) :
    A.BoundedlyManyPropositions := by
  have := hA (𝟙 A.W₀)
  have := Fintype.ofFinite (Σ U : C, A.W₀ ⟶ U)
  refine ⟨Finset.univ.sup fun p : (Σ U : C, A.W₀ ⟶ U) => Nat.card (A.Dom p.1 (.rel .t)),
    fun {V} h => ⟨finite_prop_of_finitelyManyArrows A hA h, ?_⟩⟩
  exact Finset.le_sup (f := fun p : (Σ U : C, A.W₀ ⟶ U) => Nat.card (A.Dom p.1 (.rel .t)))
    (Finset.mem_univ ⟨V, h⟩)

end FiniteTypes

end Premodel

end Classicism.Meta.Intensional
