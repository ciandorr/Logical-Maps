import Classicism.Models.Conditions
import Classicism.Semantics.RigidityGeneric

/-!
# Conditions of the topic arguments of L6, as predicates

The conditions of `conditions.yaml` that the topic arguments certified in
`MapL6Arguments.lean` need, each a predicate on intensional premodels, named in the
condition's `lean` field (12 December 2026, branch `cloud/l6-topic-arguments`):

- `codomain-intensions` (`CodomainIntensions`): at every object reachable from the
  evaluation point, every intension whose value at an arrow depends only on the arrow's
  codomain is in the domain. An intension `S` at `W` has value `{ā | ⟨U, ā, k⟩ ∈ S}` at the
  arrow `k : W ⟶ U`; the condition asks this to be the same for any two arrows `k, k'`
  into the same `U`.
- `infinitely-many-individuals-everywhere`, `infinitely-many-propositions-everywhere`: at every
  object reachable from the evaluation point the domain at `e`, at `t`, is infinite.
- `finite-extension-properties-everywhere` (`FiniteExtensionPropertiesEverywhere`): at every
  reachable object `V`, for `σ = e` and `σ = t`, some entity of type `(σ t) t` in the domain at
  `V` holds, at the identity of `V`, of exactly the properties of type `σ t` there whose
  extension at the identity is finite. The prose's first clause, that identity at `σ` is
  literal at the identity arrow, holds in every intensional premodel (`eqRead` is equality),
  so it is not repeated.
- `rigid-haecceity-disjunctions` (`RigidHaecceityDisjunctions`): at every reachable object `W` and
  relational type, every intension `k ↦ k · E` (`hInt E`, the tuples `⟨k · e, k⟩` for `e ∈ E`) is in
  the domain, and every rigid element of the domain (`GenRigid.RigidData`, the semantic reading of the
  quoted `Rigid`) is one of them. (Each `hInt E` in the domain is rigid, `rigidData_of_hInt`, so these
  are exactly the rigid relations, as the prose says.)

A reachable object is the target of an arrow out of the evaluation object `W₀`.
-/

namespace Classicism.Meta.Intensional

open CategoryTheory

namespace Premodel

variable {Sig : Signature} {C : Type} [SmallCategory C]

/-- `codomain-intensions`: at every object `W` reachable from the evaluation point, an
intension at `W` whose value at an arrow `k : W ⟶ U` depends only on `U` is in the domain. -/
def CodomainIntensions (A : Premodel Sig C) : Prop :=
  ∀ {W : C} (_ : A.W₀ ⟶ W) (ρ : RTy) (S : Intension A.inner ρ W),
    (∀ (U : C) (a : Args A.inner ρ U) (k k' : W ⟶ U),
      (⟨U, a, k⟩ : Tuple A.inner ρ W) ∈ S → (⟨U, a, k'⟩ : Tuple A.inner ρ W) ∈ S) →
    S ∈ Set.range (A.incl ρ W)

/-- `infinitely-many-individuals-everywhere`: infinitely many individuals at every object
reachable from the evaluation point. -/
def InfinitelyManyIndividualsEverywhere (A : Premodel Sig C) : Prop :=
  ∀ {V : C} (_ : A.W₀ ⟶ V), Infinite (A.Dom V .e)

/-- `infinitely-many-propositions-everywhere`: infinitely many propositions at every object
reachable from the evaluation point. -/
def InfinitelyManyPropositionsEverywhere (A : Premodel Sig C) : Prop :=
  ∀ {V : C} (_ : A.W₀ ⟶ V), Infinite (A.Dom V (.rel .t))

/-- `finite-extension-properties-everywhere`: at every object `V` reachable from the evaluation
point, and for `σ = e` and `σ = t`, some entity of type `(σ t) t` in the domain at `V` holds, at
the identity of `V`, of exactly the properties of type `σ t` there with a finite extension. (Its
`holdsOf` and `pext` are read in the pure reduct, which has the same domains.) -/
def FiniteExtensionPropertiesEverywhere (A : Premodel Sig C) : Prop :=
  ∀ {V : C} (_ : A.W₀ ⟶ V) (σ : Ty), (σ = .e ∨ σ = .rel .t) →
    ∃ X : A.Dom V (.rel (.arr (tC σ) .t)),
      (A.incl _ V X).ext' A.inner =
        {a | ∀ P : A.Dom V (tP σ), holdsOf (B := A.reduct) a.1 P → (pext (B := A.reduct) P).Finite}


/-- `k ↦ k · E`: the disjunction of the haecceities of the members of `E`, as an intension. -/
def hInt {A : Premodel Sig C} {ρ : RTy} {W : C} (E : Set (Args A.inner ρ W)) : Intension A.inner ρ W :=
  {p | ∃ e ∈ E, p.2.1 = Args.map A.inner ρ p.2.2 e}

/-- `rigid-haecceity-disjunctions`: at every object `W` reachable from the evaluation point and every
relational type, every `hInt E` is in the domain, and the rigid elements of the domain are among them. -/
def RigidHaecceityDisjunctions (A : Premodel Sig C) : Prop :=
  ∀ {W : C} (_ : A.W₀ ⟶ W) (ρ : RTy),
    (∀ E : Set (Args A.inner ρ W), hInt E ∈ Set.range (A.incl ρ W)) ∧
    ∀ Y : A.Dom W (.rel ρ), GenRigid.RigidData A.reduct Y →
      ∃ E : Set (Args A.inner ρ W), A.incl ρ W Y = hInt E

/-- An extensionally full model meets `finite-extension-properties-everywhere`. -/
theorem ExtFull.finiteExtensionPropertiesEverywhere {A : Premodel Sig C} (hE : A.ExtFull) :
    A.FiniteExtensionPropertiesEverywhere :=
  fun {V} _ σ _ => hE (.arr (tC σ) .t) V _

/-- With a single object, `infinitely-many-individuals` is everywhere. -/
theorem InfinitelyManyIndividuals.everywhere {A : Premodel Sig C} (hO : A.OneObject)
    (h : A.InfinitelyManyIndividuals) : A.InfinitelyManyIndividualsEverywhere := by
  intro V _
  obtain rfl : V = A.W₀ := @Subsingleton.elim _ hO _ _
  exact h

/-- With a single object, `infinitely-many-propositions` is everywhere. -/
theorem InfinitelyManyPropositions.everywhere {A : Premodel Sig C} (hO : A.OneObject)
    (h : A.InfinitelyManyPropositions) : A.InfinitelyManyPropositionsEverywhere := by
  intro V _
  obtain rfl : V = A.W₀ := @Subsingleton.elim _ hO _ _
  exact h

/-- Extensional fullness at one object, from `codomain-intensions`: the intension whose value at
every arrow from a reachable `W` back to `W` is `E`, and empty at arrows into other objects. -/
theorem CodomainIntensions.extFullAt {A : Premodel Sig C} (hC : A.CodomainIntensions) {W : C}
    (h : A.W₀ ⟶ W) (ρ : RTy) (E : Set (Args A.inner ρ W)) :
    ∃ x : A.Dom W (.rel ρ), (A.incl ρ W x).ext' A.inner = E := by
  let S : Intension A.inner ρ W := {p | ∃ e : p.1 = W, (e ▸ p.2.1 : Args A.inner ρ W) ∈ E}
  obtain ⟨x, hx⟩ := hC h ρ S (by
    rintro U a k k' ⟨e, he⟩
    exact ⟨e, he⟩)
  refine ⟨x, ?_⟩
  ext a
  show (⟨W, a, 𝟙 W⟩ : Tuple A.inner ρ W) ∈ A.incl ρ W x ↔ a ∈ E
  rw [hx]
  exact ⟨fun ⟨_, he⟩ => he, fun ha => ⟨rfl, ha⟩⟩

/-- A full model meets `codomain-intensions`: every intension is in the domain. -/
theorem Full.codomainIntensions {A : Premodel Sig C} (hF : A.Full) : A.CodomainIntensions :=
  fun _ ρ S _ => hF ρ _ S

end Premodel

/-- The ideally full model on any category meets `codomain-intensions`: an intension depending
only on the arrow's codomain is pinned down by `∅` (`mem_range_idealIncl`). -/
theorem Premodel.ideal_codomainIntensions {C : Type} [SmallCategory C] {Sig : Signature}
    (De : C ⥤ Type) (W₀ : C) (ne : ∀ W : C, Nonempty (De.obj W))
    (I : ∀ c : Sig.Const, (IdealT De (Sig.typeOf c)).obj W₀) :
    (Premodel.ideal De W₀ ne I).CodomainIntensions := by
  intro W _ ρ S hS
  refine (mem_range_idealIncl De ρ W S).2 ⟨∅, Set.finite_empty, fun V h i _ => ?_⟩
  ext ⟨U, a, j⟩
  exact ⟨hS U a _ _, hS U a _ _⟩

end Classicism.Meta.Intensional
