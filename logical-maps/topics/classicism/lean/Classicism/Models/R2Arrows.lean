import Classicism.Models.R2Conditions
import Classicism.Semantics.Arrows

/-!
# Conditions on arrows, as predicates (R2, 12 December 2026)

Conditions of `conditions.yaml` about the arrows of an action model, each a predicate on
intensional premodels named in the condition's `lean` field (branch `cloud/r2-finite-counting`,
Claude Opus 5.5 (Anthropic), prompted by Cian Dorr). The records write `m ∘ k` for `k` followed by
`m`, here `k ≫ m`. An arrow `k : V ⟶ U` is **free** (`FreeArrow`) when it is fixed under
post-composition only by the identity: `k ≫ m = k` implies `m = 𝟙 U`. Two arrows out of an object
are identified as elements of `Σ U, V ⟶ U`.

- `fixed-arrow` (`FixedArrow`): some arrow out of the evaluation object is fixed by a non-identity
  arrow.
- `trivial-left-stabilisers-everywhere`: every arrow out of every reachable object is free.
- `comparable-free-arrows`(`-everywhere`): any two free arrows out of the evaluation (every
  reachable) object are comparable, one a left multiple of the other.
- `incomparable-free-arrows`: two distinct free arrows out of the evaluation object, neither a left
  multiple of the other.
- `uniquely-factored-free-arrows`(`-everywhere`): every free arrow `k` out of the evaluation (every
  reachable) object factors through each arrow `h` out of it in at most one way.
- `free-nonepic-composite`: an arrow `h` out of the evaluation object and `j ≠ j'` after it with
  `h ≫ j = h ≫ j'` free.
- `trivial-isomorphisms-everywhere`, `nonidentity-isomorphism`, `retracted-arrows-invertible-everywhere`,
  `noninvertible-retracted-arrow`: invertible and retracted arrows.
- `relationally-epic-arrows`: every arrow out of every reachable object is an epimorphism.
- `irreversible-arrow`: some world sees no world at which the actual-world proposition is true. The
  actual-world proposition, the strongest truth, is true at an arrow `i` out of the evaluation object
  when every proposition in the domain true at the identity is true at `i` (`ActualAt`); this does
  not ask the proposition itself to be in the domain.
- `numbered-returning-arrows`: pairwise distinct arrows `h n` out of the evaluation object, one for
  each `n : ℕ`, each with a retraction. (The record's "given by the construction without choice" is
  about the choiceless metatheory, which has no Lean.)
- `independent-pair`: propositions `p`, `q` at the evaluation object, each nonempty and disjoint,
  with arrows into a common target that transport one alike and the other not, both ways round.
-/

namespace Classicism.Meta.Intensional

open CategoryTheory

namespace Premodel

variable {Sig : Signature} {C : Type} [SmallCategory C] (A : Premodel Sig C)

/-- An arrow fixed under post-composition only by the identity. -/
def FreeArrow {V U : C} (k : V ⟶ U) : Prop := ∀ m : U ⟶ U, k ≫ m = k → m = 𝟙 U

/-- `fixed-arrow`: some arrow `k` out of the evaluation object is fixed by a non-identity arrow:
`m ∘ k = k` with `m ≠ 1`. -/
def FixedArrow : Prop :=
  ∃ (V : C) (k : A.W₀ ⟶ V) (m : V ⟶ V), k ≫ m = k ∧ m ≠ 𝟙 V

/-- `trivial-left-stabilisers-everywhere`: at every object reachable from the evaluation point, the
only arrow `m` with `m ∘ k = k`, for an arrow `k` out of that object, is the identity. -/
def TrivialLeftStabilisersEverywhere : Prop :=
  ∀ {V U : C} (_ : A.W₀ ⟶ V) (k : V ⟶ U), FreeArrow k

/-- Two free arrows out of `V` are comparable. -/
def ComparableFreeAt (V : C) : Prop :=
  ∀ {U U' : C} (k : V ⟶ U) (k' : V ⟶ U'), FreeArrow k → FreeArrow k' →
    (∃ m : U ⟶ U', k ≫ m = k') ∨ ∃ m : U' ⟶ U, k' ≫ m = k

/-- `comparable-free-arrows`: any two free arrows out of the evaluation object are comparable, one a
left multiple of the other. -/
def ComparableFreeArrows : Prop := ComparableFreeAt A.W₀

/-- `comparable-free-arrows-everywhere`: the same at every object reachable from the evaluation
point. -/
def ComparableFreeArrowsEverywhere : Prop := ∀ {V : C} (_ : A.W₀ ⟶ V), ComparableFreeAt V

/-- `incomparable-free-arrows`: two distinct free arrows out of the evaluation object, neither a left
multiple of the other. -/
def IncomparableFreeArrows : Prop :=
  ∃ (U U' : C) (k : A.W₀ ⟶ U) (k' : A.W₀ ⟶ U'),
    (⟨U, k⟩ : Σ U : C, A.W₀ ⟶ U) ≠ ⟨U', k'⟩ ∧ FreeArrow k ∧ FreeArrow k' ∧
      (∀ m : U ⟶ U', k ≫ m ≠ k') ∧ ∀ m : U' ⟶ U, k' ≫ m ≠ k

/-- Every free arrow out of `V` factors through each arrow out of `V` in at most one way. -/
def UniquelyFactoredFreeAt (V : C) : Prop :=
  ∀ {U T : C} (h : V ⟶ U) (k : V ⟶ T), FreeArrow k →
    ∀ m m' : U ⟶ T, h ≫ m = k → h ≫ m' = k → m = m'

/-- `uniquely-factored-free-arrows`: at the evaluation object. -/
def UniquelyFactoredFreeArrows : Prop := UniquelyFactoredFreeAt A.W₀

/-- `uniquely-factored-free-arrows-everywhere`: at every reachable object. -/
def UniquelyFactoredFreeArrowsEverywhere : Prop :=
  ∀ {V : C} (_ : A.W₀ ⟶ V), UniquelyFactoredFreeAt V

/-- `free-nonepic-composite`: an arrow `h` out of the evaluation object and arrows `j ≠ j'` after it
with `j ∘ h = j' ∘ h`, the composite free. -/
def FreeNonepicComposite : Prop :=
  ∃ (U T : C) (h : A.W₀ ⟶ U) (j j' : U ⟶ T), j ≠ j' ∧ h ≫ j = h ≫ j' ∧ FreeArrow (h ≫ j)

/-- `trivial-isomorphisms-everywhere`: out of every reachable object the identity is the only
invertible arrow. -/
def TrivialIsomorphismsEverywhere : Prop :=
  ∀ {V U : C} (_ : A.W₀ ⟶ V) (k : V ⟶ U), IsIso k →
    (⟨U, k⟩ : Σ U : C, V ⟶ U) = ⟨V, 𝟙 V⟩

/-- `nonidentity-isomorphism`: some invertible arrow out of the evaluation object is not its
identity. -/
def NonidentityIsomorphism : Prop :=
  ∃ (U : C) (k : A.W₀ ⟶ U), IsIso k ∧ (⟨U, k⟩ : Σ U : C, A.W₀ ⟶ U) ≠ ⟨A.W₀, 𝟙 A.W₀⟩

/-- `retracted-arrows-invertible-everywhere`: out of every reachable object, every arrow with a
retraction is invertible. -/
def RetractedArrowsInvertibleEverywhere : Prop :=
  ∀ {V U : C} (_ : A.W₀ ⟶ V) (k : V ⟶ U) (r : U ⟶ V), k ≫ r = 𝟙 V → IsIso k

/-- `noninvertible-retracted-arrow`: some arrow out of the evaluation object has a retraction but is
not invertible. -/
def NoninvertibleRetractedArrow : Prop :=
  ∃ (U : C) (k : A.W₀ ⟶ U) (r : U ⟶ A.W₀), k ≫ r = 𝟙 A.W₀ ∧ ¬ IsIso k

/-- `relationally-epic-arrows`: every arrow out of every reachable object is an epimorphism. -/
def RelationallyEpicArrows : Prop := ∀ {V U : C} (_ : A.W₀ ⟶ V) (k : V ⟶ U), Epi k

/-- The actual-world proposition is true at the arrow `i` out of the evaluation object: every
proposition in the domain true at the identity is true at `i`. -/
def ActualAt {V : C} (i : A.W₀ ⟶ V) : Prop :=
  ∀ p : A.Dom A.W₀ (.rel .t), (⟨A.W₀, PUnit.unit, 𝟙 A.W₀⟩ : Tuple A.inner .t A.W₀) ∈ A.incl .t A.W₀ p →
    (⟨V, PUnit.unit, i⟩ : Tuple A.inner .t A.W₀) ∈ A.incl .t A.W₀ p

/-- `irreversible-arrow`: some world sees no world at which the actual-world proposition is true. -/
def IrreversibleArrow : Prop :=
  ∃ (V : C) (j : A.W₀ ⟶ V), ∀ (U : C) (l : V ⟶ U), ¬ A.ActualAt (j ≫ l)

/-- `numbered-returning-arrows`: pairwise distinct arrows out of the evaluation object, one for each
natural number, each with a retraction. -/
def NumberedReturningArrows : Prop :=
  ∃ h : ℕ → Σ U : C, A.W₀ ⟶ U, Function.Injective h ∧ ∀ n, ∃ r : (h n).1 ⟶ A.W₀, (h n).2 ≫ r = 𝟙 A.W₀

/-- `independent-pair`: propositions `p`, `q` in the domain at the evaluation object, each nonempty,
disjoint, with arrows `k, k'` into a common target transporting `p` alike and `q` not, and arrows
`l, l'` into a common target transporting `q` alike and `p` not. -/
def IndependentPair : Prop :=
  ∃ p q : A.Dom A.W₀ (.rel .t),
    A.incl .t A.W₀ p ≠ ∅ ∧ A.incl .t A.W₀ q ≠ ∅ ∧ A.incl .t A.W₀ p ∩ A.incl .t A.W₀ q = ∅ ∧
    (∃ (U : C) (k k' : A.W₀ ⟶ U), (A.inner (.rel .t)).map k p = (A.inner (.rel .t)).map k' p ∧
      (A.inner (.rel .t)).map k q ≠ (A.inner (.rel .t)).map k' q) ∧
    ∃ (U : C) (l l' : A.W₀ ⟶ U), (A.inner (.rel .t)).map l q = (A.inner (.rel .t)).map l' q ∧
      (A.inner (.rel .t)).map l p ≠ (A.inner (.rel .t)).map l' p

/-- `infinitely-many-individuals-eventually-everywhere`: every reachable object has an arrow to an
object with infinitely many individuals. -/
def InfinitelyManyIndividualsEventuallyEverywhere : Prop :=
  ∀ {V : C} (_ : A.W₀ ⟶ V), ∃ (U : C) (_ : V ⟶ U), Infinite (A.Dom U .e)

/-! ### Relations between them -/

variable {A}

/-- Trivial left stabilisers make every arrow out of the evaluation object free. -/
theorem TrivialLeftStabilisersEverywhere.free (h : A.TrivialLeftStabilisersEverywhere) {U : C}
    (k : A.W₀ ⟶ U) : FreeArrow k := h (𝟙 _) k

/-- A fixed arrow is not free, so there is none with trivial left stabilisers. -/
theorem FixedArrow.not_trivialLeftStabilisers (h : A.FixedArrow) :
    ¬ A.TrivialLeftStabilisersEverywhere := by
  rintro hT
  obtain ⟨V, k, m, hk, hm⟩ := h
  exact hm (hT.free k m hk)

/-- Everywhere gives the evaluation object. -/
theorem ComparableFreeArrowsEverywhere.here (h : A.ComparableFreeArrowsEverywhere) :
    A.ComparableFreeArrows := h (𝟙 _)

theorem UniquelyFactoredFreeArrowsEverywhere.here (h : A.UniquelyFactoredFreeArrowsEverywhere) :
    A.UniquelyFactoredFreeArrows := h (𝟙 _)

/-- With one object reachable, the conditions at the evaluation object hold everywhere. -/
theorem ComparableFreeArrows.everywhere (hO : A.OneObject) (h : A.ComparableFreeArrows) :
    A.ComparableFreeArrowsEverywhere := by
  intro V _
  obtain rfl : V = A.W₀ := @Subsingleton.elim _ hO _ _
  exact h

theorem UniquelyFactoredFreeArrows.everywhere (hO : A.OneObject) (h : A.UniquelyFactoredFreeArrows) :
    A.UniquelyFactoredFreeArrowsEverywhere := by
  intro V _
  obtain rfl : V = A.W₀ := @Subsingleton.elim _ hO _ _
  exact h

end Premodel

end Classicism.Meta.Intensional
