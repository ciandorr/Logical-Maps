import Classicism.Models.FullActionModels

/-!
# Small full action models: general facts

Facts about the full action model of the pure language on any category, with any action `De`
for `e` (`fullModel`), that the members of the map's group `full-action-models` use to meet the
topic's conditions: the actual world is isolated when nothing returns to the identity
(`isolated`), an arrow other than the identity (`nonidentity`), how many propositions there are
(`finitely_many`, `infinitely_many`, `fewer_after`), and the same for a partial order, where every
arrow is unique (`PartialOrder` section), with individuals growing along the order (`inclDe`).

Added 11 December 2026 by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr.
-/

namespace Classicism.Meta.Intensional

open CategoryTheory

namespace SmallFull

variable {C : Type} [SmallCategory C]

/-- The full action model of the pure language on `C`, based at `W₀`, with the action `De` for
`e`. `FullActionModels.unitModel` is the one with `De` the constant `Unit`. -/
noncomputable abbrev fullModel (De : C ⥤ Type) (W₀ : C) (ne : ∀ W : C, Nonempty (De.obj W)) :
    Premodel Signature.pure C :=
  Premodel.full De W₀ ne (fun c => nomatch c)

variable (De : C ⥤ Type) (W₀ : C) (ne : ∀ W : C, Nonempty (De.obj W))

theorem fullModel_isModel : (fullModel De W₀ ne).IsModel := Premodel.full_isModel _

theorem fullModel_full : (fullModel De W₀ ne).Full := fun ρ W => fullIncl_surjective _ ρ W

/-- **The actual world is isolated** when an arrow out of the base returns to its identity only
if it is the identity: no world other than the actual one sees it. -/
theorem isolated (hret : ∀ {V : C} (i : W₀ ⟶ V) (j : V ⟶ W₀), i ≫ j = 𝟙 W₀ →
      (⟨V, i⟩ : Σ V : C, W₀ ⟶ V) = ⟨W₀, 𝟙 W₀⟩) :
    (fullModel De W₀ ne).ActualWorldIsolated := by
  obtain ⟨a, ha⟩ := fullModel_full De W₀ ne .t W₀
    ({⟨W₀, PUnit.unit, 𝟙 W₀⟩} : Set (Σ V : C, PUnit × (W₀ ⟶ V)))
  refine ⟨a, ?_, fun p hp => ?_, fun {V U} i j hi => ?_⟩
  · change (⟨W₀, PUnit.unit, 𝟙 W₀⟩ : Σ V : C, PUnit × (W₀ ⟶ V)) ∈
      (fullModel De W₀ ne).incl .t W₀ a
    exact ha ▸ Set.mem_singleton _
  · change (fullModel De W₀ ne).incl .t W₀ a ⊆ (fullModel De W₀ ne).incl .t W₀ p
    rw [ha]
    intro t ht
    rw [Set.mem_singleton_iff.1 ht]
    exact hp
  · change (⟨V, PUnit.unit, i⟩ : Σ V : C, PUnit × (W₀ ⟶ V)) ∉
      (fullModel De W₀ ne).incl .t W₀ a at hi
    change (⟨U, PUnit.unit, i ≫ j⟩ : Σ V : C, PUnit × (W₀ ⟶ V)) ∉
      (fullModel De W₀ ne).incl .t W₀ a
    rw [ha] at hi ⊢
    intro h
    obtain ⟨hU, hh⟩ := Sigma.mk.inj_iff.mp h
    subst hU
    have e : i ≫ j = 𝟙 _ := (Prod.mk.inj (eq_of_heq hh)).2
    obtain ⟨hV, hi'⟩ := Sigma.mk.inj_iff.mp (hret i j e)
    subst hV
    exact hi (Set.mem_singleton_iff.2 (by rw [eq_of_heq hi']))

/-- An arrow out of the base other than its identity. -/
theorem nonidentity {V : C} (k : W₀ ⟶ V) (hk : (⟨V, k⟩ : Σ V : C, W₀ ⟶ V) ≠ ⟨W₀, 𝟙 W₀⟩) :
    (fullModel De W₀ ne).NonidentityArrow :=
  ⟨V, k, fun e => hk (congrArg (fun x : Σ V : C, PUnit.{1} × (W₀ ⟶ V) =>
    (⟨x.1, x.2.2⟩ : Σ V : C, W₀ ⟶ V)) e)⟩

/-- An arrow to another object is not the identity. -/
theorem nonidentity_of_ne {V : C} (k : W₀ ⟶ V) (hV : V ≠ W₀) :
    (fullModel De W₀ ne).NonidentityArrow :=
  nonidentity De W₀ ne k fun e => hV (congrArg Sigma.fst e)

/-- An endomorphism of the base other than its identity. -/
theorem nonidentity_of_endo (k : W₀ ⟶ W₀) (hk : k ≠ 𝟙 W₀) :
    (fullModel De W₀ ne).NonidentityArrow :=
  nonidentity De W₀ ne k fun e => hk (eq_of_heq (Sigma.mk.inj_iff.mp e).2)

/-- An arrow with no retraction. -/
theorem unretracted {V : C} (k : W₀ ⟶ V) (hk : ∀ m : V ⟶ W₀, k ≫ m ≠ 𝟙 W₀) :
    (fullModel De W₀ ne).UnretractedArrow :=
  ⟨V, k, hk⟩

/-- The worlds after `V`, as the tuples of the propositional domain there, are the arrows out
of `V`. -/
def tupleEquiv (V : C) : (Σ U : C, PUnit.{1} × (V ⟶ U)) ≃ (Σ U : C, V ⟶ U) :=
  Equiv.sigmaCongrRight fun _ => Equiv.punitProd _

theorem tuple_finite {V : C} (h : Finite (Σ U : C, V ⟶ U)) :
    Finite (Σ U : C, PUnit.{1} × (V ⟶ U)) :=
  Finite.of_equiv _ (tupleEquiv V).symm

theorem tuple_infinite {V : C} (h : Infinite (Σ U : C, V ⟶ U)) :
    Infinite (Σ U : C, PUnit.{1} × (V ⟶ U)) :=
  Infinite.of_injective _ (tupleEquiv V).symm.injective

/-- Finitely many propositions at the base when finitely many arrows leave it. -/
theorem finitely_many (h : Finite (Σ U : C, W₀ ⟶ U)) :
    (fullModel De W₀ ne).FinitelyManyPropositions := by
  have := tuple_finite h
  change Finite (Set (Σ U : C, PUnit × (W₀ ⟶ U)))
  infer_instance

/-- Finitely many propositions at every object reachable from the base when finitely many arrows
leave each. -/
theorem finitely_many_everywhere_of (h : ∀ {V : C} (_ : W₀ ⟶ V), Finite (Σ U : C, V ⟶ U)) :
    (fullModel De W₀ ne).FinitelyManyPropositionsEverywhere := fun {V} k => by
  have := tuple_finite (h k)
  change Finite (Set (Σ U : C, PUnit × (V ⟶ U)))
  infer_instance

/-- Finitely many propositions everywhere on a finite category. -/
theorem finitely_many_everywhere [Finite C] [∀ V U : C, Finite (V ⟶ U)] :
    (fullModel De W₀ ne).FinitelyManyPropositionsEverywhere :=
  finitely_many_everywhere_of De W₀ ne fun _ => inferInstance

theorem finitely_many_of_finite [Finite C] [∀ V U : C, Finite (V ⟶ U)] :
    (fullModel De W₀ ne).FinitelyManyPropositions :=
  finitely_many De W₀ ne inferInstance

/-- Infinitely many propositions at the base when infinitely many arrows leave it: their
singletons. -/
theorem infinitely_many (h : Infinite (Σ U : C, W₀ ⟶ U)) :
    (fullModel De W₀ ne).InfinitelyManyPropositions := by
  have := tuple_infinite h
  change Infinite (Set (Σ U : C, PUnit × (W₀ ⟶ U)))
  exact Infinite.of_injective (fun x => ({x} : Set _)) Set.singleton_injective

/-- Infinitely many arrows from the base, when infinitely many go to one object. -/
theorem sigma_infinite_of {V : C} (h : Infinite (W₀ ⟶ V)) : Infinite (Σ U : C, W₀ ⟶ U) :=
  Infinite.of_injective (fun k : W₀ ⟶ V => (⟨V, k⟩ : Σ U : C, W₀ ⟶ U)) fun _ _ e =>
    eq_of_heq (Sigma.mk.inj_iff.mp e).2

/-- **Fewer propositions after an arrow**: the base has at least three propositions (`∅`, the
actual world, and the singleton of an arrow `k` other than the identity), and after `k` every
object has only one world, so at most two propositions. -/
theorem fewer_after {V : C} (k : W₀ ⟶ V) (hk : (⟨V, k⟩ : Σ V : C, W₀ ⟶ V) ≠ ⟨W₀, 𝟙 W₀⟩)
    (hV : ∀ {U : C} (_ : V ⟶ U), Subsingleton (Σ W : C, U ⟶ W)) :
    (fullModel De W₀ ne).FewerPropositionsAfter := by
  refine ⟨3, V, k, ?_, fun U j f hf => ?_⟩
  · let t0 : Σ V : C, PUnit.{1} × (W₀ ⟶ V) := ⟨W₀, PUnit.unit, 𝟙 W₀⟩
    let t1 : Σ V : C, PUnit.{1} × (W₀ ⟶ V) := ⟨V, PUnit.unit, k⟩
    have h01 : t0 ≠ t1 := fun e => hk (congrArg (tupleEquiv W₀) e).symm
    let f : Fin 3 → Set (Σ V : C, PUnit.{1} × (W₀ ⟶ V)) := ![∅, {t0}, {t1}]
    refine ⟨f, fun i i' e => ?_⟩
    fin_cases i <;> fin_cases i' <;> simp only [f] at e <;>
      first
        | rfl
        | exact absurd e.symm (Set.singleton_ne_empty _)
        | exact absurd e (Set.singleton_ne_empty _)
        | exact absurd (Set.singleton_eq_singleton_iff.1 e) h01
        | exact absurd (Set.singleton_eq_singleton_iff.1 e).symm h01
  · have hs0 := hV j
    have hs : Subsingleton (Σ W : C, PUnit.{1} × (U ⟶ W)) := (tupleEquiv U).subsingleton
    have univ_of : ∀ S : Set (Σ W : C, PUnit.{1} × (U ⟶ W)), S.Nonempty → S = Set.univ :=
      fun S ⟨y, hy⟩ => Set.eq_univ_of_forall fun x => Subsingleton.elim y x ▸ hy
    let g : Set (Σ W : C, PUnit.{1} × (U ⟶ W)) → Bool :=
      fun S => @decide S.Nonempty (Classical.dec _)
    have hg : Function.Injective g := by
      intro S S' e
      by_cases hS : S.Nonempty <;> by_cases hS' : S'.Nonempty
      · rw [univ_of S hS, univ_of S' hS']
      · simp [g, hS, hS'] at e
      · simp [g, hS, hS'] at e
      · rw [Set.not_nonempty_iff_eq_empty.1 hS, Set.not_nonempty_iff_eq_empty.1 hS']
    let f' : Fin 3 → Set (Σ W : C, PUnit.{1} × (U ⟶ W)) := f
    have := Fintype.card_le_of_injective (g ∘ f') (hg.comp hf)
    simp at this

/-! ### Infinitely many fixed individuals

The group's variant `individuals-fixed-infinite`: the same infinite set `ℕ` of individuals at every
object, every arrow acting as the identity. -/

/-- The constant action `ℕ`. -/
def natDe (C : Type) [SmallCategory C] : C ⥤ Type := (Functor.const C).obj ℕ

/-- The full model with the individuals `ℕ`, fixed by every arrow. -/
noncomputable abbrev natModel (W₀ : C) : Premodel Signature.pure C :=
  fullModel (natDe C) W₀ (fun _ => ⟨(0 : ℕ)⟩)

theorem natModel_infinitely_many_individuals (W₀ : C) : (natModel W₀).InfinitelyManyIndividuals :=
  inferInstanceAs (Infinite ℕ)

/-! ### Partial orders

In the category of a partial order there is at most one arrow between two objects, and an
arrow back to the base is its identity. -/

section PartialOrder

variable {P : Type} [PartialOrder P] (D : P ⥤ Type) (p₀ : P) (nD : ∀ W : P, Nonempty (D.obj W))

/-- In a partial order, the actual world is isolated. -/
theorem order_isolated : (fullModel D p₀ nD).ActualWorldIsolated :=
  isolated D p₀ nD fun {V} i j _ => by
    obtain rfl : V = p₀ := le_antisymm (leOfHom j) (leOfHom i)
    rw [Subsingleton.elim i (𝟙 V)]

/-- In a partial order, retractions are unique. -/
theorem order_unique_retractions : (fullModel D p₀ nD).UniqueRetractionsEverywhere :=
  fun _ _ r r' _ _ => Subsingleton.elim r r'

/-- An arrow to a strictly later object has no retraction. -/
theorem order_unretracted {V : P} (h : p₀ < V) : (fullModel D p₀ nD).UnretractedArrow :=
  unretracted D p₀ nD (homOfLE h.le) fun m _ => absurd (leOfHom m) (not_le_of_gt h)

theorem order_nonidentity {V : P} (h : p₀ < V) : (fullModel D p₀ nD).NonidentityArrow :=
  nonidentity_of_ne D p₀ nD (homOfLE h.le) (ne_of_gt h)

/-- After a maximal object there is only that object. -/
theorem order_subsingleton_of_maximal {V : P} (hV : ∀ U : P, V ≤ U → U = V) {U : P} (j : V ⟶ U) :
    Subsingleton (Σ W : P, U ⟶ W) := ⟨by
  rintro ⟨W, h⟩ ⟨W', h'⟩
  obtain rfl := hV U (leOfHom j)
  obtain rfl := hV W (leOfHom h)
  obtain rfl := hV W' (leOfHom h')
  rw [Subsingleton.elim h h']⟩

end PartialOrder

/-- **Individuals growing along a preorder**: at `p` the members of `S p`, a monotone family of
subsets of a fixed set `X`, each arrow acting as the inclusion. So the individuals at a later
object include those at an earlier one, and some may be new. -/
def inclDe {P : Type} [Preorder P] {X : Type} (S : P → Set X) (hS : Monotone S) : P ⥤ Type where
  obj p := S p
  map f := TypeCat.ofHom fun x => ⟨x.1, hS (leOfHom f) x.2⟩
  map_id _ := by
    ext x
    rfl
  map_comp _ _ := by
    ext x
    rfl

end SmallFull

end Classicism.Meta.Intensional
