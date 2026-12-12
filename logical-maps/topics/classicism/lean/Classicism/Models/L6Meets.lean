import Classicism.Models.L6Conditions
import Classicism.Models.Henkin
import Classicism.Models.GluedFreeMonoid
import Classicism.Models.Monoids
import Classicism.Models.PairInjCollapse
import Classicism.Models.Permutations
import Classicism.Models.SymBase
import Classicism.Models.FullActionModels

/-!
# Models meeting the conditions of L6

The proofs named in the records' `lean.meets` (and the groups') for the conditions of
`Models/L6Conditions.lean` (12 December 2026, branch `cloud/l6-topic-arguments`). Each is short:
the work is in the general lemmas there.
-/

namespace Classicism.Meta.Intensional

open CategoryTheory

namespace MonoidModel

variable (M : Type) [Monoid M] [MulAction M ℕ]

/-- The finite-support models have the individuals `ℕ` at their one object. -/
theorem infinitelyManyIndividualsEverywhere : (model M).InfinitelyManyIndividualsEverywhere :=
  fun _ => inferInstanceAs (Infinite ℕ)

/-- And at the evaluation object. -/
theorem infinitelyManyIndividuals : (model M).InfinitelyManyIndividuals :=
  inferInstanceAs (Infinite ℕ)

/-- **An infinite monoid acting faithfully on `ℕ` gives infinitely many propositions**: were there
finitely many, an arrow would be determined by which of them it is in (the propositions `g • n = k • n`,
pinned down by `{n}`), so there would be finitely many arrows. -/
theorem infinitelyManyPropositions_of_infinite [FaithfulSMul M ℕ] [Infinite M] :
    (model M).InfinitelyManyPropositions := by
  by_contra hfin
  rw [Premodel.InfinitelyManyPropositions, not_infinite_iff_finite] at hfin
  classical
  let φ : M → ((model M).Dom (star M) (.rel .t) → Bool) := fun k p =>
    decide (tup k ∈ (model M).incl .t (star M) p)
  have hφ : Function.Injective φ := by
    intro k k' e
    refine FaithfulSMul.eq_of_smul_eq_smul (α := ℕ) fun n => ?_
    obtain ⟨q, hq⟩ := exists_inner (M := M) ⟨{n}, Set.finite_singleton n, agreeSet_pinned {n} k⟩
    have hq' : (model M).incl .t (star M) q = agreeSet {n} k := hq
    have hk : φ k q = true := by
      simp only [φ, decide_eq_true_eq]
      rw [hq']; intro x hx; rw [Set.mem_singleton_iff.1 hx]
    have hk' : tup k' ∈ (model M).incl .t (star M) q := by
      have := (congrFun e q) ▸ hk
      simpa [φ] using this
    rw [hq'] at hk'
    exact (hk' n rfl).symm
  have hfin' : Finite ((model M).Dom (star M) (.rel .t)) := hfin
  have := Finite.of_injective φ hφ
  exact not_finite M

/-- **A free arrow makes the monoid infinite**, when it acts faithfully: in a finite monoid the
arrows other than `k` are told apart from `k` on a finite set, on which no other arrow agrees with
`k`. -/
theorem infinite_of_free [FaithfulSMul M ℕ] {k : M} (hk : Free k) : Infinite M := by
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  have hd : ∀ k' : {k' : M // k' ≠ k}, ∃ n : ℕ, k'.1 • n ≠ k • n := fun k' => by
    by_contra h
    exact k'.2 (FaithfulSMul.eq_of_smul_eq_smul (α := ℕ) fun n => not_not.1 fun hn => h ⟨n, hn⟩)
  choose d hd using hd
  obtain ⟨k', hag, n, hn⟩ := hk (Set.range d) (Set.finite_range d)
  have hne : k' ≠ k := fun e => hn (by rw [e])
  exact hd ⟨k', hne⟩ (hag _ ⟨⟨k', hne⟩, rfl⟩)

/-- So, with one object, infinitely many propositions everywhere. -/
theorem infinitelyManyPropositionsEverywhere [FaithfulSMul M ℕ] [Infinite M] :
    (model M).InfinitelyManyPropositionsEverywhere :=
  Premodel.InfinitelyManyPropositions.everywhere (oneObject M) (infinitelyManyPropositions_of_infinite M)

end MonoidModel

namespace Monoids

open MonoidModel

/-! The finite-support members' monoids are infinite. -/

instance : Infinite monoSurj := infinite_of_free monoSurj (MonoSurj.free 1)
instance : Infinite mono := infinite_of_free mono (Mono.free 1)
instance : Infinite mono01 := infinite_of_free mono01 (Mono01.free_of_collapse Mono01.zero rfl)
instance : Infinite monoSurj01 :=
  infinite_of_free monoSurj01 (MonoSurj01.free_of_collapse MonoSurj01.half (by decide))
instance : Infinite truncs := infinite_of_free truncs Truncs.free_one
instance : Infinite pairInjCol := infinite_of_free pairInjCol (PairInjCol.free 1)

instance : Infinite pow2 := Infinite.of_injective Pow2.f fun a b e => by
  have key : ∀ a b : ℕ, a < b → Pow2.f a ≠ Pow2.f b := fun a b hab e => by
    have := congrArg (fun g : pow2 => (g : F) (2 ^ a)) e
    simp only [Pow2.f_apply, Nat.div_self (Nat.pow_pos (n := a) two_pos),
      Nat.div_eq_of_lt (Nat.pow_lt_pow_right one_lt_two hab), mul_zero, mul_one] at this
    exact (Nat.pow_pos (n := a) two_pos).ne' this
  rcases lt_trichotomy a b with h | h | h
  · exact absurd e (key a b h)
  · exact h
  · exact absurd e.symm (key b a h)

instance : Infinite shifts := Infinite.of_injective Shifts.k fun a b e => by
  have := congrArg (fun g : shifts => (g : F) (a + b + 1)) e
  change a + b + 1 - a = a + b + 1 - b at this
  omega

end Monoids

namespace Henkin

/-- The Henkin model over `ℕ` has infinitely many individuals at its one object. -/
theorem nat_infinitelyManyIndividualsEverywhere : (model ℕ).InfinitelyManyIndividualsEverywhere :=
  fun _ => inferInstanceAs (Infinite ℕ)

/-- And the finite-extension properties, being extensionally full. -/
theorem finiteExtensionPropertiesEverywhere (D : Type) [Nonempty D] :
    (model D).FiniteExtensionPropertiesEverywhere :=
  (extFull D).finiteExtensionPropertiesEverywhere

end Henkin

namespace FreeMonoidMembers

/-- The thread individuals are infinitely many at the one object. -/
theorem thread_infinitely_many_individuals_everywhere :
    freeMonoidThread.model.InfinitelyManyIndividualsEverywhere :=
  fun _ => FreeObj.thread_infinite

theorem thread_infinitely_many_propositions_everywhere :
    freeMonoidThread.model.InfinitelyManyPropositionsEverywhere :=
  Premodel.InfinitelyManyPropositions.everywhere thread_oneObject thread_infinitely_many_propositions

theorem singleton_infinitely_many_propositions_everywhere :
    freeMonoidSingleton.model.InfinitelyManyPropositionsEverywhere :=
  Premodel.InfinitelyManyPropositions.everywhere singleton_oneObject
    singleton_infinitely_many_propositions

end FreeMonoidMembers


namespace SymBase

/-- **A symmetric ideally full model meets `finite-extension-properties-everywhere`**: being finite is
a property of properties blind to the arrow, so pinned down by `∅`, and symmetric, a symmetry `g`
having an inverse `g'` that carries the extension of `g · P` injectively into that of `P`. -/
theorem finiteExtensionPropertiesEverywhere (S : SymBase) :
    S.model.FiniteExtensionPropertiesEverywhere := by
  intro V _ σ _
  let Φ : Intension S.model.inner (.arr (tP σ) .t) V :=
    {p | (Premodel.pext (B := S.model) p.2.1.1).Finite}
  obtain ⟨X, hX⟩ := (mem_range_symIncl S.F.De S.G S.J (.arr (tP σ) .t) V Φ).2
    ⟨⟨∅, S.J.finite Set.finite_empty, fun U h i _ => Set.ext fun _ => Iff.rfl⟩, by
      rintro U ⟨P, ⟨⟩⟩ k g hg hP
      obtain ⟨g', hg', e₁, e₂⟩ := S.G_inv U g hg
      have hsub : Premodel.pext (B := S.model) ((S.model.inner (tP σ)).map g P) ⊆
          (S.model.inner σ).map g' ⁻¹' Premodel.pext (B := S.model) P := fun u hu => by
        have hu' : (⟨U, (u, PUnit.unit), g⟩ : Tuple S.model.inner (.arr σ .t) U) ∈
            S.model.incl (.arr σ .t) U P := by
          have := hu
          change (⟨U, (u, PUnit.unit), 𝟙 U⟩ : Tuple S.model.inner (.arr σ .t) U) ∈
            S.model.incl (.arr σ .t) U ((S.model.inner (tP σ)).map g P) at this
          rw [S.model.incl_map (.arr σ .t) g P, Intension.mem_map, Category.comp_id] at this
          exact this
        have := (S.model_domSym (.arr σ .t) U P) U (u, PUnit.unit) g g' hg' hu'
        rw [e₁] at this
        exact this
      have hinj : Function.Injective ((S.model.inner σ).map g') := fun x y e => by
        have := congrArg ((S.model.inner σ).map g) e
        rwa [Premodel.map_map_inv e₂, Premodel.map_map_inv e₂] at this
      exact (hP.preimage hinj.injOn).subset hsub⟩
  have hX' : S.model.incl (.arr (tP σ) .t) V X = Φ := hX
  exact ⟨X, by ext a; show _ ∈ S.model.incl (.arr (tP σ) .t) V X ↔ _; rw [hX']; rfl⟩

end SymBase


namespace MSet

variable (M : Type) [Monoid M]

/-- **A full M-set model on an infinite monoid has infinitely many propositions**: the singletons of
the arrows are distinct propositions, all present. -/
theorem infinitelyManyPropositions [Infinite M] : (model M).InfinitelyManyPropositions := by
  let f : M → (model M).Dom (SingleObj.star M) (.rel .t) := fun m =>
    Classical.choose (model_full M .t (SingleObj.star M) {arrow M m})
  have hf : ∀ m, (model M).incl .t (SingleObj.star M) (f m) = {arrow M m} := fun m =>
    Classical.choose_spec (model_full M .t (SingleObj.star M) {arrow M m})
  refine Infinite.of_injective f fun m n e => arrow_injective M ?_
  have := congrArg ((model M).incl .t (SingleObj.star M)) e
  rw [hf, hf] at this
  exact Set.singleton_eq_singleton_iff.1 this

theorem infinitelyManyPropositionsEverywhere [Infinite M] :
    (model M).InfinitelyManyPropositionsEverywhere :=
  Premodel.InfinitelyManyPropositions.everywhere (Premodel.oneObject_of_subsingleton _)
    (infinitelyManyPropositions M)

end MSet

namespace FullActionModels

instance : Infinite surj := Infinite.of_injective
  (fun n : ℕ => (⟨fun x => x - n, fun y => ⟨y + n, by show y + n - n = y; omega⟩⟩ : surj))
  fun a b e => by
    have := congrArg (fun f : surj => (f : Function.End ℕ) (a + b + 1)) e
    change a + b + 1 - a = a + b + 1 - b at this
    omega

end FullActionModels

end Classicism.Meta.Intensional
