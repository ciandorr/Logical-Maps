import Classicism.Models.R3Pair
import Classicism.Models.Conditions

/-!
# Models meeting `actuality-contingent` and `independent-pair`

The proofs, for the map's Lean models, of the conditions the arguments of
`Models/R3Sigma.lean` and `Models/R3Pair.lean` require, beyond the full models
(`R3.actualityContingent_of_full`): the finite-support models on one object
(`MonoidModel.model M`), from the conditions they already meet in Lean.

Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 12 December 2026 (branch
`cloud/r3-sigma-interpretations`).
-/

namespace Classicism.Meta.Intensional.R3

open CategoryTheory Premodel MonoidModel

/-! ### The ideally full models over a monoid acting on `ℕ` -/

section monoid

variable {M : Type} [Monoid M] [MulAction M ℕ]

omit [MulAction M ℕ] in
theorem monoid_obj_eq (V : SingleObj M) : V = star M := Subsingleton.elim _ _

omit [MulAction M ℕ] in
/-- A monoid element as an arrow of the one-object category. -/
abbrev arr (g : M) : star M ⟶ star M := g

/-- The transport of `ofPred P` along `k`: the arrows `j` with `P (j * k)`. -/
theorem mem_map_ofPred (P : M → Prop) (k j : M) :
    (⟨star M, PUnit.unit, (j : star M ⟶ star M)⟩ : Tuple (model M).inner .t (star M)) ∈
      Intension.map (model M).inner (arr k) (ofPred P) ↔ P (j * k) := by
  rw [Intension.mem_map]; rfl

/-- **`actuality-contingent`** in the finite-support model over a nontrivial monoid whose `{1}`
is pinned down by a finite set: `{1}` is the actual-world proposition; at `1` some other arrow
leads outside it, and at another arrow the identity does. -/
theorem actualityContingent_monoid (hpin : ActualWorldPinned M) (hne : ∃ g : M, g ≠ 1) :
    ActualityContingent (model M) := by
  obtain ⟨a, ha⟩ := exists_inner hpin
  have ha' : (model M).incl .t (model M).W₀ a = ({tup (1 : M)} : Prop' M) := ha
  obtain ⟨g, hg⟩ := hne
  have hact : IsActualProp (model M) a := by
    refine ⟨?_, fun p hp => ?_⟩
    · show (⟨star M, PUnit.unit, 𝟙 (star M)⟩ : Tuple (model M).inner .t (star M)) ∈ (model M).incl .t (model M).W₀ a
      rw [ha', tup_id]; rfl
    · rw [ha', Set.singleton_subset_iff, ← tup_id]; exact hp
  have hnec : ∀ {V : SingleObj M} (h : (model M).W₀ ⟶ V), ∃ (U : SingleObj M) (k : V ⟶ U),
      (⟨U, PUnit.unit, h ≫ k⟩ : Tuple (model M).inner .t (model M).W₀) ∉ (model M).incl .t (model M).W₀ a := by
    intro V h
    obtain rfl := monoid_obj_eq V
    rw [ha']
    by_cases e : arrow h = 1
    · refine ⟨star M, (arr g), fun hm => hg ?_⟩
      have := tup_injective (Set.mem_singleton_iff.1 hm)
      rw [SingleObj.comp_as_mul] at this
      simpa [arrow, e] using this
    · refine ⟨star M, 𝟙 _, fun hm => e ?_⟩
      have := tup_injective (Set.mem_singleton_iff.1 hm)
      simpa [arrow] using this
  refine ⟨a, hact, hnec, ?_⟩
  obtain ⟨U, k, hk⟩ := hnec (𝟙 (model M).W₀)
  exact ⟨U, 𝟙 _ ≫ k, fun H => hk (by simpa [Intension.True, Intension.mem_map] using H)⟩

/-- **`independent-pair`** in the finite-support model over a monoid, from two predicates on
arrows pinned down by finite sets, each holding of some arrow and never together, with two
arrows agreeing where the first is pinned and disagreeing on the second, and conversely. -/
theorem independentPair_monoid (P Q : M → Prop) (Np Nq : Set ℕ) (hNp : Np.Finite) (hNq : Nq.Finite)
    (hP : ∀ g g' : M, (∀ x ∈ Np, g • x = g' • x) → (P g ↔ P g'))
    (hQ : ∀ g g' : M, (∀ x ∈ Nq, g • x = g' • x) → (Q g ↔ Q g'))
    (g₀ g₁ : M) (hP₀ : P g₀) (hQ₁ : Q g₁) (hdisj : ∀ g, P g → ¬ Q g)
    (k k' : M) (hk : ∀ x ∈ Np, k • x = k' • x) (hQk : Q k) (hQk' : ¬ Q k')
    (l l' : M) (hl : ∀ x ∈ Nq, l • x = l' • x) (hPl : P l) (hPl' : ¬ P l') :
    IndependentPair (model M) := by
  obtain ⟨p, hp⟩ := exists_inner ⟨Np, hNp, ofPred_pinned P Np hP⟩
  obtain ⟨q, hq⟩ := exists_inner ⟨Nq, hNq, ofPred_pinned Q Nq hQ⟩
  have hp' : (model M).incl .t (model M).W₀ p = ofPred P := hp
  have hq' : (model M).incl .t (model M).W₀ q = ofPred Q := hq
  have alike : ∀ (R : M → Prop) (N : Set ℕ), (∀ g g' : M, (∀ x ∈ N, g • x = g' • x) → (R g ↔ R g')) →
      ∀ k k' : M, (∀ x ∈ N, k • x = k' • x) →
        Intension.map (model M).inner (arr k) (ofPred R) =
          Intension.map (model M).inner (arr k') (ofPred R) := by
    intro R N hR k k' hkk
    ext t
    rw [tuple_eq t, mem_map_ofPred, mem_map_ofPred]
    exact hR _ _ fun x hx => by rw [mul_smul, mul_smul, hkk x hx]
  have unlike : ∀ (R : M → Prop) (k k' : M), R k → ¬ R k' →
      Intension.map (model M).inner (arr k) (ofPred R) ≠
        Intension.map (model M).inner (arr k') (ofPred R) := by
    intro R k k' hk hk' e
    have := congrArg (fun S => tup (1 : M) ∈ S) e
    simp only [eq_iff_iff] at this
    rw [mem_map_ofPred, mem_map_ofPred, one_mul, one_mul] at this
    exact hk' (this.1 hk)
  refine ⟨p, q, ⟨tup g₀, by rw [hp']; exact hP₀⟩, ⟨tup g₁, by rw [hq']; exact hQ₁⟩, ?_,
    ⟨star M, (arr k), (arr k'), ?_, ?_⟩,
    ⟨star M, (arr l), (arr l'), ?_, ?_⟩⟩
  · rw [hp', hq', Set.disjoint_left]
    intro t h1 h2
    exact hdisj _ h1 h2
  · rw [hp']; exact alike P Np hP k k' hk
  · rw [hq']; exact unlike Q k k' hQk hQk'
  · rw [hq']; exact alike Q Nq hQ l l' hl
  · rw [hp']; exact unlike P l l' hPl hPl'

end monoid

end Classicism.Meta.Intensional.R3
