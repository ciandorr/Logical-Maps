import Classicism.Models.R3Pair
import Classicism.Models.Conditions
import Classicism.Models.Monoids
import Classicism.Models.PairInjCollapse
import Classicism.Semantics.IntensionalExamples
import Classicism.Models.FullActionModels
import Classicism.Models.Permutations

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
@[elab_without_expected_type]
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
@[elab_without_expected_type]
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

/-! ### Non-identity arrows of two of Appendix D's monoids -/

theorem pow2_ne_one : ∃ g : Monoids.pow2, g ≠ 1 := ⟨Monoids.Pow2.f 1, fun h => by
  have := congrArg (fun g : Monoids.pow2 => (g : Monoids.F) 1) h
  simp [Monoids.Pow2.f, Monoids.round] at this
  exact Nat.zero_ne_one this⟩

theorem shifts_ne_one : ∃ g : Monoids.shifts, g ≠ 1 := ⟨Monoids.Shifts.k 1, fun h => by
  have := congrArg (fun g : Monoids.shifts => (g : Monoids.F) 1) h
  simp [Monoids.Shifts.k, Monoids.shift] at this
  exact Nat.zero_ne_one this⟩


/-! ### `independent-pair` in Appendix D's monoids

The propositions and arrows are the records' (`models/finite-support-*.yaml`, under
`independent-pair`). -/

section appendixD

open Monoids

/-- A monotone surjection of `ℕ` rises by at most one at each step. -/
theorem monoSurj_step (g : F) (hm : Monotone g) (hs : Function.Surjective g) (x : ℕ) :
    g (x + 1) ≤ g x + 1 := by
  by_contra h
  obtain ⟨y, hy⟩ := hs (g x + 1)
  rcases le_or_gt y x with hyx | hyx
  · have := hm hyx; omega
  · have := hm (show x + 1 ≤ y by omega); omega

theorem singleton_agree {M : Type} [Monoid M] [MulAction M ℕ] (n : ℕ) (k k' : M)
    (h : k • n = k' • n) : ∀ x ∈ ({n} : Set ℕ), k • x = k' • x := by
  intro x hx
  rw [Set.mem_singleton_iff.1 hx]; exact h

/-- `finite-support-monotone-maps`: `p := {h : h 1 = 0}`, `q := {h : h 0 ≥ 1}`. -/
theorem mono_independentPair : IndependentPair (model mono) := by
  let c1 : mono := ⟨fun _ => 1, monotone_const⟩
  refine independentPair_monoid (fun g : mono => (g : F) 1 = 0) (fun g : mono => 1 ≤ (g : F) 0)
    {1} {0} (Set.finite_singleton _) (Set.finite_singleton _)
    (fun g g' h => by rw [show (g : F) 1 = (g' : F) 1 from h 1 rfl])
    (fun g g' h => by rw [show (g : F) 0 = (g' : F) 0 from h 0 rfl])
    Mono.zero c1 rfl le_rfl ?_ c1 1 (singleton_agree 1 _ _ rfl) le_rfl ?_ Mono.zero 1
    (singleton_agree 0 _ _ rfl) rfl ?_
  · intro g (h1 : (g : F) 1 = 0) (h0 : 1 ≤ (g : F) 0)
    have : (g : F) 0 ≤ (g : F) 1 := g.2 (show (0 : ℕ) ≤ 1 by omega)
    omega
  · show ¬ 1 ≤ (0 : ℕ); omega
  · show ¬ (1 : ℕ) = 0; omega

/-- `finite-support-monotone-surjections`: `p := {h : h 1 = 0}`, `q := {h : h 2 = 2}`. -/
theorem monoSurj_independentPair : IndependentPair (model monoSurj) := by
  let r : monoSurj := ⟨rep 1, rep_mono 1, rep_surj 1⟩
  let u : monoSurj := ⟨pred, pred_mono, pred_surj⟩
  refine independentPair_monoid (fun g : monoSurj => (g : F) 1 = 0) (fun g : monoSurj => (g : F) 2 = 2)
    {1} {2} (Set.finite_singleton _) (Set.finite_singleton _)
    (fun g g' h => by rw [show (g : F) 1 = (g' : F) 1 from h 1 rfl])
    (fun g g' h => by rw [show (g : F) 2 = (g' : F) 2 from h 2 rfl])
    u 1 rfl rfl ?_ 1 r (singleton_agree 1 _ _ rfl) rfl ?_ u r (singleton_agree 2 _ _ rfl) rfl ?_
  · intro g (h1 : (g : F) 1 = 0) (h2 : (g : F) 2 = 2)
    have : (g : F) 2 ≤ (g : F) 1 + 1 := monoSurj_step (g : F) g.2.1 g.2.2 1
    omega
  · show ¬ rep 1 2 = 2; simp [rep]
  · show ¬ rep 1 1 = 0; simp [rep]

/-- `finite-support-identity-or-collapse`: `p := {h : h 2 = 0}`, `q := {h : h 1 ≥ 1}`. -/
theorem mono01_independentPair : IndependentPair (model mono01) := by
  let col : mono01 := ⟨fun x => if x ≤ 1 then 0 else x, fun a b hab => by
      simp only; split_ifs <;> omega, Or.inl rfl⟩
  let u : mono01 := ⟨pred, pred_mono, Or.inl rfl⟩
  refine independentPair_monoid (fun g : mono01 => (g : F) 2 = 0) (fun g : mono01 => 1 ≤ (g : F) 1)
    {2} {1} (Set.finite_singleton _) (Set.finite_singleton _)
    (fun g g' h => by rw [show (g : F) 2 = (g' : F) 2 from h 2 rfl])
    (fun g g' h => by rw [show (g : F) 1 = (g' : F) 1 from h 1 rfl])
    Mono01.zero 1 rfl le_rfl ?_ 1 col (singleton_agree 2 _ _ rfl) le_rfl ?_ Mono01.zero u
    (singleton_agree 1 _ _ rfl) rfl ?_
  · intro g (h2 : (g : F) 2 = 0) (h1 : 1 ≤ (g : F) 1)
    have : (g : F) 1 ≤ (g : F) 2 := g.2.1 (show (1 : ℕ) ≤ 2 by omega)
    omega
  · show ¬ 1 ≤ (if (1 : ℕ) ≤ 1 then 0 else 1); simp
  · show ¬ pred 2 = 0; simp [pred]

/-- `finite-support-identity-or-collapse-surjections`: `p := {h : h 2 = 0}`,
`q := {h : h 3 = 2}`. -/
theorem monoSurj01_independentPair : IndependentPair (model monoSurj01) := by
  let u : monoSurj01 := ⟨pred, pred_mono, pred_surj, Or.inl rfl⟩
  let v : monoSurj01 := ⟨step 1, step_mono 1, step_surj 1, Or.inl rfl⟩
  let w : monoSurj01 := ⟨fun x => x - 2, fun _ _ h => Nat.sub_le_sub_right h 2,
    fun y => ⟨y + 2, by simp⟩, Or.inl rfl⟩
  refine independentPair_monoid (fun g : monoSurj01 => (g : F) 2 = 0) (fun g : monoSurj01 => (g : F) 3 = 2)
    {2} {3} (Set.finite_singleton _) (Set.finite_singleton _)
    (fun g g' h => by rw [show (g : F) 2 = (g' : F) 2 from h 2 rfl])
    (fun g g' h => by rw [show (g : F) 3 = (g' : F) 3 from h 3 rfl])
    w u rfl rfl ?_ u v (singleton_agree 2 _ _ rfl) rfl ?_ w v (singleton_agree 3 _ _ rfl) rfl ?_
  · intro g (h2 : (g : F) 2 = 0) (h3 : (g : F) 3 = 2)
    have : (g : F) 3 ≤ (g : F) 2 + 1 := monoSurj_step (g : F) g.2.1 g.2.2.1 2
    omega
  · show ¬ step 1 3 = 2; simp [step]
  · show ¬ step 1 2 = 0; simp [step]

/-- `finite-support-pair-injections-or-collapses`: `p := {h : h 0 = h 1, h 2 = 2}`,
`q := {h : h 0 ≠ h 1, h 3 = 3}`. -/
theorem pairInjCol_independentPair : IndependentPair (model pairInjCol) := by
  let s : pairInjCol := ⟨⇑(Equiv.swap 3 4), Or.inl ⟨(Equiv.swap 3 4).injective, Or.inl
    ⟨Equiv.swap_apply_of_ne_of_ne (by decide) (by decide), Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)⟩⟩⟩
  let l : pairInjCol := ⟨fun x => if x ≤ 1 then 0 else x, Or.inr rfl⟩
  let l' : pairInjCol := ⟨fun x => if x ≤ 1 then 0 else if x = 2 then 5 else x, Or.inr rfl⟩
  refine independentPair_monoid (fun g : pairInjCol => (g : F) 0 = (g : F) 1 ∧ (g : F) 2 = 2)
    (fun g : pairInjCol => (g : F) 0 ≠ (g : F) 1 ∧ (g : F) 3 = 3)
    {0, 1, 2} {0, 1, 3} (Set.toFinite _) (Set.toFinite _)
    (fun g g' h => by
      rw [show (g : F) 0 = (g' : F) 0 from h 0 (by simp), show (g : F) 1 = (g' : F) 1 from h 1 (by simp),
        show (g : F) 2 = (g' : F) 2 from h 2 (by simp)])
    (fun g g' h => by
      rw [show (g : F) 0 = (g' : F) 0 from h 0 (by simp), show (g : F) 1 = (g' : F) 1 from h 1 (by simp),
        show (g : F) 3 = (g' : F) 3 from h 3 (by simp)])
    l 1 ⟨rfl, rfl⟩ ⟨by decide, rfl⟩ (fun g hP hQ => hQ.1 hP.1) 1 s ?_ ⟨by decide, rfl⟩ ?_ l l' ?_
    ⟨rfl, rfl⟩ ?_
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    show x = Equiv.swap 3 4 x
    rcases hx with rfl | rfl | rfl <;> simp [Equiv.swap_apply_def]
  · rintro ⟨-, h⟩
    have : Equiv.swap 3 4 3 = 3 := h
    simp at this
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    show (if x ≤ 1 then 0 else x) = (if x ≤ 1 then 0 else if x = 2 then 5 else x)
    rcases hx with rfl | rfl | rfl <;> simp
  · rintro ⟨-, h⟩
    have : (if (2 : ℕ) ≤ 1 then 0 else if (2 : ℕ) = 2 then 5 else 2) = 2 := h
    simp at this

end appendixD

/-! ### One-object models in general, and the full one over the permutations of `ℕ` -/

section singleObj

variable {M : Type} [Monoid M]

/-- **`independent-pair`** in a model on a monoid's one-object category, from two predicates on
arrows whose propositions are in the domain: each holds of some arrow and never together;
`k`, `k'` transport the first alike (`j ∘ k` and `j ∘ k'` agree on it for every `j`) and the
second differently (at some `j`); and conversely for `l`, `l'`. -/
@[elab_without_expected_type]
theorem independentPair_singleObj {Sig : Signature} {A : Premodel Sig (SingleObj M)} (P Q : M → Prop)
    (hp : ∃ p, A.incl .t A.W₀ p = {t | P (MonoidModel.arrow t.2.2)})
    (hq : ∃ q, A.incl .t A.W₀ q = {t | Q (MonoidModel.arrow t.2.2)})
    (g₀ g₁ : M) (hP₀ : P g₀) (hQ₁ : Q g₁) (hdisj : ∀ g, P g → ¬ Q g)
    (k k' : M) (hk : ∀ j : M, P (j * k) ↔ P (j * k')) (j₀ : M) (hQk : Q (j₀ * k)) (hQk' : ¬ Q (j₀ * k'))
    (l l' : M) (hl : ∀ j : M, Q (j * l) ↔ Q (j * l')) (j₁ : M) (hPl : P (j₁ * l)) (hPl' : ¬ P (j₁ * l')) :
    IndependentPair A := by
  obtain ⟨p, hp⟩ := hp
  obtain ⟨q, hq⟩ := hq
  have hW : A.W₀ = SingleObj.star M := Subsingleton.elim _ _
  have alike : ∀ (R : M → Prop) (k k' : M), (∀ j : M, R (j * k) ↔ R (j * k')) →
      Intension.map A.inner (ρ := .t) (W := A.W₀) (V := A.W₀) (k : A.W₀ ⟶ A.W₀) {t | R (MonoidModel.arrow t.2.2)} =
        Intension.map A.inner (ρ := .t) (W := A.W₀) (V := A.W₀) (k' : A.W₀ ⟶ A.W₀) {t | R (MonoidModel.arrow t.2.2)} := by
    intro R k k' h
    ext t
    simp only [Intension.mem_map, Set.mem_ofPred_eq, MonoidModel.arrow, SingleObj.comp_as_mul]
    exact h _
  have unlike : ∀ (R : M → Prop) (k k' j : M), R (j * k) → ¬ R (j * k') →
      Intension.map A.inner (ρ := .t) (W := A.W₀) (V := A.W₀) (k : A.W₀ ⟶ A.W₀) {t | R (MonoidModel.arrow t.2.2)} ≠
        Intension.map A.inner (ρ := .t) (W := A.W₀) (V := A.W₀) (k' : A.W₀ ⟶ A.W₀) {t | R (MonoidModel.arrow t.2.2)} := by
    intro R k k' j hk hk' e
    have := congrArg (fun S => (⟨A.W₀, PUnit.unit, (j : A.W₀ ⟶ A.W₀)⟩ : Tuple A.inner .t A.W₀) ∈ S) e
    simp only [eq_iff_iff, Intension.mem_map, Set.mem_ofPred_eq, MonoidModel.arrow, SingleObj.comp_as_mul] at this
    exact hk' (this.1 hk)
  refine ⟨p, q, ⟨⟨A.W₀, PUnit.unit, (g₀ : A.W₀ ⟶ A.W₀)⟩, by rw [hp]; exact hP₀⟩,
    ⟨⟨A.W₀, PUnit.unit, (g₁ : A.W₀ ⟶ A.W₀)⟩, by rw [hq]; exact hQ₁⟩, ?_,
    ⟨A.W₀, (k : A.W₀ ⟶ A.W₀), (k' : A.W₀ ⟶ A.W₀), by rw [hp]; exact alike P k k' hk,
      by rw [hq]; exact unlike Q k k' j₀ hQk hQk'⟩,
    ⟨A.W₀, (l : A.W₀ ⟶ A.W₀), (l' : A.W₀ ⟶ A.W₀), by rw [hq]; exact alike Q l l' hl,
      by rw [hp]; exact unlike P l l' j₁ hPl hPl'⟩⟩
  rw [hp, hq, Set.disjoint_left]
  intro t h1 h2
  exact hdisj _ h1 h2

end singleObj

/-- `full-permutation-group-infinite-set`: `p := {h : h 0 = 0}`, `q := {h : h 1 = 0}`;
`k := (0 1)`, `k' := (0 1 2)`, `l := 1`, `l' := (0 2)`. -/
theorem permFull_independentPair : IndependentPair (MSet.model (Equiv.Perm ℕ)) := by
  refine independentPair_singleObj (fun g : Equiv.Perm ℕ => g 0 = 0) (fun g : Equiv.Perm ℕ => g 1 = 0)
    (MSet.model_full _ .t _ _) (MSet.model_full _ .t _ _) 1 (Equiv.swap 0 1) rfl (by simp)
    (fun g (h0 : g 0 = 0) (h1 : g 1 = 0) => absurd (g.injective (h0.trans h1.symm)) (by decide))
    (Equiv.swap 0 1) (Equiv.swap 0 1 * Equiv.swap 1 2) (fun j => by simp [Equiv.swap_apply_def])
    1 (by simp) (by simp [Equiv.swap_apply_def])
    1 (Equiv.swap 0 2) (fun j => by simp [Equiv.swap_apply_def]) 1 (by simp) (by simp [Equiv.swap_apply_def])

section surj

open FullActionModels

/-- A permutation of `ℕ`, as a surjection. -/
def surjOfPerm (e : Equiv.Perm ℕ) : surj := ⟨⇑e, e.surjective⟩

theorem surj_mul_apply (g h : surj) (n : ℕ) : ((g * h : surj) : Function.End ℕ) n = (g : Function.End ℕ) ((h : Function.End ℕ) n) := rfl

/-- `full-surjection-monoid`: `p := {h : {h 0, h 1} = {0, 1}, h 2 = 2}`,
`q := {h : {h 2, h 3} = {0, 1}, h 0 = 2}`; `k := l := 1`, `k' := (0 1)`, `l' := (2 3)`, the
difference at `β := (0 2)(1 3)` and `1`. -/
theorem surjFull_independentPair : IndependentPair (MSet.model surj) := by
  let σ := surjOfPerm (Equiv.swap (0 : ℕ) 1)
  let τ := surjOfPerm (Equiv.swap (2 : ℕ) 3)
  let β := surjOfPerm (Equiv.swap (0 : ℕ) 2 * Equiv.swap 1 3)
  have eσ : ∀ n, (σ : Function.End ℕ) n = Equiv.swap (0 : ℕ) 1 n := fun _ => rfl
  have eτ : ∀ n, (τ : Function.End ℕ) n = Equiv.swap (2 : ℕ) 3 n := fun _ => rfl
  have eβ : ∀ n, (β : Function.End ℕ) n = ((Equiv.swap (0 : ℕ) 2 * Equiv.swap 1 3 : Equiv.Perm ℕ) n) := fun _ => rfl
  have e1 : ∀ n, ((1 : surj) : Function.End ℕ) n = n := fun _ => rfl
  refine independentPair_singleObj
    (fun g : surj => ((g : Function.End ℕ) 0 = 0 ∧ (g : Function.End ℕ) 1 = 1 ∨
        (g : Function.End ℕ) 0 = 1 ∧ (g : Function.End ℕ) 1 = 0) ∧ (g : Function.End ℕ) 2 = 2)
    (fun g : surj => ((g : Function.End ℕ) 2 = 0 ∧ (g : Function.End ℕ) 3 = 1 ∨
        (g : Function.End ℕ) 2 = 1 ∧ (g : Function.End ℕ) 3 = 0) ∧ (g : Function.End ℕ) 0 = 2)
    (MSet.model_full _ .t _ _) (MSet.model_full _ .t _ _) 1 β ?_ ?_ ?_ 1 σ ?_ β ?_ ?_ 1 τ ?_ 1 ?_ ?_
  · simp only [e1]; tauto
  · simp only [eβ, Equiv.Perm.mul_apply, Equiv.swap_apply_def]; decide
  · rintro g ⟨h01, -⟩ ⟨-, h0⟩
    rcases h01 with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  · intro j
    simp only [surj_mul_apply, e1, eσ, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (show (2 : ℕ) ≠ 0 by decide) (show (2 : ℕ) ≠ 1 by decide)]
    tauto
  · simp only [surj_mul_apply, e1, eβ, Equiv.Perm.mul_apply, Equiv.swap_apply_def]; decide
  · simp only [surj_mul_apply, eσ, eβ, Equiv.Perm.mul_apply, Equiv.swap_apply_def]; decide
  · intro j
    simp only [surj_mul_apply, e1, eτ, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (show (0 : ℕ) ≠ 2 by decide) (show (0 : ℕ) ≠ 3 by decide)]
    tauto
  · simp only [surj_mul_apply, e1]; tauto
  · simp only [surj_mul_apply, e1, eτ, Equiv.swap_apply_def]; decide

end surj

section dyadicTruncs

open Monoids

theorem pow2_one_eq_one (g : pow2) (h : (g : F) 1 = 1) : (g : F) 2 = 2 := by
  obtain ⟨a, e⟩ := g.2
  have e' : (g : F) = round a := e
  rw [e'] at h ⊢
  rcases a with _ | b
  · rfl
  · exfalso
    have h2 : 1 < 2 ^ (b + 1) := Nat.one_lt_two_pow (by omega)
    rw [round_apply, Nat.div_eq_of_lt h2] at h
    simp at h

/-- `finite-support-dyadic-roundings`: `p := {1}` (`h 1 = 1`), `q := {f_4}` (`h 2 = 0`,
`h 4 = 4`); `k, k' := f_4, f_2`, `l, l' := 1, f_2`. -/
theorem pow2_independentPair : IndependentPair (model pow2) := by
  refine independentPair_monoid (fun g : pow2 => (g : F) 1 = 1)
    (fun g : pow2 => (g : F) 2 = 0 ∧ (g : F) 4 = 4)
    {1} {2, 4} (Set.finite_singleton _) (Set.toFinite _)
    (fun g g' h => by rw [show (g : F) 1 = (g' : F) 1 from h 1 rfl])
    (fun g g' h => by
      rw [show (g : F) 2 = (g' : F) 2 from h 2 (by simp), show (g : F) 4 = (g' : F) 4 from h 4 (by simp)])
    1 (Pow2.f 2) rfl ⟨by decide, by decide⟩ ?_ (Pow2.f 2) (Pow2.f 1) ?_ ⟨by decide, by decide⟩ ?_
    1 (Pow2.f 1) ?_ rfl ?_
  · rintro g h1 ⟨h2, -⟩
    change (g : F) 1 = 1 at h1
    change (g : F) 2 = 0 at h2
    rw [pow2_one_eq_one g h1] at h2; omega
  · exact singleton_agree 1 _ _ (by decide)
  · rintro ⟨(h : round 1 2 = 0), -⟩; exact absurd h (by decide)
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> decide
  · show ¬ round 1 1 = 1; decide

theorem truncs_bounds (j : truncs) : (j : F) 0 = 0 ∧ (j : F) 1 ≤ 1 := by
  rcases j.2 with e | ⟨n, e⟩
  · have e' : (j : F) = id := e
    simp [e']
  · have e' : (j : F) = trunc n := e
    simp only [e', trunc]; omega

theorem truncs_one_eq_zero (j : truncs) (h : (j : F) 1 = 0) : (j : F) 3 = 0 := by
  rcases j.2 with e | ⟨n, e⟩
  · have e' : (j : F) = id := e
    rw [e'] at h; simp at h
  · have e' : (j : F) = trunc n := e
    rw [e'] at h ⊢; simp only [trunc] at h ⊢; omega

/-- `finite-support-truncations`: `p := {g_0}` (`h 1 = 0`), `q := {g_2}` (`h 3 = 2`);
`k, k' := g_2, g_3`, `l, l' := g_0, g_1`. -/
theorem truncs_independentPair : IndependentPair (model truncs) := by
  refine independentPair_singleObj (A := model truncs) (fun g : truncs => (g : F) 1 = 0)
    (fun g : truncs => (g : F) 3 = 2)
    (exists_inner ⟨{1}, Set.finite_singleton _,
      ofPred_pinned (fun g : truncs => (g : F) 1 = 0) {1} fun g g' h => by
        rw [show (g : F) 1 = (g' : F) 1 from h 1 rfl]⟩)
    (exists_inner ⟨{3}, Set.finite_singleton _,
      ofPred_pinned (fun g : truncs => (g : F) 3 = 2) {3} fun g g' h => by
        rw [show (g : F) 3 = (g' : F) 3 from h 3 rfl]⟩)
    (Truncs.g 0) (Truncs.g 2) rfl rfl ?_ (Truncs.g 2) (Truncs.g 3) ?_ 1 rfl (by decide)
    (Truncs.g 0) (Truncs.g 1) ?_ 1 rfl (by decide)
  · intro g (h1 : (g : F) 1 = 0) (h3 : (g : F) 3 = 2)
    rw [truncs_one_eq_zero g h1] at h3; omega
  · intro j
    show (j : F) (min 1 2) = 0 ↔ (j : F) (min 1 3) = 0
    rfl
  · intro j
    show (j : F) (min 3 0) = 2 ↔ (j : F) (min 3 1) = 2
    have := truncs_bounds j
    simp only [show min 3 0 = 0 from rfl, show min 3 1 = 1 from rfl]
    omega

end dyadicTruncs

/-- `finite-support-permutations`: as in the full model, `p := {h : h 0 = 0}`, `q := {h : h 1 = 0}`,
pinned down by `{0}` and `{1}`. -/
theorem permFS_independentPair : IndependentPair Perms.model :=
  independentPair_singleObj (A := Perms.model) (fun g : Equiv.Perm ℕ => g 0 = 0) (fun g : Equiv.Perm ℕ => g 1 = 0)
    (Premodel.ideal_pinned_inner Perms.natAction .t Perms.star (Perms.fix 0 0)
      ⟨{(0 : ℕ)}, Set.finite_singleton _, Perms.fix_pinned 0 0⟩)
    (Premodel.ideal_pinned_inner Perms.natAction .t Perms.star (Perms.fix 1 0)
      ⟨{(1 : ℕ)}, Set.finite_singleton _, Perms.fix_pinned 1 0⟩)
    1 (Equiv.swap 0 1) rfl (by simp)
    (fun g (h0 : g 0 = 0) (h1 : g 1 = 0) => absurd (g.injective (h0.trans h1.symm)) (by decide))
    (Equiv.swap 0 1) (Equiv.swap 0 1 * Equiv.swap 1 2) (fun j => by simp [Equiv.swap_apply_def])
    1 (by simp) (by simp [Equiv.swap_apply_def])
    1 (Equiv.swap 0 2) (fun j => by simp [Equiv.swap_apply_def]) 1 (by simp) (by simp [Equiv.swap_apply_def])

end Classicism.Meta.Intensional.R3
