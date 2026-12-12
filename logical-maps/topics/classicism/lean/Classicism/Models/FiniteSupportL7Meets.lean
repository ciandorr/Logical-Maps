import Classicism.Models.FiniteSupportL7
import Classicism.Models.Monoids
import Classicism.Models.PairInjCollapse

/-!
# The finite-support members on one object meet the conditions of `FiniteSupportL7.lean`

For each member with a Lean model (Appendix D, Parts 1–8, and the pair-preserving injections and
collapses), its witness for `no-least-pinned-cover`, through `noLeastPinnedCover_ofPred`: a family
of propositions `{g | P i g}`, each pinned down by a finite set, and for every finite `N` (below
`n`) an arrow `h` agreeing on `N` with a member of the union, every arrow agreeing with `h` on a
finite `N'` lying outside it. The families are the records' (under `meets`), with the indices
shifted where that keeps the arithmetic in `ℕ`:

| member | `P m g` | `h` for `N ⊆ [0, n]` |
| --- | --- | --- |
| permutations | `g 0 = m ∧ g m = 0` | `(0 n+1) ∘ (0 n+2)` |
| monotone surjections | first step at `2m + 2` | first step at `2n + 3` |
| monotone maps | constant on `[0, 2m + 1]`, changing at `2m + 2` | the step at `2n + 3` |
| identity or collapse | constant on `[1, 2m + 2]`, changing at `2m + 3` | the step at `2n + 4` |
| identity or collapse, surjections | first step at `2m + 3` | first step at `2n + 4` |
| truncations | `g = g_{2m}` | `g_{2n+1}` |
| dyadic roundings | `g = f_{2^{2m}}` | `f_{2^{2n+1}}` |
| truncated shifts | `g = k_{2m}` | `k_{2n+1}` |
| pair injections or collapses | `g 2 = m ∧ g m = 2` | `(2 n+3) ∘ (2 n+4)` |

Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 12 December 2026.
-/

namespace Classicism.Meta.Intensional.MonoidModel

open CategoryTheory Premodel

variable {M : Type} [Monoid M] [MulAction M ℕ]

/-- `no-least-pinned-cover` from a family of propositions given by predicates on the monoid. -/
theorem noLeastPinnedCover_ofPred {ι : Type} (P : ι → M → Prop)
    (hP : ∀ i, ∃ N : Set ℕ, N.Finite ∧ ∀ g g' : M, (∀ x ∈ N, g • x = g' • x) → (P i g ↔ P i g'))
    (H : ∀ n : ℕ, ∃ h : M, (∃ f : M, (∃ i, P i f) ∧ ∀ x, x < n + 1 → f • x = h • x) ∧
      ∃ N' : Set ℕ, N'.Finite ∧ ∀ g : M, (∀ x ∈ N', g • x = h • x) → ∀ i, ¬ P i g) :
    NoLeastPinnedCover M := by
  refine noLeastPinnedCover_of (Set.range fun i => ofPred (P i)) ?_ ?_
  · rintro _ ⟨i, rfl⟩
    obtain ⟨N, hN, h⟩ := hP i
    exact ⟨N, hN, ofPred_pinned _ N h⟩
  · intro N hN
    obtain ⟨n, hn⟩ := Monoids.exists_bound hN
    obtain ⟨h, ⟨f, ⟨i, hi⟩, hfh⟩, N', hN', hout⟩ := H n
    exact ⟨h, ⟨f, ⟨_, ⟨i, rfl⟩, hi⟩, fun x hx => hfh x (Nat.lt_succ_of_le (hn x hx))⟩, N', hN',
      fun g hg ⟨_, ⟨j, rfl⟩, hj⟩ => hout g hg j hj⟩

/-- **Infinitely many propositions** where `no-least-pinned-cover` holds: with finitely many, the
intersection of the finitely pinned supersets of any union, pinned down by the union of their
pinning sets, would be its least finitely pinned superset. -/
theorem infinitelyManyPropositions_of_noLeastPinnedCover (h : NoLeastPinnedCover M) :
    (model M).InfinitelyManyPropositions := by
  obtain ⟨F, -, hno⟩ := h
  by_contra hfin
  have : Finite ((model M).Dom (star M) (.rel .t)) := not_infinite_iff_finite.1 hfin
  let Q : Set ((model M).Dom (star M) (.rel .t)) := {q | ⋃₀ F ⊆ (model M).Incl _ (star M) q}
  have hN : ∀ q : (model M).Dom (star M) (.rel .t), ∃ N : Set ℕ, N.Finite ∧
      (model M).PinnedO (.rel .t) N ((model M).Incl _ (star M) q) := fun q => finPinned'_Incl q
  choose N hNf hNp using hN
  let q0 : Prop' M := ⋂ q ∈ Q, (model M).Incl _ (star M) q
  apply hno
  refine ⟨q0, ⟨⋃ q ∈ Q, N q, (Set.toFinite Q).biUnion fun q _ => hNf q, ?_⟩, ?_, ?_⟩
  · rw [pinnedO_iff]
    intro g g' ha
    simp only [q0, Set.mem_iInter]
    refine forall_congr' fun q => forall_congr' fun hq => mem_iff_of_pinned (hNp q) fun x hx => ?_
    exact ha x (Set.mem_biUnion hq hx)
  · intro t ht
    simp only [q0, Set.mem_iInter]
    exact fun q hq => hq ht
  · intro q' hq' hsub
    obtain ⟨u, hu⟩ := exists_inner hq'
    intro t ht
    simp only [q0, Set.mem_iInter] at ht
    rw [← hu]
    exact ht u (by show ⋃₀ F ⊆ _; rw [hu]; exact hsub)

variable (M) in
/-- The individuals are `ℕ`: `infinitely-many-individuals`. -/
theorem infinitelyManyIndividuals : (model M).InfinitelyManyIndividuals :=
  inferInstanceAs (Infinite ℕ)

end Classicism.Meta.Intensional.MonoidModel

namespace Classicism.Meta.Intensional.Monoids

open MonoidModel

/-- The monotone map with its first step at `j`: `x ↦ (x + 1) - j`. -/
def stepAt (j : ℕ) : F := fun x => (x + 1) - j

theorem stepAt_mono (j : ℕ) : Monotone (stepAt j) := fun _ _ h =>
  Nat.sub_le_sub_right (Nat.add_le_add_right h 1) j

theorem stepAt_surj {j : ℕ} (hj : 1 ≤ j) : Function.Surjective (stepAt j) := fun y =>
  ⟨y + j - 1, by show (y + j - 1 + 1) - j = y; omega⟩

/-- The indicator of `[j, ∞)`, a monotone map. -/
def ind (j : ℕ) : F := fun x => if j ≤ x then 1 else 0

theorem ind_mono (j : ℕ) : Monotone (ind j) := fun a b h => by
  simp only [ind]; split_ifs <;> omega

/-! ### Part 1: the permutations -/

/-- `no-least-pinned-cover` for the permutations: the propositions that the permutation swaps
`0` and `m`. -/
theorem perm_noLeastPinnedCover : NoLeastPinnedCover (Equiv.Perm ℕ) := by
  refine noLeastPinnedCover_ofPred (fun (m : ℕ) (g : Equiv.Perm ℕ) => g 0 = m ∧ g m = 0)
    (fun m => ⟨{0, m}, Set.toFinite _, fun g g' ha => by
      have h0 : g 0 = g' 0 := ha 0 (by simp)
      have hm : g m = g' m := ha m (by simp)
      rw [h0, hm]⟩) fun n => ?_
  refine ⟨Equiv.swap 0 (n + 1) * Equiv.swap 0 (n + 2),
    ⟨Equiv.swap 0 (n + 2), ⟨n + 2, ?_⟩, fun x hx => ?_⟩, {0, n + 2}, Set.toFinite _, ?_⟩
  · simp [Equiv.swap_apply_left, Equiv.swap_apply_right]
  · show Equiv.swap 0 (n + 2) x = Equiv.swap 0 (n + 1) (Equiv.swap 0 (n + 2) x)
    rcases Nat.eq_zero_or_pos x with rfl | hx0
    · rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
    · rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega),
        Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
  · intro g hg m ⟨h0, hm⟩
    have e0 : g 0 = n + 2 := (hg 0 (by simp)).trans (by
      show Equiv.swap 0 (n + 1) (Equiv.swap 0 (n + 2) 0) = n + 2
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)])
    have e1 : g (n + 2) = n + 1 := (hg (n + 2) (by simp)).trans (by
      show Equiv.swap 0 (n + 1) (Equiv.swap 0 (n + 2) (n + 2)) = n + 1
      rw [Equiv.swap_apply_right, Equiv.swap_apply_left])
    rw [e0] at h0
    subst h0
    omega

/-! ### Part 2: the monotone surjections -/

theorem monoSurj_noLeastPinnedCover : NoLeastPinnedCover monoSurj := by
  refine noLeastPinnedCover_ofPred
    (fun (m : ℕ) (g : monoSurj) => (g : F) (2 * m + 1) = 0 ∧ (g : F) (2 * m + 2) = 1)
    (fun m => ⟨{2 * m + 1, 2 * m + 2}, Set.toFinite _, fun g g' ha => by
      have h1 : (g : F) (2 * m + 1) = (g' : F) (2 * m + 1) := ha _ (by simp)
      have h2 : (g : F) (2 * m + 2) = (g' : F) (2 * m + 2) := ha _ (by simp)
      rw [h1, h2]⟩) fun n => ?_
  refine ⟨⟨stepAt (2 * n + 3), stepAt_mono _, stepAt_surj (by omega)⟩,
    ⟨⟨stepAt (2 * n + 2), stepAt_mono _, stepAt_surj (by omega)⟩, ⟨n, ?_⟩, fun x hx => ?_⟩,
    Set.Iio (2 * n + 4), Set.finite_Iio _, ?_⟩
  · constructor <;> (show (_ + 1) - _ = _; omega)
  · show (x + 1) - (2 * n + 2) = (x + 1) - (2 * n + 3); omega
  · intro g hg m ⟨h1, h2⟩
    have hv : ∀ x, x < 2 * n + 4 → (g : F) x = (x + 1) - (2 * n + 3) := fun x hx => hg x hx
    by_cases hm : 2 * m + 2 < 2 * n + 3
    · rw [hv _ (by omega)] at h2; omega
    · have := g.2.1 (Nat.le_of_lt_succ (show 2 * n + 3 < 2 * m + 2 by omega))
      rw [hv _ (Nat.lt_succ_self _), h1] at this; omega

/-! ### Part 3: the monotone maps -/

theorem mono_noLeastPinnedCover : NoLeastPinnedCover mono := by
  refine noLeastPinnedCover_ofPred
    (fun (m : ℕ) (g : mono) => (g : F) 0 = (g : F) (2 * m + 1) ∧ (g : F) (2 * m + 2) ≠ (g : F) (2 * m + 1))
    (fun m => ⟨{0, 2 * m + 1, 2 * m + 2}, Set.toFinite _, fun g g' ha => by
      have h0 : (g : F) 0 = (g' : F) 0 := ha _ (by simp)
      have h1 : (g : F) (2 * m + 1) = (g' : F) (2 * m + 1) := ha _ (by simp)
      have h2 : (g : F) (2 * m + 2) = (g' : F) (2 * m + 2) := ha _ (by simp)
      rw [h0, h1, h2]⟩) fun n => ?_
  refine ⟨⟨ind (2 * n + 3), ind_mono _⟩, ⟨⟨ind (2 * n + 2), ind_mono _⟩, ⟨n, ?_⟩, fun x hx => ?_⟩,
    Set.Iio (2 * n + 4), Set.finite_Iio _, ?_⟩
  · show ind (2 * n + 2) 0 = ind (2 * n + 2) (2 * n + 1) ∧ ind (2 * n + 2) (2 * n + 2) ≠ ind (2 * n + 2) (2 * n + 1)
    simp only [ind]; split_ifs <;> omega
  · show ind (2 * n + 2) x = ind (2 * n + 3) x
    simp only [ind]; split_ifs <;> omega
  · intro g hg m ⟨h0, h2⟩
    have hv : ∀ x, x < 2 * n + 4 → (g : F) x = ind (2 * n + 3) x := fun x hx => hg x hx
    have hv0 : (g : F) 0 = 0 := by rw [hv 0 (by omega)]; simp [ind]
    by_cases hm : 2 * m + 2 < 2 * n + 3
    · rw [hv _ (by omega), hv _ (by omega)] at h2; simp only [ind] at h2; split_ifs at h2 <;> omega
    · have := g.2 (Nat.le_of_lt_succ (show 2 * n + 3 < 2 * m + 2 by omega))
      rw [hv _ (Nat.lt_succ_self _), ← h0, hv0] at this; simp [ind] at this

/-! ### Part 4: the monotone collapses of `0` and `1`, and the identity -/

theorem mono01_noLeastPinnedCover : NoLeastPinnedCover mono01 := by
  refine noLeastPinnedCover_ofPred
    (fun (m : ℕ) (g : mono01) => (g : F) 1 = (g : F) (2 * m + 2) ∧ (g : F) (2 * m + 3) ≠ (g : F) (2 * m + 2))
    (fun m => ⟨{1, 2 * m + 2, 2 * m + 3}, Set.toFinite _, fun g g' ha => by
      have h0 : (g : F) 1 = (g' : F) 1 := ha _ (by simp)
      have h1 : (g : F) (2 * m + 2) = (g' : F) (2 * m + 2) := ha _ (by simp)
      have h2 : (g : F) (2 * m + 3) = (g' : F) (2 * m + 3) := ha _ (by simp)
      rw [h0, h1, h2]⟩) fun n => ?_
  refine ⟨⟨ind (2 * n + 4), ind_mono _, Or.inl (by simp [ind])⟩,
    ⟨⟨ind (2 * n + 3), ind_mono _, Or.inl (by simp [ind])⟩, ⟨n, ?_⟩, fun x hx => ?_⟩,
    Set.Iio (2 * n + 5), Set.finite_Iio _, ?_⟩
  · show ind (2 * n + 3) 1 = ind (2 * n + 3) (2 * n + 2) ∧ ind (2 * n + 3) (2 * n + 3) ≠ ind (2 * n + 3) (2 * n + 2)
    simp only [ind]; split_ifs <;> omega
  · show ind (2 * n + 3) x = ind (2 * n + 4) x
    simp only [ind]; split_ifs <;> omega
  · intro g hg m ⟨h0, h2⟩
    have hv : ∀ x, x < 2 * n + 5 → (g : F) x = ind (2 * n + 4) x := fun x hx => hg x hx
    have hv1 : (g : F) 1 = 0 := by rw [hv 1 (by omega)]; simp [ind]
    by_cases hm : 2 * m + 3 < 2 * n + 4
    · rw [hv _ (by omega), hv _ (by omega)] at h2; simp only [ind] at h2; split_ifs at h2 <;> omega
    · have := g.2.1 (Nat.le_of_lt_succ (show 2 * n + 4 < 2 * m + 3 by omega))
      rw [hv _ (Nat.lt_succ_self _), ← h0, hv1] at this; simp [ind] at this

/-! ### Part 5: the surjective ones among them -/

theorem monoSurj01_noLeastPinnedCover : NoLeastPinnedCover monoSurj01 := by
  refine noLeastPinnedCover_ofPred
    (fun (m : ℕ) (g : monoSurj01) => (g : F) (2 * m + 2) = 0 ∧ (g : F) (2 * m + 3) = 1)
    (fun m => ⟨{2 * m + 2, 2 * m + 3}, Set.toFinite _, fun g g' ha => by
      have h1 : (g : F) (2 * m + 2) = (g' : F) (2 * m + 2) := ha _ (by simp)
      have h2 : (g : F) (2 * m + 3) = (g' : F) (2 * m + 3) := ha _ (by simp)
      rw [h1, h2]⟩) fun n => ?_
  refine ⟨⟨stepAt (2 * n + 4), stepAt_mono _, stepAt_surj (by omega),
      Or.inl (by show (0 + 1) - _ = (1 + 1) - _; omega)⟩,
    ⟨⟨stepAt (2 * n + 3), stepAt_mono _, stepAt_surj (by omega),
      Or.inl (by show (0 + 1) - _ = (1 + 1) - _; omega)⟩, ⟨n, ?_⟩, fun x hx => ?_⟩,
    Set.Iio (2 * n + 5), Set.finite_Iio _, ?_⟩
  · constructor <;> (show (_ + 1) - _ = _; omega)
  · show (x + 1) - (2 * n + 3) = (x + 1) - (2 * n + 4); omega
  · intro g hg m ⟨h1, h2⟩
    have hv : ∀ x, x < 2 * n + 5 → (g : F) x = (x + 1) - (2 * n + 4) := fun x hx => hg x hx
    by_cases hm : 2 * m + 3 < 2 * n + 4
    · rw [hv _ (by omega)] at h2; omega
    · have := g.2.1 (Nat.le_of_lt_succ (show 2 * n + 4 < 2 * m + 3 by omega))
      rw [hv _ (Nat.lt_succ_self _), h1] at this; omega

/-! ### Part 6: the truncations -/

theorem truncs_noLeastPinnedCover : NoLeastPinnedCover truncs := by
  refine noLeastPinnedCover_ofPred (fun (m : ℕ) (g : truncs) => g = Truncs.g (2 * m))
    (fun m => ⟨{2 * m, 2 * m + 1}, Set.toFinite _, fun g g' ha => by
      constructor
      · rintro rfl; exact Truncs.eq_g_of_agree _ g' fun x hx => (ha x hx).symm
      · rintro rfl; exact Truncs.eq_g_of_agree _ g ha⟩) fun n => ?_
  refine ⟨Truncs.g (2 * n + 1), ⟨Truncs.g (2 * (n + 1)), ⟨n + 1, rfl⟩, fun x hx => ?_⟩,
    {2 * n + 1, 2 * n + 1 + 1}, Set.toFinite _, fun g hg m hm => ?_⟩
  · show min x (2 * (n + 1)) = min x (2 * n + 1); omega
  · have e := Truncs.eq_g_of_agree _ g hg
    rw [e] at hm
    have := congrArg (fun k : truncs => (k : F) (2 * n + 2)) hm
    change min (2 * n + 2) (2 * n + 1) = min (2 * n + 2) (2 * m) at this
    omega

/-! ### Part 7: the dyadic roundings -/

theorem Pow2.f_injective : Function.Injective Pow2.f := by
  have key : ∀ a b, Pow2.f a = Pow2.f b → a ≤ b := by
    intro a b e
    by_contra hlt
    have := congrArg (fun k : pow2 => (k : F) (2 ^ b)) e
    change 2 ^ a * (2 ^ b / 2 ^ a) = 2 ^ b * (2 ^ b / 2 ^ b) at this
    rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) (not_le.1 hlt)), Nat.mul_zero,
      Nat.div_self (Nat.two_pow_pos b), mul_one] at this
    exact (Nat.two_pow_pos b).ne' this.symm
  exact fun a b e => le_antisymm (key a b e) (key b a e.symm)

theorem pow2_noLeastPinnedCover : NoLeastPinnedCover pow2 := by
  refine noLeastPinnedCover_ofPred (fun (m : ℕ) (g : pow2) => g = Pow2.f (2 * m))
    (fun m => ⟨{2 ^ (2 * m) - 1, 2 ^ (2 * m)}, Set.toFinite _, fun g g' ha => by
      constructor
      · rintro rfl; exact Pow2.eq_f_of_agree _ g' fun x hx => (ha x hx).symm
      · rintro rfl; exact Pow2.eq_f_of_agree _ g ha⟩) fun n => ?_
  have hlt : n < 2 ^ (2 * n + 1) := by
    have := Nat.lt_two_pow_self (n := 2 * n + 1); omega
  refine ⟨Pow2.f (2 * n + 1), ⟨Pow2.f (2 * (n + 1)), ⟨n + 1, rfl⟩, fun x hx => ?_⟩,
    {2 ^ (2 * n + 1) - 1, 2 ^ (2 * n + 1)}, Set.toFinite _, fun g hg m hm => ?_⟩
  · show 2 ^ (2 * (n + 1)) * (x / 2 ^ (2 * (n + 1))) = 2 ^ (2 * n + 1) * (x / 2 ^ (2 * n + 1))
    have h2 : 2 ^ (2 * n + 1) ≤ 2 ^ (2 * (n + 1)) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega), Nat.mul_zero, Nat.mul_zero]
  · have e := Pow2.eq_f_of_agree _ g hg
    rw [e] at hm
    have := Pow2.f_injective hm
    omega

/-! ### Part 8: the truncated shifts -/

theorem shifts_noLeastPinnedCover : NoLeastPinnedCover shifts := by
  refine noLeastPinnedCover_ofPred (fun (m : ℕ) (g : shifts) => g = Shifts.k (2 * m))
    (fun m => ⟨{2 * m + 1}, Set.toFinite _, fun g g' ha => by
      constructor
      · rintro rfl; exact Shifts.eq_k_of_agree _ g' fun x hx => (ha x hx).symm
      · rintro rfl; exact Shifts.eq_k_of_agree _ g ha⟩) fun n => ?_
  refine ⟨Shifts.k (2 * n + 1), ⟨Shifts.k (2 * (n + 1)), ⟨n + 1, rfl⟩, fun x hx => ?_⟩,
    {2 * n + 1 + 1}, Set.toFinite _, fun g hg m hm => ?_⟩
  · show x - 2 * (n + 1) = x - (2 * n + 1); omega
  · have e := Shifts.eq_k_of_agree _ g hg
    rw [e] at hm
    have := congrArg (fun k : shifts => (k : F) (2 * n + 2)) hm
    change 2 * n + 2 - (2 * n + 1) = 2 * n + 2 - 2 * m at this
    omega

/-! ### The pair-preserving injections and collapses -/

/-- A transposition of two numbers at least `2` is a pair-preserving injection. -/
theorem swap_pairInj {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) : PairInj ⇑(Equiv.swap a b) :=
  ⟨(Equiv.swap a b).injective, Or.inl ⟨Equiv.swap_apply_of_ne_of_ne (by omega) (by omega),
    Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)⟩⟩

theorem pairInjCol_noLeastPinnedCover : NoLeastPinnedCover pairInjCol := by
  refine noLeastPinnedCover_ofPred (fun (m : ℕ) (g : pairInjCol) => (g : F) 2 = m ∧ (g : F) m = 2)
    (fun m => ⟨{2, m}, Set.toFinite _, fun g g' ha => by
      have h0 : (g : F) 2 = (g' : F) 2 := ha 2 (by simp)
      have hm : (g : F) m = (g' : F) m := ha m (by simp)
      rw [h0, hm]⟩) fun n => ?_
  let s1 : pairInjCol := ⟨⇑(Equiv.swap 2 (n + 3)), Or.inl (swap_pairInj (by omega) (by omega))⟩
  let s2 : pairInjCol := ⟨⇑(Equiv.swap 2 (n + 4)), Or.inl (swap_pairInj (by omega) (by omega))⟩
  refine ⟨s1 * s2, ⟨s2, ⟨n + 4, ?_⟩, fun x hx => ?_⟩, {2, n + 4}, Set.toFinite _, ?_⟩
  · show Equiv.swap 2 (n + 4) 2 = n + 4 ∧ Equiv.swap 2 (n + 4) (n + 4) = 2
    simp [Equiv.swap_apply_left, Equiv.swap_apply_right]
  · show Equiv.swap 2 (n + 4) x = Equiv.swap 2 (n + 3) (Equiv.swap 2 (n + 4) x)
    by_cases hx2 : x = 2
    · subst hx2
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
    · rw [Equiv.swap_apply_of_ne_of_ne hx2 (by omega),
        Equiv.swap_apply_of_ne_of_ne hx2 (by omega)]
  · intro g hg m ⟨h0, hm⟩
    have e0 : (g : F) 2 = n + 4 := (hg 2 (by simp)).trans (by
      show Equiv.swap 2 (n + 3) (Equiv.swap 2 (n + 4) 2) = n + 4
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)])
    have e1 : (g : F) (n + 4) = n + 3 := (hg (n + 4) (by simp)).trans (by
      show Equiv.swap 2 (n + 3) (Equiv.swap 2 (n + 4) (n + 4)) = n + 3
      rw [Equiv.swap_apply_right, Equiv.swap_apply_left])
    rw [e0] at h0
    subst h0
    omega

/-! ### `arrows-finitely-determined`: Parts 6, 7 and 8 -/

theorem truncs_arrowsFinitelyDetermined : ArrowsFinitelyDetermined truncs := by
  intro k hk
  rcases k.2 with e | ⟨n, e⟩
  · exact absurd (Subtype.ext e) hk
  · obtain rfl : k = Truncs.g n := Subtype.ext e
    exact ⟨_, Set.toFinite _, Truncs.g_pinned n⟩

theorem pow2_arrowsFinitelyDetermined : ArrowsFinitelyDetermined pow2 := by
  intro k _
  obtain ⟨j, e⟩ := k.2
  obtain rfl : k = Pow2.f j := Subtype.ext e
  exact ⟨_, Set.toFinite _, Pow2.f_pinned j⟩

theorem shifts_arrowsFinitelyDetermined : ArrowsFinitelyDetermined shifts := by
  intro k _
  obtain ⟨n, e⟩ := k.2
  obtain rfl : k = Shifts.k n := Subtype.ext e
  exact ⟨_, Set.toFinite _, Shifts.k_pinned n⟩

/-! ### `evens-avoidable`: Parts 1, 2, 3 and 6 -/

theorem perm_evensAvoidable : EvensAvoidable (Equiv.Perm ℕ) := by
  intro N₀ hN₀
  obtain ⟨n, hn⟩ := exists_bound hN₀
  refine ⟨Equiv.swap (2 * n + 2) (2 * n + 3), fun x hx => ?_, 2 * n + 2, ⟨n + 1, by omega⟩,
    {2 * n + 3}, Set.toFinite _, fun g hg c hc e => ?_⟩
  · have := hn x hx
    exact Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  · have ho : g (2 * n + 3) = 2 * n + 2 := (hg _ rfl).trans (Equiv.swap_apply_right _ _)
    have := g.injective (e.trans ho.symm)
    obtain ⟨r, hr⟩ := hc
    omega

theorem monoSurj_evensAvoidable : EvensAvoidable monoSurj := by
  intro N₀ hN₀
  obtain ⟨n, hn⟩ := exists_bound hN₀
  refine ⟨⟨rep (n + 1), rep_mono _, rep_surj _⟩, fun x hx => ?_, 2 * n + 4, ⟨n + 2, by omega⟩,
    Set.Iio (2 * n + 7), Set.finite_Iio _, fun g hg c hc e => ?_⟩
  · exact rep_apply_of_le (by have := hn x hx; omega)
  · have hv : ∀ x, x < 2 * n + 7 → (g : F) x = rep (n + 1) x := fun x hx => hg x hx
    obtain ⟨r, hr⟩ := hc
    change (g : F) c = 2 * n + 4 at e
    by_cases hc' : c < 2 * n + 7
    · rw [hv c hc'] at e
      by_cases h1 : c < n + 2
      · rw [rep_apply_of_le (by omega)] at e; omega
      · rw [rep_apply_of_lt (by omega)] at e; omega
    · have := g.2.1 (Nat.le_of_lt_succ (show 2 * n + 6 < c + 1 by omega))
      rw [hv _ (by omega), rep_apply_of_lt (by omega), e] at this
      omega

theorem mono_evensAvoidable : EvensAvoidable mono := by
  intro N₀ hN₀
  obtain ⟨n, hn⟩ := exists_bound hN₀
  refine ⟨⟨raise id n, raise_mono monotone_id n⟩, fun x hx => ?_, 2 * n + 4, ⟨n + 2, by omega⟩,
    Set.Iio (2 * n + 5), Set.finite_Iio _, fun g hg c hc e => ?_⟩
  · exact raise_apply_of_le (hn x hx)
  · have hv : ∀ x, x < 2 * n + 5 → (g : F) x = raise id n x := fun x hx => hg x hx
    obtain ⟨r, hr⟩ := hc
    change (g : F) c = 2 * n + 4 at e
    have hr' : ∀ x, raise id n x = if n < x then x + 1 else x := fun x => rfl
    by_cases hc' : c < 2 * n + 5
    · rw [hv c hc', hr'] at e
      split_ifs at e <;> omega
    · have := g.2 (Nat.le_of_lt_succ (show 2 * n + 4 < c + 1 by omega))
      rw [hv _ (by omega), hr', e] at this
      split_ifs at this <;> omega

theorem truncs_evensAvoidable : EvensAvoidable truncs := by
  intro N₀ hN₀
  obtain ⟨n, hn⟩ := exists_bound hN₀
  refine ⟨Truncs.g n, fun x hx => ?_, 2 * n + 2, ⟨n + 1, by omega⟩,
    {n, n + 1}, Set.toFinite _, fun g hg c hc e => ?_⟩
  · show min x n = x
    exact min_eq_left (hn x hx)
  · rw [Truncs.eq_g_of_agree n g hg] at e
    change min c n = 2 * n + 2 at e
    omega

end Classicism.Meta.Intensional.Monoids
