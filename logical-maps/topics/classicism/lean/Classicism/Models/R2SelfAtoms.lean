import Classicism.Models.R2Arrows
import Classicism.Coalesced.TransferSelfAtoms

/-!
# Self-atoms of propositions in full models (R2, 12 December 2026)

In a full model the propositions at an object `V` are all the sets of arrows out of it, and the
atoms are the singletons `{k}`. Transport along `k` takes `{k}` to `{m | k ≫ m = k}`, the left
stabiliser of `k`, which contains the identity.

- `not_atomAt_map_of_fixed`: when a non-identity `m` fixes `k`, the transport of `{k}` along `k`
  is no atom, `{𝟙}` being strictly below it; so `{k}` is an atom that is not a self-atom.
  Hence Atoms are self-atoms (`t`) and Self-Atomicity (`t`) fail (`full-fixed-arrow-no-self-atom`).
- `holds_selfAtomicityT_at`: Self-Atomicity at `t` at a world, semantically (the direction that
  gives it). With trivial left stabilisers every singleton is a self-atom, so Self-Atomicity (`t`)
  holds at every reachable world (`holds_box_selfAtomicityT_of_trivial`).

Claude Opus 5.5 (Anthropic), prompted by Cian Dorr (branch `cloud/r2-finite-counting`).
-/

namespace Classicism.Meta.Intensional

open CategoryTheory

namespace Premodel

variable {C : Type} [SmallCategory C] (B : Premodel Signature.pure C)

/-- Tuples of type `t` from `V` are determined by their arrow. -/
theorem tuple_t_eq {V U : C} {k k' : V ⟶ U}
    (e : (⟨U, PUnit.unit, k⟩ : Tuple B.inner .t V) = ⟨U, PUnit.unit, k'⟩) : k = k' := by
  have := (Sigma.mk.inj_iff.1 e).2
  exact (Prod.mk.inj (eq_of_heq this)).2

/-- A singleton proposition is an atom. -/
theorem atomAt_of_singleton {V : C} (x : B.Dom V (.rel .t)) (t : Tuple B.inner .t V)
    (hx : B.incl .t V x = {t}) : B.AtomAt x := fun z => by
  rw [hx]
  constructor
  · rintro ⟨h1, h2⟩
    rcases Set.subset_singleton_iff_eq.1 h1 with h | h
    · exact h
    · exact absurd h h2
  · intro h; rw [h]
    exact ⟨Set.empty_subset _, fun e => (Set.singleton_ne_empty _) e.symm⟩

/-- **In a full model, the transport of `{k}` along `k` is no atom when a non-identity arrow fixes
`k`**: it contains the identity and `m`, and `{𝟙}` is strictly below it. -/
theorem not_atomAt_map_of_fixed (hF : B.Full) {W V : C} (k : W ⟶ V) (m : V ⟶ V) (hk : k ≫ m = k)
    (hm : m ≠ 𝟙 V) (x : B.Dom W (.rel .t)) (hx : B.incl .t W x = {⟨V, PUnit.unit, k⟩}) :
    ¬ B.AtomAt (((B.inner (.rel .t)).map k) x) := by
  intro hat
  obtain ⟨o, ho⟩ := hF .t V {⟨V, PUnit.unit, 𝟙 V⟩}
  have hmem : ∀ j : V ⟶ V, k ≫ j = k →
      (⟨V, PUnit.unit, j⟩ : Tuple B.inner .t V) ∈ B.incl .t V (((B.inner (.rel .t)).map k) x) := by
    intro j hj
    rw [B.incl_map, Intension.mem_map, hx]
    show (⟨V, PUnit.unit, k ≫ j⟩ : Tuple B.inner .t W) = ⟨V, PUnit.unit, k⟩
    rw [hj]
  have e := (hat o).1 ⟨fun t ht => ?_, fun e => ?_⟩
  · have : (⟨V, PUnit.unit, 𝟙 V⟩ : Tuple B.inner .t V) ∈ B.incl .t V o := by rw [ho]; rfl
    rw [e] at this; exact this
  · rw [ho] at ht
    rw [ht]
    exact hmem _ (Category.comp_id k)
  · have h1 := hmem m hk
    rw [← e, ho] at h1
    exact hm (B.tuple_t_eq h1)

variable (M : B.IsModel)
include M

/-- **Atoms are self-atoms (`t`) fails in a full model with a fixed arrow.** -/
theorem not_holds_aasaT_of_fixed (hF : B.Full) (h : B.FixedArrow) :
    ¬ B.HoldsSentence P.AtomsAreSelfAtomsT.quoted := by
  intro H
  obtain ⟨V, k, m, hk, hm⟩ := h
  obtain ⟨x, hx⟩ := hF .t B.W₀ {⟨V, PUnit.unit, k⟩}
  have hat : B.AtomAt x := B.atomAt_of_singleton x _ hx
  exact B.not_atomAt_map_of_fixed hF k m hk hm x hx
    (((B.holds_aasaT_iff M).1 H x hat).2 k (by rw [hx]; rfl))

/-- **Self-Atomicity (`t`) fails in a full model with a fixed arrow**: the only possible proposition
below `{k}` is `{k}` itself, no self-atom. -/
theorem not_holds_selfAtomicityT_of_fixed (hF : B.Full) (h : B.FixedArrow) :
    ¬ B.HoldsSentence P.SelfAtomicityT.quoted := by
  intro H
  obtain ⟨V, k, m, hk, hm⟩ := h
  obtain ⟨x, hx⟩ := hF .t B.W₀ {⟨V, PUnit.unit, k⟩}
  obtain ⟨y, hy0, hyx, hy⟩ := B.holds_selfAtomicityT_imp M H x (by rw [hx]; exact Set.singleton_ne_empty _)
  rw [hx] at hyx
  have hyk : B.incl .t B.W₀ y = {⟨V, PUnit.unit, k⟩} :=
    (Set.subset_singleton_iff_eq.1 hyx).resolve_left hy0
  exact B.not_atomAt_map_of_fixed hF k m hk hm y hyk (hy k (by rw [hyk]; rfl))

/-- **Self-Atomicity (`t`) at a world where every arrow out is free**, in a full model: below a
nonempty proposition lies the singleton `{j}` of one of its arrows, and its transport along `j`, the
only arrow where it is true, is `{𝟙}`, an atom. -/
theorem holds_selfAtomicityT_of_free (hF : B.Full) {W : C} (h : B.W₀ ⟶ W)
    (hT : ∀ {U : C} (k : W ⟶ U), FreeArrow k) : B.Holds h P.SelfAtomicityT.quoted .nil := by
  simp only [P.SelfAtomicityT.quoted, B.holds_forall M, B.holds_imp M, B.holds_iff M,
    B.holds_conj M, B.holds_neg M, B.holds_box M, B.holds_exists M]
  simp only [B.holds_eq M, B.sem_disj M, B.sem_neg M, B.sem_var, IEnv.get, B.sem_bot M, IEnv.get_map]
  simp only [B.atomAt_iff_quoted]
  intro a ha
  obtain ⟨⟨U, ⟨⟩, j⟩, hj⟩ := Set.nonempty_iff_ne_empty.2 ha
  obtain ⟨x, hx⟩ := hF .t W {⟨U, PUnit.unit, j⟩}
  refine ⟨x, ⟨by rw [hx]; exact Set.singleton_ne_empty _, fun {V} k hk => ?_⟩, ?_⟩
  · have hmem : (⟨V, PUnit.unit, k⟩ : Tuple B.inner .t W) ∈ B.incl .t W x := by
      by_contra hn
      apply hk
      intro hv
      exfalso
      apply hn
      rw [B.holds_var] at hv
      have hv' : (⟨V, PUnit.unit, 𝟙 V⟩ : Tuple B.inner .t V) ∈
          B.incl .t V (((B.inner (.rel .t)).map k) x) := hv
      rw [B.incl_map, Intension.mem_map, Category.comp_id] at hv'
      exact hv'
    rw [hx, Set.mem_singleton_iff] at hmem
    obtain ⟨rfl, hkj⟩ := Sigma.mk.inj_iff.1 hmem
    have hkj' : k = j := (Prod.mk.inj (eq_of_heq hkj)).2
    subst hkj'
    apply B.atomAt_of_singleton _ ⟨V, PUnit.unit, 𝟙 V⟩
    ext ⟨T, ⟨⟩, m⟩
    rw [B.incl_map, Intension.mem_map, hx, Set.mem_singleton_iff, Set.mem_singleton_iff]
    show (⟨T, PUnit.unit, k ≫ m⟩ : Tuple B.inner .t W) = ⟨V, PUnit.unit, k⟩ ↔
      (⟨T, PUnit.unit, m⟩ : Tuple B.inner .t V) = ⟨V, PUnit.unit, 𝟙 V⟩
    constructor
    · intro e
      have hTV : T = V := congrArg Sigma.fst e
      subst hTV
      rw [hT k m (B.tuple_t_eq e)]
    · intro e
      have hTV : T = V := congrArg Sigma.fst e
      subst hTV
      rw [B.tuple_t_eq e, Category.comp_id]
  · ext t
    rw [Set.mem_union]
    refine ⟨Or.inr, fun h' => h'.elim (fun ht => ?_) id⟩
    rw [hx, Set.mem_singleton_iff] at ht
    rw [ht]; exact hj

/-- **Necessary Self-Atomicity (`t`)** in a full model with trivial left stabilisers everywhere. -/
theorem holds_box_selfAtomicityT_of_trivial (hF : B.Full) (hT : B.TrivialLeftStabilisersEverywhere) :
    B.Holds (𝟙 B.W₀) (Term.box P.SelfAtomicityT.quoted) .nil := by
  rw [B.holds_box M]
  intro V k
  rw [IEnv.nil_eq (B.push k IEnv.nil)]
  exact B.holds_selfAtomicityT_of_free M hF (𝟙 _ ≫ k) fun {U} l => hT (𝟙 _ ≫ k) l

end Premodel

end Classicism.Meta.Intensional
