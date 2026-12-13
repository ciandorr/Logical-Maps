import Classicism.Models.R4FreeWordsChoice
import Classicism.Models.L6Facts
import Classicism.Semantics.Arrows
import Classicism.Coalesced.TransferChoice
import Mathlib.Data.Fintype.EquivFin

/-!
# Infinity and Strong Actuality in the free-words models

Two more group arguments of `externally-supported-action-models` for the frame `free-words`
(OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 26 November 2026), over any infinite alphabet
(12 December 2026, Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, agent R4):

- `infinity`: the property of having finitely many instances is fixed by every flip, which moves
  a property's instances bijectively, so it is in the domain (`exists_finiteProp`); with
  infinitely many individuals and propositions the Axiom of Infinity holds at `e` and at `t`, at
  every world (`Premodel.holds_axInf_of_finiteCards`).
- `strong-atoms`, Strong Actuality: the singleton of the identity word is a proposition, and no
  word has two retractions (`identitySingletons`, `uniqueRetractionsEverywhere`), the conditions
  of the topic argument `strong-actuality-unique-retractions`.
-/

namespace Classicism.Meta.Intensional.R4Ext.FreeWords

open CategoryTheory Premodel

variable {α : Type}

/-- The property of properties with finitely many instances is in the domain. -/
theorem exists_finiteProp (σ : Ty) :
    ∃ Φ : (model α).Dom (star α) (tC σ),
      ((model α).incl _ (star α) Φ).ext' (model α).inner = {a | (pext (B := model α) a.1).Finite} := by
  obtain ⟨Φ, hΦ⟩ := mem_of_invariant (α := α) (ρ := .arr (tP σ) .t)
    {p | {u : (model α).Dom p.1 σ | (⟨p.1, (u, PUnit.unit), 𝟙 p.1⟩ : Tuple (model α).inner (.arr σ .t) p.1) ∈
        (model α).incl _ p.1 p.2.1.1}.Finite}
    (fun g => by
      ext ⟨V, ⟨P, u⟩, k⟩
      obtain rfl : V = star α := Subsingleton.elim _ _
      show {u : (model α).Dom (star α) σ | (⟨star α, (u, PUnit.unit), 𝟙 (star α)⟩ : Tuple (model α).inner (.arr σ .t) (star α)) ∈
          (model α).incl _ (star α) (act (tP σ) (star α) g⁻¹ P)}.Finite ↔ _
      rw [act_isG.incl]
      simp only [mem_actI, inv_inv, actTup, actArgs]
      have e : {u : (model α).Dom (star α) σ | (⟨star α, (act σ (star α) g u, PUnit.unit), 𝟙 (star α)⟩ :
            Tuple (model α).inner (.arr σ .t) (star α)) ∈ (model α).incl _ (star α) P} =
          act σ (star α) g ⁻¹' {u | (⟨star α, (u, PUnit.unit), 𝟙 (star α)⟩ :
            Tuple (model α).inner (.arr σ .t) (star α)) ∈ (model α).incl _ (star α) P} := rfl
      rw [e]
      have hinj : Function.Injective (act (α := α) σ (star α) g) := fun x y h => by
        rw [← act_inv_act act_isG σ _ g x, h, act_inv_act act_isG]
      have hsurj : Function.Surjective (act (α := α) σ (star α) g) := fun x =>
        ⟨act σ _ g⁻¹ x, act_act_inv act_isG σ _ g x⟩
      exact ⟨fun h => by
          have := h.image (act σ (star α) g)
          rwa [Set.image_preimage_eq _ hsurj] at this,
        fun h => h.preimage hinj.injOn⟩)
  refine ⟨Φ, ?_⟩
  ext ⟨P, ⟨⟩⟩
  change (⟨star α, (P, PUnit.unit), 𝟙 (star α)⟩ : Tuple (model α).inner (.arr (tP σ) .t) (star α)) ∈
    (model α).incl _ _ Φ ↔ (pext (B := model α) P).Finite
  rw [hΦ]
  rfl

instance [Infinite α] : Infinite (FreeMonoid α) := inferInstanceAs (Infinite (List α))

instance : Infinite Pair := ⟨fun _ => pair_uncountable inferInstance⟩

theorem infinite_indivs : Infinite ((model α).Dom (star α) .e) :=
  inferInstanceAs (Infinite (Pair × ZMod 2))

theorem infinite_props [Infinite α] : Infinite ((model α).Dom (star α) (.rel .t)) := by
  have h := fun P : Set (FreeMonoid α) => exists_wordProp (α := α) (· ∈ P)
  choose f hf using h
  refine Infinite.of_injective (fun w : FreeMonoid α => f {w}) fun w w' e => ?_
  have h1 : (model α).Mem (f {w'}) (wd w) := by
    simp only at e
    rw [← e]
    exact (hf {w} (wd w)).2 rfl
  exact (hf {w'} (wd w)).1 h1

/-- **The Axiom of Infinity at `e` and at `t`, at every world.** -/
theorem holds_box_axInf [Infinite α] (σ : Ty) (hσ : σ = .e ∨ σ = .rel .t) :
    (model α).HoldsSentence (Term.box (axInf σ)) := by
  have M : (model α).IsModel := model_isModel α
  rw [HoldsSentence, (model α).holds_box M]
  intro V k
  obtain rfl : V = star α := Subsingleton.elim _ _
  have : Infinite ((model α).Dom (star α) σ) := by
    rcases hσ with rfl | rfl
    · exact infinite_indivs
    · exact infinite_props
  obtain ⟨Φ, hΦ⟩ := exists_finiteProp (α := α) σ
  exact holds_axInf_of_finiteCards M (𝟙 _ ≫ k) σ (exists_finCards M (𝟙 _ ≫ k) σ Φ hΦ)

/-! ### Strong Actuality -/

theorem eq_one_of_mul_eq_one {r k : FreeMonoid α} (h : r * k = 1) : r = 1 := by
  have := congrArg FreeMonoid.toList h
  simp only [FreeMonoid.toList_mul, FreeMonoid.toList_one, List.append_eq_nil_iff] at this
  exact FreeMonoid.toList.injective (by rw [this.1, FreeMonoid.toList_one])

theorem uniqueRetractionsEverywhere : (model α).UniqueRetractionsEverywhere := by
  intro V U _ k r r' h1 h2
  rw [SingleObj.comp_as_mul, SingleObj.id_as_one] at h1 h2
  exact (eq_one_of_mul_eq_one (α := α) h1).trans (eq_one_of_mul_eq_one (α := α) h2).symm

theorem identitySingletons : (model α).IdentitySingletons := by
  intro V _
  obtain rfl : V = star α := Subsingleton.elim _ _
  obtain ⟨x, hx⟩ := exists_wordProp (α := α) (· = 1)
  refine ⟨x, ?_⟩
  ext ⟨U, u, i⟩
  obtain rfl : U = star α := Subsingleton.elim _ _
  have := hx ⟨star α, i⟩
  simp only [Premodel.Mem] at this
  rw [this, Set.mem_singleton_iff, SingleObj.id_as_one]
  constructor
  · intro h; rw [show i = (1 : FreeMonoid α) from h]
  · intro h; cases h; rfl

/-! ### Intensional Choice fails with an uncountable alphabet -/

/-- Membership in a fixed relation is invariant under the element fixing it, at every tuple. -/
theorem mem_iff_of_fixed' {ρ : RTy} {x : (model α).Dom (star α) (.rel ρ)} {g : Flips}
    (hg : act (.rel ρ) (star α) g x = x) (p : Tuple (model α).inner ρ (star α)) :
    actTup act g p ∈ (model α).incl ρ (star α) x ↔ p ∈ (model α).incl ρ (star α) x := by
  have e := act_isG.incl ρ (star α) g x
  rw [hg] at e
  conv_lhs => rw [e]
  exact actTup_mem_actI act_isG g _ p

/-- An uncountable alphabet has a letter for each pair. -/
theorem exists_letters (hα : UncountableAlphabet α) : Nonempty (Pair ↪ α) := by
  rw [← Cardinal.le_def, Cardinal.mk_out, Cardinal.aleph_one_le_iff]
  exact lt_of_not_ge fun h => hα (Cardinal.mk_le_aleph0_iff.1 h)

/-- **Intensional Choice at `e` fails** with an uncountable alphabet (`uncountable-word-choice`):
at the one-letter word of the `i`-th letter the property holds of the pair `i`, and of everything
elsewhere; a necessarily uniquely instantiated subproperty has a countable support missing some
pair `i`, whose flip fixes it and the word but moves its instance there. -/
theorem not_ic (hα : UncountableAlphabet α) : ¬ (model α).HoldsSentence (P.IntensionalChoice.quoted .e) := by
  have M : (model α).IsModel := model_isModel α
  obtain ⟨j⟩ := exists_letters hα
  rw [(model α).holds_ic_iff M]
  intro H
  obtain ⟨F, hF⟩ : ∃ F : (model α).Dom (model α).W₀ (.rel (.arr .e .t)), (model α).incl _ (model α).W₀ F =
      {p | ∀ i, (p.2.2 : FreeMonoid α) = FreeMonoid.of (j i) → p.2.1.1.1 = i} :=
    mem_of_invariant (α := α) (ρ := .arr .e .t) _ (fun g => Set.ext fun p => Iff.rfl)
  obtain ⟨G, hle, hu⟩ := H F fun {V} k => by
    obtain rfl : V = star α := Subsingleton.elim _ _
    by_cases hk : ∃ i, (k : FreeMonoid α) = FreeMonoid.of (j i)
    · obtain ⟨i, hi⟩ := hk
      refine ⟨(i, 0), ?_⟩
      rw [hF]
      intro i' hi'
      exact j.injective (FreeMonoid.of_injective (hi.symm.trans hi'))
    · refine ⟨(Classical.arbitrary Pair, 0), ?_⟩
      rw [hF]
      exact fun i hi => absurd ⟨i, hi⟩ hk
  obtain ⟨S, hS, hfix⟩ := exists_countable_fix (α := α) (.rel (.arr .e .t)) G
  obtain ⟨i, hi⟩ := exists_fresh hS
  let k : star α ⟶ star α := (FreeMonoid.of (j i) : FreeMonoid α)
  obtain ⟨x, hx, huniq⟩ := hu k
  have hxi : x.1 = i := by
    have := hle hx
    rw [hF] at this
    exact this i rfl
  have hg := hfix (flip i) (flip_mem hi)
  have h1 := (mem_iff_of_fixed' hg ⟨star α, (x, PUnit.unit), k⟩).2 hx
  have e := huniq _ h1
  obtain ⟨x1, x2⟩ := x
  simp only at hxi
  subst hxi
  exact act_flip_ne x1 x2 e

/-! ### Intensional Choice holds necessarily with a countable alphabet -/

instance [Countable α] : Countable (FreeMonoid α) := inferInstanceAs (Countable (List α))

/-- **Intensional Choice at every type and every world** with a countable alphabet
(`countable-word-choice`): choose an instance at every word; the countably many choices have
countable supports, whose union supports the property holding at each word of its choice. -/
theorem holds_box_ic (hα : CountableAlphabet α) (σ : Ty) :
    (model α).HoldsSentence (Term.box (P.IntensionalChoice.quoted σ)) := by
  have := hα.1
  have M : (model α).IsModel := model_isModel α
  rw [(model α).box_iff_truncate M]
  intro V k
  obtain rfl : V = star α := Subsingleton.elim _ _
  rw [((model α).truncate k).holds_ic_iff ((model α).isModel_truncate k M)]
  intro F hF
  choose f hf using @hF
  -- the support of every choice
  have hsupp := fun w : FreeMonoid α => exists_countable_fix (α := α) σ (f (V := star α) w)
  choose S hS hfix using hsupp
  let T : Set Pair := ⋃ w, S w
  have hT : T.Countable := Set.countable_iUnion hS
  obtain ⟨G, hG⟩ : ∃ G : (model α).Dom (star α) (.rel (.arr σ .t)), (model α).incl _ (star α) G =
      {p | ∃ e : p.1 = star α, p.2.1.1 = e ▸ f (V := star α) (e ▸ p.2.2)} := by
    refine extSup_inner (Sig := Signature.pure) countableSupport (indivs α) (star α) _ (fun c => nomatch c)
      (.arr σ .t) (star α) _ ⟨fixS T, ⟨T, hT, le_rfl⟩, fun g hg => ?_⟩
    ext ⟨U, ⟨x, u⟩, i⟩
    obtain rfl : U = star α := Subsingleton.elim _ _
    simp only [mem_actI, actTup, actArgs, Set.mem_ofPred_eq]
    have hg' : act σ (star α) g (f (V := star α) i) = f i :=
      hfix i g (fun j hj => hg j (Set.mem_iUnion.2 ⟨i, hj⟩))
    constructor
    · rintro ⟨e, he⟩
      refine ⟨rfl, ?_⟩
      have he' : act σ (star α) g⁻¹ x = f i := he
      rw [← act_act_inv act_isG σ _ g x, he', hg']
    · rintro ⟨e, he⟩
      refine ⟨rfl, ?_⟩
      have he' : x = f i := he
      show act σ (star α) g⁻¹ x = f i
      rw [he']
      conv_lhs => rw [← hg']
      rw [act_inv_act act_isG]
  refine ⟨G, fun p hp => ?_, fun {U} i => ?_⟩
  · obtain ⟨U, ⟨x, u⟩, i⟩ := p
    obtain rfl : U = star α := Subsingleton.elim _ _
    have hp' : (⟨star α, (x, u), i⟩ : Tuple (model α).inner (.arr σ .t) (star α)) ∈ (model α).incl _ (star α) G := hp
    rw [hG] at hp'
    obtain ⟨_, he⟩ := hp'
    have he' : x = f i := he
    subst he'
    exact hf i
  · obtain rfl : U = star α := Subsingleton.elim _ _
    refine ⟨f i, ?_, fun y hy => ?_⟩
    · show _ ∈ (model α).incl _ (star α) G
      rw [hG]
      exact ⟨rfl, rfl⟩
    · have hy' : (⟨star α, (y, PUnit.unit), i⟩ : Tuple (model α).inner (.arr σ .t) (star α)) ∈ (model α).incl _ (star α) G := hy
      rw [hG] at hy'
      obtain ⟨_, he⟩ := hy'
      exact he

end Classicism.Meta.Intensional.R4Ext.FreeWords
