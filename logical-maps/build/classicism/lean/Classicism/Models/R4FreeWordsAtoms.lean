import Classicism.Models.R4FreeWordsInfinity

/-!
# Strong atoms in the free-words models

The group argument `strong-atoms` of `externally-supported-action-models`, frame `free-words`
(OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 26 November 2026), its first verdict: **Strong
Atomicity holds at every relational type and every world** (12 December 2026, Claude Opus 5.5
(Anthropic), prompted by Cian Dorr, agent R4). The singleton of one tuple at one word is
supported by what supports the tuple's arguments; along any word it becomes a singleton or empty,
since words are right-cancellable, so it lies below every relation or below its complement.
-/

namespace Classicism.Meta.Intensional.R4Ext.FreeWords

open CategoryTheory Premodel

variable {α : Type}

/-- The arguments of a tuple are fixed by the flips fixing countably many pairs. -/
theorem exists_countable_fix_args : ∀ (ρ : RTy) (a : Args (model α).inner ρ (star α)),
    ∃ S : Set Pair, S.Countable ∧ ∀ g ∈ fixS S, actArgs act ρ (star α) g a = a
  | .t, _ => ⟨∅, Set.countable_empty, fun _ _ => rfl⟩
  | .arr σ ρ, a => by
    obtain ⟨S, hS, h1⟩ := exists_countable_fix (α := α) σ a.1
    obtain ⟨T, hT, h2⟩ := exists_countable_fix_args ρ a.2
    refine ⟨S ∪ T, hS.union hT, fun g hg => ?_⟩
    show (act σ (star α) g a.1, actArgs act ρ (star α) g a.2) = a
    rw [h1 g (fun i hi => hg i (Or.inl hi)), h2 g (fun i hi => hg i (Or.inr hi))]

/-- The singleton of a tuple is in the domain. -/
theorem exists_singleton {ρ : RTy} (p : Tuple (model α).inner ρ (star α)) :
    ∃ w : (model α).Dom (star α) (.rel ρ), (model α).incl ρ (star α) w = {p} := by
  obtain ⟨U, a, i⟩ := p
  obtain rfl : U = star α := Subsingleton.elim _ _
  obtain ⟨S, hS, hfix⟩ := exists_countable_fix_args ρ a
  have hinv : ∀ g ∈ fixS S, actI act g ({⟨star α, a, i⟩} : Intension (model α).inner ρ (star α)) =
      {⟨star α, a, i⟩} := by
    intro g hg
    ext q
    simp only [mem_actI, Set.mem_singleton_iff]
    constructor
    · intro h
      have := congrArg (actTup act g) h
      rw [show actTup act g (actTup act g⁻¹ q) = q from by
        obtain ⟨Q, b, j⟩ := q; simp only [actTup, actArgs_act_inv act_isG]] at this
      rw [this]
      simp only [actTup, hfix g hg]
    · rintro rfl
      simp only [actTup]
      rw [hfix g⁻¹ ((fixS S).inv_mem hg)]
  obtain ⟨w, hw⟩ := extSup_inner (Sig := Signature.pure) countableSupport (indivs α) (star α) _
    (fun c => nomatch c) ρ (star α) {⟨star α, a, i⟩} ⟨fixS S, ⟨S, hS, le_rfl⟩, hinv⟩
  exact ⟨w, hw⟩

theorem sem_botR {Γ : Ctx} {W : Obj α} (h : (model α).W₀ ⟶ W) (g : IEnv ((model α).Dom W) Γ) (ρ : RTy) :
    (model α).sem h ((Term.constR ρ).app Term.bot) g = ∅ := by
  have M : (model α).IsModel := model_isModel α
  obtain ⟨q, hq⟩ := M h (Term.bot : Formula Signature.pure Γ) g
  show (model α).apply ((model α).constRead ρ W) ((model α).sem h Term.bot g) = ∅
  rw [← hq, (model α).apply_Incl, (model α).app_constRead]
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  intro hp
  have : (model α).incl .t W q = ∅ := (hq.trans ((model α).sem_bot M h g) : _)
  rw [this] at hp
  exact hp

theorem holds_box_strongAtomicity (ρ : RTy) :
    (model α).HoldsSentence (Term.box (P.StrongAtomicity.quoted ρ)) := by
  have M : (model α).IsModel := model_isModel α
  rw [HoldsSentence, (model α).holds_box M]
  intro V k
  obtain rfl : V = star α := Subsingleton.elim _ _
  simp only [P.StrongAtomicity.quoted, (model α).holds_forall M, (model α).holds_imp M,
    (model α).holds_exists M, (model α).holds_conj M, (model α).holds_neg M, (model α).holds_box M,
    (model α).holds_disj M, (model α).holds_eq M, sem_var, sem_botR, (model α).sem_orR M,
    (model α).sem_negR M, IEnv.get, IEnv.get_map, (model α).incl_map]
  intro X hX
  obtain ⟨p, hp⟩ := Set.nonempty_iff_ne_empty.2 hX
  obtain ⟨w, hw⟩ := exists_singleton p
  refine ⟨w, ⟨by rw [hw]; exact Set.singleton_ne_empty p, fun {V} j y => ?_⟩,
    by rw [hw]; exact (Set.union_eq_right.2 (Set.singleton_subset_iff.2 hp)).symm⟩
  obtain rfl : V = star α := Subsingleton.elim _ _
  rw [hw]
  have hsub : ∀ q q' : Tuple (model α).inner ρ (star α), q ∈ Intension.map (model α).inner j {p} →
      q' ∈ Intension.map (model α).inner j {p} → q = q' := by
    rintro ⟨U, b, i⟩ ⟨U', b', i'⟩ hq hq'
    obtain rfl : U = star α := Subsingleton.elim _ _
    obtain rfl : U' = star α := Subsingleton.elim _ _
    simp only [Intension.mem_map, Set.mem_singleton_iff] at hq hq'
    have e := hq.trans hq'.symm
    obtain ⟨-, e2⟩ := Sigma.mk.inj_iff.mp e
    obtain ⟨e3, e4⟩ := Prod.mk.inj (eq_of_heq e2)
    have := (arrows_epi α j).1
    rw [e3, cancel_epi j |>.1 e4]
  by_cases hq : ∃ q ∈ Intension.map (model α).inner j {p}, q ∈ (model α).incl ρ (star α) y
  · obtain ⟨q, hq, hqy⟩ := hq
    left
    exact (Set.union_eq_right.2 fun q' hq' => hsub q q' hq hq' ▸ hqy).symm
  · right
    exact (Set.union_eq_right.2 fun q' hq' hqy => hq ⟨q', hq', hqy⟩).symm

end Classicism.Meta.Intensional.R4Ext.FreeWords
