import Classicism.Models.R4FreeWords

/-!
# Choice fails in the free-words models: an unsupported pair

The group argument `unsupported-pair` of `externally-supported-action-models` (OpenAI Codex
(GPT-6), prompted by Daniel Kodsi, 26 November 2026), for every alphabet (12 December 2026,
Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, agent R4). A relation in the domain has a
countable support; some pair `i` lies outside it, and the flip of that pair fixes the relation
while exchanging the pair's two members. So

- **Relational Choice** fails at `(e → t)`, `e`: a functional subrelation of
  `λX y. X y ∨ ¬∃z. X z` would select a member of the pair `i` from the property of being in it,
  and the flip would select the other too;
- **Transversal Choice** fails at `e`: a transversal of being in the same pair would contain
  exactly one member of the pair `i`, and the flip would put the other in too;
- **Well-Ordering** fails at `e`: a total antisymmetric relation would order the two members of
  the pair `i`, and the flip would order them the other way.
-/

namespace Classicism.Meta.Intensional.R4Ext.FreeWords

open CategoryTheory Classical

variable {α : Type}

/-- The action on the model's domains. -/
noncomputable abbrev act : Act (model α) Flips := extModelAct countableSupport (indivs α) (star α) _

theorem act_isG : IsGAction (act (α := α)) :=
  extSup_isGAction (Sig := Signature.pure) countableSupport (indivs α) (star α) _ (fun c => nomatch c)

/-- Membership at the identity is invariant under an element fixing the relation. -/
theorem mem_iff_of_fixed {ρ : RTy} {x : (model α).Dom (star α) (.rel ρ)} {g : Flips}
    (hg : act (.rel ρ) (star α) g x = x) (a : Args (model α).inner ρ (star α)) :
    (⟨star α, actArgs act ρ (star α) g a, 𝟙 _⟩ : Tuple (model α).inner ρ (star α)) ∈ (model α).incl ρ (star α) x ↔
      (⟨star α, a, 𝟙 _⟩ : Tuple (model α).inner ρ (star α)) ∈ (model α).incl ρ (star α) x := by
  have e := act_isG.incl ρ (star α) g x
  rw [hg] at e
  conv_lhs => rw [e]
  exact actTup_mem_actI act_isG g _ ⟨star α, a, 𝟙 _⟩

/-- Every element of the domain is fixed by the flips fixing some countable set of pairs. -/
theorem exists_countable_fix (σ : Ty) (x : (model α).Dom (star α) σ) :
    ∃ S : Set Pair, S.Countable ∧ ∀ g ∈ fixS S, act σ (star α) g x = x := by
  obtain ⟨H, ⟨S, hS, hSH⟩, hx⟩ := extSup_supp (Sig := Signature.pure) countableSupport (indivs α) (star α)
    _ (fun c => nomatch c) (indivs_supported α) σ (star α) x
  exact ⟨S, hS, fun g hg => hx g (hSH hg)⟩

/-- A pair outside a countable set. -/
theorem exists_fresh {S : Set Pair} (hS : S.Countable) : ∃ i, i ∉ S := by
  by_contra h
  push Not at h
  exact pair_uncountable (Set.countable_univ_iff.1 (Set.eq_univ_of_forall h ▸ hS))

/-- The flip of one pair. -/
noncomputable def flip (i : Pair) : Flips := Multiplicative.ofAdd (Pi.single i 1)

theorem flip_mem {S : Set Pair} {i : Pair} (hi : i ∉ S) : flip i ∈ fixS S := by
  intro j hj
  have : j ≠ i := fun e => hi (e ▸ hj)
  simp [flip, this]

theorem act_flip_e (i : Pair) (x : Indiv) :
    act (α := α) .e (star α) (flip i) x = (x.1, x.2 + if x.1 = i then 1 else 0) := by
  show (x.1, x.2 + Multiplicative.toAdd (flip i) x.1) = _
  simp [flip, Pi.single_apply]

theorem act_flip_ne (i : Pair) (b : ZMod 2) : act (α := α) .e (star α) (flip i) (i, b) ≠ (i, b) := by
  rw [act_flip_e]
  intro h
  have h2 := congrArg Prod.snd h
  simp only [if_true] at h2
  have := congrArg (· - b) h2
  simp only [add_sub_cancel_left, sub_self] at this
  exact absurd this (by decide)

/-! ### Elements of the domain from invariant intensions -/

/-- An intension fixed by every flip is in the domain. -/
theorem mem_of_invariant {ρ : RTy} (A : Intension (model α).inner ρ (star α))
    (hA : ∀ g, actI act g A = A) : ∃ x : (model α).Dom (star α) (.rel ρ), (model α).incl ρ (star α) x = A := by
  obtain ⟨x, hx⟩ := extSup_inner (Sig := Signature.pure) countableSupport (indivs α) (star α) _
    (fun c => nomatch c) ρ (star α) A ⟨⊤, countableSupport.top_mem, fun g _ => hA g⟩
  exact ⟨x, hx⟩

/-- An element whose intension every flip fixes is fixed by every flip. -/
theorem fixed_of_invariant {ρ : RTy} {x : (model α).Dom (star α) (.rel ρ)} {A : Intension (model α).inner ρ (star α)}
    (hx : (model α).incl ρ (star α) x = A) (hA : ∀ g, actI act g A = A) (g : Flips) :
    act (.rel ρ) (star α) g x = x := by
  apply (model α).incl_injective
  rw [act_isG.incl, hx, hA]

theorem flip_flip (i : Pair) (b : ZMod 2) :
    act (α := α) .e (star α) (flip i) (act .e (star α) (flip i) (i, b)) = (i, b) := by
  rw [act_flip_e, act_flip_e]
  simp only [if_true, Prod.mk.injEq, true_and]
  rw [add_assoc, show (1 : ZMod 2) + 1 = 0 from rfl, add_zero]

/-! ### Transversal Choice -/

theorem not_tc : ¬ (model α).HoldsSentence (P.TransversalChoice.quoted .e) := by
  have M : (model α).IsModel := model_isModel α
  simp only [Premodel.HoldsSentence, P.TransversalChoice.quoted, (model α).holds_forall M,
    (model α).holds_imp M, (model α).holds_exists M, (model α).holds_conj M, Premodel.holds_app_var2,
    Premodel.holds_app_var1, Premodel.holds_eq_var M, IEnv.get]
  intro H
  obtain ⟨R, hR⟩ := mem_of_invariant (α := α) (ρ := .arr .e (.arr .e .t))
    {p | p.2.1.1.1 = p.2.1.2.1.1} (fun g => Set.ext fun p => Iff.rfl)
  have hRm : ∀ a b : Indiv, (a, b, PUnit.unit) ∈ Intension.ext' (model α).inner
      ((model α).incl (Ty.e ⇒ Ty.e ⇒ RTy.t) (model α).W₀ R) ↔ a.1 = b.1 := by
    intro a b
    show (⟨_, _, _⟩ : Tuple (model α).inner _ _) ∈ (model α).incl _ _ R ↔ _
    rw [hR]
    rfl
  obtain ⟨F, hF⟩ := H R ⟨fun a => (hRm a a).2 rfl, fun a b h => (hRm b a).2 ((hRm a b).1 h).symm,
    fun a b c h1 h2 => (hRm a c).2 (((hRm a b).1 h1).trans ((hRm b c).1 h2))⟩
  obtain ⟨S, hS, hfix⟩ := exists_countable_fix (α := α) (.rel (.arr .e .t)) F
  obtain ⟨i, hi⟩ := exists_fresh hS
  obtain ⟨y, hxy, hFy, huniq⟩ := hF (i, 0)
  have hyi : y.1 = i := ((hRm _ _).1 hxy).symm
  have hgF := hfix (flip i) (flip_mem hi)
  have hFgy : (act .e (star α) (flip i) y, PUnit.unit) ∈ Intension.ext' (model α).inner
      ((model α).incl (Ty.e ⇒ RTy.t) (model α).W₀ F) :=
    (mem_iff_of_fixed hgF (y, PUnit.unit)).2 hFy
  have e := huniq (act .e (star α) (flip i) y) ⟨(hRm _ _).2 hyi.symm, hFgy⟩
  obtain ⟨y1, y2⟩ := y
  simp only at hyi
  subst hyi
  exact act_flip_ne y1 y2 e.symm

/-! ### Well-Ordering -/

theorem not_wo : ¬ (model α).HoldsSentence (P.WellOrdering.quoted .e) := by
  have M : (model α).IsModel := model_isModel α
  simp only [Premodel.HoldsSentence, P.WellOrdering.quoted, (model α).holds_forall M,
    (model α).holds_imp M, (model α).holds_exists M, (model α).holds_conj M, (model α).holds_disj M,
    Premodel.holds_app_var2, Premodel.holds_app_var1, Premodel.holds_eq_var M, IEnv.get]
  rintro ⟨R, -, hanti, htot, -⟩
  obtain ⟨S, hS, hfix⟩ := exists_countable_fix (α := α) (.rel (.arr .e (.arr .e .t))) R
  obtain ⟨i, hi⟩ := exists_fresh hS
  have hg := hfix (flip i) (flip_mem hi)
  have key : ∀ a b : Indiv, (a, b, PUnit.unit) ∈ Intension.ext' (model α).inner
      ((model α).incl (Ty.e ⇒ Ty.e ⇒ RTy.t) (model α).W₀ R) →
      (act .e (star α) (flip i) a, act .e (star α) (flip i) b, PUnit.unit) ∈ Intension.ext' (model α).inner
      ((model α).incl (Ty.e ⇒ Ty.e ⇒ RTy.t) (model α).W₀ R) :=
    fun a b h => (mem_iff_of_fixed hg (a, b, PUnit.unit)).2 h
  have hne := act_flip_ne (α := α) i 0
  have hgg := flip_flip (α := α) i 0
  rcases htot (i, 0) (act .e (star α) (flip i) (i, 0)) with h | h
  · have h' := key _ _ h
    rw [hgg] at h'
    exact hne (hanti _ _ h h').symm
  · have h' := key _ _ h
    rw [hgg] at h'
    exact hne (hanti _ _ h h')

/-! ### Relational Choice -/

theorem not_rc : ¬ (model α).HoldsSentence (P.RelationalChoice.quoted (.rel (.arr .e .t)) .e) := by
  have M : (model α).IsModel := model_isModel α
  simp only [Premodel.HoldsSentence, P.RelationalChoice.quoted, (model α).holds_forall M,
    (model α).holds_imp M, (model α).holds_exists M, (model α).holds_conj M,
    Premodel.holds_app_var2, Premodel.holds_eq_var M, IEnv.get]
  intro H
  obtain ⟨U, hU⟩ := mem_of_invariant (α := α) (ρ := .arr (.rel (.arr .e .t)) (.arr .e .t))
    {p | (⟨p.1, (p.2.1.2.1, PUnit.unit), 𝟙 p.1⟩ : Tuple (model α).inner (.arr .e .t) p.1) ∈
        (model α).incl _ p.1 p.2.1.1 ∨
      ∀ z, (⟨p.1, (z, PUnit.unit), 𝟙 p.1⟩ : Tuple (model α).inner (.arr .e .t) p.1) ∉ (model α).incl _ p.1 p.2.1.1}
    (fun g => by
      ext ⟨V, ⟨X, y, u⟩, k⟩
      obtain rfl : V = star α := Subsingleton.elim _ _
      simp only [mem_actI, actTup, actArgs, Set.mem_ofPred_eq]
      rw [act_isG.incl]
      simp only [mem_actI, inv_inv, actTup, actArgs, act_act_inv act_isG]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr fun z hz => h (act .e _ g⁻¹ z) (by simpa [act_act_inv act_isG] using hz)
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr fun z hz => h (act .e _ g z) hz)
  have hUm : ∀ (X : (model α).Dom (star α) (.rel (.arr .e .t))) (y : Indiv),
      (X, y, PUnit.unit) ∈ Intension.ext' (model α).inner
        ((model α).incl (Ty.rel (Ty.e ⇒ RTy.t) ⇒ Ty.e ⇒ RTy.t) (model α).W₀ U) ↔
      ((y, PUnit.unit) ∈ Intension.ext' (model α).inner ((model α).incl (Ty.e ⇒ RTy.t) (model α).W₀ X) ∨
        ∀ z, (z, PUnit.unit) ∉ Intension.ext' (model α).inner ((model α).incl (Ty.e ⇒ RTy.t) (model α).W₀ X)) := by
    intro X y
    show (⟨_, _, _⟩ : Tuple (model α).inner _ _) ∈ (model α).incl _ _ U ↔ _
    rw [hU]
    rfl
  obtain ⟨R, hfun, hsub⟩ := H U fun X => by
    by_cases hne : ∃ z, (z, PUnit.unit) ∈ Intension.ext' (model α).inner ((model α).incl (Ty.e ⇒ RTy.t) (model α).W₀ X)
    · obtain ⟨z, hz⟩ := hne
      exact ⟨z, (hUm X z).2 (Or.inl hz)⟩
    · exact ⟨(Classical.arbitrary Pair, 0), (hUm X _).2 (Or.inr fun z hz => hne ⟨z, hz⟩)⟩
  -- the property of being in the pair `i`, for a pair `i` outside the support of `R`
  obtain ⟨S, hS, hfix⟩ := exists_countable_fix (α := α) (.rel (.arr (.rel (.arr .e .t)) (.arr .e .t))) R
  obtain ⟨i, hi⟩ := exists_fresh hS
  have hinv : ∀ g, actI act g ({p | p.2.1.1.1 = i} : Intension (model α).inner (.arr .e .t) (star α)) =
      {p | p.2.1.1.1 = i} := fun g => Set.ext fun p => Iff.rfl
  obtain ⟨A, hA⟩ := mem_of_invariant (α := α) (ρ := .arr .e .t) {p | p.2.1.1.1 = i} hinv
  have hAm : ∀ y : Indiv, (y, PUnit.unit) ∈ Intension.ext' (model α).inner
      ((model α).incl (Ty.e ⇒ RTy.t) (model α).W₀ A) ↔ y.1 = i := by
    intro y
    show (⟨_, _, _⟩ : Tuple (model α).inner _ _) ∈ (model α).incl _ _ A ↔ _
    rw [hA]
    rfl
  obtain ⟨y, hRy, huniq⟩ := hfun A
  have hyi : y.1 = i := by
    rcases (hUm A y).1 (hsub A y hRy) with h | h
    · exact (hAm y).1 h
    · exact absurd ((hAm (i, 0)).2 rfl) (h (i, 0))
  have hgR := hfix (flip i) (flip_mem hi)
  have hgA := fixed_of_invariant hA hinv (flip i)
  have h1 : (act (.rel (.arr .e .t)) (star α) (flip i) A, act .e (star α) (flip i) y, PUnit.unit) ∈
      Intension.ext' (model α).inner ((model α).incl (Ty.rel (Ty.e ⇒ RTy.t) ⇒ Ty.e ⇒ RTy.t) (model α).W₀ R) :=
    (mem_iff_of_fixed hgR (A, y, PUnit.unit)).2 hRy
  rw [hgA] at h1
  have e := huniq _ h1
  obtain ⟨y1, y2⟩ := y
  simp only at hyi
  subst hyi
  exact act_flip_ne y1 y2 e.symm

end Classicism.Meta.Intensional.R4Ext.FreeWords
