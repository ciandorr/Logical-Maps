import Classicism.Results.SentenceSchemas.WitnessedPossibility
import Classicism.Syntax.R3Duals

/-!
# The dual forms of the sentence schemas of a signature

The map's `dual` variants of No Contingency, B, Witnessed Possibility and its kin, Logical
Necessity and Modal Freedom, for the signature `Σ` and for pure sentences: each is the official
form at the negations of its sentences (formulas), contraposed, with `◇ = ¬□¬` and
`∃x̄ = ¬∀x̄¬`. Pure sentences and the sentences of `Σ` are closed under negation, and so are the
pure formulas in a block (`Term.atConsts_neg`), so each form's instance at `¬P` gives the
other's at `P`.

- `noContingencyDual`: `◇P → P`; `signatureBDual`: `◇□P → P`; their pure versions are the duals
  of No Pure Contingency and Pure B.
- `witnessedPossibilityDual`: `□P[c̄/x̄] → ∀x̄. P`; `converseWitnessedPossibilityDual`:
  `(∀x̄. P) → □P[c̄/x̄]`; `possiblyWitnessedPossibilityDual`: `□P[c̄/x̄] → □∀x̄. P`;
  `logicalNecessityDual`: `◇P[c̄/x̄] ↔ ∃x̄. P`; `modalFreedomDual`:
  `□(P[c̄/x̄] ∨ Q[d̄/ȳ]) → □P[c̄/x̄] ∨ □Q[d̄/ȳ]`.

Each entailment needs one object-level step, a shallow lemma certified once
(`#classicism_derive`) and instantiated at the sentences the instance mentions, with the block
De Morgan laws of `Syntax/Blocks.lean` where a block quantifier is negated.

Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 12 December 2026 (branch
`cloud/r3-sigma-interpretations`).
-/

namespace Classicism

/-! ### The propositional steps -/

/-- No Contingency at `¬a`: what is possible is true. -/
theorem r3_nc_dual (a : Prop) : (¬ a → □ ¬ a) → ◇ a → a :=
  fun h₁ h₂ => (em a).elim id fun hna => absurd h₂ (not_dia_of_box_not a (h₁ hna))

/-- `B` at `¬a`: `◇□a` gives `a`. -/
theorem r3_b_dual (a : Prop) : (¬ a → □ ◇ ¬ a) → ◇ □ a → a := by
  intro h₁ h₂
  refine (em a).elim id fun hna => ?_
  have h := h₁ hna
  rw [dia_not_eq, box_not_eq_not_dia] at h
  exact absurd h₂ h

/-- The dual of `B` at `¬a`: `a` gives `□◇a`. -/
theorem r3_b_of_dual (a : Prop) : (◇ □ ¬ a → ¬ a) → a → □ ◇ a := by
  intro h₁ ha
  refine (em (□ ◇ a)).elim id fun hn => ?_
  have h : ◇ (¬ ◇ a) := dia_not_of_not_box _ hn
  rw [← box_not_eq_not_dia] at h
  exact absurd ha (h₁ h)

/-- Witnessed Possibility at `¬b` (`e → ◇¬b`), with `¬f → e`: `□b` gives `f`. -/
theorem r3_wp_dual (b e f : Prop) : (e → ◇ ¬ b) → (¬ f → e) → □ b → f := by
  intro h₁ h₂ hb
  refine (em f).elim id fun hnf => ?_
  have h := h₁ (h₂ hnf)
  rw [dia_not_eq] at h
  exact absurd hb h

/-- The dual of Witnessed Possibility at `¬b` (`□¬b → g`), with `e → ¬g`: `e` gives `◇b`. -/
theorem r3_wp_of_dual (b e g : Prop) : (□ ¬ b → g) → (e → ¬ g) → e → ◇ b := by
  intro h₁ h₂ he
  rw [dia_eq_not_box_not]
  exact fun hb => h₂ he (h₁ hb)

/-- Converse Witnessed Possibility at `¬b` (`◇¬b → e`), with `e → ¬f`: `f` gives `□b`. -/
theorem r3_cwp_dual (b e f : Prop) : (◇ ¬ b → e) → (e → ¬ f) → f → □ b := by
  intro h₁ h₂ hf
  refine (em (□ b)).elim id fun hn => ?_
  exact absurd hf (h₂ (h₁ (dia_not_of_not_box _ hn)))

/-- The dual of Converse Witnessed Possibility at `¬b` (`g → □¬b`), with `¬e → g`: `◇b` gives
`e`. -/
theorem r3_cwp_of_dual (b e g : Prop) : (g → □ ¬ b) → (¬ e → g) → ◇ b → e := by
  intro h₁ h₂ hb
  refine (em e).elim id fun hne => ?_
  exact absurd hb (not_dia_of_box_not b (h₁ (h₂ hne)))

/-- Possibly Witnessed Possibility at `¬b` (`◇e → ◇¬b`), with `□(¬f → e)`: `□b` gives `□f`. -/
theorem r3_pwp_dual (b e f : Prop) : (◇ e → ◇ ¬ b) → □ (¬ f → e) → □ b → □ f := by
  intro h₁ h₂ hb
  refine (em (□ f)).elim id fun hn => ?_
  have h3 : ◇ (¬ f) := dia_not_of_not_box _ hn
  have h4 : ◇ e := dia_mono _ _ h₂ h3
  have h5 := h₁ h4
  rw [dia_not_eq] at h5
  exact absurd hb h5

/-- The dual of Possibly Witnessed Possibility at `¬b` (`□¬b → □g`), with `□(g → ¬e)`: `◇e`
gives `◇b`. -/
theorem r3_pwp_of_dual (b e g : Prop) : (□ ¬ b → □ g) → □ (g → ¬ e) → ◇ e → ◇ b := by
  intro h₁ h₂ he
  rw [dia_eq_not_box_not]
  intro hb
  exact absurd he (not_dia_of_box_not e (modal_K _ _ h₂ (h₁ hb)))

/-- Logical Necessity at `¬b` (`□¬b ↔ g`), with `g ↔ ¬e`: `◇b ↔ e`. -/
theorem r3_ln_dual (b e g : Prop) : (□ ¬ b ↔ g) → (g → ¬ e) → (¬ e → g) → (◇ b ↔ e) := fun h₁ h₂ h₃ =>
  ⟨fun hd => (em e).elim id fun hne => absurd hd (by
      rw [dia_eq_not_box_not]; exact fun hn => hn (h₁.2 (h₃ hne))),
    fun he => by rw [dia_eq_not_box_not]; exact fun hb => h₂ (h₁.1 hb) he⟩

/-- The dual of Logical Necessity at `¬b` (`◇¬b ↔ e`), with `e ↔ ¬f`: `□b ↔ f`. -/
theorem r3_ln_of_dual (b e f : Prop) : (◇ ¬ b ↔ e) → (e → ¬ f) → (¬ f → e) → (□ b ↔ f) := fun h₁ h₂ h₃ =>
  ⟨fun hb => (em f).elim id fun hnf => by
      have h4 := h₁.2 (h₃ hnf)
      rw [dia_not_eq] at h4
      exact absurd hb h4,
    fun hf => (em (□ b)).elim id fun hn => absurd hf (h₂ (h₁.1 (dia_not_of_not_box _ hn)))⟩

/-- Modal Freedom at `¬a`, `¬b`: `□(a ∨ b)` gives `□a ∨ □b`. -/
theorem r3_mf_dual (a b : Prop) : (◇ ¬ a ∧ ◇ ¬ b → ◇ (¬ a ∧ ¬ b)) → □ (a ∨ b) → □ a ∨ □ b := by
  intro h₁ h₂
  refine (em (□ a)).elim Or.inl fun ha => (em (□ b)).elim Or.inr fun hb => ?_
  exfalso
  have h := h₁ ⟨dia_not_of_not_box _ ha, dia_not_of_not_box _ hb⟩
  exact absurd h (not_dia_of_box_not _ (modal_K _ _
    (nec% (fun (hab : a ∨ b) (hn : ¬ a ∧ ¬ b) => hab.elim hn.1 hn.2)) h₂))

/-- The dual of Modal Freedom at `¬a`, `¬b`: `◇a ∧ ◇b` gives `◇(a ∧ b)`. -/
theorem r3_mf_of_dual (a b : Prop) : (□ (¬ a ∨ ¬ b) → □ ¬ a ∨ □ ¬ b) → ◇ a ∧ ◇ b → ◇ (a ∧ b) := by
  intro h₁ ⟨ha, hb⟩
  rw [dia_eq_not_box_not]
  intro hn
  have h : □ (¬ a ∨ ¬ b) := modal_K _ _
    (nec% (fun (h : ¬ (a ∧ b)) => (em a).elim (fun x => Or.inr fun y => h ⟨x, y⟩) Or.inl)) hn
  exact (h₁ h).elim (fun h' => not_dia_of_box_not a h' ha) (fun h' => not_dia_of_box_not b h' hb)

#classicism_derive Classicism.r3_nc_dual Classicism.r3_b_dual Classicism.r3_b_of_dual
  Classicism.r3_wp_dual Classicism.r3_wp_of_dual Classicism.r3_cwp_dual Classicism.r3_cwp_of_dual
  Classicism.r3_pwp_dual Classicism.r3_pwp_of_dual Classicism.r3_ln_dual Classicism.r3_ln_of_dual
  Classicism.r3_mf_dual Classicism.r3_mf_of_dual

namespace Meta


open AxiomSet AxiomSet.R3

variable {Sig : Signature}

/-- The instances built below are in the paper's language when those they are built from
are. -/
local macro "split_closed " h:ident : tactic => `(tactic| simp only [Term.closedTypes_imp,
  Term.closedTypes_iff, Term.closedTypes_dia, Term.closedTypes_box, Term.closedTypes_conj,
  Term.closedTypes_disj, Term.closedTypes_neg, Term.closedTypes_ofPure, Term.closedTypes_atConsts,
  Term.closedTypes_forallBlock_eq_existsBlock, Term.closedTypes_eq', Term.closedTypes_bot,
  Term.closedTypes_top, Term.closedTypes_forall', Term.closedTypes_var, Ty.closed_rel,
  RTy.closed_t, decide_true, Bool.and_true, Bool.and_eq_true, and_true] at $h:ident)

/-! ### No Contingency and B -/

theorem r3_noContingency_entails_dual : noContingency Sig ⟹ noContingencyDual Sig := by
  rintro a ⟨hc, p, rfl⟩
  split_closed hc
  exact Theorem.mp (Derivable.allEβ
    (Theorem.ofCMinus (C.TheoremMinus.ofPure r3_nc_dual.derivable)) p)
    (Theorem.ax (noContingency_mem (p := Term.neg p) (by rw [Term.closedTypes_neg]; exact hc.1)))

theorem r3_noContingencyDual_entails : noContingencyDual Sig ⟹ noContingency Sig := by
  rintro a ⟨hc, p, rfl⟩
  split_closed hc
  exact Theorem.mp (Derivable.allEβ
    (Theorem.ofCMinus (C.TheoremMinus.ofPure cwp_box.derivable)) p)
    (Theorem.ax (⟨by simpa using hc.1, Term.neg p, rfl⟩ : noContingencyDual Sig _))

theorem r3_signatureB_entails_dual : signatureB Sig ⟹ signatureBDual Sig := by
  rintro a ⟨hc, p, rfl⟩
  split_closed hc
  exact Theorem.mp (Derivable.allEβ
    (Theorem.ofCMinus (C.TheoremMinus.ofPure r3_b_dual.derivable)) p)
    (Theorem.ax (signatureB_mem (p := Term.neg p) (by rw [Term.closedTypes_neg]; exact hc.1)))

theorem r3_signatureBDual_entails : signatureBDual Sig ⟹ signatureB Sig := by
  rintro a ⟨hc, p, rfl⟩
  split_closed hc
  exact Theorem.mp (Derivable.allEβ
    (Theorem.ofCMinus (C.TheoremMinus.ofPure r3_b_of_dual.derivable)) p)
    (Theorem.ax (⟨by simpa using hc.1, Term.neg p, rfl⟩ : signatureBDual Sig _))

/-! ### The block De Morgan laws, as theorems of `C` -/

theorem r3_not_forall_imp_exists_neg {σs : List Ty} (P : Formula Signature.pure (Ctx.block σs [])) :
    C.Theorem (Term.imp (Term.neg (Term.ofPure (Sig := Sig) (Term.forallBlock σs P)))
      (Term.ofPure (Term.existsBlock σs (Term.neg P)))) := by
  rw [Term.ofPure_existsBlock, Term.ofPure_forallBlock]
  exact Derivable.impI (Derivable.existsBlock_neg_of_not_forallBlock _ Derivable.hyp₀)

theorem r3_exists_imp_not_forall_neg {σs : List Ty} (P : Formula Signature.pure (Ctx.block σs [])) :
    C.Theorem (Term.imp (Term.ofPure (Sig := Sig) (Term.existsBlock σs P))
      (Term.neg (Term.ofPure (Term.forallBlock σs (Term.neg P))))) := by
  rw [Term.ofPure_existsBlock, Term.ofPure_forallBlock]
  exact Derivable.impI (Derivable.notI (q := Term.top)
    (Derivable.existsBlock_forallBlock_neg _ (Derivable.weaken₁ Derivable.hyp₀) Derivable.hyp₀)
    (Derivable.existsBlock_forallBlock_neg _ (Derivable.weaken₁ Derivable.hyp₀) Derivable.hyp₀))

/-! ### Two more block De Morgan laws -/

namespace Derivable

variable {Ax : AxiomSet Sig}

/-- `∃x̄. ¬P` and `∀x̄. P` are contradictory. -/
theorem r3_existsBlock_neg_forallBlock (σs : List Ty) {Γ : Ctx} {Δ : List (Formula Sig Γ)}
    {P : Formula Sig (Ctx.block σs Γ)} {r : Formula Sig Γ}
    (h₁ : Derivable Ax Δ (Term.existsBlock σs (Term.neg P)))
    (h₂ : Derivable Ax Δ (Term.forallBlock σs P)) : Derivable Ax Δ r :=
  exEBlock σs h₁ (notE (allEBlock_vars σs
    (weaken (rename (Ren.wkBlock σs) h₂) (List.subset_cons_self _ _))) hyp₀)

/-- `¬∃x̄. P` gives `∀x̄. ¬P`. -/
theorem r3_forallBlock_neg_of_not_existsBlock (σs : List Ty) {Γ : Ctx} {Δ : List (Formula Sig Γ)}
    {P : Formula Sig (Ctx.block σs Γ)} :
    Derivable Ax (Term.neg (Term.existsBlock σs P) :: Δ) (Term.forallBlock σs (Term.neg P)) :=
  allIBlock σs (orE (em P)
    (notE (exIBlock_vars σs hyp₀) (weaken₁ (List.mem_map.2 ⟨_, List.mem_cons_self .., rfl⟩ |> hyp)))
    hyp₀)

end Derivable

theorem r3_exists_neg_imp_not_forall {σs : List Ty} (P : Formula Signature.pure (Ctx.block σs [])) :
    C.Theorem (Term.imp (Term.ofPure (Sig := Sig) (Term.existsBlock σs (Term.neg P)))
      (Term.neg (Term.ofPure (Term.forallBlock σs P)))) := by
  rw [Term.ofPure_existsBlock, Term.ofPure_forallBlock]
  exact Derivable.impI (Derivable.notI (q := Term.top)
    (Derivable.r3_existsBlock_neg_forallBlock _ (Derivable.weaken₁ Derivable.hyp₀) Derivable.hyp₀)
    (Derivable.r3_existsBlock_neg_forallBlock _ (Derivable.weaken₁ Derivable.hyp₀) Derivable.hyp₀))

theorem r3_not_exists_imp_forall_neg {σs : List Ty} (P : Formula Signature.pure (Ctx.block σs [])) :
    C.Theorem (Term.imp (Term.neg (Term.ofPure (Sig := Sig) (Term.existsBlock σs P)))
      (Term.ofPure (Term.forallBlock σs (Term.neg P)))) := by
  rw [Term.ofPure_existsBlock, Term.ofPure_forallBlock]
  exact Derivable.impI (Derivable.r3_forallBlock_neg_of_not_existsBlock _)

theorem r3_forall_neg_imp_not_exists {σs : List Ty} (P : Formula Signature.pure (Ctx.block σs [])) :
    C.Theorem (Term.imp (Term.ofPure (Sig := Sig) (Term.forallBlock σs (Term.neg P)))
      (Term.neg (Term.ofPure (Term.existsBlock σs P)))) := by
  rw [Term.ofPure_existsBlock, Term.ofPure_forallBlock]
  exact Derivable.impI (Derivable.notI (q := Term.top)
    (Derivable.existsBlock_forallBlock_neg _ Derivable.hyp₀ (Derivable.weaken₁ Derivable.hyp₀))
    (Derivable.existsBlock_forallBlock_neg _ Derivable.hyp₀ (Derivable.weaken₁ Derivable.hyp₀)))

/-! ### Witnessed Possibility, its kin, Logical Necessity and Modal Freedom -/

theorem r3_witnessedPossibility_entails_dual : witnessedPossibility Sig ⟹ witnessedPossibilityDual Sig := by
  rintro a ⟨hc, cs, P, hcs, rfl⟩
  exact Theorem.mp₂ (Derivable.allE₃β
    (Theorem.ofCMinus (C.TheoremMinus.ofPure r3_wp_dual.derivable)) _ _ _)
    (Theorem.ax (witnessedPossibility_mem (P := Term.neg P) hcs (by (repeat rw [Term.closedTypes_atConsts] at hc); (repeat rw [Term.closedTypes_atConsts]); simp_all [Term.closedTypes_iff, Term.closedTypes_dia, Term.closedTypes_box, Term.closedTypes_conj, Term.closedTypes_disj, Term.closedTypes_neg, Term.closedTypes_ofPure, Term.closedTypes_atConsts, Term.closedTypes_forallBlock, Term.closedTypes_existsBlock])))
    (Theorem.ofC (r3_not_forall_imp_exists_neg P))

theorem r3_witnessedPossibilityDual_entails : witnessedPossibilityDual Sig ⟹ witnessedPossibility Sig := by
  rintro a ⟨hc, cs, P, hcs, rfl⟩
  exact Theorem.mp₂ (Derivable.allE₃β
    (Theorem.ofCMinus (C.TheoremMinus.ofPure r3_wp_of_dual.derivable)) _ _ _)
    (Theorem.ax (⟨(by (repeat rw [Term.closedTypes_atConsts] at hc); (repeat rw [Term.closedTypes_atConsts]); simp_all [Term.closedTypes_iff, Term.closedTypes_dia, Term.closedTypes_box, Term.closedTypes_conj, Term.closedTypes_disj, Term.closedTypes_neg, Term.closedTypes_ofPure, Term.closedTypes_atConsts, Term.closedTypes_forallBlock, Term.closedTypes_existsBlock]), cs, Term.neg P, hcs, rfl⟩ : witnessedPossibilityDual Sig _))
    (Theorem.ofC (r3_exists_imp_not_forall_neg P))

theorem r3_converseWitnessedPossibility_entails_dual :
    converseWitnessedPossibility Sig ⟹ converseWitnessedPossibilityDual Sig := by
  rintro a ⟨hc, cs, P, hcs, rfl⟩
  exact Theorem.mp₂ (Derivable.allE₃β
    (Theorem.ofCMinus (C.TheoremMinus.ofPure r3_cwp_dual.derivable)) _ _ _)
    (Theorem.ax (converseWitnessedPossibility_mem (P := Term.neg P) hcs (by (repeat rw [Term.closedTypes_atConsts] at hc); (repeat rw [Term.closedTypes_atConsts]); simp_all [Term.closedTypes_iff, Term.closedTypes_dia, Term.closedTypes_box, Term.closedTypes_conj, Term.closedTypes_disj, Term.closedTypes_neg, Term.closedTypes_ofPure, Term.closedTypes_atConsts, Term.closedTypes_forallBlock, Term.closedTypes_existsBlock])))
    (Theorem.ofC (r3_exists_neg_imp_not_forall P))

theorem r3_converseWitnessedPossibilityDual_entails :
    converseWitnessedPossibilityDual Sig ⟹ converseWitnessedPossibility Sig := by
  rintro a ⟨hc, cs, P, hcs, rfl⟩
  exact Theorem.mp₂ (Derivable.allE₃β
    (Theorem.ofCMinus (C.TheoremMinus.ofPure r3_cwp_of_dual.derivable)) _ _ _)
    (Theorem.ax (⟨(by (repeat rw [Term.closedTypes_atConsts] at hc); (repeat rw [Term.closedTypes_atConsts]); simp_all [Term.closedTypes_iff, Term.closedTypes_dia, Term.closedTypes_box, Term.closedTypes_conj, Term.closedTypes_disj, Term.closedTypes_neg, Term.closedTypes_ofPure, Term.closedTypes_atConsts, Term.closedTypes_forallBlock, Term.closedTypes_existsBlock]), cs, Term.neg P, hcs, rfl⟩ : converseWitnessedPossibilityDual Sig _))
    (Theorem.ofC (r3_not_exists_imp_forall_neg P))

theorem r3_possiblyWitnessedPossibility_entails_dual :
    possiblyWitnessedPossibility Sig ⟹ possiblyWitnessedPossibilityDual Sig := by
  rintro a ⟨hc, cs, P, hcs, rfl⟩
  exact Theorem.mp₂ (Derivable.allE₃β
    (Theorem.ofCMinus (C.TheoremMinus.ofPure r3_pwp_dual.derivable)) _ _ _)
    (Theorem.ax (possiblyWitnessedPossibility_mem (P := Term.neg P) hcs (by (repeat rw [Term.closedTypes_atConsts] at hc); (repeat rw [Term.closedTypes_atConsts]); simp_all [Term.closedTypes_iff, Term.closedTypes_dia, Term.closedTypes_box, Term.closedTypes_conj, Term.closedTypes_disj, Term.closedTypes_neg, Term.closedTypes_ofPure, Term.closedTypes_atConsts, Term.closedTypes_forallBlock, Term.closedTypes_existsBlock])))
    (Theorem.ofC (C.Theorem.nec (r3_not_forall_imp_exists_neg P)))

theorem r3_possiblyWitnessedPossibilityDual_entails :
    possiblyWitnessedPossibilityDual Sig ⟹ possiblyWitnessedPossibility Sig := by
  rintro a ⟨hc, cs, P, hcs, rfl⟩
  exact Theorem.mp₂ (Derivable.allE₃β
    (Theorem.ofCMinus (C.TheoremMinus.ofPure r3_pwp_of_dual.derivable)) _ _ _)
    (Theorem.ax (⟨(by (repeat rw [Term.closedTypes_atConsts] at hc); (repeat rw [Term.closedTypes_atConsts]); simp_all [Term.closedTypes_iff, Term.closedTypes_dia, Term.closedTypes_box, Term.closedTypes_conj, Term.closedTypes_disj, Term.closedTypes_neg, Term.closedTypes_ofPure, Term.closedTypes_atConsts, Term.closedTypes_forallBlock, Term.closedTypes_existsBlock]), cs, Term.neg P, hcs, rfl⟩ : possiblyWitnessedPossibilityDual Sig _))
    (Theorem.ofC (C.Theorem.nec (r3_forall_neg_imp_not_exists P)))

theorem r3_logicalNecessity_entails_dual : logicalNecessity Sig ⟹ logicalNecessityDual Sig := by
  rintro a ⟨hc, cs, P, hcs, rfl⟩
  exact Theorem.mp (Theorem.mp₂ (Derivable.allE₃β
    (Theorem.ofCMinus (C.TheoremMinus.ofPure r3_ln_dual.derivable)) _ _ _)
    (Theorem.ax (logicalNecessity_mem (P := Term.neg P) hcs (by (repeat rw [Term.closedTypes_atConsts] at hc); (repeat rw [Term.closedTypes_atConsts]); simp_all [Term.closedTypes_iff, Term.closedTypes_dia, Term.closedTypes_box, Term.closedTypes_conj, Term.closedTypes_disj, Term.closedTypes_neg, Term.closedTypes_ofPure, Term.closedTypes_atConsts, Term.closedTypes_forallBlock, Term.closedTypes_existsBlock])))
    (Theorem.ofC (r3_forall_neg_imp_not_exists P)))
    (Theorem.ofC (r3_not_exists_imp_forall_neg P))

theorem r3_logicalNecessityDual_entails : logicalNecessityDual Sig ⟹ logicalNecessity Sig := by
  rintro a ⟨hc, cs, P, hcs, rfl⟩
  exact Theorem.mp (Theorem.mp₂ (Derivable.allE₃β
    (Theorem.ofCMinus (C.TheoremMinus.ofPure r3_ln_of_dual.derivable)) _ _ _)
    (Theorem.ax (⟨(by (repeat rw [Term.closedTypes_atConsts] at hc); (repeat rw [Term.closedTypes_atConsts]); simp_all [Term.closedTypes_iff, Term.closedTypes_dia, Term.closedTypes_box, Term.closedTypes_conj, Term.closedTypes_disj, Term.closedTypes_neg, Term.closedTypes_ofPure, Term.closedTypes_atConsts, Term.closedTypes_forallBlock, Term.closedTypes_existsBlock]), cs, Term.neg P, hcs, rfl⟩ : logicalNecessityDual Sig _))
    (Theorem.ofC (r3_exists_neg_imp_not_forall P)))
    (Theorem.ofC (r3_not_forall_imp_exists_neg P))

theorem r3_modalFreedom_entails_dual : modalFreedom Sig ⟹ modalFreedomDual Sig := by
  rintro a ⟨hc, cs, ds, P, Q, hcs, rfl⟩
  exact Theorem.mp (Derivable.allE₂β
    (Theorem.ofCMinus (C.TheoremMinus.ofPure r3_mf_dual.derivable)) _ _)
    (Theorem.ax (modalFreedom_mem (P := Term.neg P) (Q := Term.neg Q) hcs (by (repeat rw [Term.closedTypes_atConsts] at hc); (repeat rw [Term.closedTypes_atConsts]); simp_all [Term.closedTypes_iff, Term.closedTypes_dia, Term.closedTypes_box, Term.closedTypes_conj, Term.closedTypes_disj, Term.closedTypes_neg, Term.closedTypes_ofPure, Term.closedTypes_atConsts, Term.closedTypes_forallBlock, Term.closedTypes_existsBlock]) (by (repeat rw [Term.closedTypes_atConsts] at hc); (repeat rw [Term.closedTypes_atConsts]); simp_all [Term.closedTypes_iff, Term.closedTypes_dia, Term.closedTypes_box, Term.closedTypes_conj, Term.closedTypes_disj, Term.closedTypes_neg, Term.closedTypes_ofPure, Term.closedTypes_atConsts, Term.closedTypes_forallBlock, Term.closedTypes_existsBlock])))

theorem r3_modalFreedomDual_entails : modalFreedomDual Sig ⟹ modalFreedom Sig := by
  rintro a ⟨hc, cs, ds, P, Q, hcs, rfl⟩
  exact Theorem.mp (Derivable.allE₂β
    (Theorem.ofCMinus (C.TheoremMinus.ofPure r3_mf_of_dual.derivable)) _ _)
    (Theorem.ax (⟨(by (repeat rw [Term.closedTypes_atConsts] at hc); (repeat rw [Term.closedTypes_atConsts]); simp_all [Term.closedTypes_iff, Term.closedTypes_dia, Term.closedTypes_box, Term.closedTypes_conj, Term.closedTypes_disj, Term.closedTypes_neg, Term.closedTypes_ofPure, Term.closedTypes_atConsts, Term.closedTypes_forallBlock, Term.closedTypes_existsBlock]), cs, ds, Term.neg P, Term.neg Q, hcs, rfl⟩ : modalFreedomDual Sig _))

end Meta

end Classicism
