import Classicism.Results.SentenceSchemas.WitnessedPossibility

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
theorem r3_ln_dual (b e g : Prop) : (□ ¬ b ↔ g) → (g ↔ ¬ e) → (◇ b ↔ e) := by
  intro h₁ h₂
  rw [dia_eq_not_box_not, h₁, h₂]
  exact ⟨fun h => (em e).elim id fun hn => absurd hn h, fun he hn => hn he⟩

/-- The dual of Logical Necessity at `¬b` (`◇¬b ↔ e`), with `e ↔ ¬f`: `□b ↔ f`. -/
theorem r3_ln_of_dual (b e f : Prop) : (◇ ¬ b ↔ e) → (e ↔ ¬ f) → (□ b ↔ f) := by
  intro h₁ h₂
  rw [dia_not_eq, h₂] at h₁
  exact ⟨fun hb => (em f).elim id fun hn => absurd hb (h₁.2 hn),
    fun hf => (em (□ b)).elim id fun hn => absurd hf (h₁.1 hn)⟩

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

/-! ### The dual schemas -/

namespace AxiomSet.R3

variable (Sig : Signature)

/-- The dual of No Contingency: `◇P → P`. -/
def noContingencyDual : AxiomSet Sig :=
  fun a => a.closedTypes = true ∧ ∃ p : Sentence Sig, a = Term.imp (Term.dia p) p

/-- The dual of B for the sentences of the signature: `◇□P → P`. -/
def signatureBDual : AxiomSet Sig :=
  fun a => a.closedTypes = true ∧ ∃ p : Sentence Sig, a = Term.imp (Term.dia (Term.box p)) p

/-- The dual of Witnessed Possibility: `□P[c̄/x̄] → ∀x̄. P`. -/
def witnessedPossibilityDual : AxiomSet Sig := fun a => a.closedTypes = true ∧
  ∃ (cs : List Sig.Const) (P : Formula Signature.pure (Ctx.block (cs.map Sig.typeOf) [])),
    cs.Nodup ∧ a = Term.imp (Term.box (Term.atConsts cs P)) (Term.ofPure (Term.forallBlock _ P))

/-- The dual of Converse Witnessed Possibility: `(∀x̄. P) → □P[c̄/x̄]`. -/
def converseWitnessedPossibilityDual : AxiomSet Sig := fun a => a.closedTypes = true ∧
  ∃ (cs : List Sig.Const) (P : Formula Signature.pure (Ctx.block (cs.map Sig.typeOf) [])),
    cs.Nodup ∧ a = Term.imp (Term.ofPure (Term.forallBlock _ P)) (Term.box (Term.atConsts cs P))

/-- The dual of Possibly Witnessed Possibility: `□P[c̄/x̄] → □∀x̄. P`. -/
def possiblyWitnessedPossibilityDual : AxiomSet Sig := fun a => a.closedTypes = true ∧
  ∃ (cs : List Sig.Const) (P : Formula Signature.pure (Ctx.block (cs.map Sig.typeOf) [])),
    cs.Nodup ∧
      a = Term.imp (Term.box (Term.atConsts cs P)) (Term.box (Term.ofPure (Term.forallBlock _ P)))

/-- The dual of Logical Necessity: `◇P[c̄/x̄] ↔ ∃x̄. P`. -/
def logicalNecessityDual : AxiomSet Sig := fun a => a.closedTypes = true ∧
  ∃ (cs : List Sig.Const) (P : Formula Signature.pure (Ctx.block (cs.map Sig.typeOf) [])),
    cs.Nodup ∧ a = Term.iff (Term.dia (Term.atConsts cs P)) (Term.ofPure (Term.existsBlock _ P))

/-- The dual of Modal Freedom: `□(P[c̄/x̄] ∨ Q[d̄/ȳ]) → □P[c̄/x̄] ∨ □Q[d̄/ȳ]`. -/
def modalFreedomDual : AxiomSet Sig := fun a => a.closedTypes = true ∧
  ∃ (cs ds : List Sig.Const) (P : Formula Signature.pure (Ctx.block (cs.map Sig.typeOf) []))
    (Q : Formula Signature.pure (Ctx.block (ds.map Sig.typeOf) [])),
    (cs ++ ds).Nodup ∧
      a = Term.imp (Term.box (Term.disj (Term.atConsts cs P) (Term.atConsts ds Q)))
        (Term.disj (Term.box (Term.atConsts cs P)) (Term.box (Term.atConsts ds Q)))

end AxiomSet.R3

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

end Meta

end Classicism
