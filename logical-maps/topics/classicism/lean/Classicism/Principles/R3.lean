import Classicism.Principles.Lattice

/-!
# The greatest-lower-bound form of Countable Boolean Completeness

`countable-boolean-completeness-r#glb` and its boxed form: every property countable relative to
`σ` has a greatest lower bound. Equivalent to the official (least-upper-bound) form, as for
Boolean Completeness: negation exchanges least upper bounds of `X` and greatest lower bounds of
`X^¬ := λz. X(¬_τ z)` (`glb_neg_iff_lub`), and `X^¬` is countable relative to `σ` iff `X` is,
negation being a bijection between their instances (`ctbl_neg`).

Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 12 December 2026 (branch
`cloud/r3-sigma-interpretations`).
-/

namespace Classicism.P

/-- `countable-boolean-completeness-r`, form `glb`, at `σ`, `τ`. -/
def CountableBooleanCompletenessGLB (σ τ : Type) [Ty σ] [Rel τ] : Prop :=
  ∀ X : τ → Prop, Ctbl σ X → ∃ y : τ, GLB y X

/-- `necessary-countable-boolean-completeness-r`, form `glb`: the GLB form, boxed. -/
def NecCountableBooleanCompletenessGLB (σ τ : Type) [Ty σ] [Rel τ] : Prop :=
  □ (CountableBooleanCompletenessGLB σ τ)

section
variable {σ τ : Type} [Ty σ] [Rel τ] [Order τ] [Pointwise τ]

/-- If `X` is countable relative to `σ`, so is `λw. X(¬w)`: count `w` as `X` counts `¬w`. -/
theorem ctbl_neg (X : τ → Prop) (h : Ctbl σ X) : Ctbl σ (λ w ↦ X (Rel.neg w)) := by
  obtain ⟨R, hR⟩ := h
  refine ⟨λ w n ↦ R (Rel.neg w) n, fun y z hyz => (hR (Rel.neg y) (Rel.neg z) hyz).trans ⟨fun e => ?_, fun e => by rw [e]⟩⟩
  have e' := congrArg (fun w : τ => Rel.neg w) e
  rwa [neg_neg_rel, neg_neg_rel] at e'

/-- `countable-boolean-completeness-r` to its GLB form: the greatest lower bound of `X` is the
negation of the least upper bound of `λw. X(¬w)`. -/
theorem CountableBooleanCompleteness.to_glb :
    CountableBooleanCompleteness σ τ → CountableBooleanCompletenessGLB σ τ := by
  intro cbc X hX
  obtain ⟨y, hy⟩ := cbc (λ w ↦ X (Rel.neg w)) (ctbl_neg X hX)
  have hg := (glb_neg_iff_lub (λ w ↦ X (Rel.neg w)) y).2 hy
  refine ⟨Rel.neg y, fun z => ?_⟩
  have e : LB z (λ w ↦ X (Rel.neg (Rel.neg w))) ↔ LB z X :=
    ⟨fun h w hw => h w (show X (Rel.neg (Rel.neg w)) by rw [neg_neg_rel]; exact hw),
     fun h w hw => h w (show X w by rw [← neg_neg_rel w]; exact hw)⟩
  exact e.symm.trans (hg z)

/-- `countable-boolean-completeness-r` from its GLB form: the least upper bound of `X` is the
negation of the greatest lower bound of `λw. X(¬w)`. -/
theorem CountableBooleanCompleteness.of_glb :
    CountableBooleanCompletenessGLB σ τ → CountableBooleanCompleteness σ τ := by
  intro cbc X hX
  obtain ⟨z, hz⟩ := cbc (λ w ↦ X (Rel.neg w)) (ctbl_neg X hX)
  refine ⟨Rel.neg z, (glb_neg_iff_lub X (Rel.neg z)).1 ?_⟩
  rw [neg_neg_rel]
  exact hz

/-- `necessary-countable-boolean-completeness-r` to its GLB form. -/
theorem NecCountableBooleanCompleteness.to_glb :
    NecCountableBooleanCompleteness σ τ → NecCountableBooleanCompletenessGLB σ τ :=
  modal_K _ _ (nec% (CountableBooleanCompleteness.to_glb (σ := σ) (τ := τ)))

/-- `necessary-countable-boolean-completeness-r` from its GLB form. -/
theorem NecCountableBooleanCompleteness.of_glb :
    NecCountableBooleanCompletenessGLB σ τ → NecCountableBooleanCompleteness σ τ :=
  modal_K _ _ (nec% (CountableBooleanCompleteness.of_glb (σ := σ) (τ := τ)))

end

end Classicism.P
