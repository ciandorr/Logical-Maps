import Classicism.Paper
import Classicism.Background.Necessity
import Classicism.Principles.Instances
import Classicism.Principles.Schematic

/-!
# McKinsey, .2 and .3

The principles of the map's category `advanced-modal` added on 9 and 11 December 2026
(`mckinsey`, `modal-dot-two`, `modal-dot-three`), with their boxed forms and their
recorded variants. Grz and Irrecoverability, of the same category, are in
`Principles/Coarse.lean`. Each propositional variable is bound by an object-language
quantifier, as for Grz.

The equivalences of the forms use only `K`, `T`, `4` and classical logic.

Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 12 December 2026.
-/

namespace Classicism.P

/-! ## McKinsey -/

/-- `mckinsey`: `∀p. □◇p → ◇□p`. -/
def McKinsey : Prop := ∀ p : Prop, □ ◇ p → ◇ □ p
/-- `mckinsey`, form `settled`: `∀p. ◇(□p ∨ □¬p)`. -/
def McKinseySettled : Prop := ∀ p : Prop, ◇ (□ p ∨ □ (¬ p))
/-- `necessary-mckinsey`: McKinsey boxed. -/
def NecMcKinsey : Prop := □ McKinsey

/-- `¬□◇p` gives `◇□¬p`. -/
theorem dia_box_not_of_not_box_dia (p : Prop) : ¬ □ ◇ p → ◇ □ (¬ p) := fun h => by
  rw [box_not_eq_not_dia]
  exact dia_not_of_not_box _ h

/-- `◇□¬p` gives `¬□◇p`. -/
theorem not_box_dia_of_dia_box_not (p : Prop) : ◇ □ (¬ p) → ¬ □ ◇ p := fun h => by
  rw [box_not_eq_not_dia, dia_not_eq] at h
  exact h

/-- `mckinsey` to its settled form. -/
theorem McKinsey.to_settled : McKinsey → McKinseySettled := fun m p =>
  (em (□ ◇ p)).elim
    (fun h => dia_mono _ _ (nec% (fun (b : □ p) => (Or.inl b : □ p ∨ □ (¬ p)))) (m p h))
    (fun h => dia_mono _ _ (nec% (fun (b : □ (¬ p)) => (Or.inr b : □ p ∨ □ (¬ p))))
      (dia_box_not_of_not_box_dia p h))

/-- `mckinsey` from its settled form. -/
theorem McKinsey.of_settled : McKinseySettled → McKinsey := fun s p h =>
  (dia_or _ _ (s p)).elim (fun d => d)
    (fun d => (not_box_dia_of_dia_box_not p d h).elim)

/-! ## .2 -/

/-- `modal-dot-two`: `∀p. ◇□p → □◇p`. -/
def DotTwo : Prop := ∀ p : Prop, ◇ □ p → □ ◇ p
/-- `modal-dot-two`, form `convergence`: `∀p. ¬(◇□p ∧ ◇□¬p)`. -/
def DotTwoConvergence : Prop := ∀ p : Prop, ¬ (◇ □ p ∧ ◇ □ (¬ p))
/-- `necessary-modal-dot-two`: .2 boxed. -/
def NecDotTwo : Prop := □ DotTwo

/-- `modal-dot-two` to its convergence form. -/
theorem DotTwo.to_convergence : DotTwo → DotTwoConvergence := fun d p h =>
  not_box_dia_of_dia_box_not p h.2 (d p h.1)

/-- `modal-dot-two` from its convergence form. -/
theorem DotTwo.of_convergence : DotTwoConvergence → DotTwo := fun c p h =>
  (em (□ ◇ p)).elim (fun b => b)
    (fun b => (c p ⟨h, dia_box_not_of_not_box_dia p b⟩).elim)

/-! ## .3 -/

/-- `modal-dot-three`: `∀p q. □(□p → q) ∨ □(□q → p)`. -/
def DotThree : Prop := ∀ p q : Prop, □ (□ p → q) ∨ □ (□ q → p)
/-- `modal-dot-three`, form `no-branching`: `∀p q. ¬(◇(□p ∧ ¬q) ∧ ◇(□q ∧ ¬p))`. -/
def DotThreeNoBranching : Prop := ∀ p q : Prop, ¬ (◇ (□ p ∧ ¬ q) ∧ ◇ (□ q ∧ ¬ p))
/-- `necessary-modal-dot-three`: .3 boxed. -/
def NecDotThree : Prop := □ DotThree

/-- `□(□p → q)` excludes `◇(□p ∧ ¬q)`. -/
theorem not_dia_box_and_not_of_box_imp (p q : Prop) : □ (□ p → q) → ¬ ◇ (□ p ∧ ¬ q) :=
  fun h => not_dia_of_box_not _
    (modal_K _ _ (nec% (fun (f : □ p → q) (a : □ p ∧ ¬ q) => a.2 (f a.1))) h)

/-- `¬□(□p → q)` gives `◇(□p ∧ ¬q)`. -/
theorem dia_box_and_not_of_not_box_imp (p q : Prop) : ¬ □ (□ p → q) → ◇ (□ p ∧ ¬ q) :=
  fun h => dia_mono _ _
    (nec% (fun (n : ¬ (□ p → q)) =>
      (⟨(em (□ p)).elim (fun b => b) (fun b => (n fun x => (b x).elim).elim),
        fun hq => n fun _ => hq⟩ : □ p ∧ ¬ q)))
    (dia_not_of_not_box _ h)

/-- `modal-dot-three` to its no-branching form. -/
theorem DotThree.to_no_branching : DotThree → DotThreeNoBranching := fun d p q h =>
  (d p q).elim (fun b => not_dia_box_and_not_of_box_imp p q b h.1)
    (fun b => not_dia_box_and_not_of_box_imp q p b h.2)

/-- `modal-dot-three` from its no-branching form. -/
theorem DotThree.of_no_branching : DotThreeNoBranching → DotThree := fun nb p q =>
  (em (□ (□ p → q))).elim Or.inl fun h₁ =>
    (em (□ (□ q → p))).elim Or.inr fun h₂ =>
      (nb p q ⟨dia_box_and_not_of_not_box_imp p q h₁,
        dia_box_and_not_of_not_box_imp q p h₂⟩).elim

/-! ## Boxed forms of older principles

The dual and least-upper-bound forms of three boxed principles whose unboxed forms are in
`Principles/Instances.lean` and `Principles/Schematic.lean`: each follows from the boxed
official form by `K` and the necessitation of the unboxed equivalence. -/

/-- `necessary-atomicity-t`, form `dual`. -/
def NecAtomicityTDual : Prop := □ AtomicityTDual
/-- `necessary-atomicity-t` to its dual form. -/
theorem NecAtomicityT.to_dual : NecAtomicityT → NecAtomicityTDual :=
  modal_K _ _ (nec% AtomicityT.to_dual)
/-- `necessary-atomicity-t` from its dual form. -/
theorem NecAtomicityT.of_dual : NecAtomicityTDual → NecAtomicityT :=
  modal_K _ _ (nec% AtomicityT.of_dual)

/-- `necessary-boolean-completeness-t`, form `lub`. -/
def NecBooleanCompletenessTLUB : Prop := □ BooleanCompletenessTLUB
/-- `necessary-boolean-completeness-t` to its least-upper-bound form. -/
theorem NecBooleanCompletenessT.to_lub : NecBooleanCompletenessT → NecBooleanCompletenessTLUB :=
  modal_K _ _ (nec% BooleanCompletenessT.to_lub)
/-- `necessary-boolean-completeness-t` from its least-upper-bound form. -/
theorem NecBooleanCompletenessT.of_lub : NecBooleanCompletenessTLUB → NecBooleanCompletenessT :=
  modal_K _ _ (nec% BooleanCompletenessT.of_lub)

/-- `necessary-truths-are-nd-necessary`, form `dual`. -/
def NecTruthsAreNDNecessaryDual : Prop := □ TruthsAreNDNecessaryDual
/-- `necessary-truths-are-nd-necessary` to its dual form. -/
theorem NecTruthsAreNDNecessary.to_dual : NecTruthsAreNDNecessary → NecTruthsAreNDNecessaryDual :=
  modal_K _ _ (nec% TruthsAreNDNecessary.to_dual)
/-- `necessary-truths-are-nd-necessary` from its dual form. -/
theorem NecTruthsAreNDNecessary.of_dual : NecTruthsAreNDNecessaryDual → NecTruthsAreNDNecessary :=
  modal_K _ _ (nec% TruthsAreNDNecessary.of_dual)

end Classicism.P
