import Classicism.Paper
import Classicism.Principles
import Classicism.Results.Records.Coarse
import Classicism.Results.Records.Necessity

/-!
# Proofs of map records: McKinsey, .2 and .3

Records about the principles of `Principles/AdvancedModal.lean` (9–11 December 2026), with
those connecting them to Grz, Irrecoverability, B, 5 and the Fregean Axiom. The prose
proofs are the records'; the conventions are in `Results/Records.lean`.

Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 12 December 2026.
-/

namespace Classicism.Proofs
open Classicism.P

/-! ### T and K -/

/-- `necessary-mckinsey-implies-mckinsey`: `T`. -/
theorem necessary_mckinsey_implies_mckinsey : NecMcKinsey → McKinsey := box_elim
/-- `necessary-modal-dot-two-implies-modal-dot-two`: `T`. -/
theorem necessary_modal_dot_two_implies_modal_dot_two : NecDotTwo → DotTwo := box_elim
/-- `necessary-modal-dot-three-implies-modal-dot-three`: `T`. -/
theorem necessary_modal_dot_three_implies_modal_dot_three : NecDotThree → DotThree := box_elim

/-! ### Between the principles -/

/-- `modal-dot-three-implies-modal-dot-two`: .3 at `□p`, `□¬p`, with `4`, refutes
`◇□p ∧ ◇□¬p`. -/
theorem modal_dot_three_implies_modal_dot_two : DotThree → DotTwo := fun d =>
  DotTwo.of_convergence fun p h =>
    (d (□ p) (□ (¬ p))).elim
      (fun b => not_dia_of_box_not _ (modal_K _ _
        (nec% (fun (f : □ □ p → □ (¬ p)) (x : □ p) =>
          box_elim (f (modal_four p x)) (box_elim x))) b) h.1)
      (fun b => not_dia_of_box_not _ (modal_K _ _
        (nec% (fun (f : □ □ (¬ p) → □ p) (x : □ (¬ p)) =>
          box_elim x (box_elim (f (modal_four (¬ p) x))))) b) h.2)

/-- `modal-five-implies-modal-dot-three`: in the no-branching form, `◇□q` gives `□q` by 5,
against `◇¬q`. -/
theorem modal_five_implies_modal_dot_three : ModalFive → DotThree := fun f =>
  DotThree.of_no_branching fun p q h =>
    have hq : □ q := ModalFive.to_dual f q
      (dia_mono _ _ (nec% (fun (a : □ q ∧ ¬ p) => a.1)) h.2)
    have hn : ◇ (¬ q) := dia_mono _ _ (nec% (fun (a : □ p ∧ ¬ q) => a.2)) h.1
    (dia_not_eq q ▸ hn) hq

/-- Where `q ∧ □(¬q → □¬q)`, `q` is possibly settled: `◇(□q ∨ □¬q)`. -/
theorem grz_settled_step (q : Prop) : (q ∧ □ (¬ q → □ (¬ q))) → ◇ (□ q ∨ □ (¬ q)) := fun a =>
  (em (□ q)).elim (fun b => dia_intro _ (Or.inl b)) fun nb =>
    dia_mono _ _ (modal_K _ _
      (nec% (fun (f : ¬ q → □ (¬ q)) (n : ¬ q) => (Or.inr (f n) : □ q ∨ □ (¬ q)))) a.2)
      (dia_not_of_not_box _ nb)

/-- `□¬¬p ∨ □¬p` gives `□p ∨ □¬p`. -/
theorem settled_of_settled_not (p : Prop) : (□ (¬ p) ∨ □ (¬ ¬ p)) → □ p ∨ □ (¬ p) := fun h =>
  h.elim Or.inr fun b => Or.inl (by rw [not_not_eq] at b; exact b)

/-- `grz-implies-mckinsey`: the settled form, from Grz at whichever of `p`, `¬p` is true. -/
theorem grz_implies_mckinsey : Grz → McKinsey := fun g =>
  McKinsey.of_settled fun p => (em p).elim
    (fun hp => dia_dia _ (dia_mono _ _ (nec% (grz_settled_step p)) (g p hp)))
    (fun hn => dia_mono _ _ (nec% (settled_of_settled_not p))
      (dia_dia _ (dia_mono _ _ (nec% (grz_settled_step (¬ p))) (g (¬ p) hn))))

/-- `necessary-grz-implies-necessary-mckinsey`: the unboxed record, necessitated. -/
theorem necessary_grz_implies_necessary_mckinsey : NecGrz → NecMcKinsey :=
  modal_K _ _ (nec% grz_implies_mckinsey)

/-- `necessary-modal-dot-three-implies-necessary-modal-dot-two`: the unboxed record,
necessitated. -/
theorem necessary_modal_dot_three_implies_necessary_modal_dot_two : NecDotThree → NecDotTwo :=
  modal_K _ _ (nec% modal_dot_three_implies_modal_dot_two)

/-- `mckinsey-and-five-imply-fregean-axiom`: every truth `r` is necessary, since McKinsey
gives `◇□r ∨ ◇□¬r`, 5 turns each into `□r` or `□¬r`, and the second is false; then
necessarily equivalent propositions are identical. -/
theorem mckinsey_and_five_imply_fregean_axiom : McKinsey → ModalFive → FregeanAxiom :=
  fun m f p q h =>
  have hr : □ (p ↔ q) := (dia_or _ _ (McKinsey.to_settled m (p ↔ q))).elim
    (fun d => ModalFive.to_dual f _ d)
    (fun d => (box_elim (ModalFive.to_dual f _ d) h).elim)
  modalized_fregean p q hr

/-- `modal-b-implies-irrecoverability`: the actual world witnesses it, as B gives `□◇q`
for every truth `q`, and `4` carries it on. -/
theorem modal_b_implies_irrecoverability : ModalB → Irrecoverability := fun b p hp =>
  dia_intro _ ⟨hp, fun q hq => modal_K _ _
    (nec% (fun (x : □ ◇ q) (_ : ¬ p) => modal_K _ _ (nec% (fun (d : ◇ q) (_ : p) => d)) x))
    (modal_four _ (b q hq))⟩

/-- `necessary-modal-b-implies-necessary-irrecoverability`: the unboxed record,
necessitated. -/
theorem necessary_modal_b_implies_necessary_irrecoverability :
    NecModalB → NecIrrecoverability :=
  modal_K _ _ (nec% modal_b_implies_irrecoverability)

/-- `fregean-axiom-implies-grz`: a truth `p` is `⊤`, so necessary, and the actual world
witnesses Grz at it. -/
theorem fregean_axiom_implies_grz : FregeanAxiom → Grz := fun fa p hp =>
  have hb : □ p := fa p True ⟨fun _ => trivial, fun _ => hp⟩
  dia_intro _ ⟨hp, modal_K _ _ (nec% (fun (x : p) (n : ¬ p) => (n x).elim)) hb⟩

/-! ### With BF (type `t`): necessity *de re*, then BF -/

/-- `.2` necessary *de re*: `□(◇□p → □◇p)`. A world with `◇□p ∧ ¬□◇p` would give
`◇□p ∧ ◇□¬p` here, by `4`. -/
theorem dot_two_box_instance (d : DotTwo) (p : Prop) : □ (◇ □ p → □ ◇ p) :=
  (em (□ (◇ □ p → □ ◇ p))).elim (fun b => b) fun nb =>
    have h := dia_not_of_not_box _ nb
    have h₁ : ◇ ◇ □ p := dia_mono _ _ (nec% (fun (n : ¬ (◇ □ p → □ ◇ p)) =>
      (em (◇ □ p)).elim (fun x => x) (fun x => (n fun y => (x y).elim).elim))) h
    have h₂ : ◇ ◇ □ (¬ p) := dia_mono _ _ (nec% (fun (n : ¬ (◇ □ p → □ ◇ p)) =>
      dia_box_not_of_not_box_dia p (fun b => n fun _ => b))) h
    (DotTwo.to_convergence d p ⟨dia_dia _ h₁, dia_dia _ h₂⟩).elim

/-- `barcan-t-and-modal-dot-two-imply-necessary-modal-dot-two`. -/
theorem barcan_t_and_modal_dot_two_imply_necessary_modal_dot_two :
    BarcanT → DotTwo → NecDotTwo := fun bf d =>
  bf (fun p => ◇ □ p → □ ◇ p) (fun p => dot_two_box_instance d p)

/-- `.3` necessary *de re*: each disjunct is boxed, so necessary if true, by `4`. -/
theorem dot_three_box_instance (d : DotThree) (p q : Prop) :
    □ (□ (□ p → q) ∨ □ (□ q → p)) :=
  (d p q).elim
    (fun b => modal_K _ _ (nec% (fun (x : □ (□ p → q)) =>
      (Or.inl x : □ (□ p → q) ∨ □ (□ q → p)))) (modal_four _ b))
    (fun b => modal_K _ _ (nec% (fun (x : □ (□ q → p)) =>
      (Or.inr x : □ (□ p → q) ∨ □ (□ q → p)))) (modal_four _ b))

/-- `barcan-t-and-modal-dot-three-imply-necessary-modal-dot-three`: BF twice. -/
theorem barcan_t_and_modal_dot_three_imply_necessary_modal_dot_three :
    BarcanT → DotThree → NecDotThree := fun bf d =>
  bf (fun p => ∀ q : Prop, □ (□ p → q) ∨ □ (□ q → p))
    (fun p => bf (fun q => □ (□ p → q) ∨ □ (□ q → p)) (fun q => dot_three_box_instance d p q))

/-- Given .2, McKinsey necessary *de re*: `□(□◇p → ◇□p)`. -/
theorem mckinsey_box_instance (m : McKinsey) (d : DotTwo) (p : Prop) : □ (□ ◇ p → ◇ □ p) :=
  (dia_or _ _ (McKinsey.to_settled m p)).elim
    (fun h => modal_K _ _ (nec% (fun (x : ◇ □ p) (_ : □ ◇ p) => x))
      (d (□ p) (dia_mono _ _ (nec% (modal_four p)) h)))
    (fun h => modal_K _ _ (nec% (fun (x : ◇ □ (¬ p)) (y : □ ◇ p) =>
        (not_box_dia_of_dia_box_not p x y).elim))
      (d (□ (¬ p)) (dia_mono _ _ (nec% (modal_four (¬ p))) h)))

/-- `barcan-t-mckinsey-and-modal-dot-two-imply-necessary-mckinsey`. -/
theorem barcan_t_mckinsey_and_modal_dot_two_imply_necessary_mckinsey :
    BarcanT → McKinsey → DotTwo → NecMcKinsey := fun bf m d =>
  bf (fun p => □ ◇ p → ◇ □ p) (fun p => mckinsey_box_instance m d p)

end Classicism.Proofs
