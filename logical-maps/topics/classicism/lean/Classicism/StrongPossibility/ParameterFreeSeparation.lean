import Classicism.StrongPossibility.ParameterFreeRecorders
import Classicism.Completeness.CanonicalTransfer
import Classicism.Coalesced.Complete
import Classicism.Syntax.Russell

/-! The separation property (S) of the parameter-free term:
if `⊢ QG = QR_Q` then `⊢ G(QR_Q)`, in the canonical form used by the Strong Possibility
argument: if `QG = QR_Q` holds at every canonical point, then `□G(QR_Q)` does.

The proof is the write-up's. Given a model `O₀` refuting `G(QR_Q)` at its base, put one new
world beneath it (`beneath`, a two-layer model with one upper object); it is a no-return
world. Let `q` be the value of `QR_Q` there and form `O⟨q⟩` (`recorded`). The Reading
Lemma, applied to `G` and to `R_Q`, shows that `QG` holds and `QR_Q` fails at its root. -/

namespace Classicism.Meta.StrongPossibility.ParamFree

open CategoryTheory Intensional Term Layers

noncomputable section

variable {Sig : Signature}

/-- `R_Q`. -/
abbrev rho : Term Sig [] (.rel Tst) := Diagonal.russell (s := RTy.t) op
/-- The diagonal `QR_Q`. -/
abbrev diag : Sentence Sig := .app op rho

/-- (RM) holds at every arrow of every model. -/
theorem self {C : Type} [SmallCategory C] (A : Premodel Sig C) (M : A.IsModel) {W : C}
    (h : A.W₀ ⟶ W) : A.Holds h (.app rho diag) .nil :=
  A.sound M (Ax := AxiomSet.empty) h (fun _ H => H.elim) (Δ := [])
    (Diagonal.russell_self (s := RTy.t) op) .nil (by intro p hp; cases hp)

/-! ### One new world beneath a model -/

/-- The category with one object. -/
inductive Pt
  | pt

instance : Preorder Pt where
  le _ _ := True
  le_refl _ := trivial
  le_trans _ _ _ _ _ := trivial

variable {C : Type} [SmallCategory C] (O₀ : Premodel Sig C)

def piBeneath : Pt ⥤ C := (Functor.const Pt).obj O₀.W₀

/-- `O₀` with one new world put beneath it. -/
abbrev beneath : Premodel Sig (Site (piBeneath O₀)) :=
  layer (piBeneath O₀) O₀ Pt.pt (𝟙 O₀.W₀)

variable (M₀ : O₀.IsModel)
include M₀

theorem beneath_isModel : (beneath O₀).IsModel :=
  isModel_layer (piBeneath O₀) O₀ Pt.pt (𝟙 O₀.W₀) M₀

theorem beneath_vars (vars : O₀.HoldsAx AxiomSet.varExistence) :
    (beneath O₀).HoldsAx AxiomSet.varExistence :=
  Layers.holdsAx_varExistence (piBeneath O₀) O₀ (atom (piBeneath O₀) O₀ .e) Pt.pt (𝟙 O₀.W₀)
    (fun v => O₀.nonempty_e ((piBeneath O₀).obj v)) id (fun _ => rfl) M₀ vars

/-- The world put beneath is a no-return world. -/
theorem beneath_snr : SNR (beneath O₀) (beneath O₀).W₀ :=
  snr_upper M₀ (u := Pt.pt) (base := 𝟙 O₀.W₀) (v := Pt.pt) (𝟙 O₀.W₀)
    (fun _ _ => Subsingleton.elim _ _) (fun x _ _ => by cases x; rfl)

omit M₀ in
/-- The old base keeps its truths. -/
theorem beneath_old (φ : Sentence Sig) :
    (beneath O₀).Holds (Site.cross (piBeneath O₀) (u := Pt.pt) (𝟙 O₀.W₀)) φ .nil ↔
      O₀.HoldsSentence φ := by
  have := holds_lower (piBeneath O₀) O₀ Pt.pt (𝟙 O₀.W₀) (𝟙 O₀.W₀) φ
  erw [Category.comp_id] at this
  exact this

end

/-! ### Separation -/

open Completeness Coalesced

/-- A countermodel to `G(QR_Q)` yields a countermodel to `QG = QR_Q`. -/
theorem predecessors {C : Type} [SmallCategory C] (O₀ : Premodel Sig C) (M₀ : O₀.IsModel)
    (vars : O₀.HoldsAx AxiomSet.varExistence) (G : Term Sig [] (.rel Tst))
    (fail : ¬ O₀.HoldsSentence (.app G diag)) :
    ∃ (D : Type) (_ : SmallCategory D) (B : Premodel Sig D),
      B.IsModel ∧ B.HoldsAx AxiomSet.varExistence ∧ ¬ B.HoldsSentence (eq' (.app op G) diag) := by
  let O := beneath O₀
  have MO : O.IsModel := beneath_isModel O₀ M₀
  have varsO := beneath_vars O₀ M₀ vars
  have hw : SNR O O.W₀ := beneath_snr O₀ M₀
  obtain ⟨q, hq'⟩ := MO (𝟙 O.W₀) (diag (Sig := Sig)) .nil
  have hd : O.sem (𝟙 _) diag .nil = pr O q := hq'.symm
  have hq : ∀ (z : Site (piBeneath O₀)) (l : O.W₀ ⟶ z), At O (pr O q) l → SNR O z := by
    intro z l hl
    rw [← hd, at_sem O (𝟙 _) .nil, Category.id_comp] at hl
    exact ((holds_app_op O MO l rho).1 hl).1
  let R := recorded O q
  have MR : R.IsModel := isModel_layer (proj O q) O Up.root (𝟙 O.W₀) MO
  have varsR : R.HoldsAx AxiomSet.varExistence :=
    Layers.holdsAx_varExistence (proj O q) O (atom (proj O q) O .e) Up.root (𝟙 O.W₀)
      (fun v => O.nonempty_e ((proj O q).obj v)) id (fun _ => rfl) MO varsO
  refine ⟨_, inferInstance, R, MR, varsR, fun same => ?_⟩
  have hG : R.HoldsSentence (.app op G) :=
    (reading MO hw hq G diag hd).2 ⟨_, Site.cross (piBeneath O₀) (u := Pt.pt) (𝟙 O₀.W₀),
      fun h => fail ((beneath_old O₀ _).1 h)⟩
  have hD : ¬ R.HoldsSentence diag := fun h => by
    obtain ⟨z, l, bad⟩ := (reading MO hw hq rho diag hd).1 h
    exact bad (self O MO l)
  have e := (R.holds_eq MR (𝟙 _) .nil _ _).1 same
  unfold Premodel.HoldsSentence Premodel.Holds at hG hD
  rw [e] at hG
  exact hD hG

/-- The necessitated separation property on the canonical family: if `QG = QR_Q` holds
at every canonical point, so does `□G(QR_Q)`. -/
theorem canonical_separation [Countable Sig.Const] (G : Term Sig [] (.rel Tst))
    (pos : ∀ w, (canonicalFamily Sig w).HoldsSentence (eq' (.app op G) diag)) :
    ∀ w, (canonicalFamily Sig w).HoldsSentence (box (.app G diag)) :=
  Canonical.box_of_countermodels _ _
    (fun O M vars fail => predecessors O M vars G fail) pos

end Classicism.Meta.StrongPossibility.ParamFree
