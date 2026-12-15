import Classicism.StrongPossibility.CodingModel
import Classicism.Completeness.CanonicalTransfer
import Classicism.Coalesced.Complete
import Classicism.Syntax.Russell

/-! The coding property of `C` (`writeups/parameter-free-separation.md`, the Theorem) and the
separation property of `Q := λF. ∃pq. C(p,q) ∧ ◇(q ∧ ¬Fp)` derived from it
(`background/russell-myhill.md`, "Q has the separation property if C has the coding
property").

* `coding_model`: given a model `O` and a closed sentence `A` with `□(A → NoReturn)` true at
  its base, `O⟨A⟩` is a model (with the variable-existence axioms if `O` has them) at whose
  root `(Ψ)` holds, and `(Φ)` holds for every `B` true at the base of `O`.
* `coding_property`: the coding property itself, for countable closed-type signatures: if
  `⊢ □(A → ∃pq. C(p,q))` and `B` is consistent, then `(Φ) ∧ (Ψ)` is consistent.
* `separation_of_coding`: in any model, at any arrow, `(Φ)` for `A := QR_Q`,
  `B := ¬G(QR_Q)` gives `QG`, and `(Ψ)` for `A := QR_Q` gives `¬QR_Q` (with (RM)).
* `predecessors`, `canonical_separation`: the separation property, in the canonical form
  used by the Strong Possibility argument. -/

namespace Classicism.Meta.StrongPossibility.Coding

open CategoryTheory Intensional Term Layers Completeness Coalesced
open Classicism.Meta.StrongPossibility.ParamFree (P Tst Prp At pr mp at_mp pr_map SAW SNR
  at_sem isModel_layer holds_lower)

noncomputable section

variable {Sig : Signature}

/-! ### The coding property -/

section Model

variable {C : Type} [SmallCategory C] (O : Premodel Sig C) (M : O.IsModel)

include M in
/-- `□(A → ∃pq. C(p,q))` at the base makes every `A`-arrow end at a no-return world. -/
theorem noReturn_of_someCode (φA : Sentence Sig)
    (hA : O.HoldsSentence (box (Term.imp φA someCode))) :
    ∀ (z : C) (l : O.W₀ ⟶ z), O.Holds l φA .nil → SNR O z := by
  intro z l hl
  unfold Premodel.HoldsSentence at hA
  rw [O.holds_box M] at hA
  have := hA l
  rw [Category.id_comp, O.holds_imp M, holds_someCode O M] at this
  obtain ⟨p, q, hc⟩ := this hl
  exact hc.1

include M in
/-- The Theorem, at the level of models: `O⟨A⟩` is a model of Classicism at whose root
`(Ψ)` holds and `(Φ)` holds for every `B` true at the base of `O`. -/
theorem coding_model (vars : O.HoldsAx AxiomSet.varExistence) (φA : Sentence Sig)
    (hA : ∀ (z : C) (l : O.W₀ ⟶ z), O.Holds l φA .nil → SNR O z) :
    ∃ (D : Type) (_ : SmallCategory D) (B : Premodel Sig D),
      B.IsModel ∧ B.HoldsAx AxiomSet.varExistence ∧ B.HoldsSentence (psi φA) ∧
        ∀ φB : Sentence Sig, O.HoldsSentence φB → B.HoldsSentence (phi φA φB) := by
  obtain ⟨q, hq'⟩ := M (𝟙 O.W₀) φA .nil
  have hq : ∀ {z : C} (l : O.W₀ ⟶ z), At O (pr O q) l ↔ O.Holds l φA .nil := by
    intro z l
    have e : pr O q = O.sem (𝟙 O.W₀) φA .nil := hq'
    rw [e, at_sem O (𝟙 _) .nil, Category.id_comp]; rfl
  have hA' : ∀ (z : C) (l : O.W₀ ⟶ z), At O (pr O q) l → SNR O z :=
    fun z l h => hA z l ((hq l).1 h)
  refine ⟨_, inferInstance, coded O q, isModel_layer (proj O q) O Up.root (𝟙 O.W₀) M,
    Layers.holdsAx_varExistence (proj O q) O (atom (proj O q) O .e) Up.root (𝟙 O.W₀)
      (fun v => O.nonempty_e ((proj O q).obj v)) id (fun _ => rfl) M vars,
    psi_root M hq hA', fun φB hB => phi_root M hq hA' hB⟩

end Model

/-- **The coding property** of `C` for Classicism, in every countable closed-type
signature: if `⊢ □(A → ∃pq. C(p,q))` and `B` is consistent, so is `(Φ) ∧ (Ψ)`. -/
theorem coding_property [Countable Sig.Const] (hS : Sig.Closed) (φA φB : Sentence Sig)
    (hBc : φB.closedTypes = true) (hA : Meta.C.Theorem (box (Term.imp φA someCode)))
    (hB : AxiomSet.Consistent (AxiomSet.single φB)) :
    AxiomSet.Consistent (AxiomSet.single (conj (phi φA φB) (psi φA))) := by
  obtain ⟨w, hw⟩ := canonicalFamily_complete hS φB hBc hB
  let O := canonicalFamily Sig w
  have M : O.IsModel := canonicalFamily_isModel w
  obtain ⟨D, _, B, MB, -, hpsi, hphi⟩ := coding_model O M
    (Completeness.Canonical.holds_varExistence w) φA
    (noReturn_of_someCode O M φA (O.theorem_holds M hA))
  apply AxiomSet.Consistent.of_model B MB
  apply B.holdsAx_single
  unfold Premodel.HoldsSentence
  rw [B.holds_conj MB]
  exact ⟨hphi φB hw, hpsi⟩

/-! ### Coding gives separation -/

/-- `R_Q`. -/
abbrev rho : Term Sig [] (.rel Tst) := Diagonal.russell (s := RTy.t) op
/-- The diagonal `QR_Q`. -/
abbrev diag : Sentence Sig := .app op rho

section Separation

variable {C : Type} [SmallCategory C] (K : Premodel Sig C) (M : K.IsModel)
include M

/-- (RM) holds at every arrow of every model. -/
theorem self {W : C} (h : K.W₀ ⟶ W) : K.Holds h (.app rho diag) .nil :=
  K.sound M (Ax := AxiomSet.empty) h (fun _ H => H.elim) (Δ := [])
    (Diagonal.russell_self (s := RTy.t) op) .nil (by intro p hp; cases hp)

omit M in
/-- A closed tester applied to a closed proposition, read after an arrow. -/
theorem holds_tester {W V : C} (h : K.W₀ ⟶ W) (k : W ⟶ V) (G : Term Sig [] (.rel Tst))
    (d : Sentence Sig) (p : K.Dom W P) (hp : pr K ((K.inner P).map k p) = K.sem (h ≫ k) d .nil) :
    K.Holds (h ≫ k) (.app G d) .nil ↔
      (⟨V, ((K.inner P).map k p, PUnit.unit), k⟩ : Tuple K.inner Tst W) ∈ K.sem h G .nil := by
  rw [K.holds_app (h ≫ k) .nil G d hp]
  have := K.sem_push h G .nil k
  change _ ∈ K.sem (h ≫ k) G (K.push k .nil) ↔ _
  rw [this]
  simp only [Outer.map_rel, Intension.mem_map, Category.comp_id]

/-- **Q has the separation property if C has the coding property**, the model-theoretic
core: where `(Φ)` holds for `A := QR_Q` and `B := ¬G(QR_Q)`, `QG` holds (existential
generalization on `QR_Q`); where `(Ψ)` holds for `A := QR_Q`, `QR_Q` fails (by (RM) at every
world of the flag). -/
theorem separation_of_coding {W : C} (h : K.W₀ ⟶ W) (G : Term Sig [] (.rel Tst))
    (hphi : K.Holds h (phi diag (neg (.app G diag))) .nil) (hpsi : K.Holds h (psi diag) .nil) :
    K.Holds h (.app op G) .nil ∧ ¬ K.Holds h diag .nil := by
  obtain ⟨pD, hpD'⟩ := M h (diag (Sig := Sig)) .nil
  have hpD : pr K pD = K.sem h diag .nil := hpD'
  constructor
  · rw [holds_phi K M] at hphi
    obtain ⟨q, hc, V, k, hqk, hB⟩ := hphi
    rw [holds_app_op K M]
    refine ⟨pD, q, hpD ▸ hc, V, k, hqk, fun hin => ?_⟩
    rw [K.holds_neg M] at hB
    refine hB ((holds_tester K h k G diag pD ?_).2 hin)
    rw [pr_map, hpD]
    exact (K.sem_push h diag .nil k).symm
  · intro hD
    rw [holds_app_op K M] at hD
    obtain ⟨p, q, hc, V, k, hqk, hout⟩ := hD
    rw [holds_psi K M] at hpsi
    have e := hpsi p q hc V k hqk
    exact hout ((holds_tester K h k rho diag p e).1 (self K M (h ≫ k)))

end Separation

/-- A countermodel to `G(QR_Q)` yields a countermodel to `QG = QR_Q`: take `A := QR_Q`,
`B := ¬G(QR_Q)` in `coding_model`. -/
theorem predecessors {C : Type} [SmallCategory C] (O : Premodel Sig C) (M : O.IsModel)
    (vars : O.HoldsAx AxiomSet.varExistence) (G : Term Sig [] (.rel Tst))
    (fail : ¬ O.HoldsSentence (.app G diag)) :
    ∃ (D : Type) (_ : SmallCategory D) (B : Premodel Sig D),
      B.IsModel ∧ B.HoldsAx AxiomSet.varExistence ∧ ¬ B.HoldsSentence (eq' (.app op G) diag) := by
  have hA : ∀ (z : C) (l : O.W₀ ⟶ z), O.Holds l diag .nil → SNR O z := by
    intro z l hl
    obtain ⟨p, q, hc, -⟩ := (holds_app_op O M l rho).1 hl
    exact hc.1
  obtain ⟨D, _, B, MB, varsB, hpsi, hphi⟩ := coding_model O M vars diag hA
  refine ⟨D, inferInstance, B, MB, varsB, fun same => ?_⟩
  have hB : O.HoldsSentence (neg (.app G diag)) := (O.holdsSentence_neg M _).2 fail
  obtain ⟨hG, hD⟩ := separation_of_coding B MB (𝟙 _) G (hphi _ hB) hpsi
  have e := (B.holds_eq MB (𝟙 _) .nil _ _).1 same
  unfold Premodel.Holds at hG hD
  rw [e] at hG
  exact hD hG

/-- The necessitated separation property on the canonical family: if `QG = QR_Q` holds
at every canonical point, so does `□G(QR_Q)`. -/
theorem canonical_separation [Countable Sig.Const] (G : Term Sig [] (.rel Tst))
    (pos : ∀ w, (canonicalFamily Sig w).HoldsSentence (eq' (.app op G) diag)) :
    ∀ w, (canonicalFamily Sig w).HoldsSentence (box (.app G diag)) :=
  Canonical.box_of_countermodels _ _
    (fun O M vars fail => predecessors O M vars G fail) pos

end
end Classicism.Meta.StrongPossibility.Coding
