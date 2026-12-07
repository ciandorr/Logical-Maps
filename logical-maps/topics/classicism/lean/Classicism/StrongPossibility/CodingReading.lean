import Classicism.StrongPossibility.CodingTerm
import Classicism.StrongPossibility.ParameterFreeReading

/-! The native semantics of the coding term in an arbitrary intensional action model. Each
formula of `CodingTerm.lean` is read as a condition on the intensions of its arguments at the
current object; a proposition at `W` is a set of arrows out of `W` (`At X k`: `X` is true at
the arrow `k`), and the quantifiers range over the inner propositions at `W`. The readings of
`AW` and `NoReturn` (`SAW`, `SNR`) are those of `ParameterFreeReading.lean`. -/

namespace Classicism.Meta.StrongPossibility.Coding

open CategoryTheory Intensional Term
open Classicism.Meta.StrongPossibility.ParamFree (P Tst Fam aw noReturn Prp At pr mp at_mp pr_map
  SAW SNR at_sem at_conj at_disj at_neg at_imp holds_box' holds_dia' at_box at_dia sem_v0 sem_v1
  holds_aw at_aw holds_noReturn at_noReturn)

variable {Sig : Signature} {C : Type} [SmallCategory C] (A : Premodel Sig C)

/-! ### The semantic conditions -/

section Conditions
variable {W : C}

/-- `Anchor(a)`. -/
def SAnchor (a : Prp A W) : Prop :=
  ¬ At A a (𝟙 W) ∧ ¬ SAW A aᶜ ∧
    ∀ r : A.Dom W P, At A (pr A r) (𝟙 W) →
      ∀ (V : C) (k : W ⟶ V), ¬ At A a k → ∃ (U : C) (l : V ⟶ U), At A (pr A r) (k ≫ l)

/-- `Seen(a)`. -/
def SSeen (a : Prp A W) : Prop :=
  ∀ y : A.Dom W P,
    (∀ (V : C) (k : W ⟶ V), SAnchor A (mp A k a) →
      ∀ (U : C) (l : V ⟶ U), At A a (k ≫ l) → At A (pr A y) (k ≫ l)) →
    ∀ (V : C) (k : W ⟶ V), At A a k → At A (pr A y) k

/-- `Old(a)`. -/
def SOld (a : Prp A W) : Prop :=
  SSeen A a ∧
    ∀ a' : A.Dom W P, SSeen A (pr A a') → ∀ (V : C) (k : W ⟶ V), At A (pr A a') k → At A a k

/-- `Recorder(a) = AW(¬a)`. -/
def SRecorder (a : Prp A W) : Prop := SAW A aᶜ

/-- `WhenNext(a,X)`. -/
def SWhenNext (a X : Prp A W) : Prop :=
  ∀ y : A.Dom W P, (∃ (V : C) (k : W ⟶ V), At A a k ∧ At A (pr A y) k) →
    ∃ (V : C) (k : W ⟶ V), (At A a k ∧ At A X k) ∧ ∃ (U : C) (l : V ⟶ U), At A (pr A y) (k ≫ l)

/-- `Fits(X,a)`. -/
def SFits (X a : Prp A W) : Prop :=
  (∀ (V : C) (k : W ⟶ V), SRecorder A (mp A k a) → SWhenNext A (mp A k a) (mp A k X)) ∧
  ∀ p' : A.Dom W P,
    (∀ (V : C) (k : W ⟶ V), SRecorder A (mp A k a) → SWhenNext A (mp A k a) (mp A k (pr A p'))) →
    ∀ (V : C) (k : W ⟶ V), At A a k ∧ At A X k → At A (pr A p') k

/-- `C(X,a)`. -/
def SCode (X a : Prp A W) : Prop := SNR A W ∧ SOld A a ∧ SFits A X a

/-- The value of `QF` at `W`, for a tester intension `F`. -/
def SBody (F : Intension A.inner Tst W) : Prop :=
  ∃ p q : A.Dom W P, SCode A (pr A p) (pr A q) ∧
    ∃ (V : C) (k : W ⟶ V), At A (pr A q) k ∧
      (⟨V, ((A.inner P).map k p, PUnit.unit), k⟩ : Tuple A.inner Tst W) ∉ F

end Conditions

/-! ### The formulas of `C` -/

variable (M : A.IsModel)
variable {Γ : Ctx} {W : C} (h : A.W₀ ⟶ W) (g : IEnv (A.Dom W) Γ)

include M

theorem holds_anchor (q : Formula Sig Γ) :
    A.Holds h (anchor q) g ↔ SAnchor A (A.sem h q g) := by
  unfold anchor SAnchor
  rw [A.holds_conj M, A.holds_neg M, A.holds_conj M, A.holds_neg M, holds_aw A M, A.sem_neg M,
    A.holds_forall M]
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl
  apply forall_congr'; intro r
  rw [A.holds_imp M, holds_box' A M]
  apply imp_congr Iff.rfl
  apply forall_congr'; intro V; apply forall_congr'; intro k
  rw [at_imp A M, at_neg A M, at_dia A M, A.sem_weaken, sem_v0]

theorem at_anchor (q : Formula Sig Γ) {V : C} (k : W ⟶ V) :
    At A (A.sem h (anchor q) g) k ↔ SAnchor A (mp A k (A.sem h q g)) := by
  rw [at_sem A h g, holds_anchor A M, A.sem_push]; rfl

theorem holds_seen (q : Formula Sig Γ) :
    A.Holds h (seen q) g ↔ SSeen A (A.sem h q g) := by
  unfold seen SSeen
  rw [A.holds_forall M]
  apply forall_congr'; intro y
  rw [A.holds_imp M, holds_box' A M, holds_box' A M]
  apply imp_congr
  · apply forall_congr'; intro V; apply forall_congr'; intro k
    rw [at_imp A M, at_anchor A M, at_box A M, A.sem_weaken]
    apply imp_congr Iff.rfl
    apply forall_congr'; intro U; apply forall_congr'; intro l
    rw [at_imp A M, A.sem_weaken, sem_v0]
  · apply forall_congr'; intro V; apply forall_congr'; intro k
    rw [at_imp A M, A.sem_weaken, sem_v0]

theorem holds_old (q : Formula Sig Γ) :
    A.Holds h (old q) g ↔ SOld A (A.sem h q g) := by
  unfold old SOld
  rw [A.holds_conj M, holds_seen A M, A.holds_forall M]
  apply and_congr Iff.rfl
  apply forall_congr'; intro a'
  rw [A.holds_imp M, holds_seen A M, sem_v0, holds_box' A M]
  apply imp_congr Iff.rfl
  apply forall_congr'; intro V; apply forall_congr'; intro k
  rw [at_imp A M, A.sem_weaken, sem_v0]

theorem holds_recorder (q : Formula Sig Γ) :
    A.Holds h (recorder q) g ↔ SRecorder A (A.sem h q g) := by
  unfold recorder SRecorder
  rw [holds_aw A M, A.sem_neg M]

theorem at_recorder (q : Formula Sig Γ) {V : C} (k : W ⟶ V) :
    At A (A.sem h (recorder q) g) k ↔ SRecorder A (mp A k (A.sem h q g)) := by
  rw [at_sem A h g, holds_recorder A M, A.sem_push]; rfl

theorem holds_whenNext (q p : Formula Sig Γ) :
    A.Holds h (whenNext q p) g ↔ SWhenNext A (A.sem h q g) (A.sem h p g) := by
  unfold whenNext SWhenNext
  rw [A.holds_forall M]
  apply forall_congr'; intro y
  rw [A.holds_imp M, holds_dia' A M, holds_dia' A M]
  apply imp_congr
  · apply exists_congr; intro V; apply exists_congr; intro k
    rw [at_conj A M, A.sem_weaken, sem_v0]
  · apply exists_congr; intro V; apply exists_congr; intro k
    rw [at_conj A M, at_conj A M, at_dia A M, A.sem_weaken, A.sem_weaken, sem_v0]

theorem at_whenNext (q p : Formula Sig Γ) {V : C} (k : W ⟶ V) :
    At A (A.sem h (whenNext q p) g) k ↔
      SWhenNext A (mp A k (A.sem h q g)) (mp A k (A.sem h p g)) := by
  rw [at_sem A h g, holds_whenNext A M, A.sem_push, A.sem_push]; rfl

theorem holds_fits (p q : Formula Sig Γ) :
    A.Holds h (fits p q) g ↔ SFits A (A.sem h p g) (A.sem h q g) := by
  unfold fits SFits
  rw [A.holds_conj M, holds_box' A M, A.holds_forall M]
  apply and_congr
  · apply forall_congr'; intro V; apply forall_congr'; intro k
    rw [at_imp A M, at_recorder A M, at_whenNext A M]
  apply forall_congr'; intro p'
  rw [A.holds_imp M, holds_box' A M, holds_box' A M]
  apply imp_congr
  · apply forall_congr'; intro V; apply forall_congr'; intro k
    rw [at_imp A M, at_recorder A M, at_whenNext A M, A.sem_weaken, sem_v0]
  · apply forall_congr'; intro V; apply forall_congr'; intro k
    rw [at_imp A M, at_conj A M, A.sem_weaken, A.sem_weaken, sem_v0]

theorem holds_code (p q : Formula Sig Γ) :
    A.Holds h (code p q) g ↔ SCode A (A.sem h p g) (A.sem h q g) := by
  unfold code SCode
  rw [A.holds_conj M, holds_noReturn A M, A.holds_conj M, holds_old A M, holds_fits A M]

theorem holds_someCode :
    A.Holds h (someCode : Formula Sig Γ) g ↔ ∃ p q : A.Dom W P, SCode A (pr A p) (pr A q) := by
  unfold someCode
  rw [A.holds_exists M]
  apply exists_congr; intro p
  rw [A.holds_exists M]
  apply exists_congr; intro q
  rw [holds_code A M, sem_v0, sem_v1]

theorem holds_body (F : Term Sig Γ Tst) :
    A.Holds h (body F) g ↔ SBody A (A.sem h F g) := by
  unfold body SBody
  rw [A.holds_exists M]
  apply exists_congr; intro p
  rw [A.holds_exists M]
  apply exists_congr; intro q
  rw [A.holds_conj M, holds_code A M, sem_v0, sem_v1, holds_dia' A M]
  apply and_congr Iff.rfl
  apply exists_congr; intro V; apply exists_congr; intro k
  rw [at_conj A M, at_neg A M, sem_v0, at_sem A h _ _ k,
    A.holds_app _ _ _ _ (a' := (A.inner P).map k p) (by
      rw [A.sem_push]; exact A.incl_map RTy.t k p)]
  rw [A.sem_push, A.sem_weaken, A.sem_weaken]
  simp only [Outer.map_rel, Intension.mem_map, Category.comp_id]

/-- The value of `Q` applied to an inner tester, read at an arrow. -/
theorem at_op (h : A.W₀ ⟶ W) (F : A.Dom W (.rel Tst)) {V : C} (k : W ⟶ V) :
    At A ((A.sem h op .nil).app A.inner F) k ↔
      SBody A (Intension.map A.inner k (A.incl Tst W F)) := by
  change (⟨V, ((A.inner (.rel Tst)).map k F, PUnit.unit), k⟩ : Tuple A.inner Fam W) ∈
    A.sem h op .nil ↔ _
  unfold op
  rw [A.mem_sem_lam]
  change A.Holds (h ≫ k) (body v0) (.cons ((A.inner (.rel Tst)).map k F) (A.push k .nil)) ↔ _
  rw [holds_body A M]
  change SBody A (A.incl Tst V ((A.inner (.rel Tst)).map k F)) ↔ _
  rw [A.incl_map]

/-- `QG` holds iff the reading of the body holds of the value of `G`. -/
theorem holds_app_op (h : A.W₀ ⟶ W) (G : Term Sig [] (.rel Tst)) :
    A.Holds h (.app op G) .nil ↔ SBody A (A.sem h G .nil) := by
  obtain ⟨F, hF⟩ := M h G .nil
  unfold Premodel.Holds
  change At A (A.apply (A.sem h op .nil) (A.sem h G .nil)) (𝟙 W) ↔ _
  rw [A.apply_eq _ hF, at_op A M h F (𝟙 W), Intension.map_id]
  rw [← hF]; rfl

/-- `(Φ)` read at an arrow. -/
theorem holds_phi (h : A.W₀ ⟶ W) (φA φB : Sentence Sig) :
    A.Holds h (phi φA φB) .nil ↔
      ∃ q : A.Dom W P, SCode A (A.sem h φA .nil) (pr A q) ∧
        ∃ (V : C) (k : W ⟶ V), At A (pr A q) k ∧ A.Holds (h ≫ k) φB .nil := by
  unfold phi
  rw [A.holds_exists M]
  apply exists_congr; intro q
  rw [A.holds_conj M, holds_code A M, sem_v0, A.sem_close, holds_dia' A M]
  apply and_congr Iff.rfl
  apply exists_congr; intro V; apply exists_congr; intro k
  rw [at_conj A M, sem_v0, at_sem A h _ _ k, A.holds_close]

/-- `(Ψ)` read at an arrow. -/
theorem holds_psi (h : A.W₀ ⟶ W) (φA : Sentence Sig) :
    A.Holds h (psi φA) .nil ↔
      ∀ p q : A.Dom W P, SCode A (pr A p) (pr A q) →
        ∀ (V : C) (k : W ⟶ V), At A (pr A q) k →
          pr A ((A.inner P).map k p) = A.sem (h ≫ k) φA .nil := by
  unfold psi
  rw [A.holds_forall M]
  apply forall_congr'; intro p
  rw [A.holds_forall M]
  apply forall_congr'; intro q
  rw [A.holds_imp M, holds_code A M, sem_v0, sem_v1, holds_box' A M]
  apply imp_congr Iff.rfl
  apply forall_congr'; intro V; apply forall_congr'; intro k
  rw [at_imp A M, sem_v0, at_sem A h _ _ k, A.holds_eq M, A.sem_close]
  apply imp_congr Iff.rfl
  exact Iff.rfl

end Classicism.Meta.StrongPossibility.Coding
