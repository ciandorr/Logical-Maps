import Classicism.StrongPossibility.ParameterFreeTerm
import Classicism.Semantics.IntensionalFacts

/-! The native semantics of the parameter-free term in an arbitrary intensional action
model. Each formula of `ParameterFreeTerm.lean` is read as a condition on the intensions
of its arguments at the current object. A proposition at `W` is a set of arrows out of `W`
(`At X k`: `X` is true at the arrow `k`), and the quantifiers range over the inner
propositions at `W`. -/

namespace Classicism.Meta.StrongPossibility.ParamFree

open CategoryTheory Intensional Term

variable {Sig : Signature} {C : Type} [SmallCategory C] (A : Premodel Sig C)

abbrev Prp (W : C) : Type := Intension A.inner RTy.t W

/-- `X` is true at the arrow `k`. -/
abbrev At {W V : C} (X : Prp A W) (k : W ⟶ V) : Prop :=
  (⟨V, PUnit.unit, k⟩ : Tuple A.inner RTy.t W) ∈ X

/-- The intension of an inner proposition. -/
abbrev pr {W : C} (p : A.Dom W P) : Prp A W := A.incl RTy.t W p

/-- Transport of an intension. -/
abbrev mp {W V : C} (k : W ⟶ V) (X : Prp A W) : Prp A V := Intension.map A.inner k X

theorem at_mp {W V U : C} (k : W ⟶ V) (X : Prp A W) (l : V ⟶ U) :
    At A (mp A k X) l ↔ At A X (k ≫ l) := Iff.rfl

theorem pr_map {W V : C} (k : W ⟶ V) (p : A.Dom W P) :
    pr A ((A.inner P).map k p) = mp A k (pr A p) := A.incl_map RTy.t k p

/-! ### The semantic conditions -/

section Conditions
variable {W : C}

def SAW (X : Prp A W) : Prop :=
  At A X (𝟙 W) ∧ ∀ q : A.Dom W P, At A (pr A q) (𝟙 W) →
    ∀ (V : C) (k : W ⟶ V), At A X k → At A (pr A q) k

/-- The no-return condition at an object. -/
def SNR (W : C) : Prop :=
  ∃ p : A.Dom W P, SAW A (pr A p) ∧
    ∀ (V : C) (k : W ⟶ V), (∃ (U : C) (l : V ⟶ U), At A (pr A p) (k ≫ l)) → At A (pr A p) k

def SSource (X a : Prp A W) : Prop :=
  (∃ (V : C) (k : W ⟶ V), At A a k ∧ At A X k) ∧
    ∀ y : A.Dom W P, (∃ (V : C) (k : W ⟶ V), At A a k ∧ At A (pr A y) k) →
      ∀ (V : C) (k : W ⟶ V), At A a k ∧ At A X k → ∃ (U : C) (l : V ⟶ U), At A (pr A y) (k ≫ l)

def SAtSource (Y a : Prp A W) : Prop :=
  ∃ p : A.Dom W P, SSource A (pr A p) a ∧
    ∃ (V : C) (k : W ⟶ V), (At A a k ∧ At A (pr A p) k) ∧ At A Y k

def SSingle (a : Prp A W) : Prop :=
  SAW A aᶜ ∧ ∃ p : A.Dom W P, SSource A (pr A p) a

def SPaired (a : Prp A W) : Prop :=
  ¬ At A a (𝟙 W) ∧ ¬ SAW A aᶜ ∧
    (∀ q : A.Dom W P, At A (pr A q) (𝟙 W) →
      ∀ (V : C) (k : W ⟶ V), ¬ At A a k → ∃ (U : C) (l : V ⟶ U), At A (pr A q) (k ≫ l)) ∧
    ∃ p : A.Dom W P, SSource A (pr A p) a

def SRec (a : Prp A W) : Prop := SSingle A a ∨ SPaired A a

def SFlag (a : Prp A W) : Prop :=
  ¬ At A a (𝟙 W) ∧ (∀ (V : C) (k : W ⟶ V), At A a k → ∀ (U : C) (l : V ⟶ U), At A a (k ≫ l)) ∧
    ¬ SRec A a ∧
    ∀ y : A.Dom W P,
      (∀ (V : C) (k : W ⟶ V), SRec A (mp A k a) →
        ∀ (U : C) (l : V ⟶ U), At A a (k ≫ l) → At A (pr A y) (k ≫ l)) →
      ∀ (V : C) (k : W ⟶ V), At A a k → At A (pr A y) k

def SCode (X a : Prp A W) : Prop :=
  (∀ (V : C) (k : W ⟶ V), At A a k ∧ At A X k → SNR A V) ∧
  (∀ (V : C) (k : W ⟶ V), SSingle A (mp A k a) → SAtSource A (mp A k X) (mp A k a)) ∧
  (∀ (V : C) (k : W ⟶ V), SPaired A (mp A k a) → ¬ SAtSource A (mp A k X) (mp A k a))

/-- The value of `QF` at `W`, for a tester intension `F`. -/
def SBody (F : Intension A.inner Tst W) : Prop :=
  SNR A W ∧ ∃ a : A.Dom W P, SFlag A (pr A a) ∧ ∃ p : A.Dom W P, SCode A (pr A p) (pr A a) ∧
    ∃ (V : C) (k : W ⟶ V), At A (pr A a) k ∧
      (⟨V, ((A.inner P).map k p, PUnit.unit), k⟩ : Tuple A.inner Tst W) ∉ F

end Conditions

/-! ### The connectives, read at an arbitrary arrow -/

variable (M : A.IsModel)
variable {Γ : Ctx} {W : C} (h : A.W₀ ⟶ W) (g : IEnv (A.Dom W) Γ)

theorem at_sem (φ : Formula Sig Γ) {V : C} (k : W ⟶ V) :
    At A (A.sem h φ g) k ↔ A.Holds (h ≫ k) φ (A.push k g) := A.mem_sem_iff h g φ k

include M

theorem at_conj (p q : Formula Sig Γ) {V : C} (k : W ⟶ V) :
    At A (A.sem h (conj p q) g) k ↔ At A (A.sem h p g) k ∧ At A (A.sem h q g) k := by
  rw [A.sem_conj M]; exact Iff.rfl

theorem at_disj (p q : Formula Sig Γ) {V : C} (k : W ⟶ V) :
    At A (A.sem h (disj p q) g) k ↔ At A (A.sem h p g) k ∨ At A (A.sem h q g) k := by
  rw [A.sem_disj M]; exact Iff.rfl

theorem at_neg (p : Formula Sig Γ) {V : C} (k : W ⟶ V) :
    At A (A.sem h (neg p) g) k ↔ ¬ At A (A.sem h p g) k := by
  rw [A.sem_neg M]; exact Iff.rfl

theorem at_imp (p q : Formula Sig Γ) {V : C} (k : W ⟶ V) :
    At A (A.sem h (imp p q) g) k ↔ (At A (A.sem h p g) k → At A (A.sem h q g) k) := by
  rw [at_disj A M, at_neg A M]; exact imp_iff_not_or.symm

theorem holds_box' (p : Formula Sig Γ) :
    A.Holds h (box p) g ↔ ∀ (V : C) (k : W ⟶ V), At A (A.sem h p g) k := by
  rw [A.holds_box M]
  exact ⟨fun H V k => (at_sem A h g p k).2 (H k), fun H V k => (at_sem A h g p k).1 (H V k)⟩

theorem holds_dia' (p : Formula Sig Γ) :
    A.Holds h (dia p) g ↔ ∃ (V : C) (k : W ⟶ V), At A (A.sem h p g) k := by
  rw [A.holds_dia M]
  exact exists_congr fun V => exists_congr fun k => (at_sem A h g p k).symm

theorem at_box (p : Formula Sig Γ) {V : C} (k : W ⟶ V) :
    At A (A.sem h (box p) g) k ↔ ∀ (U : C) (l : V ⟶ U), At A (A.sem h p g) (k ≫ l) := by
  rw [at_sem A h g, holds_box' A M, A.sem_push]; exact Iff.rfl

theorem at_dia (p : Formula Sig Γ) {V : C} (k : W ⟶ V) :
    At A (A.sem h (dia p) g) k ↔ ∃ (U : C) (l : V ⟶ U), At A (A.sem h p g) (k ≫ l) := by
  rw [at_sem A h g, holds_dia' A M, A.sem_push]; exact Iff.rfl

omit M in
theorem sem_v0 (p : A.Dom W P) :
    A.sem h (v0 : Term Sig (P :: Γ) P) (.cons p g) = pr A p := rfl

omit M in
theorem sem_v1 (p q : A.Dom W P) :
    A.sem h (v1 : Term Sig (P :: P :: Γ) P) (.cons q (.cons p g)) = pr A p := rfl

/-! ### The formulas of `Q` -/

theorem holds_aw (p : Formula Sig Γ) :
    A.Holds h (aw p) g ↔ SAW A (A.sem h p g) := by
  unfold aw SAW
  rw [A.holds_conj M, A.holds_forall M]
  apply and_congr Iff.rfl
  apply forall_congr'; intro q
  rw [A.holds_imp M, holds_box' A M]
  apply imp_congr Iff.rfl
  apply forall_congr'; intro V
  apply forall_congr'; intro k
  rw [at_imp A M, A.sem_weaken, sem_v0]

theorem at_aw (p : Formula Sig Γ) {V : C} (k : W ⟶ V) :
    At A (A.sem h (aw p) g) k ↔ SAW A (mp A k (A.sem h p g)) := by
  rw [at_sem A h g, holds_aw A M, A.sem_push]; rfl

theorem holds_noReturn : A.Holds h (noReturn : Formula Sig Γ) g ↔ SNR A W := by
  unfold noReturn SNR
  rw [A.holds_exists M]
  apply exists_congr; intro p
  rw [A.holds_conj M, holds_aw A M, sem_v0, holds_box' A M]
  apply and_congr Iff.rfl
  apply forall_congr'; intro V
  apply forall_congr'; intro k
  rw [at_imp A M, at_dia A M, sem_v0]

theorem at_noReturn {V : C} (k : W ⟶ V) :
    At A (A.sem h (noReturn : Formula Sig Γ) g) k ↔ SNR A V := by
  rw [at_sem A h g, holds_noReturn A M]

theorem holds_source (p a : Formula Sig Γ) :
    A.Holds h (source p a) g ↔ SSource A (A.sem h p g) (A.sem h a g) := by
  unfold source SSource
  rw [A.holds_conj M, holds_dia' A M, A.holds_forall M]
  apply and_congr
  · exact exists_congr fun V => exists_congr fun k => at_conj A M h g a p k
  apply forall_congr'; intro y
  rw [A.holds_imp M, holds_dia' A M, holds_box' A M]
  apply imp_congr
  · apply exists_congr; intro V; apply exists_congr; intro k
    rw [at_conj A M, A.sem_weaken, sem_v0]
  apply forall_congr'; intro V
  apply forall_congr'; intro k
  rw [at_imp A M, at_conj A M, at_dia A M, A.sem_weaken, A.sem_weaken, sem_v0]

theorem at_source (p a : Formula Sig Γ) {V : C} (k : W ⟶ V) :
    At A (A.sem h (source p a) g) k ↔
      SSource A (mp A k (A.sem h p g)) (mp A k (A.sem h a g)) := by
  rw [at_sem A h g, holds_source A M, A.sem_push, A.sem_push]; rfl

theorem holds_atSource (y a : Formula Sig Γ) :
    A.Holds h (atSource y a) g ↔ SAtSource A (A.sem h y g) (A.sem h a g) := by
  unfold atSource SAtSource
  rw [A.holds_exists M]
  apply exists_congr; intro p
  rw [A.holds_conj M, holds_source A M, holds_dia' A M, sem_v0, A.sem_weaken]
  apply and_congr Iff.rfl
  apply exists_congr; intro V; apply exists_congr; intro k
  rw [at_conj A M, at_conj A M, A.sem_weaken, A.sem_weaken, sem_v0]

theorem at_atSource (y a : Formula Sig Γ) {V : C} (k : W ⟶ V) :
    At A (A.sem h (atSource y a) g) k ↔
      SAtSource A (mp A k (A.sem h y g)) (mp A k (A.sem h a g)) := by
  rw [at_sem A h g, holds_atSource A M, A.sem_push, A.sem_push]; rfl

theorem holds_single (a : Formula Sig Γ) :
    A.Holds h (single a) g ↔ SSingle A (A.sem h a g) := by
  unfold single SSingle
  rw [A.holds_conj M, holds_aw A M, A.sem_neg M, A.holds_exists M]
  apply and_congr Iff.rfl
  apply exists_congr; intro p
  rw [holds_source A M, sem_v0, A.sem_weaken]

theorem at_single (a : Formula Sig Γ) {V : C} (k : W ⟶ V) :
    At A (A.sem h (single a) g) k ↔ SSingle A (mp A k (A.sem h a g)) := by
  rw [at_sem A h g, holds_single A M, A.sem_push]; rfl

theorem holds_paired (a : Formula Sig Γ) :
    A.Holds h (paired a) g ↔ SPaired A (A.sem h a g) := by
  unfold paired SPaired
  rw [A.holds_conj M, A.holds_neg M, A.holds_conj M, A.holds_neg M, holds_aw A M, A.sem_neg M,
    A.holds_conj M, A.holds_forall M, A.holds_exists M]
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl
  apply and_congr
  · apply forall_congr'; intro q
    rw [A.holds_imp M, holds_box' A M]
    apply imp_congr Iff.rfl
    apply forall_congr'; intro V; apply forall_congr'; intro k
    rw [at_imp A M, at_neg A M, at_dia A M, A.sem_weaken, sem_v0]
  · apply exists_congr; intro p
    rw [holds_source A M, sem_v0, A.sem_weaken]

theorem at_paired (a : Formula Sig Γ) {V : C} (k : W ⟶ V) :
    At A (A.sem h (paired a) g) k ↔ SPaired A (mp A k (A.sem h a g)) := by
  rw [at_sem A h g, holds_paired A M, A.sem_push]; rfl

theorem holds_recorder (a : Formula Sig Γ) :
    A.Holds h (recorder a) g ↔ SRec A (A.sem h a g) := by
  unfold recorder SRec
  rw [A.holds_disj M, holds_single A M, holds_paired A M]

theorem at_recorder (a : Formula Sig Γ) {V : C} (k : W ⟶ V) :
    At A (A.sem h (recorder a) g) k ↔ SRec A (mp A k (A.sem h a g)) := by
  rw [at_sem A h g, holds_recorder A M, A.sem_push]; rfl

theorem holds_flag (a : Formula Sig Γ) :
    A.Holds h (flag a) g ↔ SFlag A (A.sem h a g) := by
  unfold flag SFlag
  rw [A.holds_conj M, A.holds_neg M, A.holds_conj M, holds_box' A M, A.holds_conj M,
    A.holds_neg M, holds_recorder A M, A.holds_forall M]
  apply and_congr Iff.rfl
  apply and_congr
  · apply forall_congr'; intro V; apply forall_congr'; intro k
    rw [at_imp A M, at_box A M]
  apply and_congr Iff.rfl
  apply forall_congr'; intro y
  rw [A.holds_imp M, holds_box' A M, holds_box' A M]
  apply imp_congr
  · apply forall_congr'; intro V; apply forall_congr'; intro k
    rw [at_imp A M, at_recorder A M, at_box A M, A.sem_weaken]
    apply imp_congr Iff.rfl
    apply forall_congr'; intro U; apply forall_congr'; intro l
    rw [at_imp A M, A.sem_weaken, sem_v0]
  · apply forall_congr'; intro V; apply forall_congr'; intro k
    rw [at_imp A M, A.sem_weaken, sem_v0]

theorem holds_code (p a : Formula Sig Γ) :
    A.Holds h (code p a) g ↔ SCode A (A.sem h p g) (A.sem h a g) := by
  unfold code SCode
  rw [A.holds_conj M, A.holds_conj M, holds_box' A M, holds_box' A M, holds_box' A M]
  apply and_congr
  · apply forall_congr'; intro V; apply forall_congr'; intro k
    rw [at_imp A M, at_conj A M, at_noReturn A M]
  apply and_congr
  · apply forall_congr'; intro V; apply forall_congr'; intro k
    rw [at_imp A M, at_single A M, at_atSource A M]
  · apply forall_congr'; intro V; apply forall_congr'; intro k
    rw [at_imp A M, at_paired A M, at_neg A M, at_atSource A M]

theorem holds_body (F : Term Sig Γ Tst) :
    A.Holds h (body F) g ↔ SBody A (A.sem h F g) := by
  unfold body SBody
  rw [A.holds_conj M, holds_noReturn A M, A.holds_exists M]
  apply and_congr Iff.rfl
  apply exists_congr; intro a
  rw [A.holds_conj M, holds_flag A M, sem_v0, A.holds_exists M]
  apply and_congr Iff.rfl
  apply exists_congr; intro p
  rw [A.holds_conj M, holds_code A M, sem_v0, sem_v1, holds_dia' A M]
  apply and_congr Iff.rfl
  apply exists_congr; intro V; apply exists_congr; intro k
  rw [at_conj A M, at_neg A M, sem_v1, at_sem A h _ _ k,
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

end Classicism.Meta.StrongPossibility.ParamFree

namespace Classicism.Meta.StrongPossibility.ParamFree
open CategoryTheory Intensional Term
variable {Sig : Signature} {C : Type} [SmallCategory C] (A : Premodel Sig C) (M : A.IsModel)
include M

/-- `QG` holds iff the reading of the body holds of the value of `G`. -/
theorem holds_app_op {W : C} (h : A.W₀ ⟶ W) (G : Term Sig [] (.rel Tst)) :
    A.Holds h (.app op G) .nil ↔ SBody A (A.sem h G .nil) := by
  obtain ⟨F, hF⟩ := M h G .nil
  unfold Premodel.Holds
  change At A (A.apply (A.sem h op .nil) (A.sem h G .nil)) (𝟙 W) ↔ _
  rw [A.apply_eq _ hF, at_op A M h F (𝟙 W), Intension.map_id]
  rw [← hF]; rfl

end Classicism.Meta.StrongPossibility.ParamFree
