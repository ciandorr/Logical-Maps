import Classicism.Semantics.FullModels
import Classicism.Semantics.IntensionalFacts

/-!
# Rigidity and Rigid Power read in any intensional action model

The semantic readings of the quoted `Rigid(X)` at any relational type and of the quoted
Rigid Power, for any intensional action model of the pure language: `WeakData`, `RigidData`,
`holds_formulaRigid`, `holds_rigidPower_iff`. A copy, for an arbitrary model, of the readings
that `Models/FiniteCompressionLogic.lean` and `Models/FiniteCompressionFormula.lean` give for
the finite-compression model (original semantic bridge of 23 October 2026); the proofs are
theirs, with the model abstracted (12 December 2026, branch `cloud/l6-topic-arguments`,
Claude Opus 5.5 (Anthropic), prompted by Cian Dorr).
-/

namespace Classicism.Meta.Intensional.GenRigid

open CategoryTheory
noncomputable section

set_option linter.unusedSectionVars false

variable {C : Type} [SmallCategory C] (B : Premodel Signature.pure C)

def prof {ρ : RTy} {W V : C} (F : B.Dom W (.rel ρ)) (h : W ⟶ V) (a : Args B.inner ρ V) : Prop :=
  (⟨V, a, h⟩ : Tuple B.inner ρ W) ∈ B.incl ρ W F

def WeakData {ρ : RTy} {W : C} (F : B.Dom W (.rel ρ)) : Prop :=
  (∀ a : Args B.inner ρ W, prof B F (𝟙 W) a → ∀ {V : C} (h : W ⟶ V),
    prof B F h (Args.map B.inner ρ h a)) ∧
  (∀ Z : B.Dom W (.rel ρ), (∀ a : Args B.inner ρ W, prof B F (𝟙 W) a → ∀ {V : C} (h : W ⟶ V),
    prof B Z h (Args.map B.inner ρ h a)) → B.incl ρ W F ⊆ B.incl ρ W Z)

def RigidData {ρ : RTy} {W : C} (F : B.Dom W (.rel ρ)) : Prop :=
  ∀ {V : C} (h : W ⟶ V), WeakData B ((B.inner (.rel ρ)).map h F)

def formulaIncl {Γ : Ctx} {ρ : RTy}
    (s t : Term Signature.pure Γ ρ) : Formula Signature.pure Γ :=
  .app (.app (.inclR ρ) s) t

def formulaLe {Γ : Ctx} {ρ : RTy}
    (s t : Term Signature.pure Γ ρ) : Formula Signature.pure Γ :=
  Term.box (formulaIncl s t)

/-- The algebraic order in the quoted power body. This has the same
semantics as `formulaLe`, but its syntax is equality with a join. -/
def formulaOrder {Γ : Ctx} {ρ : RTy}
    (s t : Term Signature.pure Γ ρ) : Formula Signature.pure Γ :=
  Term.leR ρ s t

def formulaTest {Γ : Ctx} {ρ : RTy}
    (s t : Term Signature.pure Γ ρ) : Formula Signature.pure Γ :=
  formulaIncl s (.app (.boxR ρ) t)

def formulaWP {Γ : Ctx} {ρ : RTy}
    (t : Term Signature.pure Γ ρ) : Formula Signature.pure Γ :=
  formulaTest t t

def formulaWI {Γ : Ctx} {ρ : RTy}
    (t : Term Signature.pure Γ ρ) : Formula Signature.pure Γ :=
  Term.forall' (Term.imp (formulaTest t.weaken (.var .zero))
    (formulaLe t.weaken (.var .zero)))

def formulaWeak {Γ : Ctx} {ρ : RTy}
    (t : Term Signature.pure Γ ρ) : Formula Signature.pure Γ :=
  Term.conj (formulaWP t) (formulaWI t)

def formulaRigid {Γ : Ctx} {ρ : RTy}
    (t : Term Signature.pure Γ ρ) : Formula Signature.pure Γ :=
  Term.conj (Term.box (formulaWP t)) (Term.box (formulaWI t))

def WPData {ρ : RTy} {W : C} (F : B.Dom W (.rel ρ)) : Prop :=
  ∀ a : Args B.inner ρ W, prof B F (𝟙 W) a → ∀ {V : C} (k : W ⟶ V),
    prof B F k (Args.map B.inner ρ k a)

def WIData {ρ : RTy} {W : C} (F : B.Dom W (.rel ρ)) : Prop :=
  ∀ Z : B.Dom W (.rel ρ), (∀ a : Args B.inner ρ W, prof B F (𝟙 W) a →
    ∀ {V : C} (k : W ⟶ V), prof B Z k (Args.map B.inner ρ k a)) →
      B.incl ρ W F ⊆ B.incl ρ W Z

def rigidPowerBody {Γ : Ctx} {ρ : RTy} (t : Term Signature.pure Γ ρ) :
    Formula Signature.pure (.rel ρ :: Γ) :=
  Term.conj (formulaRigid (.var .zero)) (formulaOrder (.var .zero) t.weaken)

def weakPowerBody {Γ : Ctx} {ρ : RTy} (t : Term Signature.pure Γ ρ) :
    Formula Signature.pure (.rel ρ :: Γ) :=
  Term.conj (formulaWeak (.var .zero)) (formulaOrder (.var .zero) t.weaken)

def formulaUnaryWP {Γ : Ctx} {σ : Ty}
    (b : Formula Signature.pure (σ :: Γ)) : Formula Signature.pure Γ :=
  Term.forall' (Term.imp b (Term.box b))

def formulaSkip {Γ : Ctx} {σ τ : Ty}
    (b : Formula Signature.pure (σ :: Γ)) : Formula Signature.pure (σ :: τ :: Γ) :=
  b.rename (Ren.lift Ren.shift)

def formulaUnaryWI {Γ : Ctx} {σ : Ty}
    (b : Formula Signature.pure (σ :: Γ)) : Formula Signature.pure Γ :=
  Term.forall' (σ := .rel (.arr σ .t))
    (Term.imp
      (Term.forall' (Term.imp (formulaSkip b)
        (Term.box (.app (.var (.succ .zero)) (.var .zero)))))
      (Term.box (Term.forall' (Term.imp (formulaSkip b)
        (.app (.var (.succ .zero)) (.var .zero))))))

def formulaUnaryWeak {Γ : Ctx} {σ : Ty}
    (b : Formula Signature.pure (σ :: Γ)) : Formula Signature.pure Γ :=
  Term.conj (formulaUnaryWP b) (formulaUnaryWI b)

def formulaUnaryRigid {Γ : Ctx} {σ : Ty}
    (b : Formula Signature.pure (σ :: Γ)) : Formula Signature.pure Γ :=
  Term.conj (Term.box (formulaUnaryWP b)) (Term.box (formulaUnaryWI b))

variable {B} (M : B.IsModel)

/-- The value of a relation term, using the actual B condition. -/
def termEntity {Γ : Ctx} {ρ : RTy} {W : C} (h : B.W₀ ⟶ W)
    (t : Term Signature.pure Γ ρ) (g : IEnv (B.Dom W) Γ) : B.Dom W (.rel ρ) :=
  Classical.choose (M h t g)

def rigidPowerEntity {ρ : RTy} {W : C} (h : B.W₀ ⟶ W) (F : B.Dom W (.rel ρ)) :
    B.Dom W (.rel (.arr (.rel ρ) .t)) :=
  termEntity M h (.lam (rigidPowerBody (.var .zero))) (.cons F .nil)

def weakPowerEntity {ρ : RTy} {W : C} (h : B.W₀ ⟶ W) (F : B.Dom W (.rel ρ)) :
    B.Dom W (.rel (.arr (.rel ρ) .t)) :=
  termEntity M h (.lam (weakPowerBody (.var .zero))) (.cons F .nil)

def rigidTestEntity {W : C} (h : B.W₀ ⟶ W) (ρ : RTy) :
    B.Dom W (.rel (.arr (.rel ρ) .t)) :=
  termEntity M h (.lam (formulaRigid (.var .zero))) .nil

include M

@[simp] theorem prof_map {ρ : RTy} {W V U : C} (F : B.Dom W (.rel ρ)) (h : W ⟶ V)
    (k : V ⟶ U) (a : Args B.inner ρ U) :
    prof B ((B.inner (.rel ρ)).map h F) k a ↔ prof B F (h ≫ k) a := by
  unfold prof
  rw [B.incl_map]
  rfl

/-- Transport and extensional comparison at arbitrary relational types. -/
theorem rigid_weak {ρ : RTy} {W : C} {F : B.Dom W (.rel ρ)}
    (hF : RigidData B F) : WeakData B F := by
  simpa only [Functor.map_id_apply] using hF (𝟙 W)

theorem rigid_map {ρ : RTy} {W V : C} {F : B.Dom W (.rel ρ)}
    (hF : RigidData B F) (h : W ⟶ V) : RigidData B ((B.inner (.rel ρ)).map h F) := by
  intro U k
  simpa only [Functor.map_comp_apply] using hF (h ≫ k)

theorem weak_eq_of_current {ρ : RTy} {W : C} {F G : B.Dom W (.rel ρ)}
    (hF : WeakData B F) (hG : WeakData B G)
    (he : ∀ a, prof B F (𝟙 W) a ↔ prof B G (𝟙 W) a) : F = G := by
  apply B.Incl_injective (.rel ρ) W
  apply Set.Subset.antisymm
  · exact hF.2 G (fun a ha V h => hG.1 a ((he a).1 ha) h)
  · exact hG.2 F (fun a ha V h => hF.1 a ((he a).2 ha) h)

theorem weak_le_of_current {ρ : RTy} {W : C} {F G : B.Dom W (.rel ρ)}
    (hF : WeakData B F) (hG : WeakData B G)
    (hc : ∀ a, prof B F (𝟙 W) a → prof B G (𝟙 W) a) :
    B.incl ρ W F ⊆ B.incl ρ W G :=
  hF.2 G (fun a ha V h => hG.1 a (hc a ha) h)

theorem sem_eq_transport {Γ : Ctx} {ρ : RTy} {W V : C}
    (h : B.W₀ ⟶ W) (t : Term Signature.pure Γ ρ) (g : IEnv (B.Dom W) Γ)
    (F : B.Dom W (.rel ρ)) (he : B.sem h t g = B.incl ρ W F) (k : W ⟶ V) :
    B.sem (h ≫ k) t (B.push k g) =
      B.incl ρ V ((B.inner (.rel ρ)).map k F) := by
  rw [B.sem_push, he]
  exact (B.incl_map ρ k F).symm

theorem holds_formulaTest {Γ : Ctx} {ρ : RTy} {W : C}
    (h : B.W₀ ⟶ W) (g : IEnv (B.Dom W) Γ)
    (s t : Term Signature.pure Γ ρ) (F Z : B.Dom W (.rel ρ))
    (hs : B.sem h s g = B.incl ρ W F)
    (ht : B.sem h t g = B.incl ρ W Z) :
    B.Holds h (formulaTest s t) g ↔
      ∀ a : Args B.inner ρ W, prof B F (𝟙 W) a → ∀ {V : C} (k : W ⟶ V),
        prof B Z k (Args.map B.inner ρ k a) := by
  simp only [formulaTest, formulaIncl, Premodel.holds_inclR M,
    Premodel.sem_boxR M, hs, ht, Set.mem_ofPred_eq, Category.id_comp, prof]

theorem holds_formulaLe {Γ : Ctx} {ρ : RTy} {W : C}
    (h : B.W₀ ⟶ W) (g : IEnv (B.Dom W) Γ)
    (s t : Term Signature.pure Γ ρ) (F Z : B.Dom W (.rel ρ))
    (hs : B.sem h s g = B.incl ρ W F)
    (ht : B.sem h t g = B.incl ρ W Z) :
    B.Holds h (formulaLe s t) g ↔ B.incl ρ W F ⊆ B.incl ρ W Z := by
  simp only [formulaLe, formulaIncl, B.holds_box M,
    Premodel.holds_inclR M, B.sem_push, hs, ht, Outer.map_rel,
    Intension.mem_map, Category.comp_id]
  constructor
  · intro hh
    rintro ⟨V, a, k⟩ ha
    exact hh k a ha
  · intro hh V k a ha
    exact hh ha

theorem holds_formulaWP {Γ : Ctx} {ρ : RTy} {W : C}
    (h : B.W₀ ⟶ W) (g : IEnv (B.Dom W) Γ)
    (t : Term Signature.pure Γ ρ) (F : B.Dom W (.rel ρ))
    (he : B.sem h t g = B.incl ρ W F) :
    B.Holds h (formulaWP t) g ↔ WPData B F :=
  holds_formulaTest M h g t t F F he he

theorem holds_formulaOrder {Γ : Ctx} {ρ : RTy} {W : C}
    (h : B.W₀ ⟶ W) (g : IEnv (B.Dom W) Γ)
    (s t : Term Signature.pure Γ ρ) (F Z : B.Dom W (.rel ρ))
    (hs : B.sem h s g = B.incl ρ W F)
    (ht : B.sem h t g = B.incl ρ W Z) :
    B.Holds h (formulaOrder s t) g ↔ B.incl ρ W F ⊆ B.incl ρ W Z := by
  rw [formulaOrder, B.holds_leR M, hs, ht]

theorem holds_formulaWI {Γ : Ctx} {ρ : RTy} {W : C}
    (h : B.W₀ ⟶ W) (g : IEnv (B.Dom W) Γ)
    (t : Term Signature.pure Γ ρ) (F : B.Dom W (.rel ρ))
    (he : B.sem h t g = B.incl ρ W F) :
    B.Holds h (formulaWI t) g ↔ WIData B F := by
  simp only [formulaWI, B.holds_forall M, B.holds_imp M]
  have hs (Z : B.Dom W (.rel ρ)) : B.sem h t.weaken (.cons Z g) = B.incl ρ W F := by
    rw [B.sem_weaken]
    exact he
  constructor
  · intro hh Z hZ
    exact (holds_formulaLe M h (.cons Z g) t.weaken (.var .zero) F Z (hs Z) rfl).1
      (hh Z ((holds_formulaTest M h (.cons Z g) t.weaken (.var .zero) F Z (hs Z) rfl).2 hZ))
  · intro hh Z hZ
    exact (holds_formulaLe M h (.cons Z g) t.weaken (.var .zero) F Z (hs Z) rfl).2
      (hh Z ((holds_formulaTest M h (.cons Z g) t.weaken (.var .zero) F Z (hs Z) rfl).1 hZ))

theorem holds_formulaWeak {Γ : Ctx} {ρ : RTy} {W : C}
    (h : B.W₀ ⟶ W) (g : IEnv (B.Dom W) Γ)
    (t : Term Signature.pure Γ ρ) (F : B.Dom W (.rel ρ))
    (he : B.sem h t g = B.incl ρ W F) :
    B.Holds h (formulaWeak t) g ↔ WeakData B F := by
  rw [formulaWeak, B.holds_conj M,
    holds_formulaWP M h g t F he, holds_formulaWI M h g t F he]
  rfl

theorem holds_formulaRigid {Γ : Ctx} {ρ : RTy} {W : C}
    (h : B.W₀ ⟶ W) (g : IEnv (B.Dom W) Γ)
    (t : Term Signature.pure Γ ρ) (F : B.Dom W (.rel ρ))
    (he : B.sem h t g = B.incl ρ W F) :
    B.Holds h (formulaRigid t) g ↔ RigidData B F := by
  simp only [formulaRigid, B.holds_conj M, B.holds_box M]
  constructor
  · rintro ⟨hp, hi⟩ V k
    exact ⟨(holds_formulaWP M (h ≫ k) (B.push k g) t _
      (sem_eq_transport M h t g F he k)).1 (hp k),
      (holds_formulaWI M (h ≫ k) (B.push k g) t _
        (sem_eq_transport M h t g F he k)).1 (hi k)⟩
  · intro hr
    exact ⟨fun {V} k => (holds_formulaWP M (h ≫ k) (B.push k g) t _
      (sem_eq_transport M h t g F he k)).2 (hr k).1,
      fun {V} k => (holds_formulaWI M (h ≫ k) (B.push k g) t _
        (sem_eq_transport M h t g F he k)).2 (hr k).2⟩

theorem incl_termEntity {Γ : Ctx} {ρ : RTy} {W : C} (h : B.W₀ ⟶ W)
    (t : Term Signature.pure Γ ρ) (g : IEnv (B.Dom W) Γ) :
    B.incl ρ W (termEntity M h t g) = B.sem h t g :=
  Classical.choose_spec (M h t g)

theorem holds_rigidPowerBody {Γ : Ctx} {ρ : RTy} {W : C}
    (h : B.W₀ ⟶ W) (g : IEnv (B.Dom W) Γ) (t : Term Signature.pure Γ ρ)
    (F X : B.Dom W (.rel ρ)) (he : B.sem h t g = B.incl ρ W F) :
    B.Holds h (rigidPowerBody t) (.cons X g) ↔
      RigidData B X ∧ B.incl ρ W X ⊆ B.incl ρ W F := by
  rw [rigidPowerBody, B.holds_conj M]
  exact and_congr (holds_formulaRigid M h (.cons X g) (.var .zero) X rfl)
    (holds_formulaOrder M h (.cons X g) (.var .zero) t.weaken X F rfl
      (by rw [B.sem_weaken]; exact he))

theorem holds_weakPowerBody {Γ : Ctx} {ρ : RTy} {W : C}
    (h : B.W₀ ⟶ W) (g : IEnv (B.Dom W) Γ) (t : Term Signature.pure Γ ρ)
    (F X : B.Dom W (.rel ρ)) (he : B.sem h t g = B.incl ρ W F) :
    B.Holds h (weakPowerBody t) (.cons X g) ↔
      WeakData B X ∧ B.incl ρ W X ⊆ B.incl ρ W F := by
  rw [weakPowerBody, B.holds_conj M]
  exact and_congr (holds_formulaWeak M h (.cons X g) (.var .zero) X rfl)
    (holds_formulaOrder M h (.cons X g) (.var .zero) t.weaken X F rfl
      (by rw [B.sem_weaken]; exact he))

theorem prof_rigidPowerEntity {ρ : RTy} {W V : C}
    (h : B.W₀ ⟶ W) (F : B.Dom W (.rel ρ)) (k : W ⟶ V) (X : B.Dom V (.rel ρ)) :
    prof B (rigidPowerEntity M h F) k (X, PUnit.unit) ↔
      RigidData B X ∧ B.incl ρ V X ⊆
        B.incl ρ V ((B.inner (.rel ρ)).map k F) := by
  unfold prof rigidPowerEntity
  rw [incl_termEntity M, B.mem_sem_lam]
  change B.Holds (h ≫ k) (rigidPowerBody (.var .zero))
    (.cons X (B.push k (.cons F .nil))) ↔ _
  exact holds_rigidPowerBody M (h ≫ k) (B.push k (.cons F .nil))
    (.var .zero) _ X rfl

theorem prof_weakPowerEntity {ρ : RTy} {W V : C}
    (h : B.W₀ ⟶ W) (F : B.Dom W (.rel ρ)) (k : W ⟶ V) (X : B.Dom V (.rel ρ)) :
    prof B (weakPowerEntity M h F) k (X, PUnit.unit) ↔
      WeakData B X ∧ B.incl ρ V X ⊆
        B.incl ρ V ((B.inner (.rel ρ)).map k F) := by
  unfold prof weakPowerEntity
  rw [incl_termEntity M, B.mem_sem_lam]
  change B.Holds (h ≫ k) (weakPowerBody (.var .zero))
    (.cons X (B.push k (.cons F .nil))) ↔ _
  exact holds_weakPowerBody M (h ≫ k) (B.push k (.cons F .nil))
    (.var .zero) _ X rfl

theorem prof_rigidTestEntity {ρ : RTy} {W V : C}
    (h : B.W₀ ⟶ W) (k : W ⟶ V) (X : B.Dom V (.rel ρ)) :
    prof B (rigidTestEntity M h ρ) k (X, PUnit.unit) ↔ RigidData B X := by
  unfold prof rigidTestEntity
  rw [incl_termEntity M, B.mem_sem_lam]
  exact holds_formulaRigid M (h ≫ k) (.cons X (B.push k .nil)) (.var .zero) X rfl

theorem holds_formulaSkip {Γ : Ctx} {σ τ : Ty} {W : C}
    (h : B.W₀ ⟶ W) (g : IEnv (B.Dom W) Γ)
    (b : Formula Signature.pure (σ :: Γ)) (x : B.Dom W σ) (y : B.Dom W τ) :
    B.Holds h (formulaSkip b) (.cons x (.cons y g)) ↔
      B.Holds h b (.cons x g) := by
  unfold Premodel.Holds formulaSkip
  rw [B.sem_rename, IEnv.ren_lift, IEnv.ren_shift]

theorem holds_test_app {Γ : Ctx} {σ : Ty} {W : C}
    (h : B.W₀ ⟶ W) (g : IEnv (B.Dom W) Γ)
    (x : B.Dom W σ) (Z : B.Dom W (.rel (.arr σ .t))) :
    B.Holds h (.app (.var (.succ .zero)) (.var .zero)) (.cons x (.cons Z g)) ↔
      prof B Z (𝟙 W) (x, PUnit.unit) := by
  exact B.holds_app h (.cons x (.cons Z g))
    (.var (.succ .zero)) (.var .zero) (a' := x) rfl

theorem holds_lambda_body_at {Γ : Ctx} {σ : Ty} {W : C}
    (h : B.W₀ ⟶ W) (g : IEnv (B.Dom W) Γ)
    (b : Formula Signature.pure (σ :: Γ)) (Q : B.Dom W (.rel (.arr σ .t)))
    (he : B.sem h (.lam b) g = B.incl (.arr σ .t) W Q)
    {V : C} (k : W ⟶ V) (x : B.Dom V σ) :
    B.Holds (h ≫ k) b (.cons x (B.push k g)) ↔
      prof B Q k (x, PUnit.unit) := by
  unfold prof
  rw [← he]
  exact (B.mem_sem_lam h g b x PUnit.unit k).symm

theorem holds_lambda_body_here {Γ : Ctx} {σ : Ty} {W : C}
    (h : B.W₀ ⟶ W) (g : IEnv (B.Dom W) Γ)
    (b : Formula Signature.pure (σ :: Γ)) (Q : B.Dom W (.rel (.arr σ .t)))
    (he : B.sem h (.lam b) g = B.incl (.arr σ .t) W Q)
    (x : B.Dom W σ) :
    B.Holds h b (.cons x g) ↔ prof B Q (𝟙 W) (x, PUnit.unit) := by
  simpa only [Category.comp_id, B.push_id] using
    holds_lambda_body_at M h g b Q he (𝟙 W) x

theorem holds_formulaUnaryWP {Γ : Ctx} {σ : Ty} {W : C}
    (h : B.W₀ ⟶ W) (g : IEnv (B.Dom W) Γ)
    (b : Formula Signature.pure (σ :: Γ)) (Q : B.Dom W (.rel (.arr σ .t)))
    (he : B.sem h (.lam b) g = B.incl (.arr σ .t) W Q) :
    B.Holds h (formulaUnaryWP b) g ↔ WPData B Q := by
  simp only [formulaUnaryWP, B.holds_forall M, B.holds_imp M,
    B.holds_box M, B.push_cons,
    holds_lambda_body_here M h g b Q he, holds_lambda_body_at M h g b Q he]
  constructor
  · intro hh a ha V k
    obtain ⟨x, u⟩ := a
    cases u
    exact hh x ha k
  · intro hh x hx V k
    exact hh (x, PUnit.unit) hx k

theorem holds_formulaUnaryWI {Γ : Ctx} {σ : Ty} {W : C}
    (h : B.W₀ ⟶ W) (g : IEnv (B.Dom W) Γ)
    (b : Formula Signature.pure (σ :: Γ)) (Q : B.Dom W (.rel (.arr σ .t)))
    (he : B.sem h (.lam b) g = B.incl (.arr σ .t) W Q) :
    B.Holds h (formulaUnaryWI b) g ↔ WIData B Q := by
  simp only [formulaUnaryWI, B.holds_forall M, B.holds_imp M,
    B.holds_box M, B.push_cons, holds_formulaSkip M, holds_test_app M,
    holds_lambda_body_here M h g b Q he, holds_lambda_body_at M h g b Q he,
    prof_map M, Category.comp_id]
  constructor
  · intro hh Z hZ
    rintro ⟨V, ⟨x, u⟩, k⟩ hx
    cases u
    exact hh Z (fun x hx V k => hZ (x, PUnit.unit) hx k) k x hx
  · intro hh Z hZ V k x hx
    apply hh Z _ hx
    intro a ha U j
    obtain ⟨y, u⟩ := a
    cases u
    exact hZ y ha j

theorem holds_formulaUnaryWeak {Γ : Ctx} {σ : Ty} {W : C}
    (h : B.W₀ ⟶ W) (g : IEnv (B.Dom W) Γ)
    (b : Formula Signature.pure (σ :: Γ)) (Q : B.Dom W (.rel (.arr σ .t)))
    (he : B.sem h (.lam b) g = B.incl (.arr σ .t) W Q) :
    B.Holds h (formulaUnaryWeak b) g ↔ WeakData B Q := by
  rw [formulaUnaryWeak, B.holds_conj M,
    holds_formulaUnaryWP M h g b Q he, holds_formulaUnaryWI M h g b Q he]
  rfl

theorem holds_formulaUnaryRigid {Γ : Ctx} {σ : Ty} {W : C}
    (h : B.W₀ ⟶ W) (g : IEnv (B.Dom W) Γ)
    (b : Formula Signature.pure (σ :: Γ)) (Q : B.Dom W (.rel (.arr σ .t)))
    (he : B.sem h (.lam b) g = B.incl (.arr σ .t) W Q) :
    B.Holds h (formulaUnaryRigid b) g ↔ RigidData B Q := by
  simp only [formulaUnaryRigid, B.holds_conj M, B.holds_box M]
  constructor
  · rintro ⟨hp, hi⟩ V k
    exact ⟨(holds_formulaUnaryWP M (h ≫ k) (B.push k g) b _
      (sem_eq_transport M h (.lam b) g Q he k)).1 (hp k),
      (holds_formulaUnaryWI M (h ≫ k) (B.push k g) b _
        (sem_eq_transport M h (.lam b) g Q he k)).1 (hi k)⟩
  · intro hr
    exact ⟨fun {V} k => (holds_formulaUnaryWP M (h ≫ k) (B.push k g) b _
      (sem_eq_transport M h (.lam b) g Q he k)).2 (hr k).1,
      fun {V} k => (holds_formulaUnaryWI M (h ≫ k) (B.push k g) b _
        (sem_eq_transport M h (.lam b) g Q he k)).2 (hr k).2⟩

theorem quoted_rigidPower_eq (ρ : RTy) :
    P.RigidPower.quoted ρ =
      Term.forall' (σ := .rel ρ) (Term.imp (formulaRigid (.var .zero))
        (formulaUnaryRigid (rigidPowerBody (.var .zero)))) := by
  rfl

theorem holds_rigidPower_iff {W : C} (h : B.W₀ ⟶ W) (ρ : RTy) :
    B.Holds h (P.RigidPower.quoted ρ) .nil ↔
      ∀ F : B.Dom W (.rel ρ), RigidData B F → RigidData B (rigidPowerEntity M h F) := by
  rw [quoted_rigidPower_eq M]
  simp only [B.holds_forall M, B.holds_imp M]
  apply forall_congr'
  intro F
  rw [holds_formulaRigid M h (.cons F .nil) (.var .zero) F rfl]
  rw [holds_formulaUnaryRigid M h (.cons F .nil) (rigidPowerBody (.var .zero))
    (rigidPowerEntity M h F) (incl_termEntity M h _ _).symm]

end
end Classicism.Meta.Intensional.GenRigid
