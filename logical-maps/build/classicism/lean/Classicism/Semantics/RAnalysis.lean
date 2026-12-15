import Classicism.Certified.Analysis
import Classicism.Semantics.RArithmetic

/-!
# Real number structures inside an intensional action model

The analysis half of `Semantics/RArithmetic.lean`: the semantic value, in any intensional action
model of the pure language, of the quoted `Real_σ(𝔑)` (`realF`), of the structure's `Sum` and
`Prod`, and of the analytical sentences `SForm.read`. Where the model is extensionally full at a
world, a real number structure there is standard: its numbers are the closure of its zero under
its successor, a copy of `ℕ` (`RealS.num`, `RealS.num_injective`, `RealS.eq_num`), its reals with
membership a copy of the sets of natural numbers (`RealS.reals`, `RealS.reals_injOn`,
`RealS.reals_surj`), and its `Sum` and `Prod` the graphs of `+` and `·` (`holds_sumRead`,
`holds_prodRead`). An analytical sentence then holds of the structure iff it holds in the standard
model of second-order arithmetic under full semantics (`SForm.Std`, `holds_read`). So the Necessity
of Second-Order Analysis holds where every reachable world is extensionally full
(`holds_necessityOfSecondOrderAnalysis`).

Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 12 December 2026, branch
`cloud/r1-arithmetic-models`.
-/

namespace Classicism.Meta.Intensional.RAnal

open CategoryTheory Classicism.Meta Classicism.Meta.Intensional.Premodel
open Classicism.Meta.Intensional.RArith.Sem (ExtFullAt rext apply_sem_lam exists_rel)

/-! ### The standard model of second-order arithmetic -/

/-- The values of a sort: natural numbers, and sets of them. -/
abbrev SortVal : ASort → Type
  | .num => ℕ
  | .real => Set ℕ

/-- Tuples of values of the given sorts. -/
abbrev SArgs : List ASort → Type
  | [] => PUnit
  | s :: l => SortVal s × SArgs l

/-- The values of a kind of variable: a number, a set of numbers, or a relation on tuples of the
relation's sorts (full second-order semantics). -/
abbrev SVal : AKind → Type
  | .ind s => SortVal s
  | .rel s l => SArgs (s :: l) → Prop

/-- An assignment of standard values to variables of the kinds `K`. -/
inductive SEnv : List AKind → Type
  | nil : SEnv []
  | cons {k : AKind} {K : List AKind} : SVal k → SEnv K → SEnv (k :: K)

/-- The value of a variable. -/
def SEnv.get : ∀ {K : List AKind} {k : AKind}, SEnv K → AVar K k → SVal k
  | _, _, .cons x _, .zero => x
  | _, _, .cons _ e, .succ v => SEnv.get e v

/-- The value of a term. -/
def tsval {K : List AKind} (e : SEnv K) : ∀ {s : ASort}, ATerm' K s → SortVal s
  | _, .zero => (0 : ℕ)
  | _, .num v => e.get v
  | _, .real v => e.get v

/-- The values of a tuple of terms. -/
def asval {K : List AKind} (e : SEnv K) : ∀ {l : List ASort}, AArgs K l → SArgs l
  | _, .nil => PUnit.unit
  | _, .cons a as => (tsval e a, asval e as)

/-- **Truth of an analytical formula in the standard model** of second-order arithmetic, under
full semantics. -/
def Std : ∀ {K : List AKind}, SForm K → SEnv K → Prop
  | _, .succ m n, e => (tsval e n : ℕ) = (tsval e m : ℕ) + 1
  | _, .sum m n k, e => (tsval e m : ℕ) + (tsval e n : ℕ) = (tsval e k : ℕ)
  | _, .prod m n k, e => (tsval e m : ℕ) * (tsval e n : ℕ) = (tsval e k : ℕ)
  | _, .mem n x, e => (tsval e n : ℕ) ∈ (tsval e x : Set ℕ)
  | _, .eqN m n, e => (tsval e m : ℕ) = (tsval e n : ℕ)
  | _, .eqR x y, e => (tsval e x : Set ℕ) = (tsval e y : Set ℕ)
  | _, .app (s := s) (l := l) R as, e => (e.get R : SArgs (s :: l) → Prop) (asval e as)
  | _, .neg φ, e => ¬ Std φ e
  | _, .disj φ ψ, e => Std φ e ∨ Std ψ e
  | _, .conj φ ψ, e => Std φ e ∧ Std ψ e
  | _, .allN φ, e => ∀ n : ℕ, Std φ (.cons (k := .ind .num) n e)
  | _, .allR φ, e => ∀ x : Set ℕ, Std φ (.cons (k := .ind .real) x e)
  | _, .allRel s l φ, e => ∀ P : SArgs (s :: l) → Prop, Std φ (.cons (k := .rel s l) P e)

/-! ### `Real_σ(𝔑)` read at a world -/

namespace Sem

variable {C : Type} [SmallCategory C] {B : Premodel Signature.pure C} (M : B.IsModel)

/-- The assignment of a structure to the structure variables. -/
abbrev strEnv {W : C} {σ : Ty} (n : B.Dom W (tP σ)) (z : B.Dom W σ)
    (s : B.Dom W (.rel (.arr σ (.arr σ .t)))) (x : B.Dom W (tP σ))
    (e : B.Dom W (.rel (.arr σ (.arr σ .t)))) : IEnv (B.Dom W) (strCtx σ) :=
  .cons e (.cons x (.cons s (.cons z (.cons n .nil))))

/-- `Real_σ(N, 0, S, X, E)` read at a world, its quantifiers over properties ranging over the
domain there. -/
structure RealS {W : C} {σ : Ty} (n : B.Dom W (tP σ)) (z : B.Dom W σ)
    (s : B.Dom W (.rel (.arr σ (.arr σ .t)))) (x : B.Dom W (tP σ))
    (e : B.Dom W (.rel (.arr σ (.arr σ .t)))) : Prop where
  zero_mem : z ∈ pext n
  succ_num : ∀ a b, (a, b) ∈ rext s → a ∈ pext n ∧ b ∈ pext n
  succ_ex : ∀ a, a ∈ pext n → ∃ b, (a, b) ∈ rext s ∧ ∀ b', (a, b') ∈ rext s → b' = b
  zero_not : ∀ a, (a, z) ∉ rext s
  succ_inj : ∀ a a' b, (a, b) ∈ rext s → (a', b) ∈ rext s → a = a'
  ind : ∀ Y : B.Dom W (tP σ), z ∈ pext Y → (∀ a b, a ∈ pext Y → (a, b) ∈ rext s → b ∈ pext Y) →
    ∀ b, b ∈ pext n → b ∈ pext Y
  mem_sorts : ∀ a y, (a, y) ∈ rext e → a ∈ pext n ∧ y ∈ pext x
  ext : ∀ y y', y ∈ pext x → y' ∈ pext x →
    (∀ a, ((a, y) ∈ rext e → (a, y') ∈ rext e) ∧ ((a, y') ∈ rext e → (a, y) ∈ rext e)) → y = y'
  full : ∀ Y : B.Dom W (tP σ), ∃ y, y ∈ pext x ∧ ∀ a, a ∈ pext n →
    ((a, y) ∈ rext e → a ∈ pext Y) ∧ (a ∈ pext Y → (a, y) ∈ rext e)

include M in
/-- **`Real_σ(𝔑)` holds at a world iff its clauses do there.** -/
theorem holds_realF {W : C} (h : B.W₀ ⟶ W) (σ : Ty) (n : B.Dom W (tP σ)) (z : B.Dom W σ)
    (s : B.Dom W (.rel (.arr σ (.arr σ .t)))) (x : B.Dom W (tP σ))
    (e : B.Dom W (.rel (.arr σ (.arr σ .t)))) :
    B.Holds h (realF σ) (strEnv n z s x e) → RealS n z s x e := by
  rw [realF, B.holds_app h _ _ _ (a' := e) rfl]
  show _ ∈ B.apply (B.apply (B.apply (B.apply (B.sem h (Anal.Real.term σ).close _)
    (B.Incl _ W n)) (B.Incl _ W z)) (B.Incl _ W s)) (B.Incl _ W x) → _
  rw [B.sem_close]
  unfold Anal.Real.term
  rw [apply_sem_lam, apply_sem_lam, apply_sem_lam, apply_sem_lam, B.mem_sem_lam,
    Category.comp_id, B.push_id]
  change B.Holds h _ _ → _
  simp only [B.holds_forall M, B.holds_imp M, B.holds_exists M, B.holds_conj M, B.holds_neg M,
    holds_app_var2, holds_app_var1, holds_eq_var M, IEnv.get]
  rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩


/-- Extensional fullness gives a property with any extension. -/
theorem exists_prop {W : C} (hE : ExtFullAt (B := B) W) {τ : Ty} (P : B.Dom W τ → Prop) :
    ∃ Y : B.Dom W (tP τ), ∀ a, a ∈ pext Y ↔ P a := by
  obtain ⟨Y, hY⟩ := hE (.arr τ .t) {a | P a.1}
  refine ⟨Y, fun a => ?_⟩
  show (a, PUnit.unit) ∈ (B.incl _ W Y).ext' B.inner ↔ _
  rw [hY]
  rfl

namespace RealS

variable {W : C} {σ : Ty} {n : B.Dom W (tP σ)} {z : B.Dom W σ}
  {s : B.Dom W (.rel (.arr σ (.arr σ .t)))} {x : B.Dom W (tP σ)}
  {e : B.Dom W (.rel (.arr σ (.arr σ .t)))}

open Classical in
/-- The successor of a number. -/
noncomputable def next (hR : RealS n z s x e) (a : B.Dom W σ) : B.Dom W σ :=
  if ha : a ∈ pext n then Classical.choose (hR.succ_ex a ha) else a

/-- The `k`-th number of the structure. -/
noncomputable def num (hR : RealS n z s x e) : ℕ → B.Dom W σ
  | 0 => z
  | k + 1 => hR.next (num hR k)

theorem next_spec (hR : RealS n z s x e) {a : B.Dom W σ} (ha : a ∈ pext n) :
    (a, hR.next a) ∈ rext s ∧ ∀ b', (a, b') ∈ rext s → b' = hR.next a := by
  unfold next
  rw [dif_pos ha]
  exact Classical.choose_spec (hR.succ_ex a ha)

theorem num_mem (hR : RealS n z s x e) : ∀ k, hR.num k ∈ pext n
  | 0 => hR.zero_mem
  | k + 1 => (hR.succ_num _ _ (hR.next_spec (num_mem hR k)).1).2

theorem num_succ (hR : RealS n z s x e) (k : ℕ) : (hR.num k, hR.num (k + 1)) ∈ rext s :=
  (hR.next_spec (hR.num_mem k)).1

theorem succ_eq (hR : RealS n z s x e) {k : ℕ} {b : B.Dom W σ} (hb : (hR.num k, b) ∈ rext s) : b = hR.num (k + 1) :=
  (hR.next_spec (hR.num_mem k)).2 b hb

/-- The numbers are pairwise distinct. -/
theorem num_injective (hR : RealS n z s x e) : Function.Injective hR.num := by
  intro a
  induction a with
  | zero =>
    intro b hb
    cases b with
    | zero => rfl
    | succ b =>
      have := hR.num_succ b
      rw [← hb] at this
      exact absurd this (hR.zero_not _)
  | succ a ih =>
    intro b hb
    cases b with
    | zero =>
      have := hR.num_succ a
      rw [hb] at this
      exact absurd this (hR.zero_not _)
    | succ b =>
      have h2 := hR.num_succ b
      rw [← hb] at h2
      exact congrArg _ (ih (hR.succ_inj _ _ _ (hR.num_succ a) h2))

/-- **Where the model is extensionally full, every number of the structure is one of the
`num k`**: their range is a property, which contains zero and is closed under successor. -/
theorem eq_num (hR : RealS n z s x e) (hE : ExtFullAt (B := B) W) {b : B.Dom W σ} (hb : b ∈ pext n) :
    ∃ k, b = hR.num k := by
  obtain ⟨Y, hY⟩ := exists_prop hE (fun a => ∃ k, a = hR.num k)
  refine (hY b).1 (hR.ind Y ((hY z).2 ⟨0, rfl⟩) (fun a b ha hab => ?_) b hb)
  obtain ⟨k, rfl⟩ := (hY a).1 ha
  exact (hY b).2 ⟨k + 1, hR.succ_eq hab⟩

/-- The set of numbers that are members of a real. -/
def reals (hR : RealS n z s x e) (y : B.Dom W σ) : Set ℕ := {k | (hR.num k, y) ∈ rext e}

theorem reals_injOn (hR : RealS n z s x e) (hE : ExtFullAt (B := B) W) {y y' : B.Dom W σ} (hy : y ∈ pext x)
    (hy' : y' ∈ pext x) (he : hR.reals y = hR.reals y') : y = y' := by
  refine hR.ext y y' hy hy' fun a => ⟨fun ha => ?_, fun ha => ?_⟩
  · obtain ⟨k, rfl⟩ := hR.eq_num hE (hR.mem_sorts _ _ ha).1
    have : k ∈ hR.reals y' := he ▸ ha
    exact this
  · obtain ⟨k, rfl⟩ := hR.eq_num hE (hR.mem_sorts _ _ ha).1
    have : k ∈ hR.reals y := he.symm ▸ ha
    exact this

theorem reals_surj (hR : RealS n z s x e) (hE : ExtFullAt (B := B) W) (T : Set ℕ) :
    ∃ y, y ∈ pext x ∧ hR.reals y = T := by
  obtain ⟨Y, hY⟩ := exists_prop hE (fun a => ∃ k ∈ T, a = hR.num k)
  obtain ⟨y, hy, hfull⟩ := hR.full Y
  refine ⟨y, hy, Set.ext fun k => ?_⟩
  constructor
  · intro hk
    obtain ⟨k', hk', e'⟩ := (hY _).1 ((hfull _ (hR.num_mem k)).1 hk)
    exact hR.num_injective e' ▸ hk'
  · intro hk
    exact (hfull _ (hR.num_mem k)).2 ((hY _).2 ⟨k, hk, rfl⟩)

/-- The real with the given members. -/
noncomputable def realOf (hR : RealS n z s x e) (hE : ExtFullAt (B := B) W) (T : Set ℕ) : B.Dom W σ :=
  Classical.choose (hR.reals_surj hE T)

theorem realOf_mem (hR : RealS n z s x e) (hE : ExtFullAt (B := B) W) (T : Set ℕ) : hR.realOf hE T ∈ pext x :=
  (Classical.choose_spec (hR.reals_surj hE T)).1

theorem reals_realOf (hR : RealS n z s x e) (hE : ExtFullAt (B := B) W) (T : Set ℕ) : hR.reals (hR.realOf hE T) = T :=
  (Classical.choose_spec (hR.reals_surj hE T)).2

theorem realOf_reals (hR : RealS n z s x e) (hE : ExtFullAt (B := B) W) {y : B.Dom W σ} (hy : y ∈ pext x) :
    hR.realOf hE (hR.reals y) = y :=
  hR.reals_injOn hE (hR.realOf_mem hE _) hy (hR.reals_realOf hE _)

end RealS

/-! ### The structure's `Sum` and `Prod` -/

/-- `Sum_𝔑(m, n, k)` read at a world. -/
def SumS {W : C} {σ : Ty} (z : B.Dom W σ) (s : B.Dom W (.rel (.arr σ (.arr σ .t))))
    (m n k : B.Dom W σ) : Prop :=
  ∀ R : B.Dom W (.rel (.arr σ (.arr σ .t))), (z, m) ∈ rext R →
    (∀ i j i' j', (i, j) ∈ rext R ∧ (i, i') ∈ rext s ∧ (j, j') ∈ rext s → (i', j') ∈ rext R) →
    (n, k) ∈ rext R

/-- `Prod_𝔑(m, n, k)` read at a world. -/
def ProdS {W : C} {σ : Ty} (z : B.Dom W σ) (s : B.Dom W (.rel (.arr σ (.arr σ .t))))
    (m n k : B.Dom W σ) : Prop :=
  ∀ R : B.Dom W (.rel (.arr σ (.arr σ .t))), (z, z) ∈ rext R →
    (∀ i j i' j', (i, j) ∈ rext R ∧ (i, i') ∈ rext s ∧ SumS z s m j j' → (i', j') ∈ rext R) →
    (n, k) ∈ rext R

include M in
theorem holds_sum_app {Γ : Ctx} {W : C} (h : B.W₀ ⟶ W) (σ : Ty) (g : IEnv (B.Dom W) Γ)
    (t₁ : Term Signature.pure Γ σ) (t₂ : Term Signature.pure Γ (.rel (.arr σ (.arr σ .t))))
    (t₃ t₄ t₅ : Term Signature.pure Γ σ) {z : B.Dom W σ} {s : B.Dom W (.rel (.arr σ (.arr σ .t)))}
    {m n k : B.Dom W σ} (h₁ : B.Incl _ W z = B.sem h t₁ g) (h₂ : B.Incl _ W s = B.sem h t₂ g)
    (h₃ : B.Incl _ W m = B.sem h t₃ g) (h₄ : B.Incl _ W n = B.sem h t₄ g)
    (h₅ : B.Incl _ W k = B.sem h t₅ g) :
    B.Holds h (.app (.app (.app (.app (.app (Anal.Sum.term σ).close t₁) t₂) t₃) t₄) t₅) g ↔
      SumS z s m n k := by
  rw [B.holds_app h g _ _ h₅]
  show _ ∈ B.apply (B.apply (B.apply (B.apply (B.sem h (Anal.Sum.term σ).close g)
    (B.sem h t₁ g)) (B.sem h t₂ g)) (B.sem h t₃ g)) (B.sem h t₄ g) ↔ _
  rw [B.sem_close, ← h₁, ← h₂, ← h₃, ← h₄]
  unfold Anal.Sum.term
  rw [apply_sem_lam, apply_sem_lam, apply_sem_lam, apply_sem_lam, B.mem_sem_lam,
    Category.comp_id, B.push_id]
  change B.Holds h _ _ ↔ _
  simp only [B.holds_forall M, B.holds_imp M, B.holds_conj M, holds_app_var2, IEnv.get]
  exact Iff.rfl

include M in
theorem holds_prod_app {Γ : Ctx} {W : C} (h : B.W₀ ⟶ W) (σ : Ty) (g : IEnv (B.Dom W) Γ)
    (t₁ : Term Signature.pure Γ σ) (t₂ : Term Signature.pure Γ (.rel (.arr σ (.arr σ .t))))
    (t₃ t₄ t₅ : Term Signature.pure Γ σ) {z : B.Dom W σ} {s : B.Dom W (.rel (.arr σ (.arr σ .t)))}
    {m n k : B.Dom W σ} (h₁ : B.Incl _ W z = B.sem h t₁ g) (h₂ : B.Incl _ W s = B.sem h t₂ g)
    (h₃ : B.Incl _ W m = B.sem h t₃ g) (h₄ : B.Incl _ W n = B.sem h t₄ g)
    (h₅ : B.Incl _ W k = B.sem h t₅ g) :
    B.Holds h (.app (.app (.app (.app (.app (Anal.Prod.term σ).close t₁) t₂) t₃) t₄) t₅) g ↔
      ProdS z s m n k := by
  rw [B.holds_app h g _ _ h₅]
  show _ ∈ B.apply (B.apply (B.apply (B.apply (B.sem h (Anal.Prod.term σ).close g)
    (B.sem h t₁ g)) (B.sem h t₂ g)) (B.sem h t₃ g)) (B.sem h t₄ g) ↔ _
  rw [B.sem_close, ← h₁, ← h₂, ← h₃, ← h₄]
  unfold Anal.Prod.term
  rw [apply_sem_lam, apply_sem_lam, apply_sem_lam, apply_sem_lam, B.mem_sem_lam,
    Category.comp_id, B.push_id]
  change B.Holds h _ _ ↔ _
  simp only [B.holds_forall M, B.holds_imp M, B.holds_conj M, holds_app_var2, IEnv.get]
  exact Iff.rfl

namespace RealS

variable {W : C} {σ : Ty} {n : B.Dom W (tP σ)} {z : B.Dom W σ}
  {s : B.Dom W (.rel (.arr σ (.arr σ .t)))} {x : B.Dom W (tP σ)}
  {e : B.Dom W (.rel (.arr σ (.arr σ .t)))}

theorem sum_num (hR : RealS n z s x e) (hE : ExtFullAt (B := B) W) (a b : ℕ) (y : B.Dom W σ) :
    SumS z s (hR.num a) (hR.num b) y ↔ y = hR.num (a + b) := by
  constructor
  · intro H
    obtain ⟨R, hRel⟩ := exists_rel hE (fun p q => ∃ i, p = hR.num i ∧ q = hR.num (a + i))
    have := H R ((hRel _ _).2 ⟨0, rfl, rfl⟩) (fun i j i' j' ⟨hij, hi, hj⟩ => by
      obtain ⟨p, rfl, rfl⟩ := (hRel _ _).1 hij
      exact (hRel _ _).2 ⟨p + 1, hR.succ_eq hi, hR.succ_eq hj⟩)
    obtain ⟨i, e1, rfl⟩ := (hRel _ _).1 this
    rw [hR.num_injective e1]
  · rintro rfl R h0 hc
    have key : ∀ i, (hR.num i, hR.num (a + i)) ∈ rext R := by
      intro i
      induction i with
      | zero => exact h0
      | succ i ih => exact hc _ _ _ _ ⟨ih, hR.num_succ i, hR.num_succ (a + i)⟩
    exact key b

theorem prod_num (hR : RealS n z s x e) (hE : ExtFullAt (B := B) W) (a b : ℕ) (y : B.Dom W σ) :
    ProdS z s (hR.num a) (hR.num b) y ↔ y = hR.num (a * b) := by
  constructor
  · intro H
    obtain ⟨R, hRel⟩ := exists_rel hE (fun p q => ∃ i, p = hR.num i ∧ q = hR.num (a * i))
    have := H R ((hRel _ _).2 ⟨0, rfl, rfl⟩) (fun i j i' j' ⟨hij, hi, hs⟩ => by
      obtain ⟨p, rfl, rfl⟩ := (hRel _ _).1 hij
      refine (hRel _ _).2 ⟨p + 1, hR.succ_eq hi, ?_⟩
      rw [(hR.sum_num hE a (a * p) j').1 hs, Nat.mul_succ, Nat.add_comm])
    obtain ⟨i, e1, rfl⟩ := (hRel _ _).1 this
    rw [hR.num_injective e1]
  · rintro rfl R h0 hc
    have key : ∀ i, (hR.num i, hR.num (a * i)) ∈ rext R := by
      intro i
      induction i with
      | zero => exact h0
      | succ i ih =>
        exact hc _ _ _ _ ⟨ih, hR.num_succ i,
          (hR.sum_num hE a (a * i) _).2 (by rw [Nat.mul_succ, Nat.add_comm])⟩
    exact key b

end RealS


/-! ### Analytical formulas read at a world -/

namespace RealS

variable {W : C} {σ : Ty} {n : B.Dom W (tP σ)} {z : B.Dom W σ}
  {s : B.Dom W (.rel (.arr σ (.arr σ .t)))} {x : B.Dom W (tP σ)}
  {e : B.Dom W (.rel (.arr σ (.arr σ .t)))}

/-- The structure's entity standing for a standard value. -/
noncomputable def embed (hR : RealS n z s x e) (hE : ExtFullAt (B := B) W) :
    ∀ {so : ASort}, SortVal so → B.Dom W σ
  | .num, k => hR.num k
  | .real, T => hR.realOf hE T

/-- The structure's tuple standing for a standard tuple. -/
noncomputable def embArgs (hR : RealS n z s x e) (hE : ExtFullAt (B := B) W) :
    ∀ (l : List ASort), SArgs l → Args B.inner (naryR σ l.length) W
  | [], _ => PUnit.unit
  | _ :: l, v => (hR.embed hE v.1, hR.embArgs hE l v.2)

theorem embed_injective (hR : RealS n z s x e) (hE : ExtFullAt (B := B) W) :
    ∀ {so : ASort} (a b : SortVal so), hR.embed hE a = hR.embed hE b → a = b
  | .num, a, b, h => hR.num_injective h
  | .real, a, b, h => by
    have := congrArg hR.reals h
    rwa [embed, embed, hR.reals_realOf hE, hR.reals_realOf hE] at this

theorem embArgs_injective (hR : RealS n z s x e) (hE : ExtFullAt (B := B) W) :
    ∀ (l : List ASort) (a b : SArgs l), hR.embArgs hE l a = hR.embArgs hE l b → a = b
  | [], _, _, _ => rfl
  | _ :: l, ⟨a, as⟩, ⟨b, bs⟩, h => by
    have h' : ((hR.embed hE a, hR.embArgs hE l as) : B.Dom W σ × Args B.inner (naryR σ l.length) W) =
        (hR.embed hE b, hR.embArgs hE l bs) := h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h'
    rw [hR.embed_injective hE a b h1, hR.embArgs_injective hE l as bs h2]

/-- The model's assignment corresponds to the standard one: structure variables to the structure,
number variables to `num k`, real variables to reals with the given members, relation variables
to relations whose extension on the structure's tuples is the given relation. -/
def Corr (hR : RealS n z s x e) (hE : ExtFullAt (B := B) W) :
    ∀ {K : List AKind}, IEnv (B.Dom W) (actx σ K) → SEnv K → Prop
  | [], g, .nil => g = strEnv n z s x e
  | .ind .num :: _, .cons y g, .cons v ε => y = hR.num v ∧ Corr hR hE g ε
  | .ind .real :: _, .cons y g, .cons v ε => y ∈ pext x ∧ hR.reals y = v ∧ Corr hR hE g ε
  | .rel so l :: _, .cons y g, .cons P ε =>
    (∀ a, P a ↔ hR.embArgs hE (so :: l) a ∈
      (B.incl (naryR σ (l.length + 1)) W y).ext' B.inner) ∧ Corr hR hE g ε

theorem corr_str (hR : RealS n z s x e) (hE : ExtFullAt (B := B) W) :
    ∀ {K : List AKind} (g : IEnv (B.Dom W) (actx σ K)) (ε : SEnv K), Corr hR hE g ε →
      ∀ {τ : Ty} (v : Var (strCtx σ) τ), g.get (AVar.str K v) = (strEnv n z s x e).get v
  | [], g, .nil, hc, _, v => by rw [show g = _ from hc]; rfl
  | .ind .num :: K, .cons _ g, .cons _ ε, hc, _, v => corr_str hR hE g ε hc.2 v
  | .ind .real :: K, .cons _ g, .cons _ ε, hc, _, v => corr_str hR hE g ε hc.2.2 v
  | .rel _ _ :: K, .cons _ g, .cons _ ε, hc, _, v => corr_str hR hE g ε hc.2 v

theorem corr_num (hR : RealS n z s x e) (hE : ExtFullAt (B := B) W) :
    ∀ {K : List AKind} (g : IEnv (B.Dom W) (actx σ K)) (ε : SEnv K), Corr hR hE g ε →
      ∀ v : AVar K (.ind .num), g.get (v.read σ) = hR.num (ε.get v)
  | .ind .num :: _, .cons _ _, .cons _ _, hc, .zero => hc.1
  | .ind .num :: _, .cons _ g, .cons _ ε, hc, .succ v => corr_num hR hE g ε hc.2 v
  | .ind .real :: _, .cons _ g, .cons _ ε, hc, .succ v => corr_num hR hE g ε hc.2.2 v
  | .rel _ _ :: _, .cons _ g, .cons _ ε, hc, .succ v => corr_num hR hE g ε hc.2 v

theorem corr_real (hR : RealS n z s x e) (hE : ExtFullAt (B := B) W) :
    ∀ {K : List AKind} (g : IEnv (B.Dom W) (actx σ K)) (ε : SEnv K), Corr hR hE g ε →
      ∀ v : AVar K (.ind .real), g.get (v.read σ) ∈ pext x ∧ hR.reals (g.get (v.read σ)) = ε.get v
  | .ind .real :: _, .cons _ _, .cons _ _, hc, .zero => ⟨hc.1, hc.2.1⟩
  | .ind .num :: _, .cons _ g, .cons _ ε, hc, .succ v => corr_real hR hE g ε hc.2 v
  | .ind .real :: _, .cons _ g, .cons _ ε, hc, .succ v => corr_real hR hE g ε hc.2.2 v
  | .rel _ _ :: _, .cons _ g, .cons _ ε, hc, .succ v => corr_real hR hE g ε hc.2 v

theorem corr_rel (hR : RealS n z s x e) (hE : ExtFullAt (B := B) W) {so : ASort} {l : List ASort} :
    ∀ {K : List AKind} (g : IEnv (B.Dom W) (actx σ K)) (ε : SEnv K), Corr hR hE g ε →
      ∀ v : AVar K (.rel so l), ∀ a, (ε.get v : SArgs (so :: l) → Prop) a ↔
        hR.embArgs hE (so :: l) a ∈ (B.incl (naryR σ (l.length + 1)) W (g.get (v.read σ))).ext' B.inner
  | .rel _ _ :: _, .cons _ _, .cons _ _, hc, .zero => hc.1
  | .ind .num :: _, .cons _ g, .cons _ ε, hc, .succ v => corr_rel hR hE g ε hc.2 v
  | .ind .real :: _, .cons _ g, .cons _ ε, hc, .succ v => corr_rel hR hE g ε hc.2.2 v
  | .rel _ _ :: _, .cons _ g, .cons _ ε, hc, .succ v => corr_rel hR hE g ε hc.2 v

end RealS


theorem mem_sem_app_term {Γ : Ctx} {W : C} (h : B.W₀ ⟶ W) (g : IEnv (B.Dom W) Γ) {σ : Ty} {ρ : RTy}
    (F : Term Signature.pure Γ (.rel (.arr σ ρ))) (t : Term Signature.pure Γ σ) {y : B.Dom W σ}
    (hy : B.Incl σ W y = B.sem h t g) (a : Args B.inner ρ W) :
    (⟨W, a, 𝟙 W⟩ : Tuple B.inner ρ W) ∈ B.sem h (.app F t) g ↔
      (⟨W, (y, a), 𝟙 W⟩ : Tuple B.inner (.arr σ ρ) W) ∈ B.sem h F g := by
  show _ ∈ B.apply (B.sem h F g) (B.sem h t g) ↔ _
  rw [← hy, B.apply_Incl, Intension.mem_app, Functor.map_id_apply]

namespace RealS

variable {W : C} {σ : Ty} {n : B.Dom W (tP σ)} {z : B.Dom W σ}
  {s : B.Dom W (.rel (.arr σ (.arr σ .t)))} {x : B.Dom W (tP σ)}
  {e : B.Dom W (.rel (.arr σ (.arr σ .t)))}

theorem sem_str (hR : RealS n z s x e) (hE : ExtFullAt (B := B) W) {K : List AKind}
    {g : IEnv (B.Dom W) (actx σ K)} {ε : SEnv K} (hc : Corr hR hE g ε) (h : B.W₀ ⟶ W) {τ : Ty}
    (v : Var (strCtx σ) τ) :
    B.sem h (.var (AVar.str K v)) g = B.Incl τ W ((strEnv n z s x e).get v) := by
  show B.Incl τ W (g.get (AVar.str K v)) = _
  rw [corr_str hR hE g ε hc v]

/-- The value of a term is the entity standing for its standard value. -/
theorem incl_term (hR : RealS n z s x e) (hE : ExtFullAt (B := B) W) {K : List AKind}
    {g : IEnv (B.Dom W) (actx σ K)} {ε : SEnv K} (hc : Corr hR hE g ε) (h : B.W₀ ⟶ W) :
    ∀ {so : ASort} (t : ATerm' K so), B.Incl σ W (hR.embed hE (tsval ε t)) = B.sem h (t.read σ) g
  | _, .zero => (sem_str hR hE hc h Str.vZ).symm
  | _, .num v => congrArg (B.Incl σ W) (corr_num hR hE g ε hc v).symm
  | _, .real v => by
    obtain ⟨hm, hr⟩ := corr_real hR hE g ε hc v
    have e2 : hR.realOf hE (ε.get v) = g.get (v.read σ) := by
      rw [← hr]; exact hR.realOf_reals hE hm
    exact congrArg (B.Incl σ W) e2

/-- A relation applied to a tuple of terms holds iff the relation's value holds of the tuple
standing for the terms' standard values. -/
theorem holds_apply (hR : RealS n z s x e) (hE : ExtFullAt (B := B) W) {K : List AKind}
    {g : IEnv (B.Dom W) (actx σ K)} {ε : SEnv K} (hc : Corr hR hE g ε) (h : B.W₀ ⟶ W) :
    ∀ {l : List ASort} (F : Term Signature.pure (actx σ K) (naryR σ l.length)) (as : AArgs K l),
      B.Holds h (AArgs.apply σ F as) g ↔
        (⟨W, hR.embArgs hE l (asval ε as), 𝟙 W⟩ : Tuple B.inner (naryR σ l.length) W) ∈ B.sem h F g
  | _, _, .nil => Iff.rfl
  | _ :: l, F, .cons a as =>
    (holds_apply hR hE hc h (l := l) (.app F (a.read σ)) as).trans
      (mem_sem_app_term h g (ρ := naryR σ l.length) F (a.read σ) (incl_term hR hE hc h a) _)

theorem holds_succ (hR : RealS n z s x e) (a b : ℕ) :
    (hR.num a, hR.num b) ∈ rext s ↔ b = a + 1 := by
  constructor
  · intro H
    exact hR.num_injective (hR.succ_eq H)
  · rintro rfl
    exact hR.num_succ a

include M in
/-- **An analytical formula holds of a real number structure at a world where the model is
extensionally full, under corresponding assignments, iff it holds in the standard model.** -/
theorem holds_read (hR : RealS n z s x e) (hE : ExtFullAt (B := B) W) (h : B.W₀ ⟶ W) :
    ∀ {K : List AKind} (φ : SForm K) (g : IEnv (B.Dom W) (actx σ K)) (ε : SEnv K),
      Corr hR hE g ε → (B.Holds h (φ.read σ) g ↔ Std φ ε)
  | K, .succ m n', g, ε, hc => by
    rw [SForm.read, RArith.Sem.holds_app2 h g _ _ _ (incl_term hR hE hc h m)
      (incl_term hR hE hc h n'), corr_str hR hE g ε hc]
    exact hR.holds_succ _ _
  | K, .sum m n' k, g, ε, hc => by
    rw [SForm.read, holds_sum_app M h σ g _ _ _ _ _ (sem_str hR hE hc h Str.vZ).symm
      (sem_str hR hE hc h Str.vS).symm (incl_term hR hE hc h m) (incl_term hR hE hc h n')
      (incl_term hR hE hc h k)]
    show SumS z s (hR.num _) (hR.num _) (hR.num _) ↔ _
    rw [hR.sum_num hE]
    exact ⟨fun H => (hR.num_injective H).symm, fun H => by rw [Std] at H; rw [H]⟩
  | K, .prod m n' k, g, ε, hc => by
    rw [SForm.read, holds_prod_app M h σ g _ _ _ _ _ (sem_str hR hE hc h Str.vZ).symm
      (sem_str hR hE hc h Str.vS).symm (incl_term hR hE hc h m) (incl_term hR hE hc h n')
      (incl_term hR hE hc h k)]
    show ProdS z s (hR.num _) (hR.num _) (hR.num _) ↔ _
    rw [hR.prod_num hE]
    exact ⟨fun H => (hR.num_injective H).symm, fun H => by rw [Std] at H; rw [H]⟩
  | K, .mem n' y, g, ε, hc => by
    rw [SForm.read, RArith.Sem.holds_app2 h g _ _ _ (incl_term hR hE hc h n')
      (incl_term hR hE hc h y), corr_str hR hE g ε hc]
    show (hR.num _, hR.realOf hE _) ∈ rext e ↔ _
    exact Set.ext_iff.mp (hR.reals_realOf hE (tsval ε y)) _
  | K, .eqN m n', g, ε, hc => by
    rw [SForm.read, B.holds_eq M, ← incl_term hR hE hc h m, ← incl_term hR hE hc h n']
    exact ⟨fun H => hR.num_injective (B.Incl_injective σ W H), fun H => by
      rw [Std] at H; show B.Incl σ W (hR.num _) = B.Incl σ W (hR.num _); rw [H]⟩
  | K, .eqR y y', g, ε, hc => by
    rw [SForm.read, B.holds_eq M, ← incl_term hR hE hc h y, ← incl_term hR hE hc h y']
    exact ⟨fun H => hR.embed_injective hE _ _ (B.Incl_injective σ W H), fun H => by
      rw [Std] at H; rw [H]⟩
  | K, .app (s := so) (l := l) R as, g, ε, hc => by
    rw [SForm.read, holds_apply hR hE hc h (l := so :: l) (.var (R.read σ)) as]
    exact (corr_rel hR hE g ε hc R _).symm
  | K, .neg φ, g, ε, hc => by
    rw [SForm.read, B.holds_neg M, holds_read hR hE h φ g ε hc]; rfl
  | K, .disj φ ψ, g, ε, hc => by
    rw [SForm.read, B.holds_disj M, holds_read hR hE h φ g ε hc, holds_read hR hE h ψ g ε hc]; rfl
  | K, .conj φ ψ, g, ε, hc => by
    rw [SForm.read, B.holds_conj M, holds_read hR hE h φ g ε hc, holds_read hR hE h ψ g ε hc]; rfl
  | K, .allN φ, g, ε, hc => by
    have mem_iff : ∀ y : B.Dom W σ, (⟨W, (y, PUnit.unit), 𝟙 W⟩ : Tuple B.inner (.arr σ .t) W) ∈
        B.incl _ W (g.get (AVar.str K Str.vN)) ↔ y ∈ pext n := by
      intro y; rw [corr_str hR hE g ε hc]; rfl
    rw [SForm.read, B.holds_forall M]
    show _ ↔ ∀ k : ℕ, Std φ (.cons (k := .ind .num) k ε)
    constructor
    · intro H k
      have := (B.holds_imp M _ _ _ _).1 (H (hR.num k))
        ((B.holds_app h _ _ _ (a' := hR.num k) rfl).2 ((mem_iff _).2 (hR.num_mem k)))
      exact (holds_read hR hE h φ (.cons (hR.num k) g) (.cons k ε) ⟨rfl, hc⟩).1 this
    · intro H y
      refine (B.holds_imp M _ _ _ _).2 fun hy => ?_
      have hn : y ∈ pext n := (mem_iff y).1 ((B.holds_app h _ _ _ (a' := y) rfl).1 hy)
      obtain ⟨k, rfl⟩ := hR.eq_num hE hn
      exact (holds_read hR hE h φ (.cons (hR.num k) g) (.cons k ε) ⟨rfl, hc⟩).2 (H k)
  | K, .allR φ, g, ε, hc => by
    have mem_iff : ∀ y : B.Dom W σ, (⟨W, (y, PUnit.unit), 𝟙 W⟩ : Tuple B.inner (.arr σ .t) W) ∈
        B.incl _ W (g.get (AVar.str K Str.vX)) ↔ y ∈ pext x := by
      intro y; rw [corr_str hR hE g ε hc]; rfl
    rw [SForm.read, B.holds_forall M]
    show _ ↔ ∀ T : Set ℕ, Std φ (.cons (k := .ind .real) T ε)
    constructor
    · intro H T
      have hm := hR.realOf_mem hE T
      have := (B.holds_imp M _ _ _ _).1 (H (hR.realOf hE T))
        ((B.holds_app h _ _ _ (a' := hR.realOf hE T) rfl).2 ((mem_iff _).2 hm))
      have := (holds_read hR hE h φ (.cons (hR.realOf hE T) g)
        (.cons (hR.reals (hR.realOf hE T)) ε) ⟨hm, rfl, hc⟩).1 this
      rwa [hR.reals_realOf hE] at this
    · intro H y
      refine (B.holds_imp M _ _ _ _).2 fun hy => ?_
      have hx : y ∈ pext x := (mem_iff y).1 ((B.holds_app h _ _ _ (a' := y) rfl).1 hy)
      exact (holds_read hR hE h φ (.cons y g) (.cons (hR.reals y) ε) ⟨hx, rfl, hc⟩).2 (H _)
  | K, .allRel so l φ, g, ε, hc => by
    rw [SForm.read]
    refine (B.holds_forall M h g (σ := AKind.ty σ (.rel so l)) (Γ := actx σ K) (φ.read σ)).trans ?_
    show _ ↔ ∀ P : SArgs (so :: l) → Prop, Std φ (.cons (k := .rel so l) P ε)
    constructor
    · intro H P
      obtain ⟨Rel, hRel⟩ := hE (naryR σ (l.length + 1))
        {a | ∃ a', hR.embArgs hE (so :: l) a' = a ∧ P a'}
      refine (holds_read hR hE h φ (.cons Rel g) (.cons P ε) ⟨fun a => ?_, hc⟩).1 (H Rel)
      rw [hRel]
      exact ⟨fun hp => ⟨a, rfl, hp⟩, fun ⟨a', e', hp⟩ =>
        hR.embArgs_injective hE _ _ _ e' ▸ hp⟩
    · intro H Rel
      exact (holds_read hR hE h φ (.cons Rel g)
        (.cons (k := .rel so l) (fun a => hR.embArgs hE (so :: l) a ∈
          (B.incl (naryR σ (l.length + 1)) W Rel).ext' B.inner) ε)
        ⟨fun _ => Iff.rfl, hc⟩).2 (H _)

end RealS

include M in
/-- **The Necessity of Second-Order Analysis holds where every reachable world is extensionally
full**: at each such world, any real number structure is standard, so an analytical sentence
holds of it iff it holds in the standard model, which depends neither on the world nor on the
structure. -/
theorem holds_necessityOfSecondOrderAnalysis
    (hE : ∀ {V : C} (_ : B.W₀ ⟶ V), ExtFullAt (B := B) V) :
    B.HoldsAx AxiomSet.necessityOfSecondOrderAnalysis := by
  rintro _ ⟨σ, -, A, rfl⟩
  show B.Holds (𝟙 _) (analysisInstance σ A) .nil
  have key : ∀ {V : C} (k : B.W₀ ⟶ V) (n : B.Dom V (tP σ)) (z : B.Dom V σ)
      (s : B.Dom V (.rel (.arr σ (.arr σ .t)))) (x : B.Dom V (tP σ))
      (e : B.Dom V (.rel (.arr σ (.arr σ .t)))),
      B.Holds k (realF σ) (strEnv n z s x e) →
        (B.Holds k (A.read σ) (strEnv n z s x e) ↔ Std A .nil) := fun k n z s x e hr =>
    RealS.holds_read M (holds_realF M k σ n z s x e hr) (hE k) k A _ .nil rfl
  rw [analysisInstance, B.holds_disj M]
  by_cases hA : Std A .nil
  · left
    rw [B.holds_box M]
    intro V k
    simp only [Term.forallBlock, B.holds_forall M]
    intro n z s x e
    exact (B.holds_imp M _ _ _ _).2 fun hr => (key _ n z s x e hr).2 hA
  · right
    rw [B.holds_box M]
    intro V k
    simp only [Term.forallBlock, B.holds_forall M]
    intro n z s x e
    exact (B.holds_imp M _ _ _ _).2 fun hr =>
      (B.holds_neg M _ _ _).2 fun hA' => hA ((key _ n z s x e hr).1 hA')

include M in
/-- In an extensionally full model. -/
theorem holds_necessityOfSecondOrderAnalysis_of_extFull (hE : B.ExtFull) :
    B.HoldsAx AxiomSet.necessityOfSecondOrderAnalysis :=
  holds_necessityOfSecondOrderAnalysis M fun {V} _ => fun ρ E => hE ρ V E

end Sem

end Classicism.Meta.Intensional.RAnal
