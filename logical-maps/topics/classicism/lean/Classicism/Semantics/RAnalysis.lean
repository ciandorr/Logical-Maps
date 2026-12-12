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

end Sem

end Classicism.Meta.Intensional.RAnal
