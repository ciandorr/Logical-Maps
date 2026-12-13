import Classicism.Certified.Arithmetic
import Classicism.Semantics.Numerals
import Classicism.Semantics.RigidityGeneric
import Classicism.Results.SentenceSchemas.ArithmeticNecessitism
import Classicism.Models.R1Conditions

/-!
# Arithmetic inside an intensional action model

The semantic values, in any intensional action model of the pure language, of the quoted
arithmetic vocabulary of `Certified/Arithmetic.lean` (`Arith.N.term`, `Arith.Sum.term`,
`Arith.Prod.term`, the arithmetical formulas `AForm.toTerm` and `arithI`), and of the quoted
Arithmetic Necessitism. The quoted terms are fully inlined λ-terms; each is, by `rfl`, a
presentation built from the `zeroT`/`sucT` of `Semantics/Numerals.lean` (`N_term_eq`,
`Sum_term_eq`, `Prod_term_eq`, `an_quoted_eq`), which the lemmas evaluate.

At a world `W` (an arrow `h : W₀ ⟶ W`), with `Premodel.numeral M h σ n` the `n`-th numeral there:

1. `ℕ_σ` holds of `Y` iff `Y` has every property that `𝟎_σ` has and that passes to successors
   (`IsNum`, `holds_NAt`, `holds_N_app`); every numeral is a number (`isNum_numeral`), and
   where some property's extension is exactly the numerals (`NumeralsCut`: in an extensionally
   full model, or a finitely pinned one), every number is a numeral (`eq_numeral_of_isNum`).
2. Transport carries numerals to numerals (`map_numeral`). So `ℕ_σ` is rigid where the numerals
   are cut out at every reachable world (`holds_rigid_N`), which is Arithmetic Necessitism
   (`holds_arithmeticNecessitism`).
3. Where the numerals are pairwise distinct and cut out, `Sum_σ` and `Prod_σ` hold of numerals
   exactly on the graphs of `+` and `·` (`holds_Sum_numeral`, `holds_Prod_numeral`), and an
   arithmetical formula holds exactly when it is true in `ℕ` (`holds_toTerm`).
4. Where two numerals coincide, they coincide at every world after, so `I*_σ` fails at all of
   them and `I_σ = ◇I*_σ` fails (`numeral_injective_of_holds_arithI`). So Necessity of
   Arithmetic holds where the numerals are cut out at every reachable world
   (`holds_necessityOfArithmetic`).

Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 12 December 2026, branch
`cloud/r1-arithmetic-models`.
-/

namespace Classicism.Meta.Intensional.RArith

open CategoryTheory Classicism.Meta Classicism.Meta.Intensional.Premodel

/-! ### The quoted vocabulary, presented through `zeroT` and `sucT` -/

/-- The renaming sending the one variable of `[τ]` to `v`. -/
def ren1 {Γ : Ctx} {τ : Ty} (v : Var Γ τ) : Ren [τ] Γ
  | _, .zero => v
  | _, .succ w => nomatch w

/-- The renaming sending the three variables of `[τ, τ, τ]` to `a, b, c`. -/
def ren3 {Γ : Ctx} {τ : Ty} (a b c : Var Γ τ) : Ren [τ, τ, τ] Γ
  | _, .zero => a
  | _, .succ .zero => b
  | _, .succ (.succ .zero) => c
  | _, .succ (.succ (.succ w)) => nomatch w

/-- `Suc_σ v`, β-reduced. -/
abbrev sucAt {Γ : Ctx} {σ : Ty} (v : Var Γ (tC σ)) : Term Signature.pure Γ (tC σ) :=
  (sucT σ).rename (ren1 v)
/-- `𝟎_σ`. -/
abbrev zeroAt {Γ : Ctx} (σ : Ty) : Term Signature.pure Γ (tC σ) := (zeroT σ).rename Ren.ofEmpty

/-- The body of `ℕ_σ`, in the context `[Y]`: every property of cardinalities that `𝟎_σ` has
and that passes from a cardinality to its successor holds of `Y`. -/
def NBody (σ : Ty) : Formula Signature.pure [tC σ] :=
  Term.forall' (σ := tP (tC σ)) (Term.imp
    (Term.conj (Term.app (Term.var .zero) (zeroAt σ))
      (Term.forall' (σ := tC σ) (Term.imp (Term.app (Term.var Var.zero.succ) (Term.var .zero))
        (Term.app (Term.var Var.zero.succ) (sucAt Var.zero)))))
    (Term.app (Term.var .zero) (Term.var Var.zero.succ)))

/-- `ℕ_σ v`, β-reduced. -/
abbrev NAt {Γ : Ctx} {σ : Ty} (v : Var Γ (tC σ)) : Formula Signature.pure Γ :=
  (NBody σ).rename (ren1 v)

theorem zero_term_eq (σ : Ty) : Arith.zero.term σ = zeroT σ := rfl
theorem suc_term_eq (σ : Ty) : Arith.suc.term σ = .lam (sucT σ) := rfl
theorem N_term_eq (σ : Ty) : Arith.N.term σ = .lam (NBody σ) := rfl

/-- The body of `Sum_σ(m, n, o)`, in the context `[o, n, m]`. -/
def SumBody (σ : Ty) : Formula Signature.pure [tC σ, tC σ, tC σ] :=
  Term.forall' (σ := .rel (.arr (tC σ) (.arr (tC σ) .t))) (Term.imp
    (Term.app (Term.app (Term.var .zero) (zeroAt σ)) (Term.var Var.zero.succ.succ.succ))
    (Term.imp
      (Term.forall' (σ := tC σ) (Term.forall' (σ := tC σ)
        (Term.imp (NAt Var.zero.succ) (Term.imp (NAt Var.zero)
          (Term.imp (Term.app (Term.app (Term.var Var.zero.succ.succ) (Term.var Var.zero.succ))
              (Term.var .zero))
            (Term.app (Term.app (Term.var Var.zero.succ.succ) (sucAt Var.zero.succ))
              (sucAt Var.zero)))))))
      (Term.app (Term.app (Term.var .zero) (Term.var Var.zero.succ.succ)) (Term.var Var.zero.succ))))

theorem Sum_term_eq (σ : Ty) : Arith.Sum.term σ = .lam (.lam (.lam (SumBody σ))) := rfl

/-- The body of `Prod_σ(m, n, o)`, in the context `[o, n, m]`. -/
def ProdBody (σ : Ty) : Formula Signature.pure [tC σ, tC σ, tC σ] :=
  Term.forall' (σ := .rel (.arr (tC σ) (.arr (tC σ) .t))) (Term.imp
    (Term.app (Term.app (Term.var .zero) (zeroAt σ)) (zeroAt σ))
    (Term.imp
      (Term.forall' (σ := tC σ) (Term.forall' (σ := tC σ) (Term.forall' (σ := tC σ)
        (Term.imp (NAt Var.zero.succ.succ) (Term.imp (NAt Var.zero.succ) (Term.imp (NAt Var.zero)
          (Term.imp (Term.app (Term.app (Term.var Var.zero.succ.succ.succ)
              (Term.var Var.zero.succ.succ)) (Term.var Var.zero.succ))
            (Term.imp ((SumBody σ).rename
                (ren3 Var.zero Var.zero.succ Var.zero.succ.succ.succ.succ.succ.succ))
              (Term.app (Term.app (Term.var Var.zero.succ.succ.succ) (sucAt Var.zero.succ.succ))
                (Term.var .zero))))))))))
      (Term.app (Term.app (Term.var .zero) (Term.var Var.zero.succ.succ)) (Term.var Var.zero.succ))))

theorem Prod_term_eq (σ : Ty) : Arith.Prod.term σ = .lam (.lam (.lam (ProdBody σ))) := rfl

/-- The quoted Arithmetic Necessitism at `σ`: `□I*_σ → Rigid(ℕ_σ)`, with `Rigid` in its unary
form over the body of `ℕ_σ`. -/
theorem an_quoted_eq (σ : Ty) : P.ArithmeticNecessitism.quoted σ =
    Term.imp (Term.box (IStar.term σ)) (GenRigid.formulaUnaryRigid (NBody σ)) := rfl

/-! ### Numbers and numerals at a world -/

namespace Sem

variable {C : Type} [SmallCategory C] {B : Premodel Signature.pure C} (M : B.IsModel)

/-- The value of `Suc_σ Y` at a world. -/
noncomputable def sucE {W : C} (h : B.W₀ ⟶ W) (σ : Ty) (Y : B.Dom W (tC σ)) : B.Dom W (tC σ) :=
  Classical.choose (M h (sucT σ) (.cons Y .nil))

theorem sucE_spec {W : C} (h : B.W₀ ⟶ W) (σ : Ty) (Y : B.Dom W (tC σ)) :
    B.Incl _ W (sucE M h σ Y) = B.sem h (sucT σ) (.cons Y .nil) :=
  Classical.choose_spec (M h (sucT σ) (.cons Y .nil))

theorem numeral_succ {W : C} (h : B.W₀ ⟶ W) (σ : Ty) (n : ℕ) :
    Premodel.numeral M h σ (n + 1) = sucE M h σ (Premodel.numeral M h σ n) := rfl

/-- `ℕ_σ` read at a world: `Y` has every property of cardinalities in the domain that `𝟎_σ` has
and that passes to successors. -/
def IsNum {W : C} (h : B.W₀ ⟶ W) (σ : Ty) (Y : B.Dom W (tC σ)) : Prop :=
  ∀ X : B.Dom W (tP (tC σ)), Premodel.numeral M h σ 0 ∈ pext X →
    (∀ Y' ∈ pext X, sucE M h σ Y' ∈ pext X) → Y ∈ pext X

/-- **The numerals are cut out at a world**: some property's extension there is exactly the
numerals. -/
def NumeralsCut {W : C} (h : B.W₀ ⟶ W) (σ : Ty) : Prop :=
  ∃ X : B.Dom W (tP (tC σ)), pext X = Set.range (Premodel.numeral M h σ)

/-- **The numerals are distinct at a world.** -/
def NumeralsDistinct {W : C} (h : B.W₀ ⟶ W) (σ : Ty) : Prop :=
  Function.Injective (Premodel.numeral M h σ)

theorem incl_zeroAt {Γ : Ctx} {W : C} (h : B.W₀ ⟶ W) (σ : Ty) (g : IEnv (B.Dom W) Γ) :
    B.Incl _ W (Premodel.numeral M h σ 0) = B.sem h (zeroAt σ) g := by
  rw [B.sem_rename, IEnv.nil_eq (IEnv.ren _ _)]
  exact numeral_zero_spec M h σ

theorem ren_ren1 {Γ : Ctx} {W : C} {τ : Ty} (v : Var Γ τ) (g : IEnv (B.Dom W) Γ) :
    IEnv.ren (ren1 v) g = .cons (g.get v) .nil :=
  IEnv.ext fun _ w => by
    cases w with
    | zero => rfl
    | succ w => exact nomatch w

theorem incl_sucAt {Γ : Ctx} {W : C} (h : B.W₀ ⟶ W) {σ : Ty} (v : Var Γ (tC σ))
    (g : IEnv (B.Dom W) Γ) : B.Incl _ W (sucE M h σ (g.get v)) = B.sem h (sucAt v) g := by
  rw [B.sem_rename, ren_ren1]
  exact sucE_spec M h σ _

variable {M}

omit M in
/-- A property variable applied to a term. -/
theorem holds_app_pext {Γ : Ctx} {W : C} (h : B.W₀ ⟶ W) (g : IEnv (B.Dom W) Γ) {τ : Ty}
    (v : Var Γ (tP τ)) (t : Term Signature.pure Γ τ) {a : B.Dom W τ}
    (ha : B.Incl τ W a = B.sem h t g) :
    B.Holds h (.app (.var v) t) g ↔ a ∈ pext (g.get v) := by
  rw [B.holds_app h g _ _ ha]; rfl

/-- The extension of a binary relation at its world. -/
def rext {W : C} {τ : Ty} (R : B.Dom W (.rel (.arr τ (.arr τ .t)))) : Set (B.Dom W τ × B.Dom W τ) :=
  {p | (p.1, (p.2, PUnit.unit)) ∈ (B.incl _ W R).ext' B.inner}

omit M in
/-- A relation variable applied to two terms. -/
theorem holds_app2 {Γ : Ctx} {W : C} (h : B.W₀ ⟶ W) (g : IEnv (B.Dom W) Γ) {τ : Ty}
    (v : Var Γ (.rel (.arr τ (.arr τ .t)))) (s t : Term Signature.pure Γ τ) {a b : B.Dom W τ}
    (ha : B.Incl τ W a = B.sem h s g) (hb : B.Incl τ W b = B.sem h t g) :
    B.Holds h (.app (.app (.var v) s) t) g ↔ (a, b) ∈ rext (g.get v) := by
  rw [B.holds_app h g _ _ hb]
  show _ ∈ B.apply (B.sem h (.var v) g) (B.sem h s g) ↔ _
  rw [B.apply_eq _ ha]
  rw [Intension.mem_app, Functor.map_id_apply]
  rfl

theorem holds_NBody {W : C} (h : B.W₀ ⟶ W) {σ : Ty} (g : IEnv (B.Dom W) [tC σ]) :
    B.Holds h (NBody σ) g ↔ IsNum M h σ (g.get .zero) := by
  rw [NBody, B.holds_forall M]
  refine forall_congr' fun X => ?_
  rw [B.holds_imp M, B.holds_conj M, B.holds_forall M,
    holds_app_pext h _ _ _ (incl_zeroAt M h σ _),
    holds_app_pext h _ .zero (.var Var.zero.succ) rfl, and_imp]
  refine imp_congr Iff.rfl (imp_congr (forall_congr' fun Y => ?_) Iff.rfl)
  rw [B.holds_imp M, holds_app_pext h _ _ (.var .zero) rfl,
    holds_app_pext h _ _ _ (incl_sucAt M h Var.zero _)]
  exact ⟨fun H hY => H hY, fun H hY => H hY⟩

/-- **`ℕ_σ v` holds iff the value of `v` is a number.** -/
theorem holds_NAt {Γ : Ctx} {W : C} (h : B.W₀ ⟶ W) {σ : Ty} (v : Var Γ (tC σ))
    (g : IEnv (B.Dom W) Γ) : B.Holds h (NAt v) g ↔ IsNum M h σ (g.get v) := by
  unfold Holds
  rw [B.sem_rename]
  exact (holds_NBody h _).trans (by rw [IEnv.get_ren]; rfl)

/-- `ℕ_σ t`, with the quoted `ℕ_σ` applied. -/
theorem holds_N_app {Γ : Ctx} {W : C} (h : B.W₀ ⟶ W) {σ : Ty} (t : Term Signature.pure Γ (tC σ))
    (g : IEnv (B.Dom W) Γ) {Y : B.Dom W (tC σ)} (hY : B.Incl _ W Y = B.sem h t g) :
    B.Holds h (.app (Arith.N.term σ).close t) g ↔ IsNum M h σ Y := by
  rw [B.holds_app h g _ _ hY, B.sem_close, N_term_eq, B.mem_sem_lam, Category.comp_id]
  exact holds_NBody h _

variable (M)

/-- Every numeral is a number. -/
theorem isNum_numeral {W : C} (h : B.W₀ ⟶ W) (σ : Ty) (n : ℕ) : IsNum M h σ (Premodel.numeral M h σ n) := by
  intro X h0 hs
  induction n with
  | zero => exact h0
  | succ n ih => exact hs _ ih

/-- **Where the numerals are cut out, every number is a numeral.** -/
theorem eq_numeral_of_isNum {W : C} {h : B.W₀ ⟶ W} {σ : Ty} (hC : NumeralsCut M h σ)
    {Y : B.Dom W (tC σ)} (hY : IsNum M h σ Y) : ∃ n, Y = Premodel.numeral M h σ n := by
  obtain ⟨X, hX⟩ := hC
  have := hY X (by rw [hX]; exact ⟨0, rfl⟩) (by
    rw [hX]; rintro _ ⟨n, rfl⟩; exact ⟨n + 1, rfl⟩)
  rw [hX] at this
  obtain ⟨n, rfl⟩ := this
  exact ⟨n, rfl⟩

theorem isNum_iff {W : C} {h : B.W₀ ⟶ W} {σ : Ty} (hC : NumeralsCut M h σ) (Y : B.Dom W (tC σ)) :
    IsNum M h σ Y ↔ ∃ n, Y = Premodel.numeral M h σ n :=
  ⟨eq_numeral_of_isNum M hC, by rintro ⟨n, rfl⟩; exact isNum_numeral M h σ n⟩

/-- Transport carries the value of `Suc_σ Y` to that of `Suc_σ` of the transport of `Y`. -/
theorem map_sucE {W V : C} (h : B.W₀ ⟶ W) (k : W ⟶ V) (σ : Ty) (Y : B.Dom W (tC σ)) :
    (B.inner (tC σ)).map k (sucE M h σ Y) = sucE M (h ≫ k) σ ((B.inner (tC σ)).map k Y) := by
  apply B.Incl_injective _ V
  rw [B.Incl_map, sucE_spec, sucE_spec, ← B.sem_push]
  rfl

/-- **Transport carries numerals to numerals.** -/
theorem map_numeral {W V : C} (h : B.W₀ ⟶ W) (k : W ⟶ V) (σ : Ty) :
    ∀ n, (B.inner (tC σ)).map k (Premodel.numeral M h σ n) = Premodel.numeral M (h ≫ k) σ n
  | 0 => by
    apply B.Incl_injective _ V
    rw [B.Incl_map, numeral_zero_spec, numeral_zero_spec, ← B.sem_push]
    rfl
  | n + 1 => by
    rw [numeral_succ, numeral_succ, map_sucE, map_numeral h k σ n]

/-- Extensional fullness at a world cuts out the numerals there. -/
theorem numeralsCut_of_extFullAt {W : C} (h : B.W₀ ⟶ W) (σ : Ty)
    (hE : ∀ (ρ : RTy) (E : Set (Args B.inner ρ W)), ∃ x : B.Dom W (.rel ρ), (B.incl ρ W x).ext' B.inner = E) :
    NumeralsCut M h σ := by
  obtain ⟨X, hX⟩ := hE (.arr (tC σ) .t) {a | a.1 ∈ Set.range (Premodel.numeral M h σ)}
  refine ⟨X, Set.ext fun Y => ?_⟩
  show (Y, PUnit.unit) ∈ (B.incl _ W X).ext' B.inner ↔ _
  rw [hX]
  rfl

theorem numeralsCut_of_extFull (hE : B.ExtFull) {W : C} (h : B.W₀ ⟶ W) (σ : Ty) :
    NumeralsCut M h σ :=
  numeralsCut_of_extFullAt M h σ (hE · W)

/-! ### `ℕ_σ` is rigid where the numerals are cut out -/

/-- The value of `ℕ_σ` at a world. -/
noncomputable def NEnt {W : C} (h : B.W₀ ⟶ W) (σ : Ty) : B.Dom W (.rel (.arr (tC σ) .t)) :=
  GenRigid.termEntity M h (.lam (NBody σ)) .nil

theorem prof_NEnt {W V : C} (h : B.W₀ ⟶ W) (σ : Ty) (k : W ⟶ V) (Y : B.Dom V (tC σ)) (u : PUnit) :
    GenRigid.prof B (NEnt M h σ) k (Y, u) ↔ IsNum M (h ≫ k) σ Y := by
  cases u
  unfold NEnt
  rw [← GenRigid.holds_lambda_body_at M h .nil (NBody σ) _
    (GenRigid.incl_termEntity M h _ _).symm k Y]
  exact holds_NBody _ _

/-- **`ℕ_σ` is rigid at a world where the numerals are cut out at every world after**:
persistence because transport carries numerals to numerals; inextensibility because the numbers
at each later world are the numerals there, the transports of the numbers here. -/
theorem holds_rigid_N {W : C} (h : B.W₀ ⟶ W) (σ : Ty)
    (hC : ∀ {V : C} (k : W ⟶ V), NumeralsCut M (h ≫ k) σ) :
    B.Holds h (GenRigid.formulaUnaryRigid (NBody σ)) .nil := by
  rw [GenRigid.holds_formulaUnaryRigid M h .nil (NBody σ) (NEnt M h σ)
    (GenRigid.incl_termEntity M h _ _).symm]
  intro V k
  have hmap : ∀ {U : C} (j : V ⟶ U) (n : ℕ), (B.inner (tC σ)).map j (Premodel.numeral M (h ≫ k) σ n)
      = Premodel.numeral M (h ≫ (k ≫ j)) σ n := fun j n => by
    rw [map_numeral, Category.assoc]
  refine ⟨?_, ?_⟩
  · rintro ⟨Y, u⟩ hY U j
    rw [GenRigid.prof_map M, prof_NEnt, Category.comp_id] at hY
    rw [GenRigid.prof_map M]
    obtain ⟨n, rfl⟩ := eq_numeral_of_isNum M (hC k) hY
    show GenRigid.prof B (ρ := .arr (tC σ) .t) _ _ ((B.inner (tC σ)).map j _, u)
    rw [prof_NEnt, hmap]
    exact isNum_numeral M _ σ n
  · intro Z hZ
    rintro ⟨U, ⟨Y, u⟩, j⟩ hY
    change GenRigid.prof B (ρ := .arr (tC σ) .t) _ j (Y, u) at hY
    rw [GenRigid.prof_map M, prof_NEnt] at hY
    obtain ⟨n, rfl⟩ := eq_numeral_of_isNum M (hC (k ≫ j)) hY
    have := hZ (Premodel.numeral M (h ≫ k) σ n, u) (by
      rw [GenRigid.prof_map M, prof_NEnt, Category.comp_id]; exact isNum_numeral M _ σ n) j
    change GenRigid.prof B (ρ := .arr (tC σ) .t) Z j (_, u)
    rw [← hmap]
    exact this

/-- **Arithmetic Necessitism holds where the numerals are cut out at every reachable world**, at
every type: `Rigid(ℕ_σ)` holds outright (`holds_rigid_N`). -/
theorem holds_arithmeticNecessitism
    (hC : ∀ {V : C} (k : B.W₀ ⟶ V) (σ : Ty), NumeralsCut M k σ) :
    B.HoldsAx P.ArithmeticNecessitism.schema := by
  rintro _ ⟨σ, -, rfl⟩
  show B.Holds (𝟙 _) (P.ArithmeticNecessitism.quoted σ) .nil
  rw [an_quoted_eq, B.holds_imp M]
  exact fun _ => holds_rigid_N M (𝟙 _) σ fun k => hC _ σ

/-! ### Applying the quoted vocabulary -/

variable {M}

omit M in
theorem apply_sem_lam {Γ : Ctx} {W : C} (h : B.W₀ ⟶ W) {σ : Ty} {ρ : RTy}
    (b : Term Signature.pure (σ :: Γ) (.rel ρ)) (g : IEnv (B.Dom W) Γ) (a : B.Dom W σ) :
    B.apply (B.sem h (.lam b) g) (B.Incl σ W a) = B.sem h b (.cons a g) := by
  rw [B.apply_Incl]
  ext ⟨U, y, j⟩
  rw [Intension.mem_app, B.mem_sem_lam, ← B.push_cons, B.sem_push, Outer.map_rel,
    Intension.mem_map, Category.comp_id]

variable (M)

theorem incl_zero_close {Γ : Ctx} {W : C} (h : B.W₀ ⟶ W) (σ : Ty) (g : IEnv (B.Dom W) Γ) :
    B.Incl _ W (Premodel.numeral M h σ 0) = B.sem h (Arith.zero.term σ).close g := by
  rw [B.sem_close, zero_term_eq]
  exact numeral_zero_spec M h σ

theorem incl_suc_app {Γ : Ctx} {W : C} (h : B.W₀ ⟶ W) (σ : Ty) (g : IEnv (B.Dom W) Γ)
    (t : Term Signature.pure Γ (tC σ)) {Y : B.Dom W (tC σ)} (hY : B.Incl _ W Y = B.sem h t g) :
    B.Incl _ W (sucE M h σ Y) = B.sem h (.app (Arith.suc.term σ).close t) g := by
  show _ = B.apply (B.sem h (Arith.suc.term σ).close g) (B.sem h t g)
  rw [B.sem_close, ← hY, suc_term_eq, apply_sem_lam, sucE_spec]

variable {M}

omit M in
/-- A quoted ternary relation `λm n o. body`, closed, applied to three terms. -/
theorem holds_app3_close {Γ : Ctx} {W : C} (h : B.W₀ ⟶ W) {τ : Ty}
    (body : Formula Signature.pure [τ, τ, τ]) (g : IEnv (B.Dom W) Γ)
    (s t u : Term Signature.pure Γ τ) {a b c : B.Dom W τ}
    (ha : B.Incl τ W a = B.sem h s g) (hb : B.Incl τ W b = B.sem h t g)
    (hc : B.Incl τ W c = B.sem h u g) :
    B.Holds h (.app (.app (.app (Term.lam (.lam (.lam body))).close s) t) u) g ↔
      B.Holds h body (.cons c (.cons b (.cons a .nil))) := by
  rw [B.holds_app h g _ _ hc]
  show _ ∈ B.apply (B.apply (B.sem h (Term.lam (.lam (.lam body))).close g) (B.sem h s g))
    (B.sem h t g) ↔ _
  rw [B.sem_close, ← ha, ← hb, apply_sem_lam, apply_sem_lam, B.mem_sem_lam, Category.comp_id,
    B.push_id]
  rfl

theorem ren_ren3 {Γ : Ctx} {W : C} {τ : Ty} (x y z : Var Γ τ) (g : IEnv (B.Dom W) Γ) :
    IEnv.ren (ren3 x y z) g = .cons (g.get x) (.cons (g.get y) (.cons (g.get z) .nil)) :=
  IEnv.ext fun _ w => by
    rcases w with _ | _ | _ | w
    · rfl
    · rfl
    · rfl
    · exact nomatch w

/-! ### `Sum_σ` and `Prod_σ` read at a world -/

/-- `Sum_σ(m, n, o)` read at a world: `(n, o)` is in every relation in the domain that relates
`𝟎_σ` to `m` and passes from `(i, j)` to their successors for numbers `i`, `j`. -/
def SumS {W : C} (h : B.W₀ ⟶ W) (σ : Ty) (m n o : B.Dom W (tC σ)) : Prop :=
  ∀ R : B.Dom W (.rel (.arr (tC σ) (.arr (tC σ) .t))), (Premodel.numeral M h σ 0, m) ∈ rext R →
    (∀ i j, IsNum M h σ i → IsNum M h σ j → (i, j) ∈ rext R → (sucE M h σ i, sucE M h σ j) ∈ rext R) →
    (n, o) ∈ rext R

/-- `Prod_σ(m, n, o)` read at a world. -/
def ProdS {W : C} (h : B.W₀ ⟶ W) (σ : Ty) (m n o : B.Dom W (tC σ)) : Prop :=
  ∀ R : B.Dom W (.rel (.arr (tC σ) (.arr (tC σ) .t))),
    (Premodel.numeral M h σ 0, Premodel.numeral M h σ 0) ∈ rext R →
    (∀ i j k, IsNum M h σ i → IsNum M h σ j → IsNum M h σ k → (i, j) ∈ rext R → SumS (M := M) h σ m j k →
      (sucE M h σ i, k) ∈ rext R) →
    (n, o) ∈ rext R

theorem holds_SumBody {W : C} (h : B.W₀ ⟶ W) (σ : Ty) (m n o : B.Dom W (tC σ)) :
    B.Holds h (SumBody σ) (.cons o (.cons n (.cons m .nil))) ↔ SumS (M := M) h σ m n o := by
  rw [SumBody, B.holds_forall M]
  refine forall_congr' fun R => ?_
  rw [B.holds_imp M, B.holds_imp M, holds_app2 h _ _ _ _ (incl_zeroAt M h σ _) rfl,
    holds_app2 h _ _ _ _ rfl rfl, B.holds_forall M]
  refine imp_congr Iff.rfl (imp_congr (forall_congr' fun i => ?_) Iff.rfl)
  rw [B.holds_forall M]
  refine forall_congr' fun j => ?_
  rw [B.holds_imp M, B.holds_imp M, B.holds_imp M, holds_NAt h, holds_NAt h,
    holds_app2 h _ _ _ _ rfl rfl,
    holds_app2 h _ _ _ _ (incl_sucAt M h Var.zero.succ _) (incl_sucAt M h Var.zero _)]
  rfl

theorem holds_SumBody_ren {Γ : Ctx} {W : C} (h : B.W₀ ⟶ W) (σ : Ty) (x y z : Var Γ (tC σ))
    (g : IEnv (B.Dom W) Γ) :
    B.Holds h ((SumBody σ).rename (ren3 x y z)) g ↔ SumS (M := M) h σ (g.get z) (g.get y) (g.get x) := by
  unfold Holds
  rw [B.sem_rename, ren_ren3]
  exact holds_SumBody h σ _ _ _

theorem holds_ProdBody {W : C} (h : B.W₀ ⟶ W) (σ : Ty) (m n o : B.Dom W (tC σ)) :
    B.Holds h (ProdBody σ) (.cons o (.cons n (.cons m .nil))) ↔ ProdS (M := M) h σ m n o := by
  rw [ProdBody, B.holds_forall M]
  refine forall_congr' fun R => ?_
  rw [B.holds_imp M, B.holds_imp M,
    holds_app2 h _ _ _ _ (incl_zeroAt M h σ _) (incl_zeroAt M h σ _),
    holds_app2 h _ _ _ _ rfl rfl, B.holds_forall M]
  refine imp_congr Iff.rfl (imp_congr (forall_congr' fun i => ?_) Iff.rfl)
  rw [B.holds_forall M]
  refine forall_congr' fun j => ?_
  rw [B.holds_forall M]
  refine forall_congr' fun k => ?_
  rw [B.holds_imp M, B.holds_imp M, B.holds_imp M, B.holds_imp M, B.holds_imp M,
    holds_NAt h, holds_NAt h, holds_NAt h, holds_app2 h _ _ _ _ rfl rfl, holds_SumBody_ren h,
    holds_app2 h _ _ _ _ (incl_sucAt M h Var.zero.succ.succ _) rfl]
  rfl

/-! ### `Sum_σ` and `Prod_σ` are standard on distinct numerals, given extensional fullness -/

/-- Extensional fullness at a world, for the relational types of every arity. -/
def ExtFullAt (W : C) : Prop :=
  ∀ (ρ : RTy) (E : Set (Args B.inner ρ W)), ∃ x : B.Dom W (.rel ρ), (B.incl ρ W x).ext' B.inner = E

omit M in
theorem exists_rel {W : C} (hE : ExtFullAt (B := B) W) {τ : Ty} (P : B.Dom W τ → B.Dom W τ → Prop) :
    ∃ R : B.Dom W (.rel (.arr τ (.arr τ .t))), ∀ x y, (x, y) ∈ rext R ↔ P x y := by
  obtain ⟨R, hR⟩ := hE (.arr τ (.arr τ .t)) {a | P a.1 a.2.1}
  refine ⟨R, fun x y => ?_⟩
  show (x, (y, PUnit.unit)) ∈ (B.incl _ W R).ext' B.inner ↔ _
  rw [hR]
  rfl

variable (M)

theorem sumS_numeral {W : C} {h : B.W₀ ⟶ W} {σ : Ty} (hE : ExtFullAt (B := B) W)
    (hD : NumeralsDistinct M h σ) (p q r : ℕ) :
    SumS (M := M) h σ (Premodel.numeral M h σ p) (Premodel.numeral M h σ q)
      (Premodel.numeral M h σ r) ↔ p + q = r := by
  constructor
  · intro H
    obtain ⟨R, hR⟩ := exists_rel hE (fun x y =>
      ∃ k, x = Premodel.numeral M h σ k ∧ y = Premodel.numeral M h σ (p + k))
    have := H R ((hR _ _).2 ⟨0, rfl, rfl⟩) (fun i j _ _ hij => by
      obtain ⟨k, rfl, rfl⟩ := (hR _ _).1 hij
      exact (hR _ _).2 ⟨k + 1, rfl, rfl⟩)
    obtain ⟨k, e1, e2⟩ := (hR _ _).1 this
    rw [hD e1, hD e2]
  · rintro rfl R h0 hs
    have key : ∀ k, (Premodel.numeral M h σ k, Premodel.numeral M h σ (p + k)) ∈ rext R := by
      intro k
      induction k with
      | zero => exact h0
      | succ k ih => exact hs _ _ (isNum_numeral M h σ k) (isNum_numeral M h σ _) ih
    exact key q

theorem prodS_numeral {W : C} {h : B.W₀ ⟶ W} {σ : Ty} (hE : ExtFullAt (B := B) W)
    (hD : NumeralsDistinct M h σ) (p q r : ℕ) :
    ProdS (M := M) h σ (Premodel.numeral M h σ p) (Premodel.numeral M h σ q)
      (Premodel.numeral M h σ r) ↔ p * q = r := by
  have hC : NumeralsCut M h σ := numeralsCut_of_extFullAt M h σ hE
  constructor
  · intro H
    obtain ⟨R, hR⟩ := exists_rel hE (fun x y =>
      ∃ a, x = Premodel.numeral M h σ a ∧ y = Premodel.numeral M h σ (p * a))
    have := H R ((hR _ _).2 ⟨0, rfl, rfl⟩) (fun i j k _ _ hk hij hs => by
      obtain ⟨a, rfl, rfl⟩ := (hR _ _).1 hij
      obtain ⟨c, rfl⟩ := eq_numeral_of_isNum M hC hk
      have hc := (sumS_numeral M hE hD p (p * a) c).1 hs
      refine (hR _ _).2 ⟨a + 1, rfl, ?_⟩
      rw [← hc, Nat.mul_succ, Nat.add_comm])
    obtain ⟨a, e1, e2⟩ := (hR _ _).1 this
    rw [hD e1, hD e2]
  · rintro rfl R h0 hs
    have key : ∀ a, (Premodel.numeral M h σ a, Premodel.numeral M h σ (p * a)) ∈ rext R := by
      intro a
      induction a with
      | zero => exact h0
      | succ a ih =>
        have := hs _ _ (Premodel.numeral M h σ (p * a + p)) (isNum_numeral M h σ a)
          (isNum_numeral M h σ _) (isNum_numeral M h σ _) ih
          ((sumS_numeral M hE hD _ _ _).2 (Nat.add_comm _ _))
        exact this
    exact key q

end Sem

/-! ### Arithmetical formulas: truth in `ℕ`, and in a model -/

/-- The value of an arithmetical term in `ℕ`. -/
def tval {k : Nat} (e : Fin k → ℕ) : ATerm k → ℕ
  | .var i => e i
  | .zero => 0
  | .suc t => tval e t + 1

/-- Truth of an arithmetical formula in `ℕ`. -/
def Sat : ∀ {k : Nat}, AForm k → (Fin k → ℕ) → Prop
  | _, .nat _, _ => True
  | _, .sum t u v, e => tval e t + tval e u = tval e v
  | _, .prod t u v, e => tval e t * tval e u = tval e v
  | _, .eq t u, e => tval e t = tval e u
  | _, .neg φ, e => ¬ Sat φ e
  | _, .disj φ ψ, e => Sat φ e ∨ Sat ψ e
  | _, .conj φ ψ, e => Sat φ e ∧ Sat ψ e
  | _, .all φ, e => ∀ n, Sat φ (Fin.cons n e)

namespace Sem

variable {C : Type} [SmallCategory C] {B : Premodel Signature.pure C} (M : B.IsModel)

/-- The assignment of the numerals to number variables. -/
noncomputable def envOf {W : C} (h : B.W₀ ⟶ W) (σ : Ty) : ∀ {k : Nat}, (Fin k → ℕ) →
    IEnv (B.Dom W) (numCtx σ k)
  | 0, _ => .nil
  | _ + 1, e => .cons (Premodel.numeral M h σ (e 0)) (envOf h σ fun i => e i.succ)

theorem get_envOf {W : C} (h : B.W₀ ⟶ W) (σ : Ty) :
    ∀ {k : Nat} (e : Fin k → ℕ) (i : Fin k),
      (envOf M h σ e).get (numVar σ i) = Premodel.numeral M h σ (e i)
  | _ + 1, _, ⟨0, _⟩ => rfl
  | _ + 1, e, ⟨i + 1, hi⟩ => get_envOf h σ (fun i => e i.succ) ⟨i, Nat.lt_of_succ_lt_succ hi⟩

theorem envOf_cons {W : C} (h : B.W₀ ⟶ W) (σ : Ty) {k : Nat} (n : ℕ) (e : Fin k → ℕ) :
    (IEnv.cons (Premodel.numeral M h σ n) (envOf M h σ e) : IEnv (B.Dom W) (numCtx σ (k + 1))) =
      envOf M h σ (Fin.cons n e : Fin (k + 1) → ℕ) := by
  show _ = IEnv.cons _ (envOf M h σ _)
  rw [Fin.cons_zero]
  congr 2

theorem incl_tval {W : C} (h : B.W₀ ⟶ W) (σ : Ty) {k : Nat} (e : Fin k → ℕ) :
    ∀ t : ATerm k, B.Incl _ W (Premodel.numeral M h σ (tval e t)) = B.sem h (t.toTerm σ) (envOf M h σ e)
  | .var i => by
    show _ = B.Incl _ W ((envOf M h σ e).get (numVar σ i))
    rw [get_envOf]; rfl
  | .zero => incl_zero_close M h σ _
  | .suc t => incl_suc_app M h σ _ _ (incl_tval h σ e t)

/-- **An arithmetical formula holds at a world, under an assignment of numerals, iff it is true in
`ℕ`**, where the model is extensionally full there and the numerals are distinct. -/
theorem holds_toTerm {W : C} {h : B.W₀ ⟶ W} {σ : Ty} (hE : ExtFullAt (B := B) W)
    (hD : NumeralsDistinct M h σ) :
    ∀ {k : Nat} (φ : AForm k) (e : Fin k → ℕ),
      B.Holds h (φ.toTerm σ) (envOf M h σ e) ↔ Sat φ e
  | _, .nat t, e => by
    rw [AForm.toTerm, holds_N_app (M := M) h _ _ (incl_tval M h σ e t)]
    exact iff_true_intro (isNum_numeral M h σ _)
  | _, .sum t u v, e => by
    rw [AForm.toTerm, Sum_term_eq, holds_app3_close h _ _ _ _ _ (incl_tval M h σ e t)
      (incl_tval M h σ e u) (incl_tval M h σ e v), holds_SumBody (M := M), sumS_numeral M hE hD]
    rfl
  | _, .prod t u v, e => by
    rw [AForm.toTerm, Prod_term_eq, holds_app3_close h _ _ _ _ _ (incl_tval M h σ e t)
      (incl_tval M h σ e u) (incl_tval M h σ e v), holds_ProdBody (M := M), prodS_numeral M hE hD]
    rfl
  | _, .eq t u, e => by
    rw [AForm.toTerm, B.holds_eq M, ← incl_tval M h σ e t, ← incl_tval M h σ e u]
    exact ⟨fun H => hD (B.Incl_injective _ W H), fun H => by rw [Sat] at H; rw [H]⟩
  | _, .neg φ, e => by
    rw [AForm.toTerm, B.holds_neg M, holds_toTerm hE hD φ e]; rfl
  | _, .disj φ ψ, e => by
    rw [AForm.toTerm, B.holds_disj M, holds_toTerm hE hD φ e, holds_toTerm hE hD ψ e]; rfl
  | _, .conj φ ψ, e => by
    rw [AForm.toTerm, B.holds_conj M, holds_toTerm hE hD φ e, holds_toTerm hE hD ψ e]; rfl
  | _, .all φ, e => by
    rw [AForm.toTerm, B.holds_forall M]
    show _ ↔ ∀ n, Sat φ (Fin.cons n e)
    constructor
    · intro H n
      have := (B.holds_imp M _ _ _ _).1 (H (Premodel.numeral M h σ n))
        ((holds_N_app (M := M) h _ _ rfl).2 (isNum_numeral M h σ n))
      rw [envOf_cons, holds_toTerm hE hD φ] at this
      exact this
    · intro H Y
      rw [B.holds_imp M]
      intro hN
      rw [holds_N_app (M := M) h _ _ rfl] at hN
      obtain ⟨n, rfl⟩ := eq_numeral_of_isNum M (numeralsCut_of_extFullAt M h σ hE) hN
      rw [envOf_cons, holds_toTerm hE hD φ]
      exact H n

/-! ### `I_σ` gives distinct numerals -/

/-- Where `I*_σ`'s body holds at a world, the numerals there are distinct: zero is no successor's
value and successor is injective on numbers, so by induction. -/
theorem numeralsDistinct_of_iStarBody {V : C} (h : B.W₀ ⟶ V) (σ : Ty)
    (hz : ∀ a, Premodel.numeral M h σ 0 ≠ sucE M h σ (Premodel.numeral M h σ a))
    (hs : ∀ a b, sucE M h σ (Premodel.numeral M h σ a) = sucE M h σ (Premodel.numeral M h σ b) →
      Premodel.numeral M h σ a = Premodel.numeral M h σ b) :
    NumeralsDistinct M h σ := by
  intro a
  induction a with
  | zero =>
    intro b hb
    cases b with
    | zero => rfl
    | succ b => exact absurd hb (hz b)
  | succ a ih =>
    intro b hb
    cases b with
    | zero => exact absurd hb.symm (hz a)
    | succ b => exact congrArg _ (ih (hs a b hb))

/-- **`I_σ` holds at a world only where the numerals there are distinct**: were two to coincide,
their transports would coincide at every world after (`map_numeral`), where `I*_σ` would fail. -/
theorem numeralsDistinct_of_holds_arithI {W : C} (h : B.W₀ ⟶ W) (σ : Ty)
    (hI : B.Holds h (arithI σ) .nil) : NumeralsDistinct M h σ := by
  simp only [arithI] at hI
  rw [B.holds_dia M] at hI
  obtain ⟨V, k, hk⟩ := hI
  have body : ∀ a b, IsNum M (h ≫ k) σ a → IsNum M (h ≫ k) σ b →
      sucE M (h ≫ k) σ a ≠ Premodel.numeral M (h ≫ k) σ 0 ∧
      (sucE M (h ≫ k) σ a = sucE M (h ≫ k) σ b → a = b) := by
    intro a b ha hb
    rw [B.holds_forall M] at hk
    have hk := hk a
    rw [B.holds_forall M] at hk
    have hk := hk b
    rw [B.holds_imp M, B.holds_imp M, holds_N_app (M := M) _ _ _ rfl,
      holds_N_app (M := M) _ _ _ rfl, B.holds_conj M, B.holds_neg M, B.holds_imp M,
      B.holds_eq M, B.holds_eq M, B.holds_eq M,
      ← incl_zero_close M, ← incl_suc_app M _ σ _ (.var (.succ .zero)) rfl,
      ← incl_suc_app M _ σ _ (.var .zero) rfl] at hk
    obtain ⟨h1, h2⟩ := hk ha hb
    exact ⟨fun e => h1 (congrArg _ e.symm),
      fun e => B.Incl_injective _ V (h2 (congrArg _ e))⟩
  have hV : NumeralsDistinct M (h ≫ k) σ := numeralsDistinct_of_iStarBody M (h ≫ k) σ
    (fun a e => (body _ _ (isNum_numeral M _ σ a) (isNum_numeral M _ σ a)).1 e.symm)
    (fun a b e => (body _ _ (isNum_numeral M _ σ a) (isNum_numeral M _ σ b)).2 e)
  intro a b e
  apply hV
  rw [← map_numeral M h k, ← map_numeral M h k, e]

include M in
/-- **Necessity of Arithmetic holds where every reachable world is extensionally full**: at each
world where `I_σ` holds the numerals are distinct (`numeralsDistinct_of_holds_arithI`), so an
arithmetical sentence holds there iff it is true in `ℕ` (`holds_toTerm`); so `□(I_σ → A)` holds
when `A` is true and `□(I_σ → ¬A)` when it is false. -/
theorem holds_necessityOfArithmetic (hE : ∀ {V : C} (_ : B.W₀ ⟶ V), ExtFullAt (B := B) V) :
    B.HoldsAx AxiomSet.necessityOfArithmetic := by
  rintro _ ⟨σ, -, A, rfl⟩
  show B.Holds (𝟙 _) _ .nil
  have key : ∀ {V : C} (k : B.W₀ ⟶ V), B.Holds k (arithI σ) .nil →
      (B.Holds k (A.toTerm σ) .nil ↔ Sat A Fin.elim0) := fun k hI =>
    holds_toTerm M (hE k) (numeralsDistinct_of_holds_arithI M k σ hI) A Fin.elim0
  rw [B.holds_disj M]
  by_cases hA : Sat A Fin.elim0
  · left
    rw [B.holds_box M]
    intro V k
    rw [B.holds_imp M]
    exact fun hI => (key _ hI).2 hA
  · right
    rw [B.holds_box M]
    intro V k
    rw [B.holds_imp M, B.holds_neg M]
    exact fun hI hA' => hA ((key _ hI).1 hA')

include M in
/-- In an extensionally full model. -/
theorem holds_necessityOfArithmetic_of_extFull (hE : B.ExtFull) :
    B.HoldsAx AxiomSet.necessityOfArithmetic :=
  holds_necessityOfArithmetic M fun {V} _ => fun ρ E => hE ρ V E

include M in
/-- Arithmetic Necessitism in an extensionally full model. -/
theorem holds_arithmeticNecessitism_of_extFull (hE : B.ExtFull) :
    B.HoldsAx P.ArithmeticNecessitism.schema :=
  holds_arithmeticNecessitism M fun k σ => numeralsCut_of_extFull M hE k σ


/-! ### Finitely pinned models cut out the numerals -/

omit M in
/-- In a premodel of the pure language the value of a term does not depend on the arrow from the
evaluation object, which only the constants read. -/
theorem sem_indep : ∀ {Γ : Ctx} {σ : Ty} {W : C} (h h' : B.W₀ ⟶ W) (t : Term Signature.pure Γ σ)
    (g : IEnv (B.Dom W) Γ), B.sem h t g = B.sem h' t g
  | _, _, _, _, _, .var _, _ => rfl
  | _, _, _, _, _, .const c, _ => nomatch c
  | _, _, _, h, h', .app f a, g => by
    show B.apply _ _ = B.apply _ _
    rw [sem_indep h h' f g, sem_indep h h' a g]
  | _, _, _, h, h', .lam b, g => by
    ext ⟨U, ⟨x, a⟩, j⟩
    rw [B.mem_sem_lam, B.mem_sem_lam, sem_indep (h ≫ j) (h' ≫ j) b]
  | _, _, _, _, _, .and, _ | _, _, _, _, _, .or, _ | _, _, _, _, _, .not, _
  | _, _, _, _, _, .all _, _ | _, _, _, _, _, .ex _, _ | _, _, _, _, _, .eq _, _
  | _, _, _, _, _, .constR _, _ | _, _, _, _, _, .negR _, _ | _, _, _, _, _, .andR _, _
  | _, _, _, _, _, .orR _, _ | _, _, _, _, _, .coextR _, _ | _, _, _, _, _, .boxR _, _
  | _, _, _, _, _, .inclR _, _ => rfl

/-- The numerals at a world do not depend on the arrow to it. -/
theorem numeral_indep {W : C} (h h' : B.W₀ ⟶ W) (σ : Ty) :
    Premodel.numeral M h σ = Premodel.numeral M h' σ := by
  funext n
  induction n with
  | zero =>
    apply B.Incl_injective _ W
    rw [numeral_zero_spec, numeral_zero_spec, sem_indep]
  | succ n ih =>
    apply B.Incl_injective _ W
    rw [numeral_succ_spec, numeral_succ_spec, ih, sem_indep]

/-- **A finitely pinned model cuts out the numerals at every reachable world**: the intension whose
value at each arrow is the set of numerals at its target is pinned down by `∅` (the numerals do not
depend on the arrow) and symmetric under every arrow (transport carries numerals to numerals), so
it is in the domain at the evaluation object, and its transport to a reachable world has the
numerals there as its extension. -/
theorem numeralsCut_of_finitelyPinned (hP : B.FinitelyPinnedDomains) {V : C} (k : B.W₀ ⟶ V)
    (σ : Ty) : NumeralsCut M k σ := by
  obtain ⟨P, -, hdom⟩ := hP
  let Z : Intension B.inner (.arr (tC σ) .t) B.W₀ :=
    {p | p.2.1.1 ∈ Set.range (Premodel.numeral M p.2.2 σ)}
  obtain ⟨x, hx⟩ := hdom _ Z ⟨∅, Set.finite_empty, fun U h i _ => by
      ext ⟨T, ⟨Y, u⟩, j⟩
      show Y ∈ Set.range (Premodel.numeral M (h ≫ j) σ) ↔ Y ∈ Set.range (Premodel.numeral M (i ≫ j) σ)
      rw [numeral_indep M (h ≫ j) (i ≫ j)]⟩
    (fun U g _ => by
      rintro ⟨Y, u⟩ j ⟨n, hn⟩
      change Premodel.numeral M j σ n = Y at hn
      subst Y
      exact ⟨n, (map_numeral M j g σ n).symm⟩)
  refine ⟨(B.inner (tP (tC σ))).map k x, Set.ext fun Y => ?_⟩
  show (⟨V, (Y, PUnit.unit), 𝟙 V⟩ : Tuple B.inner (.arr (tC σ) .t) V) ∈
    B.incl _ V ((B.inner (tP (tC σ))).map k x) ↔ _
  rw [B.incl_map, Intension.mem_map, hx]
  show Y ∈ Set.range (Premodel.numeral M (k ≫ 𝟙 V) σ) ↔ _
  rw [Category.comp_id]

include M in
/-- Arithmetic Necessitism in a finitely pinned model. -/
theorem holds_arithmeticNecessitism_of_finitelyPinned (hP : B.FinitelyPinnedDomains) :
    B.HoldsAx P.ArithmeticNecessitism.schema :=
  holds_arithmeticNecessitism M fun k σ => numeralsCut_of_finitelyPinned M hP k σ

end Sem

end Classicism.Meta.Intensional.RArith
