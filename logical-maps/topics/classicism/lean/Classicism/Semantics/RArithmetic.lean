import Classicism.Certified.Arithmetic
import Classicism.Semantics.Numerals
import Classicism.Semantics.RigidityGeneric
import Classicism.Results.SentenceSchemas.ArithmeticNecessitism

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

end Sem

end Classicism.Meta.Intensional.RArith
