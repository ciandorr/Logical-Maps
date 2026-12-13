import Classicism.Results.SentenceSchemas.R7ArithmeticGuarded
import Classicism.Results.SentenceSchemas.ArithmeticMeta
import Classicism.Certified.Schemas
import Classicism.Tools.R7Coerce

/-!
# Necessity of Arithmetic under a hypothesis: the induction

cloud/r7-arithmetic-induction (12 December 2026). The induction of `ArithmeticMeta.lean`
(`nc_of_aform`) builds `NC(A)` in `C5`. Here it is run in `C ∪ A`, for any axiom set `A`, from
hypotheses `Δ` (closed sentences, carried in the derivation's context), one of which derives
the hypothesis

    WIg_σ(ℕ_σ, I_σ),   `wigS σ`: the numbers at `σ` are weakly inextensible under the guard `I_σ`,

and what it builds is the guarded non-contingency `NCg(I_σ, A)` of every arithmetical formula,
given that its variables are numbers (`r7_ncg_of_aform`). Each case is a step of
`R7ArithmeticGuarded.lean` instantiated at the quoted vocabulary, at the guard `arithI σ` and at
the subformulas, its equations discharged by reflexivity, as in `nc_of_aform`. For a sentence
the last step gives `□(I_σ → A) ∨ □(I_σ → ¬A)` (`r7_necessityOfArithmetic_of_wig`): so
**`WIg_σ` at every closed `σ` gives the Necessity of Arithmetic**
(`r7_entails_necessityOfArithmetic`), and the four records below supply it.

* `r7_an_pureB_entails_necessityOfArithmetic`: Arithmetic Necessitism and Pure B (the map's
  `arithmetic-necessitism-and-pure-b-imply-necessity-of-arithmetic`);
* `r7_an_necPotInfE_entails_necessityOfArithmetic`, and at `t`: Arithmetic Necessitism and
  `□`Potential Infinity at `e` (at `t`), by the Peano comparison;
* `r7_cbc_entails_necessityOfArithmetic`: Countable Boolean Completeness (Goodsell's
  Theorem 9).
-/

noncomputable section

namespace Classicism.Meta

open AxiomSet

/-- Guarded non-contingency: `(p → □(g → p)) ∧ (¬p → □(g → ¬p))`. -/
abbrev NCgt {Γ : Ctx} (g p : Formula Signature.pure Γ) : Formula Signature.pure Γ :=
  Term.conj (Term.imp p (Term.box (Term.imp g p)))
    (Term.imp (Term.neg p) (Term.box (Term.imp g (Term.neg p))))

/-- `WIg_σ(ℕ_σ, I_σ)`, the hypothesis of the induction, as a sentence. -/
def wigS (σ : Ty) : Sentence Signature.pure :=
  .app (.app (Arith.WIg.term σ) (Arith.N.term σ)) (arithI σ)

/-- Conversion passes through `NCg`, the guard fixed. -/
theorem Conv.ncgt {Γ : Ctx} (g : Formula Signature.pure Γ) {p q : Formula Signature.pure Γ}
    (h : p ≡ q) : NCgt g p ≡ NCgt g q := by
  repeat' first | exact h | exact Conv.refl _ | apply Conv.app_congr

/-- The hypotheses at `k` number variables: that they are numbers, and `Δ`, closed. -/
abbrev r7Hyps (σ : Ty) (k : Nat) (Δ : List (Sentence Signature.pure)) :
    List (Formula Signature.pure (numCtx σ k)) :=
  numHyps σ k ++ Δ.map (fun p => (p.close : Formula Signature.pure (numCtx σ k)))

theorem r7Hyps_succ (σ : Ty) (k : Nat) (Δ : List (Sentence Signature.pure)) :
    r7Hyps σ (k + 1) Δ = Nt σ (.var .zero) :: Hyps.weaken (r7Hyps σ k Δ) := by
  simp only [r7Hyps, Hyps.weaken, List.map_append, List.map_map, numHyps, List.cons_append]
  congr 2
  exact List.map_congr_left fun p _ => (Term.close_rename _ p).symm

section
variable {A : AxiomSet Signature.pure}

/-- A hypothesis of `Δ`, or what it derives, in every context. -/
theorem r7_lift {Δ : List (Sentence Signature.pure)} {p : Sentence Signature.pure}
    (h : Derivable (C.axioms ∪ A) Δ p) (σ : Ty) (k : Nat) :
    Derivable (C.axioms ∪ A) (r7Hyps σ k Δ) p.close :=
  Derivable.weaken (Derivable.rename Ren.ofEmpty h) (List.subset_append_of_subset_right _
    (fun _ h => h))

set_option linter.defProp false in
/-- `□(I_σ → I*_σ)`, from the guard step. -/
def r7_guard_thm (σ : Ty) :=
  Derivable.impE (Derivable.impE (Derivable.impE
    (Derivable.allEβ (Derivable.allEβ (Derivable.allEβ
      (Theorem.ofCMinus (Ax := A) (r7_guard_rel.derivable σ))
      (Arith.N.term σ)) (Arith.zero.term σ)) (Arith.suc.term σ))
    (Derivable.refl _)) (Derivable.refl _)) (Derivable.refl _)

/-- A term of arithmetic is a number, given that its variables are. -/
theorem r7_nat_of_aterm (σ : Ty) (Δ : List (Sentence Signature.pure)) : ∀ {k : Nat} (t : ATerm k),
    Derivable (C.axioms ∪ A) (r7Hyps σ k Δ) (Nt σ (t.toTerm σ))
  | _, .var i => Derivable.hyp (List.mem_append_left _ (mem_numHyps σ i))
  | _, .zero =>
    Derivable.impE (Derivable.impE
      (Derivable.allE₂β (Derivable.ofTheorem (Theorem.ofCMinus (arith_N_zero_rel.derivable σ)))
        (Arith.N.term σ).close (Arith.zero.term σ).close)
      (Derivable.refl _)) (Derivable.refl _)
  | _, .suc t =>
    Derivable.impE (Derivable.impE (Derivable.impE
      (Derivable.allE₃β (Derivable.ofTheorem (Theorem.ofCMinus (arith_N_suc_rel.derivable σ)))
        (Arith.N.term σ).close (Arith.suc.term σ).close (t.toTerm σ))
      (Derivable.refl _)) (Derivable.refl _)) (r7_nat_of_aterm σ Δ t)

set_option maxHeartbeats 4000000 in
/-- **An arithmetical formula is non-contingent under the guard `I_σ`**, in `C ∪ A`, from
hypotheses `Δ` that derive `WIg_σ(ℕ_σ, I_σ)`, given that its variables are numbers. -/
theorem r7_ncg_of_aform (σ : Ty) (Δ : List (Sentence Signature.pure))
    (hW : Derivable (C.axioms ∪ A) Δ (wigS σ)) : ∀ {k : Nat} (φ : AForm k),
    Derivable (C.axioms ∪ A) (r7Hyps σ k Δ) (NCgt (arithI σ).close (φ.toTerm σ))
  | _, .nat t =>
    Derivable.impE (Derivable.impE
      (Derivable.allEβ (Derivable.allEβ (Derivable.allEβ
        (Derivable.ofTheorem (Theorem.ofCMinus (r7_ncg_N_rel.derivable σ)))
        (Arith.N.term σ).close) (arithI σ).close) (t.toTerm σ))
      (Derivable.refl _)) (r7_nat_of_aterm σ Δ t)
  | _, .eq t u =>
    Derivable.impE (Derivable.impE (Derivable.impE (Derivable.impE
      (Derivable.allE₂β (Derivable.allEβ (Derivable.allEβ
        (Derivable.ofTheorem (Theorem.ofCMinus (r7_ncg_eq_rel.derivable σ)))
        (Arith.N.term σ).close) (arithI σ).close) (t.toTerm σ) (u.toTerm σ))
      (Derivable.ofTheorem (r7_guard_thm (A := A) σ))) (Derivable.refl _))
      (r7_nat_of_aterm σ Δ t)) (r7_nat_of_aterm σ Δ u)
  | _, .sum t u v =>
    Derivable.impE (Derivable.impE (Derivable.impE (Derivable.impE (Derivable.impE
      (Derivable.impE
      (Derivable.allE₃β (Derivable.allEβ (Derivable.allEβ (Derivable.allEβ
        (Derivable.ofTheorem (Theorem.ofCMinus (r7_ncg_sum_rel.derivable σ)))
        (Arith.N.term σ).close) (Arith.Sum.term σ).close) (arithI σ).close)
        (t.toTerm σ) (u.toTerm σ) (v.toTerm σ))
      (Derivable.ofTheorem (r7_guard_thm (A := A) σ))) (Derivable.refl _)) (Derivable.refl _))
      (r7_nat_of_aterm σ Δ t)) (r7_nat_of_aterm σ Δ u)) (r7_nat_of_aterm σ Δ v)
  | _, .prod t u v =>
    Derivable.impE (Derivable.impE (Derivable.impE (Derivable.impE (Derivable.impE
      (Derivable.impE
      (Derivable.allE₃β (Derivable.allEβ (Derivable.allEβ (Derivable.allEβ
        (Derivable.ofTheorem (Theorem.ofCMinus (r7_ncg_prod_rel.derivable σ)))
        (Arith.N.term σ).close) (Arith.Prod.term σ).close) (arithI σ).close)
        (t.toTerm σ) (u.toTerm σ) (v.toTerm σ))
      (Derivable.ofTheorem (r7_guard_thm (A := A) σ))) (Derivable.refl _)) (Derivable.refl _))
      (r7_nat_of_aterm σ Δ t)) (r7_nat_of_aterm σ Δ u)) (r7_nat_of_aterm σ Δ v)
  | _, .neg φ =>
    Derivable.impE
      (Derivable.allE₂β (Derivable.ofTheorem (Theorem.ofCMinus r7_ncg_neg.derivable))
        (arithI σ).close (φ.toTerm σ))
      (r7_ncg_of_aform σ Δ hW φ)
  | _, .disj φ ψ =>
    Derivable.impE (Derivable.impE
      (Derivable.allE₃β (Derivable.ofTheorem (Theorem.ofCMinus r7_ncg_disj.derivable))
        (arithI σ).close (φ.toTerm σ) (ψ.toTerm σ))
      (r7_ncg_of_aform σ Δ hW φ)) (r7_ncg_of_aform σ Δ hW ψ)
  | _, .conj φ ψ =>
    Derivable.impE (Derivable.impE
      (Derivable.allE₃β (Derivable.ofTheorem (Theorem.ofCMinus r7_ncg_conj.derivable))
        (arithI σ).close (φ.toTerm σ) (ψ.toTerm σ))
      (r7_ncg_of_aform σ Δ hW φ)) (r7_ncg_of_aform σ Δ hW ψ)
  | k, .all φ =>
    have ih : Derivable (C.axioms ∪ A) (Nt σ (.var .zero) :: Hyps.weaken (r7Hyps σ k Δ))
        (NCgt (arithI σ).close (φ.toTerm σ)) := r7Hyps_succ σ k Δ ▸ r7_ncg_of_aform σ Δ hW φ
    Derivable.conv
      (Derivable.impE (Derivable.impE (Derivable.impE (Derivable.impE
        (Derivable.allEβ (Derivable.allEβ (Derivable.allEβ (Derivable.allEβ
          (Derivable.ofTheorem (Theorem.ofCMinus (r7_ncg_all_rel.derivable σ)))
          (Arith.N.term σ).close) (Arith.WIg.term σ).close) (arithI σ).close)
          (Term.lam (φ.toTerm σ)))
        (Derivable.refl _)) (Derivable.refl _)) (r7_lift hW σ k))
        (Derivable.conv (Derivable.allI (Derivable.impI ih))
          (Conv.app_congr (Conv.refl _) (Conv.lam_congr (Conv.app_congr (Conv.refl _)
            (Conv.ncgt _ (Conv.symm (Conv.app_lam_weaken_var _))))))))
      (Conv.ncgt _ (Conv.app_congr (Conv.refl _) (Conv.lam_congr (Conv.app_congr (Conv.refl _)
        (Conv.app_lam_weaken_var _)))))

/-- **`WIg_σ` gives the Necessity of Arithmetic at `σ`**: for each arithmetical sentence `A`,
`□(I_σ → A) ∨ □(I_σ → ¬A)`, from hypotheses `Δ` deriving `WIg_σ(ℕ_σ, I_σ)`. -/
theorem r7_necessityOfArithmetic_of_wig (σ : Ty) (Δ : List (Sentence Signature.pure))
    (hW : Derivable (C.axioms ∪ A) Δ (wigS σ)) (φ : AForm 0) :
    Derivable (C.axioms ∪ A) Δ (Term.disj (Term.box (Term.imp (arithI σ) (φ.toTerm σ)))
      (Term.box (Term.imp (arithI σ) (Term.neg (φ.toTerm σ))))) := by
  have h := r7_ncg_of_aform σ Δ hW φ
  simp only [r7Hyps, numHyps, List.nil_append, Term.close_nil, List.map_id'] at h
  exact Derivable.impE
    (Derivable.allE₂β (Derivable.ofTheorem (Theorem.ofCMinus r7_ncg_final.derivable))
      (arithI σ) (φ.toTerm σ)) h

/-- **Weakly inextensible numbers under the guard give the Necessity of Arithmetic**: if
`C ∪ A` proves `WIg_σ(ℕ_σ, I_σ)` at every closed type, it proves Necessity of Arithmetic. -/
theorem r7_entails_necessityOfArithmetic
    (hW : ∀ σ : Ty, σ.Closed → Theorem (C.axioms ∪ A) (wigS σ)) :
    A ⟹ necessityOfArithmetic := by
  rintro _ ⟨σ, hσ, φ, rfl⟩
  exact r7_necessityOfArithmetic_of_wig σ [] (hW σ hσ) φ

end

/-! ### The records

The steps that supply `WIg` take a principle as premise; the translator quotes it with its
order operations unreduced, so each is first restated with the principle's schema instance as
premise (`#r7_coerce_premises`, `Tools/R7Coerce.lean`). -/

#r7_coerce_premises Classicism.r7_wig_an_b_rel.cited := Classicism.r7_wig_an_b_rel.derivable
  to fun σ => P.ArithmeticNecessitism.quoted σ
#r7_coerce_premises Classicism.r7_wig_an_potInfE_rel.cited :=
  Classicism.r7_wig_an_potInfE_rel.derivable
  to fun _ => P.ArithmeticNecessitism.quoted Ty.e, fun _ => P.NecPotentialInfinityE.quoted
#r7_coerce_premises Classicism.r7_wig_an_potInfT_rel.cited :=
  Classicism.r7_wig_an_potInfT_rel.derivable
  to fun _ => P.ArithmeticNecessitism.quoted (Ty.rel RTy.t), fun _ => P.NecPotentialInfinityT.quoted
#r7_coerce_premises Classicism.r7_wig_cbc_rel.cited := Classicism.r7_wig_cbc_rel.derivable
  to fun σ => P.CountableBooleanCompleteness.quoted σ (.arr (Ty.nu σ) .t)

/-- `arithmetic-necessitism-and-pure-b-imply-necessity-of-arithmetic`. -/
theorem r7_an_pureB_entails_necessityOfArithmetic :
    P.ArithmeticNecessitism.schema ∪ pureB Signature.pure ⟹ necessityOfArithmetic :=
  r7_entails_necessityOfArithmetic fun σ hσ =>
    Derivable.impE (Derivable.impE (Derivable.impE (Derivable.impE (Derivable.impE
      (Derivable.allEβ (Derivable.allEβ (Derivable.allEβ (Derivable.allEβ
        (Theorem.mp (Theorem.ofCMinus (r7_wig_an_b_rel.cited σ))
          (Theorem.ax (Or.inl ⟨σ, hσ, rfl⟩)))
        (Arith.N.term σ)) (Arith.zero.term σ)) (Arith.suc.term σ)) (Arith.WIg.term σ))
      (Derivable.refl _)) (Derivable.refl _)) (Derivable.refl _)) (Derivable.refl _))
      (Theorem.ax (Or.inr (pureB_mem (Term.pure_of_pureSig _) (arithI_closedTypes hσ))))

/-- `arithmetic-necessitism-and-necessary-potential-infinity-e-imply-necessity-of-arithmetic`. -/
theorem r7_an_necPotInfE_entails_necessityOfArithmetic :
    P.ArithmeticNecessitism.schema ∪ P.NecPotentialInfinityE.schema ⟹ necessityOfArithmetic :=
  r7_entails_necessityOfArithmetic fun σ _ =>
    Derivable.impE (Derivable.impE
      (Derivable.allEβ (Derivable.allEβ (Derivable.allEβ
        (Theorem.mp (Theorem.mp (Theorem.ofCMinus (r7_wig_an_potInfE_rel.cited σ))
          (Theorem.ax (Or.inl ⟨Ty.e, Ty.closed_e, rfl⟩))) (Theorem.ax (Or.inr rfl)))
        (Arith.N.term σ)) (Arith.WIg.term σ)) (arithI σ))
      (Derivable.refl _)) (Derivable.refl _)

/-- `arithmetic-necessitism-and-necessary-potential-infinity-t-imply-necessity-of-arithmetic`. -/
theorem r7_an_necPotInfT_entails_necessityOfArithmetic :
    P.ArithmeticNecessitism.schema ∪ P.NecPotentialInfinityT.schema ⟹ necessityOfArithmetic :=
  r7_entails_necessityOfArithmetic fun σ _ =>
    Derivable.impE (Derivable.impE
      (Derivable.allEβ (Derivable.allEβ (Derivable.allEβ
        (Theorem.mp (Theorem.mp (Theorem.ofCMinus (r7_wig_an_potInfT_rel.cited σ))
          (Theorem.ax (Or.inl ⟨Ty.rel RTy.t, by simp, rfl⟩))) (Theorem.ax (Or.inr rfl)))
        (Arith.N.term σ)) (Arith.WIg.term σ)) (arithI σ))
      (Derivable.refl _)) (Derivable.refl _)

/-- `countable-boolean-completeness-implies-necessity-of-arithmetic` (Goodsell, *Arithmetic is
Necessary*, Theorem 9): Countable Boolean Completeness at `σ`, `ν_σ → t` makes the numbers
weakly inextensible (Lemma 8). -/
theorem r7_cbc_entails_necessityOfArithmetic :
    P.CountableBooleanCompleteness.schema ⟹ necessityOfArithmetic :=
  r7_entails_necessityOfArithmetic fun σ hσ =>
    Derivable.impE (Derivable.impE
      (Derivable.allEβ (Derivable.allEβ (Derivable.allEβ
        (Theorem.mp (Theorem.ofCMinus (r7_wig_cbc_rel.cited σ))
          (Theorem.ax ⟨σ, .arr (Ty.nu σ) .t, hσ, by simp [hσ], rfl⟩))
        (Arith.N.term σ)) (Arith.WIg.term σ)) (arithI σ))
      (Derivable.refl _)) (Derivable.refl _)

end Classicism.Meta

end

-- The shallow steps stay inside Classicism (the gate and the type system); their derivations
-- above are kernel-checked in any case. (The module also holds their `.derivable`s, which are
-- metalogical, so the steps are checked by name.)
#classicism_check Classicism.r7_guard_rel Classicism.r7_ncg_N_rel Classicism.r7_ncg_eq_rel
  Classicism.r7_ncg_sum_rel Classicism.r7_ncg_prod_rel Classicism.r7_ncg_neg Classicism.r7_ncg_conj
  Classicism.r7_ncg_disj Classicism.r7_ncg_all_rel Classicism.r7_ncg_final Classicism.r7_wig_cbc_rel
  Classicism.r7_wig_an_b_rel Classicism.r7_wig_an_potInfE_rel Classicism.r7_wig_an_potInfT_rel
