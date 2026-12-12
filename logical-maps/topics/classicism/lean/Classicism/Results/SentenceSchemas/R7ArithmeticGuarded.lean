import Classicism.Results.SentenceSchemas.Arithmetic
import Classicism.Results.Records.Arithmetic

/-!
# Necessity of Arithmetic under a hypothesis: the shallow steps

cloud/r7-arithmetic-induction (12 December 2026). The induction of `ArithmeticMeta.lean` builds
`NC(A) := (A → □A) ∧ (¬A → □¬A)` in `C5`, where `B`, `BF` at the number type and `ND` are
theorems. Here the same induction is run in `C` alone, relative to one hypothesis: that the
numbers `ℕ_σ` are **weakly inextensible under the guard** `g := I_σ`,

    WIg_σ(ℕ, g) := ∀X. (∀v ∈ ℕ. □(g → Xv)) → □(g → ∀v ∈ ℕ. Xv).

What is proved by induction is the guarded non-contingency

    NCg(g, A) := (A → □(g → A)) ∧ (¬A → □(g → ¬A)),

and `NCg(I_σ, A)` gives `□(I_σ → A) ∨ □(I_σ → ¬A)` by excluded middle (`r7_ncg_final`). Every
atomic step is a theorem of `C` once the guard is relativised: inside the box, `I_σ` gives
`I*_σ` (`◇I* → I*` in `C`), and

* **numbers**: `ℕt` is true of every term, and numbers are necessarily numbers;
* **identity** (Goodsell's Lemma 4, relativised): distinct numbers are necessarily distinct
  where `I*` holds, `m ≠ n → □(I* → m ≠ n)`, by the double induction of `finiteCardinality_nd`,
  which needs no `I*` at the actual world (`r7_nd_guard`);
* **sums and products**: a true one is necessary; for a false `Sum(m, n, o)`, the true sum
  `Sum(m, n, o')` (`r7_sum_total`) persists, `o ≠ o'` persists where `I*` holds, and where `I*`
  holds sums are functional (`r7_sum_fun`), so `Sum(m, n, o)` fails there too; likewise products;

the connectives are as before, and the **restricted universal quantifier** is the one place the
hypothesis is used (`r7_ncg_all`): a true `∀v ∈ ℕ. Xv` gives `□(g → Xv)` at each number, and
`WIg` collects these; a false one keeps its counterexample, which is necessarily a number.

The hypothesis `WIg_σ(ℕ_σ, I_σ)` follows from each premise set of the records this file serves
(`Results/SentenceSchemas/R7ArithmeticHyp.lean`):

* **Countable Boolean Completeness** at `σ`, `ν_σ → t` makes the numbers weakly inextensible
  outright (`finiteCardinality_weaklyInextensible_of_cbc`, Goodsell's Lemma 8);
* **Arithmetic Necessitism with Pure B**: if `I_σ`, Pure B for `I_σ` gives `□◇◇I*_σ`, hence
  `□I*_σ`, so the numbers are rigid; if not, `□¬I*_σ` makes the guard necessarily false;
* **Arithmetic Necessitism with `□`Potential Infinity at a type `τ`** (`e` or `t`): the numbers
  at `τ` are rigid, and the least relation `R` matching `𝟎_σ` with `𝟎_τ` and successors with
  successors (the Peano comparison, `r7Iso`) carries weak inextensibility from `ℕ_τ` to `ℕ_σ`:
  `R` is persistent, total from `ℕ_σ`, onto `ℕ_τ`, and, where `I*_τ` holds, injective
  (`r7_wig_of_rigid`). No guard is needed there.

Each step is stated with the vocabulary as variables, equal to the definitions, as in
`Arithmetic.lean`, so that the metalogical induction can instantiate it at the quoted terms;
`Arith.WIg` is quoted as a term with a type parameter for the same reason.
-/

namespace Classicism.Arith

/-- `WIg_σ(N, g)`: `N` is weakly inextensible under the guard `g`,
`∀X. (∀v. Nv → □(g → Xv)) → □(g → ∀v. Nv → Xv)`. -/
def WIg (σ : Type) [Ty σ] (N : ν σ → Prop) (g : Prop) : Prop :=
  ∀ X : ν σ → Prop, (∀ v, N v → □ (g → X v)) → □ (g → ∀ v, N v → X v)

/-- The Peano comparison of the numbers counted at `σ` with those counted at `τ`: the least
relation holding of `(𝟎_σ, 𝟎_τ)` and passing from `(i, j)` to `(Suc i, Suc j)` for numbers
`i`, `j`. -/
def r7Iso (σ τ : Type) [Ty σ] [Ty τ] (a : ν σ) (b : ν τ) : Prop :=
  ∀ R : ν σ → ν τ → Prop, R (zero σ) (zero τ) →
    (∀ i j, N σ i → N τ j → R i j → R (suc σ i) (suc τ j)) → R a b

end Classicism.Arith

#classicism_quote_term Classicism.Arith.WIg

namespace Classicism
open Classicism.P

section shallow
variable {σ : Type} [Ty σ]

/-! ### Distinct numbers are necessarily distinct where `I*` holds -/

/-- **Goodsell's Lemma 4, relativised**: `m ≠ n → □(I* → m ≠ n)` for numbers `m`, `n`, in `C`. -/
theorem r7_nd_guard (m : Arith.ν σ) (hm : Arith.N σ m) :
    ∀ n : Arith.ν σ, Arith.N σ n → m ≠ n → □ (IStar σ → m ≠ n) :=
  (hm (fun Z => FiniteCardinality Z ∧
      ∀ n : (σ → Prop) → Prop, FiniteCardinality n → Z ≠ n → □ (IStar σ → Z ≠ n))
    ⟨⟨finiteCardinality_zero, fun n hn hne =>
        (finiteCardinality_zero_or_suc n hn).elim (fun e => absurd e.symm hne)
          fun hk => hk.elim fun k hk => hk.2 ▸ modal_K _ _
            (nec% (fun (hk : FiniteCardinality k) (h : IStar σ) => (h k k hk hk).1))
            (finiteCardinality_box k hk.1)⟩,
     fun Y hY => ⟨finiteCardinality_suc Y hY.1, fun n hn hne =>
        (finiteCardinality_zero_or_suc n hn).elim
          (fun e => e ▸ modal_K _ _
            (nec% (fun (hY : FiniteCardinality Y) (h : IStar σ) (e : SucCard Y = ZeroCard σ) =>
              (h Y Y hY hY).1 e.symm))
            (finiteCardinality_box Y hY.1))
          fun hk => hk.elim fun k hk => hk.2 ▸ modal_K _ _ (modal_K _ _ (modal_K _ _
            (nec% (fun (h : IStar σ → Y ≠ k) (hY : FiniteCardinality Y)
              (hk : FiniteCardinality k) (hI : IStar σ) (e : SucCard Y = SucCard k) =>
                h hI ((hI Y k hY hk).2 e)))
            (hY.2 k hk.1 fun e => hne (hk.2 ▸ congrArg SucCard e)))
            (finiteCardinality_box Y hY.1)) (finiteCardinality_box k hk.1)⟩⟩).2

/-- `◇I* → I*`, in `C`: `I*` is equivalent to Potential Infinity, which is true if possible. -/
theorem r7_iStar_of_dia : ◇ (IStar σ) → IStar σ := fun h =>
  iStar_of_potentialInfinity (potentialInfinity_of_dia
    (dia_mono _ _ (nec% (potentialInfinity_of_iStar (σ := σ))) h))

/-! ### Sums -/

/-- Inversion of `Sum`. -/
theorem r7_sum_inv (m n o : Arith.ν σ) : Arith.Sum σ m n o →
    (n = Arith.zero σ ∧ o = m) ∨ ∃ i j, Arith.N σ i ∧ Arith.N σ j ∧ Arith.Sum σ m i j ∧
      n = Arith.suc σ i ∧ o = Arith.suc σ j :=
  fun hs => (hs (fun n o => Arith.Sum σ m n o ∧ ((n = Arith.zero σ ∧ o = m) ∨
      ∃ i j, Arith.N σ i ∧ Arith.N σ j ∧ Arith.Sum σ m i j ∧
        n = Arith.suc σ i ∧ o = Arith.suc σ j))
    ⟨arith_Sum_zero m, Or.inl ⟨rfl, rfl⟩⟩
    (fun i j hi hj hij => ⟨arith_Sum_step m i j hi hj hij.1,
      Or.inr ⟨i, j, hi, hj, hij.1, rfl, rfl⟩⟩)).2

/-- Sums of numbers exist, and are numbers. -/
theorem r7_sum_total (m : Arith.ν σ) (hm : Arith.N σ m) (n : Arith.ν σ) (hn : Arith.N σ n) :
    ∃ o, Arith.N σ o ∧ Arith.Sum σ m n o :=
  (hn (fun Z => Arith.N σ Z ∧ ∃ o, Arith.N σ o ∧ Arith.Sum σ m Z o)
    ⟨⟨arith_N_zero, m, hm, arith_Sum_zero m⟩,
     fun Y hY => ⟨arith_N_suc Y hY.1, hY.2.elim fun o ho =>
       ⟨Arith.suc σ o, arith_N_suc o ho.1, arith_Sum_step m Y o hY.1 ho.1 ho.2⟩⟩⟩).2

/-- Under `I*`, sums are functional. -/
theorem r7_sum_fun (hI : IStar σ) (m n o : Arith.ν σ) (hs : Arith.Sum σ m n o) :
    ∀ o', Arith.Sum σ m n o' → o = o' :=
  hs (fun n o => ∀ o', Arith.Sum σ m n o' → o = o')
    (fun o' h => (r7_sum_inv m _ o' h).elim (fun h => h.2.symm)
      fun h => h.elim fun i hi => hi.elim fun _ hj => absurd hj.2.2.2.1 (hI i i hj.1 hj.1).1)
    (fun i j hi _ hij o' h => (r7_sum_inv m _ o' h).elim
      (fun h => absurd h.1.symm (hI i i hi hi).1)
      fun h => h.elim fun i' hi' => hi'.elim fun j' hj' =>
        have e : i = i' := (hI i i' hi hj'.1).2 hj'.2.2.2.1
        (congrArg (Arith.suc σ) (hij j' (e ▸ hj'.2.2.1))).trans hj'.2.2.2.2.symm)

/-! ### Products -/

/-- Inversion of `Prod`. -/
theorem r7_prod_inv (m n o : Arith.ν σ) : Arith.Prod σ m n o →
    (n = Arith.zero σ ∧ o = Arith.zero σ) ∨ ∃ i j, Arith.N σ i ∧ Arith.N σ j ∧
      Arith.Prod σ m i j ∧ Arith.Sum σ m j o ∧ n = Arith.suc σ i :=
  fun hp => (hp (fun n o => Arith.Prod σ m n o ∧ ((n = Arith.zero σ ∧ o = Arith.zero σ) ∨
      ∃ i j, Arith.N σ i ∧ Arith.N σ j ∧ Arith.Prod σ m i j ∧ Arith.Sum σ m j o ∧
        n = Arith.suc σ i))
    ⟨arith_Prod_zero m, Or.inl ⟨rfl, rfl⟩⟩
    (fun i j k hi hj hk hij hs => ⟨arith_Prod_step m i j k hi hj hk hij.1 hs,
      Or.inr ⟨i, j, hi, hj, hij.1, hs, rfl⟩⟩)).2

/-- Products of numbers exist, and are numbers. -/
theorem r7_prod_total (m : Arith.ν σ) (hm : Arith.N σ m) (n : Arith.ν σ) (hn : Arith.N σ n) :
    ∃ o, Arith.N σ o ∧ Arith.Prod σ m n o :=
  (hn (fun Z => Arith.N σ Z ∧ ∃ o, Arith.N σ o ∧ Arith.Prod σ m Z o)
    ⟨⟨arith_N_zero, Arith.zero σ, arith_N_zero, arith_Prod_zero m⟩,
     fun Y hY => ⟨arith_N_suc Y hY.1, hY.2.elim fun j hj =>
       (r7_sum_total m hm j hj.1).elim fun k hk =>
         ⟨k, hk.1, arith_Prod_step m Y j k hY.1 hj.1 hk.1 hj.2 hk.2⟩⟩⟩).2

/-- Under `I*`, products are functional. -/
theorem r7_prod_fun (hI : IStar σ) (m n o : Arith.ν σ) (hp : Arith.Prod σ m n o) :
    ∀ o', Arith.Prod σ m n o' → o = o' :=
  hp (fun n o => ∀ o', Arith.Prod σ m n o' → o = o')
    (fun o' h => (r7_prod_inv m _ o' h).elim (fun h => h.2.symm)
      fun h => h.elim fun i hi => hi.elim fun _ hj => absurd hj.2.2.2.2 (hI i i hj.1 hj.1).1)
    (fun i j k hi _ _ hij hs o' h => (r7_prod_inv m _ o' h).elim
      (fun h => absurd h.1.symm (hI i i hi hi).1)
      fun h => h.elim fun i' hi' => hi'.elim fun j' hj' =>
        have e : i = i' := (hI i i' hi hj'.1).2 hj'.2.2.2.2
        have ej : j = j' := hij j' (e ▸ hj'.2.2.1)
        r7_sum_fun hI m j k hs o' (ej ▸ hj'.2.2.2.1))

/-! ### The atomic formulas are non-contingent under the guard -/

/-- `NCg(g, ℕn)` for a number `n`. -/
theorem r7_ncg_N (g : Prop) (n : Arith.ν σ) (hn : Arith.N σ n) :
    (Arith.N σ n → □ (g → Arith.N σ n)) ∧ (¬ Arith.N σ n → □ (g → ¬ Arith.N σ n)) :=
  ⟨fun h => modal_K _ _ (nec% (fun (h : Arith.N σ n) (_ : g) => h)) (arith_N_box n h),
   fun h => absurd hn h⟩

/-- `NCg(g, m = n)` for numbers, where `g` necessarily gives `I*`. -/
theorem r7_ncg_eq (g : Prop) (hg : □ (g → IStar σ)) (m n : Arith.ν σ)
    (hm : Arith.N σ m) (hn : Arith.N σ n) :
    (m = n → □ (g → m = n)) ∧ (m ≠ n → □ (g → m ≠ n)) :=
  ⟨fun h => modal_K _ _ (nec% (fun (h : m = n) (_ : g) => h)) (necessity_of_identity m n h),
   fun h => modal_K _ _ (modal_K _ _
     (nec% (fun (hgI : g → IStar σ) (h : IStar σ → m ≠ n) (hg : g) => h (hgI hg))) hg)
     (r7_nd_guard m hm n hn h)⟩

/-- `NCg(g, Sum(m, n, o))` for numbers, where `g` necessarily gives `I*`. -/
theorem r7_ncg_sum (g : Prop) (hg : □ (g → IStar σ)) (m n o : Arith.ν σ)
    (hm : Arith.N σ m) (hn : Arith.N σ n) (ho : Arith.N σ o) :
    (Arith.Sum σ m n o → □ (g → Arith.Sum σ m n o)) ∧
      (¬ Arith.Sum σ m n o → □ (g → ¬ Arith.Sum σ m n o)) :=
  ⟨fun h => modal_K _ _ (nec% (fun (h : Arith.Sum σ m n o) (_ : g) => h)) (arith_Sum_box m n o h),
   fun h => (r7_sum_total m hm n hn).elim fun o' ho' =>
     have hne : o ≠ o' := fun e => h (e ▸ ho'.2)
     modal_K _ _ (modal_K _ _ (modal_K _ _
       (nec% (fun (hgI : g → IStar σ) (hne : IStar σ → o ≠ o') (hs' : Arith.Sum σ m n o')
         (hg : g) (hs : Arith.Sum σ m n o) =>
           hne (hgI hg) (r7_sum_fun (hgI hg) m n o hs o' hs')))
       hg) (r7_nd_guard o ho o' ho'.1 hne)) (arith_Sum_box m n o' ho'.2)⟩

/-- `NCg(g, Prod(m, n, o))` for numbers, where `g` necessarily gives `I*`. -/
theorem r7_ncg_prod (g : Prop) (hg : □ (g → IStar σ)) (m n o : Arith.ν σ)
    (hm : Arith.N σ m) (hn : Arith.N σ n) (ho : Arith.N σ o) :
    (Arith.Prod σ m n o → □ (g → Arith.Prod σ m n o)) ∧
      (¬ Arith.Prod σ m n o → □ (g → ¬ Arith.Prod σ m n o)) :=
  ⟨fun h => modal_K _ _ (nec% (fun (h : Arith.Prod σ m n o) (_ : g) => h))
     (arith_Prod_box m n o h),
   fun h => (r7_prod_total m hm n hn).elim fun o' ho' =>
     have hne : o ≠ o' := fun e => h (e ▸ ho'.2)
     modal_K _ _ (modal_K _ _ (modal_K _ _
       (nec% (fun (hgI : g → IStar σ) (hne : IStar σ → o ≠ o') (hs' : Arith.Prod σ m n o')
         (hg : g) (hs : Arith.Prod σ m n o) =>
           hne (hgI hg) (r7_prod_fun (hgI hg) m n o hs o' hs')))
       hg) (r7_nd_guard o ho o' ho'.1 hne)) (arith_Prod_box m n o' ho'.2)⟩

/-! ### The connectives and the quantifier -/

/-- `NCg(g, p) → NCg(g, ¬p)`. -/
theorem r7_ncg_neg (g p : Prop) :
    ((p → □ (g → p)) ∧ (¬ p → □ (g → ¬ p))) →
      ((¬ p → □ (g → ¬ p)) ∧ (¬ ¬ p → □ (g → ¬ ¬ p))) := fun h =>
  ⟨h.2, fun hnn => modal_K _ _ (nec% (fun (h : g → p) (hg : g) (hn : ¬ p) => hn (h hg)))
    (h.1 ((em p).elim id fun hn => (hnn hn).elim))⟩

/-- `NCg(g, p) → NCg(g, q) → NCg(g, p ∧ q)`. -/
theorem r7_ncg_conj (g p q : Prop) :
    ((p → □ (g → p)) ∧ (¬ p → □ (g → ¬ p))) → ((q → □ (g → q)) ∧ (¬ q → □ (g → ¬ q))) →
      ((p ∧ q → □ (g → p ∧ q)) ∧ (¬ (p ∧ q) → □ (g → ¬ (p ∧ q)))) := fun hp hq =>
  ⟨fun h => modal_K _ _ (modal_K _ _
      (nec% (fun (a : g → p) (b : g → q) (hg : g) => (⟨a hg, b hg⟩ : p ∧ q)))
      (hp.1 h.1)) (hq.1 h.2),
   fun hn => (em p).elim
     (fun a => (em q).elim (fun b => (hn ⟨a, b⟩).elim)
       (fun nb => modal_K _ _ (nec% (fun (nb : g → ¬ q) (hg : g) (h : p ∧ q) => nb hg h.2))
         (hq.2 nb)))
     (fun na => modal_K _ _ (nec% (fun (na : g → ¬ p) (hg : g) (h : p ∧ q) => na hg h.1))
       (hp.2 na))⟩

/-- `NCg(g, p) → NCg(g, q) → NCg(g, p ∨ q)`. -/
theorem r7_ncg_disj (g p q : Prop) :
    ((p → □ (g → p)) ∧ (¬ p → □ (g → ¬ p))) → ((q → □ (g → q)) ∧ (¬ q → □ (g → ¬ q))) →
      ((p ∨ q → □ (g → p ∨ q)) ∧ (¬ (p ∨ q) → □ (g → ¬ (p ∨ q)))) := fun hp hq =>
  ⟨fun h => h.elim
     (fun a => modal_K _ _ (nec% (fun (a : g → p) (hg : g) => (Or.inl (a hg) : p ∨ q))) (hp.1 a))
     (fun b => modal_K _ _ (nec% (fun (b : g → q) (hg : g) => (Or.inr (b hg) : p ∨ q))) (hq.1 b)),
   fun hn => modal_K _ _ (modal_K _ _
     (nec% (fun (na : g → ¬ p) (nb : g → ¬ q) (hg : g) (h : p ∨ q) => h.elim (na hg) (nb hg)))
     (hp.2 fun a => hn (Or.inl a))) (hq.2 fun b => hn (Or.inr b))⟩

/-- **The quantifier step**: if `NCg(g, Xv)` for every number `v`, then
`NCg(g, ∀v ∈ ℕ. Xv)`, given that the numbers are weakly inextensible under `g`. -/
theorem r7_ncg_all (g : Prop) (hW : Arith.WIg σ (Arith.N σ) g) (X : Arith.ν σ → Prop)
    (h : ∀ v, Arith.N σ v → (X v → □ (g → X v)) ∧ (¬ X v → □ (g → ¬ X v))) :
    ((∀ v, Arith.N σ v → X v) → □ (g → ∀ v, Arith.N σ v → X v)) ∧
      (¬ (∀ v, Arith.N σ v → X v) → □ (g → ¬ (∀ v, Arith.N σ v → X v))) :=
  ⟨fun hall => hW X fun v hv => (h v hv).1 (hall v hv),
   fun hn => (em (∃ v, Arith.N σ v ∧ ¬ X v)).elim
     (fun he => he.elim fun v hv => modal_K _ _ (modal_K _ _
       (nec% (fun (a : Arith.N σ v) (b : g → ¬ X v) (hg : g)
         (hall : ∀ v, Arith.N σ v → X v) => b hg (hall v a)))
       (arith_N_box v hv.1)) ((h v hv.1).2 hv.2))
     (fun hne => (hn fun v hv => (em (X v)).elim id fun hx => (hne ⟨v, hv, hx⟩).elim).elim)⟩

/-- **The last step**: `NCg(g, p)` gives `□(g → p) ∨ □(g → ¬p)`. -/
theorem r7_ncg_final (g p : Prop) :
    ((p → □ (g → p)) ∧ (¬ p → □ (g → ¬ p))) → □ (g → p) ∨ □ (g → ¬ p) := fun h =>
  (em p).elim (fun hp => Or.inl (h.1 hp)) (fun hn => Or.inr (h.2 hn))

/-! ### The hypothesis, from each premise set -/

/-- From weak inextensibility, guarded weak inextensibility. -/
theorem r7_wig_of_wi (g : Prop) (hwi : WeaklyInextensible (FiniteCardinality (σ := σ))) :
    Arith.WIg σ (Arith.N σ) g := fun X h =>
  modal_K _ _ (nec% (fun (a : ∀ v, FiniteCardinality v → g → X v) (hg : g) v
      (hv : Arith.N σ v) => a v hv hg))
    (hwi (fun v => g → X v) h)

/-- **Countable Boolean Completeness** at `σ`, `ν_σ → t` gives `WIg`, for any guard. -/
theorem r7_wig_of_cbc (g : Prop) :
    CountableBooleanCompleteness σ (((σ → Prop) → Prop) → Prop) → Arith.WIg σ (Arith.N σ) g :=
  fun cbc => r7_wig_of_wi g (Proofs.finiteCardinality_weaklyInextensible_of_cbc cbc)

/-- **Arithmetic Necessitism with B for `I_σ`** gives `WIg` under the guard `I_σ := ◇I*_σ`:
if `I_σ`, then `□◇◇I*`, so `□I*`, and the numbers are rigid; otherwise `□¬I*`, and the guard
is necessarily false. -/
theorem r7_wig_of_an_b : ArithmeticNecessitism σ → (◇ (IStar σ) → □ ◇ ◇ (IStar σ)) →
    Arith.WIg σ (Arith.N σ) (◇ (IStar σ)) := fun an hb =>
  (em (◇ (IStar σ))).elim
    (fun hI => r7_wig_of_wi _ (weaklyInextensible_of_inextensible
      (an (modal_K _ _ (nec% (fun (h : ◇ ◇ (IStar σ)) =>
        r7_iStar_of_dia (dia_mono _ _ (nec% (r7_iStar_of_dia (σ := σ))) h))) (hb hI))).2))
    (fun hnI X _ => modal_K _ _ (modal_K _ _
      (nec% (fun (h : ◇ (IStar σ) → IStar σ) (hn : ¬ IStar σ) (hg : ◇ (IStar σ)) =>
        ((hn (h hg)).elim : ∀ v, Arith.N σ v → X v)))
      (nec% (r7_iStar_of_dia (σ := σ)))) (box_not_of_not_dia _ hnI))

end shallow

/-! ### The Peano comparison between two counting types -/

section iso
variable {σ τ : Type} [Ty σ] [Ty τ]

theorem r7Iso_zero : Arith.r7Iso σ τ (Arith.zero σ) (Arith.zero τ) := fun _ h0 _ => h0

theorem r7Iso_step (i : Arith.ν σ) (j : Arith.ν τ) :
    Arith.N σ i → Arith.N τ j → Arith.r7Iso σ τ i j →
      Arith.r7Iso σ τ (Arith.suc σ i) (Arith.suc τ j) :=
  fun hi hj h R h0 hs => hs i j hi hj (h R h0 hs)

/-- The comparison is persistent, in `C`. -/
theorem r7Iso_box (a : Arith.ν σ) (b : Arith.ν τ) :
    Arith.r7Iso σ τ a b → □ (Arith.r7Iso σ τ a b) := fun h =>
  h (fun i j => □ (Arith.r7Iso σ τ i j)) (nec% (r7Iso_zero (σ := σ) (τ := τ)))
    fun i j hi hj hij => modal_K _ _ (modal_K _ _ (modal_K _ _
      (nec% (r7Iso_step (σ := σ) (τ := τ) i j)) (arith_N_box i hi)) (arith_N_box j hj)) hij

/-- Inversion of the comparison. -/
theorem r7Iso_inv (a : Arith.ν σ) (b : Arith.ν τ) : Arith.r7Iso σ τ a b →
    (a = Arith.zero σ ∧ b = Arith.zero τ) ∨ ∃ i j, Arith.N σ i ∧ Arith.N τ j ∧
      Arith.r7Iso σ τ i j ∧ a = Arith.suc σ i ∧ b = Arith.suc τ j :=
  fun h => (h (fun a b => Arith.r7Iso σ τ a b ∧ ((a = Arith.zero σ ∧ b = Arith.zero τ) ∨
      ∃ i j, Arith.N σ i ∧ Arith.N τ j ∧ Arith.r7Iso σ τ i j ∧
        a = Arith.suc σ i ∧ b = Arith.suc τ j))
    ⟨r7Iso_zero, Or.inl ⟨rfl, rfl⟩⟩
    (fun i j hi hj hij => ⟨r7Iso_step i j hi hj hij.1, Or.inr ⟨i, j, hi, hj, hij.1, rfl, rfl⟩⟩)).2

/-- Every number at `σ` is compared with a number at `τ`. -/
theorem r7Iso_total (a : Arith.ν σ) (ha : Arith.N σ a) :
    ∃ b, Arith.N τ b ∧ Arith.r7Iso σ τ a b :=
  (ha (fun Z => Arith.N σ Z ∧ ∃ b, Arith.N τ b ∧ Arith.r7Iso σ τ Z b)
    ⟨⟨arith_N_zero, Arith.zero τ, arith_N_zero, r7Iso_zero⟩,
     fun Y hY => ⟨arith_N_suc Y hY.1, hY.2.elim fun b hb =>
       ⟨Arith.suc τ b, arith_N_suc b hb.1, r7Iso_step Y b hY.1 hb.1 hb.2⟩⟩⟩).2

/-- Every number at `τ` is compared with a number at `σ`. -/
theorem r7Iso_onto (b : Arith.ν τ) (hb : Arith.N τ b) :
    ∃ a, Arith.N σ a ∧ Arith.r7Iso σ τ a b :=
  (hb (fun Z => Arith.N τ Z ∧ ∃ a, Arith.N σ a ∧ Arith.r7Iso σ τ a Z)
    ⟨⟨arith_N_zero, Arith.zero σ, arith_N_zero, r7Iso_zero⟩,
     fun Y hY => ⟨arith_N_suc Y hY.1, hY.2.elim fun a ha =>
       ⟨Arith.suc σ a, arith_N_suc a ha.1, r7Iso_step a Y ha.1 hY.1 ha.2⟩⟩⟩).2

/-- Under `I*_τ`, the comparison is injective. -/
theorem r7Iso_inj (hI : IStar τ) (a : Arith.ν σ) (b : Arith.ν τ) (h : Arith.r7Iso σ τ a b) :
    ∀ a', Arith.r7Iso σ τ a' b → a = a' :=
  h (fun a b => ∀ a', Arith.r7Iso σ τ a' b → a = a')
    (fun a' h => (r7Iso_inv a' _ h).elim (fun h => h.1.symm)
      fun h => h.elim fun _ hi => hi.elim fun j hj => absurd hj.2.2.2.2 (hI j j hj.2.1 hj.2.1).1)
    (fun i j _ hj hij a' h => (r7Iso_inv a' _ h).elim
      (fun h => absurd h.2.symm (hI j j hj hj).1)
      fun h => h.elim fun i' hi' => hi'.elim fun j' hj' =>
        have e : j = j' := (hI j j' hj hj'.2.1).2 hj'.2.2.2.2
        (congrArg (Arith.suc σ) (hij i' (e ▸ hj'.2.2.1))).trans hj'.2.2.2.1.symm)

/-- **Weak inextensibility passes along the Peano comparison**: if the numbers at `τ` are
weakly inextensible and necessarily Peano, the numbers at `σ` are weakly inextensible under
any guard. For `X` necessarily true of each number at `σ` under `g`, the property of `b` that
`g` gives `X` at whatever is compared with `b` is necessary at each number `b` at `τ` (the
number compared with `b` persists, and where `I*_τ` holds nothing else is compared with it), so
necessarily it holds of every number at `τ`; and every number at `σ` is compared with one. -/
theorem r7_wig_of_rigid (g : Prop) (hI : □ (IStar τ))
    (hwi : WeaklyInextensible (FiniteCardinality (σ := τ))) : Arith.WIg σ (Arith.N σ) g :=
  fun X h =>
    have hb : ∀ b : Arith.ν τ, FiniteCardinality b →
        □ (∀ a, Arith.r7Iso σ τ a b → g → X a) := fun b hb' =>
      (r7Iso_onto (σ := σ) b hb').elim fun a ha => modal_K _ _ (modal_K _ _ (modal_K _ _
        (nec% (fun (hI : IStar τ) (hr : Arith.r7Iso σ τ a b) (hx : g → X a) a'
          (hr' : Arith.r7Iso σ τ a' b) (hg : g) =>
            (r7Iso_inj hI a b hr a' hr' ▸ hx hg : X a')))
        hI) (r7Iso_box a b ha.2)) (h a ha.1)
    modal_K _ _ (nec% (fun (hall : ∀ b : Arith.ν τ, FiniteCardinality b →
        ∀ a, Arith.r7Iso σ τ a b → g → X a) (hg : g) a (ha : Arith.N σ a) =>
      (r7Iso_total (τ := τ) a ha).elim fun b hb => hall b hb.1 a hb.2 hg))
      (hwi (fun b => ∀ a, Arith.r7Iso σ τ a b → g → X a) hb)

/-- **Arithmetic Necessitism at `τ` with `□`Potential Infinity at `τ`** gives `WIg` at every
`σ`, for any guard. -/
theorem r7_wig_of_an_potInf (g : Prop) :
    ArithmeticNecessitism τ → □ (PotInf τ) → Arith.WIg σ (Arith.N σ) g := fun an hP =>
  have hI : □ (IStar τ) := modal_K _ _ (nec% (iStar_of_potentialInfinity (σ := τ))) hP
  r7_wig_of_rigid g hI (weaklyInextensible_of_inextensible (an hI).2)

end iso

/-! ### The steps with the vocabulary as variables

The metalogical induction instantiates these at the quoted vocabulary (`Arith.N.term σ` and the
rest, and `Arith.WIg.term σ`) and at the guard `I_σ` (`arithI σ`), all closed, one at a time,
then at up to three object terms at once; so the closed variables come first. -/

section rel
variable {σ : Type} [Ty σ]

/-- `□(I_σ → I*_σ)`, with `I_σ` written in the vocabulary, as `arithI` writes it. -/
theorem r7_guard_rel (N : Arith.ν σ → Prop) (z : Arith.ν σ) (s : Arith.ν σ → Arith.ν σ)
    (hN : N = Arith.N σ) (hz : z = Arith.zero σ) (hs : s = Arith.suc σ) :
    □ ((◇ (∀ m n : Arith.ν σ, N m → N n → ¬ z = s m ∧ (s m = s n → m = n))) → IStar σ) := by
  subst hN; subst hz; subst hs
  exact nec% (r7_iStar_of_dia (σ := σ))

theorem r7_ncg_N_rel (N : Arith.ν σ → Prop) (g : Prop) (n : Arith.ν σ) (hN : N = Arith.N σ)
    (hn : N n) : (N n → □ (g → N n)) ∧ (¬ N n → □ (g → ¬ N n)) := by
  subst hN; exact r7_ncg_N g n hn

theorem r7_ncg_eq_rel (N : Arith.ν σ → Prop) (g : Prop) (m n : Arith.ν σ)
    (hg : □ (g → IStar σ)) (hN : N = Arith.N σ) (hm : N m) (hn : N n) :
    (m = n → □ (g → m = n)) ∧ (¬ m = n → □ (g → ¬ m = n)) := by
  subst hN; exact r7_ncg_eq g hg m n hm hn

theorem r7_ncg_sum_rel (N : Arith.ν σ → Prop) (S : Arith.ν σ → Arith.ν σ → Arith.ν σ → Prop)
    (g : Prop) (m n o : Arith.ν σ) (hg : □ (g → IStar σ)) (hN : N = Arith.N σ)
    (hS : S = Arith.Sum σ) (hm : N m) (hn : N n) (ho : N o) :
    (S m n o → □ (g → S m n o)) ∧ (¬ S m n o → □ (g → ¬ S m n o)) := by
  subst hN; subst hS; exact r7_ncg_sum g hg m n o hm hn ho

theorem r7_ncg_prod_rel (N : Arith.ν σ → Prop) (Pr : Arith.ν σ → Arith.ν σ → Arith.ν σ → Prop)
    (g : Prop) (m n o : Arith.ν σ) (hg : □ (g → IStar σ)) (hN : N = Arith.N σ)
    (hP : Pr = Arith.Prod σ) (hm : N m) (hn : N n) (ho : N o) :
    (Pr m n o → □ (g → Pr m n o)) ∧ (¬ Pr m n o → □ (g → ¬ Pr m n o)) := by
  subst hN; subst hP; exact r7_ncg_prod g hg m n o hm hn ho

theorem r7_ncg_all_rel (N : Arith.ν σ → Prop) (W : (Arith.ν σ → Prop) → Prop → Prop) (g : Prop)
    (X : Arith.ν σ → Prop) (hN : N = Arith.N σ) (hW : W = Arith.WIg σ) (hWg : W N g)
    (h : ∀ v, N v → (X v → □ (g → X v)) ∧ (¬ X v → □ (g → ¬ X v))) :
    ((∀ v, N v → X v) → □ (g → ∀ v, N v → X v)) ∧
      (¬ (∀ v, N v → X v) → □ (g → ¬ (∀ v, N v → X v))) := by
  subst hN; subst hW; exact r7_ncg_all g hWg X h

/-- Countable Boolean Completeness gives the hypothesis. -/
theorem r7_wig_cbc_rel (cbc : CountableBooleanCompleteness σ (((σ → Prop) → Prop) → Prop))
    (N : Arith.ν σ → Prop) (W : (Arith.ν σ → Prop) → Prop → Prop) (g : Prop)
    (hN : N = Arith.N σ) (hW : W = Arith.WIg σ) : W N g := by
  subst hN; subst hW; exact r7_wig_of_cbc g cbc

/-- Arithmetic Necessitism and `B` for `I_σ` give the hypothesis, under the guard `I_σ`. -/
theorem r7_wig_an_b_rel (an : ArithmeticNecessitism σ) (N : Arith.ν σ → Prop) (z : Arith.ν σ) (s : Arith.ν σ → Arith.ν σ)
    (W : (Arith.ν σ → Prop) → Prop → Prop)
    (hN : N = Arith.N σ) (hz : z = Arith.zero σ) (hs : s = Arith.suc σ) (hW : W = Arith.WIg σ) :
      ((◇ (∀ m n : Arith.ν σ, N m → N n → ¬ z = s m ∧ (s m = s n → m = n))) →
        □ ◇ (◇ (∀ m n : Arith.ν σ, N m → N n → ¬ z = s m ∧ (s m = s n → m = n)))) →
      W N (◇ (∀ m n : Arith.ν σ, N m → N n → ¬ z = s m ∧ (s m = s n → m = n))) := by
  subst hN; subst hz; subst hs; subst hW; exact r7_wig_of_an_b an

/-- Arithmetic Necessitism and `□`Potential Infinity at `e` give the hypothesis at every type. -/
theorem r7_wig_an_potInfE_rel (an : ArithmeticNecessitism e) (hP : NecPotentialInfinityE)
    (N : Arith.ν σ → Prop) (W : (Arith.ν σ → Prop) → Prop → Prop)
    (g : Prop) (hN : N = Arith.N σ) (hW : W = Arith.WIg σ) : W N g := by
  subst hN; subst hW; exact r7_wig_of_an_potInf g an hP

/-- Arithmetic Necessitism and `□`Potential Infinity at `t` give the hypothesis at every type. -/
theorem r7_wig_an_potInfT_rel (an : ArithmeticNecessitism Prop) (hP : NecPotentialInfinityT)
    (N : Arith.ν σ → Prop) (W : (Arith.ν σ → Prop) → Prop → Prop)
    (g : Prop) (hN : N = Arith.N σ) (hW : W = Arith.WIg σ) : W N g := by
  subst hN; subst hW; exact r7_wig_of_an_potInf g an hP

end rel

#classicism_derive Classicism.r7_guard_rel Classicism.r7_ncg_N_rel Classicism.r7_ncg_eq_rel
  Classicism.r7_ncg_sum_rel Classicism.r7_ncg_prod_rel Classicism.r7_ncg_neg Classicism.r7_ncg_conj
  Classicism.r7_ncg_disj Classicism.r7_ncg_all_rel Classicism.r7_ncg_final Classicism.r7_wig_cbc_rel
  Classicism.r7_wig_an_b_rel Classicism.r7_wig_an_potInfE_rel Classicism.r7_wig_an_potInfT_rel

end Classicism
