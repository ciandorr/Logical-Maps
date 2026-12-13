import Classicism.Certified.Arithmetic
import Classicism.Background.Rigidity
import Classicism.Syntax.Blocks

/-!
# Real number structures, the analytical sentences, and the principles of analysis

The Background's section *Analysis* (`background/arithmetic.md`), at a type `σ`:

- the **shallow vocabulary**, quoted into pure terms with a type parameter by
  `#classicism_quote_term`, each with its reflection checked: `Anal.Real σ N 0 S X E`
  (`Real_σ(𝔑)`: numbers, membership, extensional, full), `Anal.Sum` and `Anal.Prod`
  (`Sum_𝔑`, `Prod_𝔑`, from the structure's zero and successor), `Anal.RigidStr`
  (`RigidStr(𝔑)`), and, for reference, `Anal.CH` (the Background's `CH(𝔑)` as displayed);
- the five structure variables `N 0 S X E` as a block of variables (`strTys σ`), so that
  `∀𝔑` and `∃𝔑` are `forallBlock`/`existsBlock`;
- the **analytical sentences** (`SForm K`, in free variables of the kinds `K`): number terms
  `0` and number variables; real variables; relation variables of arity `≥ 1`, each place
  typed for numbers or for reals; atoms `Smn`, `Sum(m,n,k)`, `Prod(m,n,k)`, `Enx`, `m = n`,
  `x = y` and `R ū`; `¬`, `∨`, `∧`; `∀n ∈ N`, `∀x ∈ X`, and unrestricted `∀R`. A
  *first-order* one has no relation variable (`SForm.FirstOrder`). Each is read in the
  structure by `SForm.read σ`, a formula of the pure language in the five structure
  variables;
- `RepPower_k(𝒫, 𝔑)` (`repPower`), with `Rigid` written out at the type of `k`-ary relations
  (`rigidF`);
- the principles, as axiom sets of the pure language over closed `σ`:
  `analyticNecessitism`, `secondOrderAnalyticNecessitism` (per `σ` and `n ≥ 1`),
  `necessityOfAnalysis`, `necessityOfSecondOrderAnalysis` and `nonContingencyOfCH`, the
  last with `CH` as the second-order analytical sentence `chSentence`;
- the three short entailments: Second-Order Analytic Necessitism gives Analytic Necessitism
  (drop the powers), and the Necessity of Second-Order Analysis gives the Necessity of
  Analysis and the Non-contingency of CH (their instances are among its instances).
-/


namespace Classicism.Anal
open Paper

/-- `Real_σ(N, 0, S, X, E)`: `(N, 0, S)` is a natural-number structure on entities of type
`σ` and the instances of `X` stand, by the membership relation `E`, extensionally and fully
for the sets of its numbers. -/
def Real (σ : Type) [Ty σ] (N : σ → Prop) (z : σ) (S : σ → σ → Prop) (X : σ → Prop)
    (E : σ → σ → Prop) : Prop :=
  -- numbers: zero is a number; successor relates numbers only, and each number to exactly
  -- one thing; zero is no successor; successor is injective; induction
  N z ∧ (∀ m n, S m n → N m ∧ N n) ∧ (∀ m, N m → ∃ n, S m n ∧ ∀ n', S m n' → n' = n) ∧
  (∀ m, ¬ S m z) ∧ (∀ m m' n, S m n → S m' n → m = m') ∧
  (∀ Y : σ → Prop, Y z → (∀ m n, Y m → S m n → Y n) → ∀ n, N n → Y n) ∧
  -- membership: `E` holds only of a number and a real, in that order
  (∀ n x, E n x → N n ∧ X x) ∧
  -- extensional
  (∀ x y, X x → X y → (∀ n, E n x ↔ E n y) → x = y) ∧
  -- full
  (∀ Y : σ → Prop, ∃ x, X x ∧ ∀ n, N n → (E n x ↔ Y n))

/-- `Sum_𝔑(m, n, k)`, from the structure's zero and successor. -/
def Sum (σ : Type) [Ty σ] (z : σ) (S : σ → σ → Prop) (m n k : σ) : Prop :=
  ∀ R : σ → σ → Prop, R z m → (∀ i j i' j', R i j ∧ S i i' ∧ S j j' → R i' j') → R n k

/-- `Prod_𝔑(m, n, k)`. -/
def Prod (σ : Type) [Ty σ] (z : σ) (S : σ → σ → Prop) (m n k : σ) : Prop :=
  ∀ R : σ → σ → Prop, R z z → (∀ i j i' j', R i j ∧ S i i' ∧ Sum σ z S m j j' → R i' j') → R n k

/-- `RigidStr(𝔑)`: `N`, `S`, `X` and `E` are rigid, and the numbers and reals are necessarily
distinct. -/
def RigidStr (σ : Type) [Ty σ] (N : σ → Prop) (_z : σ) (S : σ → σ → Prop) (X : σ → Prop)
    (E : σ → σ → Prop) : Prop :=
  Rigid N ∧ Rigid S ∧ Rigid X ∧ Rigid E ∧
    ∀ u v : σ, (N u ∨ X u) → (N v ∨ X v) → u ≠ v → □ (u ≠ v)

/-- `Y ≾ Z`: some relation is an injection from the `Y`s into the `Z`s (a relation taking each
`Y` to exactly one `Z`, and distinct `Y`s to distinct `Z`s). -/
def Inj {σ : Type} [Ty σ] (Y Z : σ → Prop) : Prop :=
  ∃ R : σ → σ → Prop, (∀ y, Y y → ∃ z, Z z ∧ R y z ∧ ∀ z', Z z' → R y z' → z' = z) ∧
    ∀ y y' z, Y y → Y y' → Z z → R y z → R y' z → y = y'

/-- `Y ≈ Z`: some relation is a bijection between the `Y`s and the `Z`s. -/
def Bij {σ : Type} [Ty σ] (Y Z : σ → Prop) : Prop :=
  ∃ R : σ → σ → Prop, (∀ y, Y y → ∃ z, Z z ∧ R y z ∧ ∀ z', Z z' → R y z' → z' = z) ∧
    (∀ y y' z, Y y → Y y' → Z z → R y z → R y' z → y = y') ∧ ∀ z, Z z → ∃ y, Y y ∧ R y z

/-- The Background's `CH(𝔑) := ∀Y. (∀x. Yx → Xx) → (Y ≾ N ∨ Y ≈ X)`, as displayed. The
principle `non-contingency-of-ch` reads instead the analytical sentence `Meta.chSentence`,
whose quantifiers over reals are restricted to `X` (see there). -/
def CH (σ : Type) [Ty σ] (N X : σ → Prop) : Prop :=
  ∀ Y : σ → Prop, (∀ x, Y x → X x) → Inj Y N ∨ Bij Y X

end Classicism.Anal

#classicism_quote_term Classicism.Anal.Real Classicism.Anal.Sum Classicism.Anal.Prod
  Classicism.Anal.RigidStr Classicism.Anal.CH

noncomputable section

namespace Classicism.Meta

/-! ### The structure variables -/

/-- The types of the five structure variables `N 0 S X E` at `σ`, `N` outermost. -/
abbrev strTys (σ : Ty) : List Ty :=
  [.rel (.arr σ .t), σ, .rel (.arr σ (.arr σ .t)), .rel (.arr σ .t), .rel (.arr σ (.arr σ .t))]

/-- The context of the five structure variables, `E` innermost. -/
abbrev strCtx (σ : Ty) : Ctx := Ctx.block (strTys σ) []

namespace Str
variable {σ : Ty}
/-- `N`. -/
def vN : Var (strCtx σ) (.rel (.arr σ .t)) := .succ (.succ (.succ (.succ .zero)))
/-- `0`. -/
def vZ : Var (strCtx σ) σ := .succ (.succ (.succ .zero))
/-- `S`. -/
def vS : Var (strCtx σ) (.rel (.arr σ (.arr σ .t))) := .succ (.succ .zero)
/-- `X`. -/
def vX : Var (strCtx σ) (.rel (.arr σ .t)) := .succ .zero
/-- `E`. -/
def vE : Var (strCtx σ) (.rel (.arr σ (.arr σ .t))) := .zero
end Str

/-- `Real_σ(𝔑)`, in the structure variables. -/
def realF (σ : Ty) : Formula Signature.pure (strCtx σ) :=
  .app (.app (.app (.app (.app (Anal.Real.term σ).close (.var Str.vN)) (.var Str.vZ))
    (.var Str.vS)) (.var Str.vX)) (.var Str.vE)

/-- `RigidStr(𝔑)`, in the structure variables. -/
def rigidStrF (σ : Ty) : Formula Signature.pure (strCtx σ) :=
  .app (.app (.app (.app (.app (Anal.RigidStr.term σ).close (.var Str.vN)) (.var Str.vZ))
    (.var Str.vS)) (.var Str.vX)) (.var Str.vE)

/-! ### Represented powers -/

/-- The relational type of `k`-ary relations on `σ`. -/
def naryR (σ : Ty) : Nat → RTy
  | 0 => .t
  | k + 1 => .arr σ (naryR σ k)

/-- `Rigid(Y)` at any relational type, written out as the Background (and
`Background/Rigidity.lean`) defines it: `□(∀x̄. Yx̄ → □Yx̄) ∧ □∀Z. (∀x̄. Yx̄ → □Zx̄) → □∀x̄. Yx̄ → Zx̄`. -/
def rigidF {Γ : Ctx} {ρ : RTy} (Y : Term Signature.pure Γ ρ) : Formula Signature.pure Γ :=
  Term.conj (Term.box (.app (.app (.inclR ρ) Y) (.app (.boxR ρ) Y)))
    (Term.box (Term.forall' (Term.imp (.app (.app (.inclR ρ) Y.weaken) (.app (.boxR ρ) Term.v0))
      (Term.box (.app (.app (.inclR ρ) Y.weaken) Term.v0)))))

/-- `D^k := λu₁ … u_k. ⋀ᵢ (N uᵢ ∨ X uᵢ)`, the `k`-tuples of numbers and reals. -/
def dTuple {Γ : Ctx} {σ : Ty} (N X : Term Signature.pure Γ (.rel (.arr σ .t))) :
    (k : Nat) → Term Signature.pure Γ (naryR σ k)
  | 0 => Term.top
  | k + 1 => .lam (.app (.app (.andR (naryR σ k))
      (.app (.constR (naryR σ k)) (Term.disj (.app N.weaken Term.v0) (.app X.weaken Term.v0))))
      (dTuple N.weaken X.weaken k))

/-- `RepPower_k(𝒫, 𝔑)`: `𝒫` is rigid; its instances are rigid `k`-ary relations holding only
of numbers and reals; and necessarily every `k`-ary relation agrees on the numbers and reals
with one of them: `□∀R∃Q. 𝒫Q ∧ ∀ū. D^kū ∧ Qū ↔ D^kū ∧ Rū`. -/
def repPower {Γ : Ctx} {σ : Ty} (N X : Term Signature.pure Γ (.rel (.arr σ .t))) (k : Nat)
    (P : Term Signature.pure Γ (.rel (.arr (.rel (naryR σ k)) .t))) : Formula Signature.pure Γ :=
  Term.conj (rigidF P)
    (Term.conj
      (Term.forall' (Term.imp (.app P.weaken Term.v0)
        (Term.conj (rigidF Term.v0) (.app (.app (.inclR (naryR σ k)) Term.v0)
          (dTuple N.weaken X.weaken k)))))
      (Term.box (Term.forall' (Term.exists' (Term.conj (.app P.weaken.weaken Term.v0)
        (.app (.app (.coextR (naryR σ k))
            (.app (.app (.andR (naryR σ k)) (dTuple N.weaken.weaken X.weaken.weaken k)) Term.v0))
          (.app (.app (.andR (naryR σ k)) (dTuple N.weaken.weaken X.weaken.weaken k)) Term.v1)))))))

/-- `∃𝒫_{k₁}. RepPower_{k₁}(𝒫_{k₁}) ∧ ∃𝒫_{k₂}. …`: represented powers of the given arities. -/
def powers {Γ : Ctx} {σ : Ty} : List Nat → (N X : Term Signature.pure Γ (.rel (.arr σ .t))) →
    Formula Signature.pure Γ
  | [], _, _ => Term.top
  | [k], N, X => Term.exists' (repPower N.weaken X.weaken k Term.v0)
  | k :: k' :: ks, N, X => Term.exists' (Term.conj (repPower N.weaken X.weaken k Term.v0)
      (powers (k' :: ks) N.weaken X.weaken))

/-! ### Analytic Necessitism and its second-order form -/

/-- The instance at `σ` of **Analytic Necessitism**:
`◇∃𝔑. Real_σ(𝔑) → ∃𝔑. RigidStr(𝔑) ∧ □Real_σ(𝔑)`. -/
def analyticNecessitismAt (σ : Ty) : Sentence Signature.pure :=
  Term.imp (Term.dia (Term.existsBlock (strTys σ) (realF σ)))
    (Term.existsBlock (strTys σ) (Term.conj (rigidStrF σ) (Term.box (realF σ))))

/-- The instance at `σ` and `n` of **Second-Order Analytic Necessitism**:
`◇∃𝔑. Real_σ(𝔑) → ∃𝔑. (RigidStr(𝔑) ∧ □Real_σ(𝔑)) ∧ ∃𝒫₁. RepPower₁(𝒫₁, 𝔑) ∧ … ∃𝒫ₙ. RepPowerₙ(𝒫ₙ, 𝔑)`,
the record's prenex `∃𝔑 𝒫₁ … 𝒫ₙ` with each `∃𝒫ₖ` moved in past the conjuncts that do not
mention it. -/
def secondOrderAnalyticNecessitismAt (σ : Ty) (n : Nat) : Sentence Signature.pure :=
  Term.imp (Term.dia (Term.existsBlock (strTys σ) (realF σ)))
    (Term.existsBlock (strTys σ) (Term.conj (Term.conj (rigidStrF σ) (Term.box (realF σ)))
      (powers (List.range' 1 n) (.var Str.vN) (.var Str.vX))))

/-! ### The analytical sentences -/

/-- The two kinds of individual term: numbers and reals. -/
inductive ASort
  | num
  | real

/-- The kinds of variable of an analytical sentence: a number or real variable, or a relation
variable whose places (at least one) are each for numbers or for reals. -/
inductive AKind
  | ind : ASort → AKind
  | rel : ASort → List ASort → AKind

/-- The object type of a variable of a kind, at `σ`: `σ`, or `σ → … → σ → t`. -/
def AKind.ty (σ : Ty) : AKind → Ty
  | .ind _ => σ
  | .rel _ l => .rel (naryR σ (l.length + 1))

/-- A variable of kind `k` among free variables of the kinds `K`, innermost first. -/
inductive AVar : List AKind → AKind → Type
  | zero {K k} : AVar (k :: K) k
  | succ {K k k'} : AVar K k → AVar (k' :: K) k

/-- A term of a sort: `0` or a number variable, or a real variable. -/
inductive ATerm' : List AKind → ASort → Type
  | zero {K} : ATerm' K .num
  | num {K} : AVar K (.ind .num) → ATerm' K .num
  | real {K} : AVar K (.ind .real) → ATerm' K .real

/-- A tuple of terms of the given sorts. -/
inductive AArgs (K : List AKind) : List ASort → Type
  | nil : AArgs K []
  | cons {s l} : ATerm' K s → AArgs K l → AArgs K (s :: l)

/-- **Analytical formulas** in free variables of the kinds `K`. -/
inductive SForm : List AKind → Type
  /-- `S m n`. -/
  | succ {K} : ATerm' K .num → ATerm' K .num → SForm K
  /-- `Sum(m, n, k)`. -/
  | sum {K} : ATerm' K .num → ATerm' K .num → ATerm' K .num → SForm K
  /-- `Prod(m, n, k)`. -/
  | prod {K} : ATerm' K .num → ATerm' K .num → ATerm' K .num → SForm K
  /-- `E n x`. -/
  | mem {K} : ATerm' K .num → ATerm' K .real → SForm K
  /-- `m = n`. -/
  | eqN {K} : ATerm' K .num → ATerm' K .num → SForm K
  /-- `x = y`. -/
  | eqR {K} : ATerm' K .real → ATerm' K .real → SForm K
  /-- `R ū`, the terms of the sorts of `R`'s places. -/
  | app {K s l} : AVar K (.rel s l) → AArgs K (s :: l) → SForm K
  | neg {K} : SForm K → SForm K
  | disj {K} : SForm K → SForm K → SForm K
  | conj {K} : SForm K → SForm K → SForm K
  /-- `∀n ∈ N. φ`. -/
  | allN {K} : SForm (.ind .num :: K) → SForm K
  /-- `∀x ∈ X. φ`. -/
  | allR {K} : SForm (.ind .real :: K) → SForm K
  /-- `∀R. φ`, unrestricted, for `R` a relation variable with places of the sorts `s :: l`. -/
  | allRel {K} (s : ASort) (l : List ASort) : SForm (.rel s l :: K) → SForm K

/-- A formula is **first-order** when it has no relation variable: no atom `R ū` and no `∀R`. -/
def SForm.FirstOrder : ∀ {K : List AKind}, SForm K → Prop
  | _, .succ _ _ | _, .sum _ _ _ | _, .prod _ _ _ | _, .mem _ _ | _, .eqN _ _ | _, .eqR _ _ => True
  | _, .app _ _ => False
  | _, .neg φ => φ.FirstOrder
  | _, .disj φ ψ | _, .conj φ ψ => φ.FirstOrder ∧ ψ.FirstOrder
  | _, .allN φ | _, .allR φ => φ.FirstOrder
  | _, .allRel _ _ _ => False

/-- The context of the reading: the formula's variables over the structure's. -/
def actx (σ : Ty) : List AKind → Ctx
  | [] => strCtx σ
  | k :: K => k.ty σ :: actx σ K

/-- A structure variable, in the reading's context. -/
def AVar.str {σ : Ty} {τ : Ty} : (K : List AKind) → Var (strCtx σ) τ → Var (actx σ K) τ
  | [], v => v
  | _ :: K, v => .succ (AVar.str K v)

/-- A variable of the formula, in the reading's context. -/
def AVar.read (σ : Ty) : ∀ {K : List AKind} {k : AKind}, AVar K k → Var (actx σ K) (k.ty σ)
  | _, _, .zero => .zero
  | _, _, .succ v => .succ (v.read σ)

/-- A term, read: zero is the structure's `0`. -/
def ATerm'.read (σ : Ty) {K : List AKind} : ∀ {s : ASort}, ATerm' K s → Term Signature.pure (actx σ K) σ
  | _, .zero => .var (AVar.str K Str.vZ)
  | _, .num v => .var (v.read σ)
  | _, .real v => .var (v.read σ)

/-- `R ū`: a relation applied to a tuple. -/
def AArgs.apply (σ : Ty) {K : List AKind} :
    ∀ {l : List ASort}, Term Signature.pure (actx σ K) (naryR σ l.length) → AArgs K l →
      Formula Signature.pure (actx σ K)
  | _, f, .nil => f
  | _, f, .cons a as => AArgs.apply σ (.app f (a.read σ)) as

/-- `A(𝔑)`: the reading of an analytical formula in the structure variables. -/
def SForm.read (σ : Ty) : ∀ {K : List AKind}, SForm K → Formula Signature.pure (actx σ K)
  | K, .succ m n => .app (.app (.var (AVar.str K Str.vS)) (m.read σ)) (n.read σ)
  | K, .sum m n k => .app (.app (.app (.app (.app (Anal.Sum.term σ).close
      (.var (AVar.str K Str.vZ))) (.var (AVar.str K Str.vS))) (m.read σ)) (n.read σ)) (k.read σ)
  | K, .prod m n k => .app (.app (.app (.app (.app (Anal.Prod.term σ).close
      (.var (AVar.str K Str.vZ))) (.var (AVar.str K Str.vS))) (m.read σ)) (n.read σ)) (k.read σ)
  | K, .mem n x => .app (.app (.var (AVar.str K Str.vE)) (n.read σ)) (x.read σ)
  | _, .eqN m n => Term.eq' (m.read σ) (n.read σ)
  | _, .eqR x y => Term.eq' (x.read σ) (y.read σ)
  | _, .app (s := s) (l := l) R as => AArgs.apply σ (l := s :: l) (.var (R.read σ)) as
  | _, .neg φ => Term.neg (φ.read σ)
  | _, .disj φ ψ => Term.disj (φ.read σ) (ψ.read σ)
  | _, .conj φ ψ => Term.conj (φ.read σ) (ψ.read σ)
  | K, .allN φ => Term.forall' (Term.imp (.app (.var (AVar.str (.ind .num :: K) Str.vN)) Term.v0)
      (φ.read σ))
  | K, .allR φ => Term.forall' (Term.imp (.app (.var (AVar.str (.ind .real :: K) Str.vX)) Term.v0)
      (φ.read σ))
  | _, .allRel _ _ φ => Term.forall' (φ.read σ)

/-- `□∀𝔑. Real_σ(𝔑) → A(𝔑) ∨ □∀𝔑. Real_σ(𝔑) → ¬A(𝔑)`, the instance at `σ` and `A` of the
necessity schemas. -/
def analysisInstance (σ : Ty) (A : SForm []) : Sentence Signature.pure :=
  Term.disj (Term.box (Term.forallBlock (strTys σ) (Term.imp (realF σ) (A.read σ))))
    (Term.box (Term.forallBlock (strTys σ) (Term.imp (realF σ) (Term.neg (A.read σ)))))

/-! ### The continuum hypothesis as an analytical sentence -/

namespace SForm
variable {K : List AKind}
/-- `φ → ψ`. -/
abbrev imp (φ ψ : SForm K) : SForm K := .disj (.neg φ) ψ
/-- `∃n ∈ N. φ`. -/
abbrev exN (φ : SForm (.ind .num :: K)) : SForm K := .neg (.allN (.neg φ))
/-- `∃x ∈ X. φ`. -/
abbrev exR (φ : SForm (.ind .real :: K)) : SForm K := .neg (.allR (.neg φ))
/-- `∃R. φ`. -/
abbrev exRel (s : ASort) (l : List ASort) (φ : SForm (.rel s l :: K)) : SForm K :=
  .neg (.allRel s l (.neg φ))
end SForm

/-- Variable shorthands, innermost `x0`. -/
abbrev x0 {K k} : AVar (k :: K) k := .zero
abbrev x1 {K k k₁} : AVar (k₁ :: k :: K) k := .succ .zero
abbrev x2 {K k k₁ k₂} : AVar (k₂ :: k₁ :: k :: K) k := .succ (.succ .zero)
abbrev x3 {K k k₁ k₂ k₃} : AVar (k₃ :: k₂ :: k₁ :: k :: K) k := .succ (.succ (.succ .zero))
abbrev x4 {K k k₁ k₂ k₃ k₄} : AVar (k₄ :: k₃ :: k₂ :: k₁ :: k :: K) k :=
  .succ (.succ (.succ (.succ .zero)))

/-- `R t t'`, for a binary relation variable. -/
abbrev app2 {K s s'} (R : AVar K (.rel s [s'])) (t : ATerm' K s) (t' : ATerm' K s') : SForm K :=
  .app R (.cons t (.cons t' .nil))

/-- `Y t`, for a unary relation variable. -/
abbrev app1 {K s} (Y : AVar K (.rel s [])) (t : ATerm' K s) : SForm K :=
  .app Y (.cons t .nil)

/-- `Y ≾ N`, in the context `Y :: K`, `Y` a property of reals: some relation `R` between reals
and numbers takes each real `x` with `Yx` to exactly one number, and distinct such reals to
distinct numbers. -/
def chInj {K : List AKind} : SForm (.rel .real [] :: K) :=
  -- context of the body: R, Y, …
  .exRel .real [.num] (.conj
    -- ∀x ∈ X. Yx → ∃n ∈ N. Rxn ∧ ∀n' ∈ N. Rxn' → n' = n
    (.allR (.imp (app1 x2 (.real x0)) (.exN (.conj (app2 x2 (.real x1) (.num x0))
      (.allN (.imp (app2 x3 (.real x2) (.num x0)) (.eqN (.num x0) (.num x1))))))))
    -- ∀x x' ∈ X ∀n ∈ N. Yx → Yx' → Rxn → Rx'n → x = x'
    (.allR (.allR (.allN (.imp (app1 x4 (.real x2)) (.imp (app1 x4 (.real x1))
      (.imp (app2 x3 (.real x2) (.num x0)) (.imp (app2 x3 (.real x1) (.num x0))
        (.eqR (.real x2) (.real x1))))))))))

/-- `Y ≈ X`, in the context `Y :: K`: some relation `R` between reals takes each real `x`
with `Yx` to exactly one real, distinct such reals to distinct reals, and some such real to
each real. -/
def chBij {K : List AKind} : SForm (.rel .real [] :: K) :=
  .exRel .real [.real] (.conj
    (.allR (.imp (app1 x2 (.real x0)) (.exR (.conj (app2 x2 (.real x1) (.real x0))
      (.allR (.imp (app2 x3 (.real x2) (.real x0)) (.eqR (.real x0) (.real x1))))))))
    (.conj
      (.allR (.allR (.allR (.imp (app1 x4 (.real x2)) (.imp (app1 x4 (.real x1))
        (.imp (app2 x3 (.real x2) (.real x0)) (.imp (app2 x3 (.real x1) (.real x0))
          (.eqR (.real x2) (.real x1)))))))))
      -- ∀y ∈ X ∃x ∈ X. Yx ∧ Rxy
      (.allR (.exR (.conj (app1 x3 (.real x0)) (app2 x2 (.real x0) (.real x1)))))))

/-- **The continuum hypothesis**, `CH(𝔑)`, as a second-order analytical sentence:
`∀Y. Y ≾ N ∨ Y ≈ X`, for `Y` a relation variable with one place for reals. Every quantifier
over reals in an analytical sentence is restricted to `X`, so the Background's
`(∀x. Yx → Xx) →` becomes this: a property `Y` of reals is read on the reals only. -/
def chSentence : SForm [] := .allRel .real [] (.disj chInj chBij)

namespace AxiomSet

/-- **Analytic Necessitism**, in the pure language, one sentence for each closed type `σ`. -/
def analyticNecessitism : AxiomSet Signature.pure := fun a =>
  ∃ σ : Ty, σ.Closed ∧ a = analyticNecessitismAt σ

/-- **Second-Order Analytic Necessitism**, one sentence for each closed `σ` and `n ≥ 1`. -/
def secondOrderAnalyticNecessitism : AxiomSet Signature.pure := fun a =>
  ∃ σ : Ty, σ.Closed ∧ ∃ n : Nat, 1 ≤ n ∧ a = secondOrderAnalyticNecessitismAt σ n

/-- **Necessity of Analysis**: `□∀𝔑. Real_σ(𝔑) → A(𝔑) ∨ □∀𝔑. Real_σ(𝔑) → ¬A(𝔑)`, for each
closed `σ` and each first-order analytical sentence `A`. -/
def necessityOfAnalysis : AxiomSet Signature.pure := fun a =>
  ∃ σ : Ty, σ.Closed ∧ ∃ A : SForm [], A.FirstOrder ∧ a = analysisInstance σ A

/-- **Necessity of Second-Order Analysis**: the same, for each second-order analytical
sentence `A`. -/
def necessityOfSecondOrderAnalysis : AxiomSet Signature.pure := fun a =>
  ∃ σ : Ty, σ.Closed ∧ ∃ A : SForm [], a = analysisInstance σ A

/-- **Non-contingency of the Continuum Hypothesis**: the instance at `chSentence`, for each
closed `σ`. -/
def nonContingencyOfCH : AxiomSet Signature.pure := fun a =>
  ∃ σ : Ty, σ.Closed ∧ a = analysisInstance σ chSentence

end AxiomSet

/-! ### The short entailments -/

open AxiomSet

/-- **The Necessity of Second-Order Analysis gives the Necessity of Analysis**: a first-order
analytical sentence is a second-order one, read the same way. -/
theorem necessityOfSecondOrderAnalysis_entails_necessityOfAnalysis :
    necessityOfSecondOrderAnalysis ⟹ necessityOfAnalysis :=
  Entails.of_subset fun _ ⟨σ, hσ, A, _, h⟩ => ⟨σ, hσ, A, h⟩

/-- **The Necessity of Second-Order Analysis gives the Non-contingency of CH**: CH is a
second-order analytical sentence. -/
theorem necessityOfSecondOrderAnalysis_entails_nonContingencyOfCH :
    necessityOfSecondOrderAnalysis ⟹ nonContingencyOfCH :=
  Entails.of_subset fun _ ⟨σ, hσ, h⟩ => ⟨σ, hσ, chSentence, h⟩

/-- `∃x̄. P`, and `P ⊢ Q` with the block's variables fresh, give `∃x̄. Q`. -/
theorem Derivable.existsBlock_mono {Sig : Signature} {Ax : AxiomSet Sig} (σs : List Ty)
    {Γ : Ctx} {Δ : List (Formula Sig Γ)} {p q : Formula Sig (Ctx.block σs Γ)}
    (h : Derivable Ax Δ (Term.existsBlock σs p))
    (hpq : Derivable Ax (p :: Hyps.wkBlock σs Δ) q) : Derivable Ax Δ (Term.existsBlock σs q) :=
  Derivable.exEBlock σs h (Derivable.exIBlock_vars σs hpq)

/-- **Second-Order Analytic Necessitism gives Analytic Necessitism**: its instance at `σ` and
`n = 1` gives the instance at `σ`, dropping the represented power. -/
theorem secondOrderAnalyticNecessitism_entails_analyticNecessitism :
    secondOrderAnalyticNecessitism ⟹ analyticNecessitism := by
  rintro _ ⟨σ, hσ, rfl⟩
  have hax : Theorem (C.axioms ∪ secondOrderAnalyticNecessitism)
      (secondOrderAnalyticNecessitismAt σ 1) :=
    Derivable.axiom (Or.inr ⟨σ, hσ, 1, le_refl 1, rfl⟩)
  refine Derivable.impI ?_
  have h := Derivable.impE (Derivable.weaken₁ hax) Derivable.hyp₀
  exact Derivable.existsBlock_mono (strTys σ) h (Derivable.andE₁ Derivable.hyp₀)

end Classicism.Meta

end
