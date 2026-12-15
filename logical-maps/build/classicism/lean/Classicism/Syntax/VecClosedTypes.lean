import Classicism.Syntax.VectorizeDerivable
import Classicism.Syntax.ClosedTypes

/-!
# Vectorization keeps a term in the paper's language

The list form of a principle, `P.X.listQuoted σs`, is the principle quoted at a type variable
and vectorized along an assignment of the list `σs` to it (`Syntax/Vectorize.lean`). When the
list is of closed types, every type in the result is closed: the list form is a sentence of
the paper's language, so the sentence schemas (No Pure Contingency, Possibility, …) apply to
its instances. This module proves that once, for every term.

A term's types are **closed on** `p : Nat → Bool` (`Term.closedOn`) when every type in it is
closed but for type variables `i` with `p i`. If the assignment `θ` gives each such variable a
list of closed types, the readable translation `t.vec θ` has only closed types
(`Term.vec_closedTypes`). `closedOn` is computed by evaluation on a concrete term, such as a
principle quoted at `var 0`, with no list mentioned; the lemma then gives the closedness of the
list form at every closed list (`listSchema_closedTypes_of`).

The proof follows `Term.vecData_sound`: a logical relation on the views (`Ty.VecOK`), saying
that the bodies and applications a view records are in the paper's language.

Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 12 December 2026 (branch
`cloud/l5-arithmetic-analysis`).
-/

namespace Classicism.Meta

variable {Sig : Signature}

set_option linter.unusedSectionVars false

/-! ### Types closed but for some variables -/

mutual
  /-- Every type variable in the type is one of those `p` admits. -/
  def Ty.closedOn (p : Nat → Bool) : Ty → Bool
    | .e => true
    | .rel ρ => RTy.closedOn p ρ
    | .var i => p i
  /-- Every type variable in the relational type is one of those `p` admits. -/
  def RTy.closedOn (p : Nat → Bool) : RTy → Bool
    | .t => true
    | .arr σ ρ => Ty.closedOn p σ && RTy.closedOn p ρ
end

section
variable {p : Nat → Bool} {θ : Assign} (Hθ : ∀ i, p i = true → Ty.AllClosed (θ i))
include Hθ

mutual
  /-- A type closed on `p` becomes a list of closed types. -/
  theorem Ty.vec_allClosed_of_closedOn : ∀ {σ : Ty}, Ty.closedOn p σ = true →
      Ty.AllClosed (σ.vec θ)
    | .e, _ => Ty.allClosed_singleton trivial
    | .rel ρ, h => Ty.allClosed_singleton (σ := .rel (ρ.vec θ))
        (RTy.vec_closed_of_closedOn (ρ := ρ) h)
    | .var i, h => Hθ i h
  /-- A relational type closed on `p` becomes a closed relational type. -/
  theorem RTy.vec_closed_of_closedOn : ∀ {ρ : RTy}, RTy.closedOn p ρ = true →
      (ρ.vec θ).Closed
    | .t, _ => trivial
    | .arr σ ρ, h => by
      simp only [RTy.closedOn, Bool.and_eq_true] at h
      rw [RTy.vec_arr, RTy.closed_arrs]
      exact ⟨Ty.vec_allClosed_of_closedOn h.1, RTy.vec_closed_of_closedOn h.2⟩
end

end

/-! ### Terms closed but for some variables -/

/-- Every type in the term is closed but for the type variables `p` admits: `closedTypes`
with `closedOn p` in place of `Closed`. -/
def Term.closedOn (p : Nat → Bool) : ∀ {Γ : Ctx} {σ : Ty}, Term Sig Γ σ → Bool
  | _, σ, .var _ => σ.closedOn p
  | _, _, .const c => decide (Sig.typeOf c).Closed
  | _, _, .app f a => f.closedOn p && a.closedOn p
  | _, _, .lam (σ := σ) b => σ.closedOn p && b.closedOn p
  | _, _, .and | _, _, .or | _, _, .not => true
  | _, _, .all σ | _, _, .ex σ | _, _, .eq σ => σ.closedOn p
  | _, _, .constR ρ | _, _, .negR ρ | _, _, .andR ρ | _, _, .orR ρ | _, _, .coextR ρ
  | _, _, .boxR ρ | _, _, .inclR ρ => ρ.closedOn p

/-! ### Tuples in the paper's language, and the block forms -/

/-- Every term of the tuple is in the paper's language. -/
def Terms.ClosedTypes : ∀ {Γ : Ctx} {σs : List Ty}, Terms Sig Γ σs → Prop
  | _, [], _ => True
  | _, _ :: _, as => as.head.closedTypes = true ∧ Terms.ClosedTypes as.tail

theorem Terms.closedTypes_rename {Γ Δ : Ctx} (r : Ren Γ Δ) :
    ∀ {σs : List Ty} (as : Terms Sig Γ σs), (as.rename r).ClosedTypes ↔ as.ClosedTypes
  | [], _ => Iff.rfl
  | _ :: _, as => by
    show (as.head.rename r).closedTypes = true ∧ (Terms.rename r as.tail).ClosedTypes ↔ _
    rw [Term.closedTypes_rename, Terms.closedTypes_rename r as.tail]; rfl

theorem Terms.closedTypes_vars : ∀ (σs : List Ty) (Γ : Ctx), Ty.AllClosed σs →
    (Terms.vars (Sig := Sig) σs Γ).ClosedTypes
  | [], _, _ => trivial
  | σ :: σs, Γ, h => by
    refine ⟨?_, Terms.closedTypes_vars σs (σ :: Γ) h.tail⟩
    show ((Term.var .zero : Term Sig (σ :: Γ) σ).rename (Ren.wkBlock σs)).closedTypes = true
    rw [Term.closedTypes_rename]; exact decide_eq_true h.head

theorem Terms.closedTypes_cast {Γ : Ctx} {σs σs' : List Ty} (h : σs = σs')
    (as : Terms Sig Γ σs) : (Terms.cast h as).ClosedTypes ↔ as.ClosedTypes := by
  subst h; rfl

theorem Terms.closedTypes_single {Γ : Ctx} {σ : Ty} (a : Term Sig Γ σ) :
    (Terms.single a).ClosedTypes ↔ a.closedTypes = true :=
  ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩

namespace Term

theorem closedTypes_appBlock_of : ∀ {Γ : Ctx} {σs : List Ty} {ρ : RTy}
    (f : Term Sig Γ (σs ⇒* ρ)) (as : Terms Sig Γ σs), f.closedTypes = true →
    as.ClosedTypes → (appBlock f as).closedTypes = true
  | _, [], _, f, _, hf, _ => hf
  | _, _ :: _, _, f, as, hf, ha =>
    closedTypes_appBlock_of (.app f as.head) as.tail
      (by simp only [closedTypes, hf, ha.1, Bool.and_self]) ha.2

theorem closedTypes_lamBlock_of : ∀ (σs : List Ty) {Γ : Ctx} {ρ : RTy}
    (b : Term Sig (Ctx.block σs Γ) ρ), Ty.AllClosed σs → b.closedTypes = true →
    (lamBlock σs b).closedTypes = true
  | [], _, _, _, _, hb => hb
  | σ :: σs, _, _, b, h, hb => by
    simp only [lamBlock, closedTypes, decide_eq_true h.head, Bool.true_and]
    exact closedTypes_lamBlock_of σs b h.tail hb

theorem closedTypes_forallBlock_of : ∀ (σs : List Ty) {Γ : Ctx}
    (b : Formula Sig (Ctx.block σs Γ)), Ty.AllClosed σs → b.closedTypes = true →
    (forallBlock σs b).closedTypes = true
  | [], _, _, _, hb => hb
  | σ :: σs, _, b, h, hb => by
    simp only [forallBlock, closedTypes_forall', decide_eq_true h.head, Bool.true_and]
    exact closedTypes_forallBlock_of σs b h.tail hb

theorem closedTypes_existsBlock_of : ∀ (σs : List Ty) {Γ : Ctx}
    (b : Formula Sig (Ctx.block σs Γ)), Ty.AllClosed σs → b.closedTypes = true →
    (existsBlock σs b).closedTypes = true
  | [], _, _, _, hb => hb
  | σ :: σs, _, b, h, hb => by
    simp only [existsBlock, closedTypes_exists', decide_eq_true h.head, Bool.true_and]
    exact closedTypes_existsBlock_of σs b h.tail hb

theorem closedTypes_eqBlock_of : ∀ {Γ : Ctx} {σs : List Ty} (as bs : Terms Sig Γ σs),
    as.ClosedTypes → bs.ClosedTypes → (eqBlock as bs).closedTypes = true
  | _, [], _, _, _, _ => rfl
  | _, [_], as, bs, ha, hb => by
    simp only [eqBlock, closedTypes_eq', ha.1, hb.1, Bool.and_self]
  | _, _ :: _ :: _, as, bs, ha, hb => by
    simp only [eqBlock, closedTypes_conj, closedTypes_eq', ha.1, hb.1, Bool.and_self,
      Bool.true_and]
    exact closedTypes_eqBlock_of as.tail bs.tail ha.2 hb.2

theorem closedTypes_var_rename_of {Γ Δ : Ctx} {σ : Ty} (v : Var Γ σ) (r : Ren Γ Δ) (h : σ.Closed) :
    ((Term.var v : Term Sig Γ σ).rename r).closedTypes = true := by
  rw [closedTypes_rename]; exact decide_eq_true h

theorem closedTypes_allC_of : ∀ (σs : List Ty) {Γ : Ctx}, Ty.AllClosed σs →
    (allC (Sig := Sig) σs (Γ := Γ)).closedTypes = true
  | [], _, _ => rfl
  | [σ], _, h => decide_eq_true h.head
  | σ :: τ :: σs, Γ, h => by
    have hc : (RTy.arrs (σ :: τ :: σs) RTy.t).Closed := (RTy.closed_arrs _ _).2 ⟨h, trivial⟩
    simp only [allC, closedTypes, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨hc, closedTypes_forallBlock_of _ _ h ?_⟩
    exact closedTypes_appBlock_of _ _ (closedTypes_var_rename_of _ _ hc)
      (Terms.closedTypes_vars _ _ h)

theorem closedTypes_exC_of : ∀ (σs : List Ty) {Γ : Ctx}, Ty.AllClosed σs →
    (exC (Sig := Sig) σs (Γ := Γ)).closedTypes = true
  | [], _, _ => rfl
  | [σ], _, h => decide_eq_true h.head
  | σ :: τ :: σs, Γ, h => by
    have hc : (RTy.arrs (σ :: τ :: σs) RTy.t).Closed := (RTy.closed_arrs _ _).2 ⟨h, trivial⟩
    simp only [exC, closedTypes, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨hc, closedTypes_existsBlock_of _ _ h ?_⟩
    exact closedTypes_appBlock_of _ _ (closedTypes_var_rename_of _ _ hc)
      (Terms.closedTypes_vars _ _ h)

theorem closedTypes_eqC_of : ∀ (σs : List Ty) {Γ : Ctx}, Ty.AllClosed σs →
    (eqC (Sig := Sig) σs (Γ := Γ)).closedTypes = true
  | [], _, _ => rfl
  | [σ], _, h => decide_eq_true h.head
  | σ :: τ :: σs, Γ, h => by
    simp only [eqC]
    refine closedTypes_lamBlock_of _ _ h (closedTypes_lamBlock_of _ _ h
      (closedTypes_eqBlock_of _ _ ?_ (Terms.closedTypes_vars _ _ h)))
    exact (Terms.closedTypes_rename _ _).2 (Terms.closedTypes_vars _ _ h)

end Term

/-! ### The readable translation -/

section
variable (θ : Assign)

mutual
  /-- A view is **in the paper's language**: the abstraction body and the applications it
  records have only closed types, given arguments that do. -/
  def Ty.VecOK : ∀ (σ : Ty) {Γ : Ctx}, Ty.VecView Sig θ Γ σ → Prop
    | .rel ρ, _, w => RTy.VecOK ρ w
    | .e, _, _ => True
    | .var _, _, _ => True
  /-- The same, at a relational type. -/
  def RTy.VecOK : ∀ (ρ : RTy) {Γ : Ctx}, RTy.VecView Sig θ Γ ρ → Prop
    | .t, _, _ => True
    | .arr σ ρ, Γ, w =>
      (∀ body, w.1 = some body → body.closedTypes = true) ∧
      (∀ dx : Terms Sig (Ctx.vec θ Γ) (σ.vec θ) × Ty.VecView Sig θ Γ σ,
        dx.1.ClosedTypes → Ty.VecOK σ dx.2 →
        ∀ d, w.2 dx = some d → d.1.closedTypes = true ∧ RTy.VecOK ρ d.2)
end

mutual
  theorem Ty.vecOK_none : ∀ (σ : Ty) {Γ : Ctx}, Ty.VecOK (Sig := Sig) θ σ (Γ := Γ) (Ty.VecView.none σ)
    | .rel ρ, _ => RTy.vecOK_none ρ
    | .e, _ => trivial
    | .var _, _ => trivial
  theorem RTy.vecOK_none : ∀ (ρ : RTy) {Γ : Ctx}, RTy.VecOK (Sig := Sig) θ ρ (Γ := Γ) (RTy.VecView.none ρ)
    | .t, _ => trivial
    | .arr _ _, _ => ⟨(fun _ h => nomatch h), (fun _ _ _ _ h => nomatch h)⟩
end

variable {θ} {p : Nat → Bool} (Hθ : ∀ i, p i = true → Ty.AllClosed (θ i))
include Hθ

theorem Var.vec_closedTypes : ∀ {Γ : Ctx} {σ : Ty} (v : Var Γ σ), Ty.closedOn p σ = true →
    (Var.vec (Sig := Sig) θ v).ClosedTypes
  | σ :: Γ, _, .zero, h =>
    Terms.closedTypes_vars (σ.vec θ) (Ctx.vec θ Γ) (Ty.vec_allClosed_of_closedOn Hθ h)
  | _ :: _, _, .succ v, h => by
    rw [Var.vec_succ, Terms.closedTypes_rename]; exact Var.vec_closedTypes v h

variable (hc : Sig.VecFixed θ)

/-- **The readable translation of a term closed on `p` is in the paper's language**, and
its view too. -/
theorem Term.vecData_closedTypes : ∀ {Γ : Ctx} {σ : Ty} (t : Term Sig Γ σ), t.closedOn p = true →
    (t.vecData θ hc).1.ClosedTypes ∧ Ty.VecOK θ σ (t.vecData θ hc).2
  | _, _, .var v, h => ⟨Var.vec_closedTypes Hθ v h, Ty.vecOK_none θ _⟩
  | _, _, .const c, h => ⟨(Terms.closedTypes_cast _ _).2 ((Terms.closedTypes_single _).2 h),
      Ty.vecOK_none θ _⟩
  | _, _, .app (ρ := ρ) f a, h => by
    simp only [Term.closedOn, Bool.and_eq_true] at h
    obtain ⟨hf, hfw⟩ := Term.vecData_closedTypes f h.1
    obtain ⟨ha, haw⟩ := Term.vecData_closedTypes a h.2
    show (match (f.vecData θ hc).2.2 (a.vecData θ hc) with
        | some d => (Terms.single d.1, d.2)
        | Option.none => (Terms.single (Term.appBlock (f.vecData θ hc).1.head1 (a.vecData θ hc).1),
            RTy.VecView.none ρ)).1.ClosedTypes ∧ RTy.VecOK θ ρ (match (f.vecData θ hc).2.2 (a.vecData θ hc) with
        | some d => (Terms.single d.1, d.2)
        | Option.none => (Terms.single (Term.appBlock (f.vecData θ hc).1.head1 (a.vecData θ hc).1),
            RTy.VecView.none ρ)).2
    cases hd : (f.vecData θ hc).2.2 (a.vecData θ hc) with
    | some d =>
      obtain ⟨h₁, h₂⟩ := hfw.2 (a.vecData θ hc) ha haw d hd
      exact ⟨⟨h₁, trivial⟩, h₂⟩
    | none =>
      exact ⟨⟨Term.closedTypes_appBlock_of _ _ hf.1 ha, trivial⟩, RTy.vecOK_none θ ρ⟩
  | _, _, .lam (σ := σ) b, h => by
    simp only [Term.closedOn, Bool.and_eq_true] at h
    obtain ⟨hb, _⟩ := Term.vecData_closedTypes b h.2
    have hσ := Ty.vec_allClosed_of_closedOn Hθ h.1
    refine ⟨⟨Term.closedTypes_lamBlock_of _ _ hσ hb.1, trivial⟩, ?_, fun _ _ _ _ h => nomatch h⟩
    intro body hbody
    cases hbody
    exact hb.1
  | _, _, .and, _ => ⟨⟨rfl, trivial⟩, Ty.vecOK_none θ _⟩
  | _, _, .or, _ => ⟨⟨rfl, trivial⟩, Ty.vecOK_none θ _⟩
  | _, _, .not, _ => ⟨⟨rfl, trivial⟩, Ty.vecOK_none θ _⟩
  | _, _, .all σ, h => by
    have hσ := Ty.vec_allClosed_of_closedOn Hθ (σ := σ) h
    refine ⟨⟨Term.closedTypes_allC_of _ hσ, trivial⟩, (fun _ h => nomatch h), ?_⟩
    intro dx _ hxw d hd
    obtain ⟨body, hbody, rfl⟩ := Option.map_eq_some_iff.1 hd
    exact ⟨Term.closedTypes_forallBlock_of _ _ hσ (hxw.1 body hbody), trivial⟩
  | _, _, .ex σ, h => by
    have hσ := Ty.vec_allClosed_of_closedOn Hθ (σ := σ) h
    refine ⟨⟨Term.closedTypes_exC_of _ hσ, trivial⟩, (fun _ h => nomatch h), ?_⟩
    intro dx _ hxw d hd
    obtain ⟨body, hbody, rfl⟩ := Option.map_eq_some_iff.1 hd
    exact ⟨Term.closedTypes_existsBlock_of _ _ hσ (hxw.1 body hbody), trivial⟩
  | _, _, .eq σ, h => by
    have hσ := Ty.vec_allClosed_of_closedOn Hθ (σ := σ) h
    refine ⟨⟨Term.closedTypes_eqC_of _ hσ, trivial⟩, (fun _ h => nomatch h), ?_⟩
    intro dx hx _ d hd
    cases hd
    refine ⟨Term.closedTypes_appBlock_of _ _ (Term.closedTypes_eqC_of _ hσ) hx,
      (fun _ h => nomatch h), ?_⟩
    intro dy hy _ d' hd'
    cases hd'
    exact ⟨Term.closedTypes_eqBlock_of _ _ hx hy, trivial⟩
  | _, _, .constR ρ, h => ⟨⟨decide_eq_true (RTy.vec_closed_of_closedOn Hθ h), trivial⟩, Ty.vecOK_none θ _⟩
  | _, _, .negR ρ, h => ⟨⟨decide_eq_true (RTy.vec_closed_of_closedOn Hθ h), trivial⟩, Ty.vecOK_none θ _⟩
  | _, _, .andR ρ, h => ⟨⟨decide_eq_true (RTy.vec_closed_of_closedOn Hθ h), trivial⟩, Ty.vecOK_none θ _⟩
  | _, _, .orR ρ, h => ⟨⟨decide_eq_true (RTy.vec_closed_of_closedOn Hθ h), trivial⟩, Ty.vecOK_none θ _⟩
  | _, _, .coextR ρ, h => ⟨⟨decide_eq_true (RTy.vec_closed_of_closedOn Hθ h), trivial⟩, Ty.vecOK_none θ _⟩
  | _, _, .boxR ρ, h => ⟨⟨decide_eq_true (RTy.vec_closed_of_closedOn Hθ h), trivial⟩, Ty.vecOK_none θ _⟩
  | _, _, .inclR ρ, h => ⟨⟨decide_eq_true (RTy.vec_closed_of_closedOn Hθ h), trivial⟩, Ty.vecOK_none θ _⟩

/-- **The readable translation of a formula closed on `p`, along an assignment of closed
types to the variables `p` admits, is in the paper's language.** -/
theorem Term.vec1_closedTypes {Γ : Ctx} {ρ : RTy} (t : Term Sig Γ ρ) (h : t.closedOn p = true) :
    (t.vec1 θ hc).closedTypes = true :=
  (Term.vecData_closedTypes Hθ hc t h).1.1

end

/-- **The list form of a principle is in the paper's language** (`P.X.listSchema_closedTypes`):
for a principle quoted with one Ty-parameter, `q`, whose instance at the type variable `0` is
closed but for that variable (checked by evaluation), every instance of the list form at a
list of closed types has only closed types. -/
theorem AxiomSet.listSchema_closedTypes_of (q : Ty → Sentence Signature.pure)
    (hq : (q (.var 0)).closedOn (· == 0) = true) :
    AxiomSet.ClosedTypes (fun a => ∃ σs : List Ty, Ty.AllClosed σs ∧
      a = Term.vec1 (Assign.ofList [σs]) (Signature.pure_vecFixed _) (q (.var 0))) := by
  rintro a ⟨σs, hσs, rfl⟩
  refine Term.vec1_closedTypes (p := (· == 0)) ?_ _ _ hq
  intro i hi
  have : i = 0 := by simpa using hi
  subst this
  exact hσs

end Classicism.Meta
