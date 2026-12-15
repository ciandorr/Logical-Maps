import Classicism.StrongPossibility.ParameterFree
import Classicism.StrongPossibility.CodingProperty
import Classicism.StrongPossibility.FiniteMaxSupport
import Classicism.Coalesced.DistinguishedDefinable
import Classicism.Semantics.IntensionalFull
import Classicism.Semantics.FullModels
import Mathlib.CategoryTheory.SingleObj

/-! The consistency half of `writeups/strong-possibility-signature-r-inconsistent.md`, for
the term `Q := λF. ∃pq. C(p,q) ∧ ◇(q ∧ ¬Fp)` built from the coding term `C` (`Coding.op`).

This file is `ParameterFreeLicences.lean` with the earlier parameter-free term replaced by
`Coding.op` and its separation property (`Coding.canonical_separation`, derived from the
coding property). Nothing in the argument depends on which term `Q` is beyond that.

* The Descriptive Sum Lemma (`guard_of_descriptors`): at the root of a descriptive
  coalesced sum (`Representatives.model` over the canonical family) where `J` fails,
  `Ψ_J := ∀F. QF = QR_Q → □(J → F(QR_Q))` holds. Each tester at the root has a closed
  description, and the necessitated separation property (`Separation`, supplied by
  `Coding.canonical_separation`) controls it at every exit.
* The guard `K` is true at the root with one copy of each individual name
  (`permanent_licence`) and false with two copies (`copies_fail_permanent`).
* `pure_licence_of_finite` reduces an arbitrary closed-type signature to finite ones.

The descriptor-root and licence arguments are those of `UnaryLicences.lean`,
`UnaryUniformPositive.lean`, `UnaryUniformNegative.lean` and `PermanentReturns.lean`,
retyped for a tester of type `t → t` and restated here so that this development does not
depend on the unary files. -/

noncomputable section
namespace Classicism.Meta.CodingSP

open CategoryTheory Intensional Coalesced DistinguishedDefinable Term
open StrongPossibility.ParamFree (P Tst Fam)
open StrongPossibility.Coding (op rho diag canonical_separation)
open Classicism.Proofs.ParamFreeSP

/-- The guard law `λJ. Ψ_J`, with `Q` substituted, in the pure language. -/
noncomputable def guardedLaw : Term Signature.pure [] ((P : Ty) ⇒ RTy.t) :=
  Term.apply guarded.term op

/-- `Ψ_J`. -/
def guardedAt {Sig : Signature} (g : Sentence Sig) : Sentence Sig :=
  .app (ofPure guardedLaw) g

abbrev params : Ctx := [Ty.rel Tst]

/-- The diagonal, spelled as the quoted guard law spells it. -/
def diagX (Sig : Signature) : Term Sig params P :=
  let q : Term Sig params (.rel Fam) := op.close
  .app q (.lam (exists' (conj (eq' (.app q.weaken.weaken v0) v1) (neg (.app v0 v1)))))

def sameOutput (Sig : Signature) : Formula Sig params := eq' (.app op.close v0) (diagX Sig)

def acceptsDiagonal (Sig : Signature) : Formula Sig params := .app v0 (diagX Sig)

def expandedGuard {Sig : Signature} (g : Sentence Sig) : Sentence Sig :=
  forall' (Term.imp (sameOutput Sig) (box (Term.imp g.close (acceptsDiagonal Sig))))

private theorem weaken_close {Sig : Signature} {σ τ : Ty} (t : Term Sig [] σ) :
    t.weaken (τ := τ) = t.close := by
  unfold Term.weaken Term.close
  apply congrArg (fun r => t.rename r)
  funext σ v; cases v

theorem guardedAt_conv {Sig : Signature} (g : Sentence Sig) :
    guardedAt g ≡ expandedGuard g := by
  unfold expandedGuard
  rw [← weaken_close]
  exact Conv.beta _ g

def plug {Sig : Signature} (f : Term Sig [] (.rel Tst)) : Sub Sig params [] := Sub.cons f Sub.id

theorem diag_plug {Sig : Signature} (f : Term Sig [] (.rel Tst)) :
    (diagX Sig).subst (plug f) = diag := rfl

theorem sameOutput_plug {Sig : Signature} (f : Term Sig [] (.rel Tst)) :
    (sameOutput Sig).subst (plug f) = eq' (.app op f) diag := rfl

theorem accepts_plug {Sig : Signature} (f : Term Sig [] (.rel Tst)) :
    (acceptsDiagonal Sig).subst (plug f) = .app f diag := rfl

/-- The necessitated separation property, on the canonical family. -/
def Separation (Sig : Signature) [Countable Sig.Const] : Prop :=
  ∀ f : Term Sig [] (.rel Tst),
    (∀ k, (canonicalFamily Sig k).HoldsSentence (eq' (.app op f) diag)) →
    ∀ k, (canonicalFamily Sig k).HoldsSentence (box (.app f diag))

theorem separation (Sig : Signature) [Countable Sig.Const] : Separation Sig :=
  fun f pos => canonical_separation f pos

section DescriptorRoot

variable {Sig : Signature} [Countable Sig.Const]
local notation "A" => canonicalFamily Sig
variable (R : Representatives Sig) (ne : Nonempty R.carrier)
local notation "RA" => Representatives.action (canonicalFamily Sig) R
local notation "desc" => Representatives.descriptor (canonicalFamily Sig) R
local notation "V" => Representatives.model (canonicalFamily Sig) R ne
local notation "mV" => Representatives.isModel (canonicalFamily Sig) R ne canonicalFamily_isModel

private theorem desc_after (σ : Ty) (x : (RA).D σ)
    {k} {z} (h : (A k).W₀ ⟶ z) :
    (A k).Incl σ z ((RA).tr σ (k := k) h x) =
    (A k).sem h (desc σ x) .nil := by
  have H := (RA).tr_map σ h (dist A k) x
  change (RA).tr σ (k := k) (𝟙 _ ≫ h) x = _ at H
  rw [Category.id_comp] at H
  rw [H, (A k).Incl_map, ← Representatives.descriptor_at]
  simpa only [Category.id_comp, Premodel.push, IEnv.map] using
    ((A k).sem_push (𝟙 _) (desc σ x) .nil h).symm

/-- At every exit, substituting the closed description gives the transported formula. -/
private theorem descriptor_exit (p : Formula Sig params) (f : (RA).D (.rel Tst))
    {k} {z} (h : (A k).W₀ ⟶ z) :
    (V).Holds (CoalescedSum.arr (baseArrows A) (x := ⟨k,z⟩) h) p
      (.cons ((RA).tr _ (k := k) h f) .nil) ↔
    (A k).Holds h (p.subst (plug (desc _ f))) .nil := by
  let K := A k
  let G : IEnv (K.Dom z) params := .cons ((RA).tr _ (k := k) h f) .nil
  refine ((RA).holds_arr (Representatives.inclusion A R) ne
    (Representatives.value A R) (k := k) h p G).trans ?_
  have E := K.rebase_sem_congr (funext fun c =>
    tr_eq_map (Representatives.transports A R) c h) (𝟙 z) p G
  refine (Set.ext_iff.mp E ⟨z, PUnit.unit, 𝟙 z⟩).trans ?_
  have base := K.holds_truncate h (𝟙 z) p G
  rw [Category.comp_id] at base
  refine base.trans ?_
  have env : G = K.subEnv (canonicalFamily_isModel k) h (plug (desc _ f)) .nil := by
    apply IEnv.ext
    intro σ v
    apply K.Incl_injective σ _
    rw [K.Incl_subEnv_get]
    cases v with
    | zero => exact desc_after R _ f h
    | succ v => cases v
  unfold Premodel.Holds
  rw [K.sem_subst (canonicalFamily_isModel k), ← env]

omit [Countable Sig.Const] in
private theorem persist_eq {C : Type} [SmallCategory C]
    (K : Premodel Sig C) (m : K.IsModel) {Γ : Ctx} {τ : Ty} {u v : Term Sig Γ τ}
    (g : IEnv (K.Dom K.W₀) Γ) (H : K.Holds (𝟙 _) (eq' u v) g)
    {z} (h : K.W₀ ⟶ z) : K.Holds h (eq' u v) (K.push h g) := by
  have eq := congrArg (Outer.map K.inner τ h) ((K.holds_eq m _ _ _ _).1 H)
  rw [← K.sem_push (𝟙 _) u g h, ← K.sem_push (𝟙 _) v g h, Category.id_comp] at eq
  exact (K.holds_eq m _ _ _ _).2 eq

private theorem descriptor_endpoint (sep : Separation Sig) (guard : Sentence Sig)
    (off : ¬ (V).HoldsSentence guard) : (V).HoldsSentence (expandedGuard guard) := by
  unfold Premodel.HoldsSentence
  rw [expandedGuard, (V).holds_forall mV]
  intro f
  rw [(V).holds_imp mV, (V).holds_box mV]
  intro pos
  let g : IEnv ((V).Dom (V).W₀) params := .cons f .nil
  have hp : ∀ k, (A k).HoldsSentence (eq' (.app op (desc _ f)) diag) := by
    intro k
    let h := CoalescedSum.arr (baseArrows A) (x := ⟨k,(A k).W₀⟩) (dist A k)
    rw [← sameOutput_plug]
    exact (descriptor_exit R ne (sameOutput Sig) f (dist A k)).mp
      (persist_eq (V) mV g pos h)
  intro site h
  rw [(V).holds_imp mV]
  intro hm
  cases site with
  | root =>
    cases h
    exact False.elim (off (((V).holds_close _ _ _).1 hm))
  | of site =>
    rcases site with ⟨k,z⟩
    rw [Category.id_comp]
    apply (descriptor_exit R ne (acceptsDiagonal Sig) f h).mpr
    rw [accepts_plug]
    apply ((A k).holdsSentence_truncate (show (A k).W₀ ⟶ z from h) _).mp
    exact ((A k).box_iff_truncate (canonicalFamily_isModel k) _).mp (sep _ hp k) z h

/-- The Descriptive Sum Lemma: a root where `J` fails satisfies `Ψ_J`. -/
theorem guard_of_descriptors (sep : Separation Sig) (guard : Sentence Sig)
    (off : ¬ (V).HoldsSentence guard) : (V).HoldsSentence (guardedAt guard) := by
  unfold Premodel.HoldsSentence Premodel.Holds
  rw [(V).sem_conv mV (guardedAt_conv guard)]
  exact descriptor_endpoint R ne sep guard off

end DescriptorRoot

/-- The public signature's consistent sentences occur at the canonical entrances
for every choice of individual representatives. -/
theorem representatives_complete {Sig : Signature} [Countable Sig.Const] (hS : Sig.Closed)
    (R : Representatives Sig) : (Representatives.action (canonicalFamily Sig) R).CompleteComponentsSig
      (Representatives.value (canonicalFamily Sig) R) := by
  intro p hp cons
  obtain ⟨w, hw⟩ := canonicalFamily_complete hS p hp cons
  refine ⟨w, (canonicalFamily Sig w).W₀, dist (canonicalFamily Sig) w, ?_⟩
  rwa [component_dist (Representatives.transports (canonicalFamily Sig) R) w]

/-- A sentence true at the root of a descriptive coalesced sum is consistent with Maximalism. -/
theorem representatives_licence {Sig : Signature} [Countable Sig.Const] (hS : Sig.Closed)
    (R : Representatives Sig) (ne : Nonempty R.carrier) {p : Sentence Sig}
    (hp : (Representatives.model (canonicalFamily Sig) R ne).HoldsSentence p) :
    AxiomSet.Consistent (AxiomSet.maximalist ∪ AxiomSet.single p) := by
  let A := canonicalFamily Sig
  let B := Representatives.model A R ne
  have M : B.IsModel := Representatives.isModel A R ne canonicalFamily_isModel
  apply AxiomSet.Consistent.of_model B M
  apply B.holdsAx_union _ (B.holdsAx_single hp)
  exact B.holdsAx_union B.holdsAx_empty
    ((Representatives.action A R).holdsAx_distinctnessC_of_complete _ _ _ M (representatives_complete hS R))

/-! ### The guard `K` -/

/-- The arrow making a distinction permanent preserves it on every continuation. -/
theorem holds_permanent_iff {Sig : Signature} {C : Type} [SmallCategory C]
    (B : Premodel Sig C) (M : B.IsModel) :
    B.HoldsSentence (ofPure (Sig := Sig) permanent.term) ↔
      ∀ x y : B.Dom B.W₀ .e, x ≠ y → ∃ (V : C) (h : B.W₀ ⟶ V),
        ∀ (U : C) (k : V ⟶ U), (B.inner .e).map (h ≫ k) x ≠ (B.inner .e).map (h ≫ k) y := by
  change B.Holds (𝟙 _) (forall' (forall' (σ := .e) (Term.imp (neg (eq' v1 v0))
    (dia (box (neg (eq' v1 v0))))))) .nil ↔ _
  simp only [B.holds_forall M, B.holds_imp M, B.holds_dia M, B.holds_box M]
  simp only [B.holds_neg M, B.holds_eq_var M, IEnv.get_map, IEnv.get, Functor.map_comp_apply]

section Positive

variable {Sig : Signature}
private abbrev Individual := names (Sig := Sig) .e

private abbrev classicalIndividuals (Sig : Signature) : SingleObj Unit ⥤ Type :=
  (Functor.const _).obj Sig.Const

private def classicalValue (c : Sig.Const) : ∀ τ : Ty,
    (FullT (classicalIndividuals Sig) τ).obj (SingleObj.star Unit)
  | .e => c
  | .var _ => c
  | .rel _ => ∅

private def nameValue {C : Type} [SmallCategory C] (B : Premodel Sig C)
    (x : Individual (Sig := Sig)) : B.Dom B.W₀ .e :=
  castD (D := B.Dom B.W₀) x.2 (B.I x.1)

private theorem sem_name {C : Type} [SmallCategory C] (B : Premodel Sig C)
    (x : Individual (Sig := Sig)) {V : C} (h : B.W₀ ⟶ V) {Γ : Ctx}
    (env : IEnv (B.Dom V) Γ) :
    B.sem h (constAt x.1 x.2) env = (B.inner .e).map h (nameValue B x) := by
  rw [sem_constAt]
  exact (castD_map (D := B.Dom B.W₀) (D' := B.Dom V) (fun τ => (B.inner τ).map h)
    x.2 (B.I x.1)).symm

private abbrev apart (x y : Individual (Sig := Sig)) : Sentence Sig :=
  neg (eq' (constAt x.1 x.2) (constAt y.1 y.2))

private theorem consistently_box_apart (x y : Individual (Sig := Sig)) (hxy : x ≠ y) :
    AxiomSet.Consistent (AxiomSet.single (box (apart x y))) := by
  let B : Premodel Sig (SingleObj Unit) := Premodel.full (classicalIndividuals Sig)
    (SingleObj.star Unit) (fun _ => ⟨x.1⟩) (fun c => classicalValue c (Sig.typeOf c))
  have M : B.IsModel := Premodel.full_isModel _
  have denotes (n : Individual (Sig := Sig)) : nameValue B n = n.1 := by
    have castValue (c : Sig.Const) (τ : Ty) (h : Sig.typeOf c = τ) :
        castD (D := fun σ => (FullT (classicalIndividuals Sig) σ).obj (SingleObj.star Unit))
          h (classicalValue c (Sig.typeOf c)) = classicalValue c τ := by cases h; rfl
    exact castValue n.1 .e n.2
  apply AxiomSet.Consistent.of_model B M
  apply B.holdsAx_single
  rw [Premodel.HoldsSentence, B.holds_box M]
  intro V k
  rw [B.holds_neg M, B.holds_eq M, sem_name B x, sem_name B y]
  change nameValue B x ≠ nameValue B y
  rw [denotes, denotes]
  exact fun same => hxy (Subtype.ext same)

/-- `K` holds at the root with one copy of each individual name. -/
theorem permanent_licence [Countable Sig.Const] (hS : Sig.Closed)
    (hn : Nonempty (names (Sig := Sig) .e)) :
    AxiomSet.Consistent (AxiomSet.maximalist ∪
      AxiomSet.single (ofPure (Sig := Sig) permanent.term)) := by
  let A := canonicalFamily Sig
  let R := ordinary Sig
  let B := Representatives.model A R hn
  have M : B.IsModel := Representatives.isModel A R hn canonicalFamily_isModel
  apply representatives_licence hS R hn
  apply (holds_permanent_iff B M).2
  intro x y hxy
  have closed : (box (apart x y)).closedTypes = true := by
    have nameClosed (c : Sig.Const) {τ : Ty} (hc : Sig.typeOf c = τ) :
        (constAt (Γ := []) c hc).closedTypes = true := by
      cases hc
      simpa only [constAt, Term.closedTypes] using (decide_eq_true (hS c))
    simp [apart, nameClosed]
  have visit := (Representatives.action A R).holds_dia_of_completeSig (Representatives.value A R)
    (Representatives.inclusion A R) hn M (representatives_complete hS R)
    closed (consistently_box_apart x y hxy)
  change B.Holds (𝟙 _) (dia (box (apart x y))) .nil at visit
  simp only [B.holds_dia M, B.holds_box M, apart, B.holds_neg M, B.holds_eq M,
    Category.id_comp] at visit
  have denotes (n : Individual (Sig := Sig)) : nameValue B n = n := by
    exact Representatives.cast_value A R n.1 n.2
  obtain ⟨V, h, separated⟩ := visit
  refine ⟨V, h, fun U k => ?_⟩
  have distinct := separated k
  rw [sem_name B x, sem_name B y, denotes x, denotes y] at distinct
  exact distinct

end Positive

section Negative

variable {Sig : Signature} [Countable Sig.Const]

/-- Two copies of each individual name. -/
def copies (Sig : Signature) : Representatives Sig where
  carrier := names (Sig := Sig) .e × Bool
  read := Prod.fst
  named n := (n, false)
  read_named _ := rfl

/-- With two copies of a name, `K` fails at the root: the copies differ there and are
identified at every exit. -/
theorem copies_fail_permanent (hS : Sig.Closed) (n : names (Sig := Sig) .e)
    (ne : Nonempty (copies Sig).carrier) :
    ¬ (Representatives.model (canonicalFamily Sig) (copies Sig) ne).HoldsSentence
      (ofPure permanent.term) := by
  let A := canonicalFamily Sig
  let B := Representatives.model A (copies Sig) ne
  have M : B.IsModel := Representatives.isModel A (copies Sig) ne canonicalFamily_isModel
  obtain ⟨w, _⟩ := Completeness.exists_world (Ax := AxiomSet.empty) hS (fun _ h => h.elim)
    (AxiomSet.Consistent.of_model B M B.holdsAx_empty)
  intro guard
  let x : B.Dom B.W₀ .e := (n, false)
  let y : B.Dom B.W₀ .e := (n, true)
  have diff : x ≠ y := fun e => Bool.noConfusion (congrArg Prod.snd e)
  obtain ⟨V, h, stays⟩ := (holds_permanent_iff B M).1 guard x y diff
  cases V with
  | root =>
    exact stays (.of ⟨w, (A w).W₀⟩) (CoalescedSum.arr (baseArrows A) (dist A w)) rfl
  | of site =>
    rcases site with ⟨i, z⟩
    exact stays (.of ⟨i,z⟩) (𝟙 _) rfl

/-- `Ψ_K` holds at the root with two copies of a name. -/
theorem guarded_permanent_licence (hS : Sig.Closed) (hn : Nonempty (names (Sig := Sig) .e)) :
    AxiomSet.Consistent (AxiomSet.maximalist ∪ AxiomSet.single
      (guardedAt (ofPure (Sig := Sig) permanent.term))) := by
  let n := Classical.choice hn
  let ne : Nonempty (copies Sig).carrier := ⟨(n,false)⟩
  apply representatives_licence hS (copies Sig) ne
  exact guard_of_descriptors (copies Sig) ne (separation Sig) _
    (copies_fail_permanent hS n ne)

end Negative

/-! ### Assembling the contradiction -/

open FiniteMaxSupport

/-- A fixed pure licence in every finite marked language transfers to every
closed-type signature, even if it has no individual names of its own. -/
theorem pure_licence_of_finite {Sig : Signature} (hS : Sig.Closed) (p : Sentence Signature.pure)
    (localCon : ∀ (T : Signature) [Finite T.Const], T.Closed →
      Nonempty (Coalesced.DistinguishedDefinable.names (Sig := T) .e) →
      AxiomSet.Consistent (AxiomSet.maximalist ∪ AxiomSet.single (ofPure (Sig := T) p))) :
    AxiomSet.Consistent (AxiomSet.maximalist ∪ AxiomSet.single (ofPure (Sig := Sig) p)) := by
  apply consistent_max_of_finite hS _ ∅ Set.finite_empty
  intro U hU _ hp
  rw [narrow_ofPure U p hp]
  let _ : Finite (marked U).Const := marked_finite hU
  exact localCon (marked U) (marked_closed hS U) ⟨⟨.inr (),rfl⟩⟩

/-- The Guard Lemma for `K`, instantiated at `Q`, as a pure theorem. -/
private theorem return_law (q : Term Signature.pure [] Fam)
    (law : Term Signature.pure [] ((P : Ty) ⇒ RTy.t)) :
    C.TheoremMinus (Term.imp (eq' law (Term.apply guarded.term q))
      (Term.imp (diaNe permanent.term) (neg (diaNe (.app law permanent.term))))) :=
  Derivable.allE₂β permanent_returns.derivable q law

/-- The two licences `K` and `Ψ_K` contradict Strong Possibility. -/
theorem inconsistent_of_permanent_licences {Sig : Signature}
    (pos : AxiomSet.Consistent (AxiomSet.maximalist ∪
      AxiomSet.single (ofPure (Sig := Sig) permanent.term)))
    (guard : AxiomSet.Consistent (AxiomSet.maximalist ∪
      AxiomSet.single (guardedAt (ofPure (Sig := Sig) permanent.term)))) :
    ¬ AxiomSet.Consistent (AxiomSet.strongPossibility Sig) := by
  have pureLaw := Theorem.mp (return_law op guardedLaw) (Derivable.refl guardedLaw)
  have clause : C.TheoremMinus (Term.imp (diaNe (ofPure (Sig := Sig) permanent.term))
      (neg (diaNe (guardedAt (ofPure permanent.term))))) := C.TheoremMinus.ofPure pureLaw
  have hp : AxiomSet.strongPossibility Sig (diaNe (ofPure permanent.term)) := ⟨rfl,_,pos,rfl⟩
  have hg : AxiomSet.strongPossibility Sig (diaNe (guardedAt (ofPure permanent.term))) :=
    ⟨rfl,_,guard,rfl⟩
  exact fun hc => hc <| Derivable.notE (Theorem.ax hg)
    (Theorem.mp (Theorem.ofCMinus clause) (Theorem.ax hp))

/-- Strong Possibility is inconsistent in every closed-type signature. -/
theorem inconsistent_in_closed_signature {Sig : Signature} (hS : Sig.Closed) :
    ¬ AxiomSet.Consistent (AxiomSet.strongPossibility Sig) := by
  apply inconsistent_of_permanent_licences
  · exact pure_licence_of_finite hS permanent.term fun _ _ closed named =>
      permanent_licence closed named
  · exact pure_licence_of_finite hS (.app guardedLaw permanent.term)
      fun _ _ closed named => guarded_permanent_licence closed named

theorem inconsistent_in_admitted_signature {Sig : Signature} (hs : Sig.Admitted) :
    ¬ AxiomSet.Consistent (AxiomSet.strongPossibility Sig) :=
  inconsistent_in_closed_signature hs.1

/-- The pure language is one instance. -/
theorem pure_inconsistent : ¬ AxiomSet.Consistent (AxiomSet.strongPossibility Signature.pure) :=
  inconsistent_in_closed_signature (by intro name; exact nomatch name)

end Classicism.Meta.CodingSP
