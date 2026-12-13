import Classicism.Models.R6PointThree
import Classicism.Models.SmallFull.FrameMeets

/-!
# The point and three, forward (`symmetry-constrained-full-point-and-three-forward`), R6

The member of `symmetry-constrained-full` with the objects of the point and three, `W₀ = {x}`
and `X = Fin 3`, but only the arrows forward: the identity of `W₀`, every map `W₀ → X`, and the
permutations of `X`. The symmetries are the permutations at `X` and the identity at `W₀`; the
model is the symmetric ideally full model of the base (`SymBase.model`).

Two facts carry the frame conditions: no arrow leads from `X` to `W₀`, and every arrow from an
object to itself is a symmetry. So a world seen from a world at the same object is its image
under a symmetry, and a world at `X` sees only worlds at `X`.

Claude Opus 5.5 (Anthropic), prompted by Cian Dorr (branch `cloud/r6-result-models`,
12 December 2026).
-/

namespace Classicism.Meta.Intensional.R6PointThreeForward

open CategoryTheory R6PointThree

/-- The arrows: everything out of `W₀`, nothing from `X` to `W₀`, the permutations of `X`. -/
def FwdArr : ∀ {i j : Bool}, (ptX i → ptX j) → Prop
  | false, _, _ => True
  | true, false, _ => False
  | true, true, f => Function.Bijective f

theorem fwdArr_comp : ∀ {i j k : Bool} {f : ptX i → ptX j} {g : ptX j → ptX k},
    FwdArr f → FwdArr g → FwdArr (g ∘ f)
  | false, _, _, _, _, _, _ => trivial
  | true, false, _, _, _, hf, _ => hf.elim
  | true, true, false, _, _, _, hg => hg.elim
  | true, true, true, _, _, hf, hg => Function.Bijective.comp hg hf

def fwdCat : FunCat where
  Obj := Bool
  X := ptX
  Arr := FwdArr
  arr_id i := match i with
    | false => trivial
    | true => Function.bijective_id
  arr_comp := fwdArr_comp

/-- The symmetries: the permutations of `X`, the identity at `W₀`. -/
def fwdSyms : ∀ V : fwdCat.Ob, Set (V ⟶ V)
  | false => Set.univ
  | true => {g | Function.Bijective (FunCat.fn g)}

/-- Every arrow from an object to itself is a symmetry. -/
theorem mem_fwdSyms : ∀ {V : fwdCat.Ob} (g : V ⟶ V), g ∈ fwdSyms V
  | false, _ => trivial
  | true, g => g.2

theorem fwdSyms_symGroup : SymGroup fwdSyms := by
  intro V g hg
  match V, g, hg with
  | false, g, _ =>
    exact ⟨g, trivial, FunCat.hom_ext (funext fun _ => rfl), FunCat.hom_ext (funext fun _ => rfl)⟩
  | true, g, hg =>
    let e := Equiv.ofBijective _ hg
    refine ⟨FunCat.arr (F := fwdCat) (i := true) (j := true) e.symm e.symm.bijective,
      e.symm.bijective, ?_, ?_⟩
    · exact FunCat.hom_ext (funext fun x => e.symm_apply_apply x)
    · exact FunCat.hom_ext (funext fun x => e.apply_symm_apply x)

def fwdBase : SymBase where
  F := fwdCat
  G := fwdSyms
  G_id _ := mem_fwdSyms _
  G_comp _ _ := mem_fwdSyms _
  G_inv := fwdSyms_symGroup
  W₀ := (false : Bool)
  ne V := match V with
    | false => ⟨()⟩
    | true => ⟨(0 : Fin 3)⟩
  J := PinIdeal.fin _
  J_base _ h := h

/-- **The model** of `symmetry-constrained-full-point-and-three-forward`. -/
noncomputable abbrev model : Premodel Signature.pure fwdCat.Ob := fwdBase.model

theorem model_isModel : model.IsModel := fwdBase.model_isModel

instance fwd_finite_Ob : Finite fwdBase.F.Ob := inferInstanceAs (Finite Bool)

theorem fwd_finite_X (i : fwdBase.F.Ob) : Finite (fwdBase.F.X i) := r6_finite_X i

theorem fwd_extFull : model.ExtFull := r6_extFull_of fwdBase fwd_finite_X

theorem fwd_finitely_many_propositions_everywhere : model.FinitelyManyPropositionsEverywhere :=
  r6_finitely_many_propositions_everywhere_of fwdBase fwd_finite_X

theorem fwd_finitely_many_propositions : model.FinitelyManyPropositions :=
  fwd_finitely_many_propositions_everywhere (𝟙 _)

/-! ### The frame -/

/-- No arrow leads from `X` to `W₀`. -/
theorem fwd_no_back {V U : fwdCat.Ob} (hV : V = true) (hU : U = false) (m : V ⟶ U) : False := by
  subst hV; subst hU; exact m.2

/-- A world seen from a world at the same object is its image under a symmetry. -/
theorem fwd_symImage_of_sees {V : fwdCat.Ob} (s t : FrameWorld V) (hst : s.Sees t) (he : s.1 = t.1) :
    Premodel.SymImage fwdSyms s t := by
  obtain ⟨U, s⟩ := s
  obtain ⟨T, t⟩ := t
  dsimp only at he
  subst he
  obtain ⟨m, hm⟩ := hst
  exact ⟨m, mem_fwdSyms m, Sigma.ext rfl (heq_of_eq hm.symm)⟩

/-- A world at `X` sees only worlds at `X`. -/
theorem fwd_target_of_sees {V : fwdCat.Ob} (s t : FrameWorld V) (hst : s.Sees t) (hs : s.1 = true) :
    t.1 = true := by
  obtain ⟨U, s⟩ := s
  obtain ⟨T, t⟩ := t
  dsimp only at hs ⊢
  subst hs
  obtain ⟨m, -⟩ := hst
  cases T
  · exact (fwd_no_back rfl rfl m).elim
  · rfl

/-- Of two worlds, one sees the other: a world at `W₀` is the identity of `W₀` and sees
everything; two worlds at `X` differ by a permutation. -/
theorem fwd_comparableAt (V : fwdCat.Ob) : ComparableAt V := by
  rintro ⟨U, s⟩ ⟨T, t⟩
  cases U with
  | false =>
    -- `s` is the identity of `W₀`, since `V → W₀` forces `V = W₀`
    left
    cases V with
    | true => exact (fwd_no_back rfl rfl s).elim
    | false =>
      refine ⟨t, ?_⟩
      exact FunCat.hom_ext (funext fun x => by
        show FunCat.fn t (FunCat.fn s x) = FunCat.fn t x
        rfl)
  | true =>
    cases T with
    | false =>
      right
      cases V with
      | true => exact (fwd_no_back rfl rfl t).elim
      | false =>
        exact ⟨s, FunCat.hom_ext (funext fun x => rfl)⟩
    | true =>
      left
      cases V with
      | false =>
        -- maps from the point: a transposition sends one value to the other
        let g : Fin 3 → Fin 3 :=
          Equiv.swap (show Fin 3 from FunCat.fn s ()) (show Fin 3 from FunCat.fn t ())
        refine ⟨FunCat.arr (F := fwdCat) (i := true) (j := true) g
          (show FwdArr (i := true) (j := true) g from (Equiv.swap _ _).bijective), ?_⟩
        exact FunCat.hom_ext (funext fun x => by
          cases x
          exact Equiv.swap_apply_left (show Fin 3 from FunCat.fn s ()) (show Fin 3 from FunCat.fn t ()))
      | true =>
        have hs : Function.Bijective (FunCat.fn s) := s.2
        let e := Equiv.ofBijective _ hs
        refine ⟨FunCat.arr (F := fwdCat) (i := true) (j := true) (FunCat.fn t ∘ e.symm)
          (t.2.comp e.symm.bijective), ?_⟩
        exact FunCat.hom_ext (funext fun x => by
          show FunCat.fn t (e.symm (FunCat.fn s x)) = FunCat.fn t x
          rw [show FunCat.fn s x = e x from rfl, e.symm_apply_apply])

theorem fwd_comparable_everywhere : model.ComparableArrowsEverywhere := fun _ => fwd_comparableAt _

theorem fwd_comparable : model.ComparableArrows := fwd_comparableAt _

theorem fwd_directed_everywhere : model.DirectedArrowsEverywhere := fun _ =>
  SmallFull.directedAt_of_comparable (fwd_comparableAt _)

theorem fwd_directed : model.DirectedArrows := fwd_directed_everywhere (𝟙 _)

theorem fwd_props_sym (V : fwdCat.Ob) (x : model.Dom V (.rel .t)) (s : FrameWorld V)
    (hs : model.Mem x s) (g : s.1 ⟶ s.1) (hg : g ∈ fwdSyms s.1) : model.Mem x (s.after g) :=
  symIdeal_domSym (De := fwdCat.De) .t V x s.1 PUnit.unit s.2 g hg hs

/-- A world at `X` out of `V`. -/
def fwdXWorld : ∀ V : fwdCat.Ob, FrameWorld V
  | false => ⟨true, FunCat.arr (F := fwdCat) (i := false) (j := true) (fun _ => (0 : Fin 3)) trivial⟩
  | true => ⟨true, 𝟙 _⟩

/-- `maximal-preorder-up-to-symmetry-everywhere`: two worlds each seeing the other are at the
same object; a set closed under symmetries has a member at `X` if any, which sees only worlds at
`X`, else every member is at `W₀`. -/
theorem fwd_maxPreorderSym_everywhere : model.MaximalPreorderUpToSymmetryEverywhere := by
  intro V _
  refine ⟨fwdSyms, fwdSyms_symGroup, fwd_props_sym V, ?_, ?_⟩
  · intro s t hst hts
    left
    refine fwd_symImage_of_sees s t hst ?_
    cases hs : s.1
    · cases ht : t.1
      · rfl
      · exact absurd (fwd_target_of_sees t s hts ht) (by rw [hs]; exact Bool.false_ne_true)
    · exact (fwd_target_of_sees s t hst hs).symm
  · intro S ⟨s₀, hs₀⟩ _
    by_cases hc : ∃ s ∈ S, s.1 = true
    · obtain ⟨s, hs, hsX⟩ := hc
      exact ⟨s, hs, fun t _ hst =>
        fwd_symImage_of_sees s t hst (hsX.trans (fwd_target_of_sees s t hst hsX).symm)⟩
    · push Not at hc
      refine ⟨s₀, hs₀, fun t ht hst => fwd_symImage_of_sees s₀ t hst ?_⟩
      have h0 : s₀.1 = false := Bool.eq_false_iff.2 (hc s₀ hs₀)
      have h1 : t.1 = false := Bool.eq_false_iff.2 (hc t ht)
      rw [h0, h1]

theorem fwd_maxPreorderSym : model.MaximalPreorderUpToSymmetry :=
  fwd_maxPreorderSym_everywhere (𝟙 _)

/-- `symmetric-dead-end-everywhere`: a world at `X` sees only worlds at `X`, its images. -/
theorem fwd_symmetricDeadEnd_everywhere : model.SymmetricDeadEndEverywhere := by
  intro V _
  refine ⟨fwdSyms, fwdSyms_symGroup, fwd_props_sym V, fwdXWorld V, fun t hst => ?_⟩
  have hX : (fwdXWorld V).1 = true := by cases V <;> rfl
  exact fwd_symImage_of_sees _ t hst (hX.trans (fwd_target_of_sees _ t hst hX).symm)

theorem fwd_symmetricDeadEnd : model.SymmetricDeadEnd := fwd_symmetricDeadEnd_everywhere (𝟙 _)

end Classicism.Meta.Intensional.R6PointThreeForward
