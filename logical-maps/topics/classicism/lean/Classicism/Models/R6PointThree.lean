import Classicism.Models.SymBase
import Classicism.Models.FrameMeets

/-!
# The point and three (`symmetry-constrained-full-point-and-three`), R6

The member of the group `symmetry-constrained-full` with two objects: `W₀ = {x}`, a point, and
`X = Fin 3`. The arrows are all maps between them; the symmetries are the permutations at `X`
and the identity at `W₀`. Every set of individuals is finite, so the ideal of finite sets
pins down everything, and the model is the symmetric ideally full model of the base
(`SymBase.model`), a model of C by Proposition 20 (`symIdeal_isModel`).

The evaluation needed by `maximalism-incompatible-with-intensional-choice` is `r6_holds_soleNoChoice`
(in `Results/Other/R6Witnesses.lean`); the model fact behind it is `r6_no_unique_below`: at `W₀`,
no property is necessarily uniquely instantiated while necessarily holding only of individuals
other than the image of `x` whenever there are such. At `h₀ : x ↦ 0`, its instance `y ≠ 0` is
moved by the transposition `τ` of `1` and `2`, which fixes `0`, so `τ ∘ h₀ = h₀`; symmetry gives
`τ y` as a second instance.

Claude Opus 5.5 (Anthropic), prompted by Cian Dorr (branch `cloud/r6-result-models`,
12 December 2026).
-/

namespace Classicism.Meta.Intensional.R6PointThree

open CategoryTheory

/-- The individuals: one point at `W₀` (`false`), three at `X` (`true`). -/
abbrev ptX : Bool → Type
  | false => Unit
  | true => Fin 3

/-- All maps between the two sets. -/
def ptCat : FunCat where
  Obj := Bool
  X := ptX
  Arr _ := True
  arr_id _ := trivial
  arr_comp _ _ := trivial

/-- The symmetries: the permutations of `X`, everything (the identity) at `W₀`. -/
def ptSyms : ∀ V : ptCat.Ob, Set (V ⟶ V)
  | false => Set.univ
  | true => {g | Function.Bijective (FunCat.fn g)}

theorem ptSyms_symGroup : SymGroup ptSyms := by
  intro V g hg
  match V, g, hg with
  | false, g, _ =>
    exact ⟨g, trivial, FunCat.hom_ext (funext fun _ => rfl), FunCat.hom_ext (funext fun _ => rfl)⟩
  | true, g, hg =>
    let e := Equiv.ofBijective _ hg
    refine ⟨FunCat.arr (F := ptCat) (i := true) (j := true) e.symm trivial, e.symm.bijective, ?_, ?_⟩
    · exact FunCat.hom_ext (funext fun x => e.symm_apply_apply x)
    · exact FunCat.hom_ext (funext fun x => e.apply_symm_apply x)

/-- The base: evaluation point `W₀`, the ideal of finite sets. -/
def ptBase : SymBase where
  F := ptCat
  G := ptSyms
  G_id V := match V with
    | false => trivial
    | true => Function.bijective_id
  G_comp {V} {g s} hg hs := match V, g, s, hg, hs with
    | false, _, _, _, _ => trivial
    | true, g, s, hg, hs => (show Function.Bijective (FunCat.fn s ∘ FunCat.fn g) from hs.comp hg)
  G_inv := ptSyms_symGroup
  W₀ := (false : Bool)
  ne V := match V with
    | false => ⟨()⟩
    | true => ⟨(0 : Fin 3)⟩
  J := PinIdeal.fin _
  J_base _ h := h

/-- **The model** of `symmetry-constrained-full-point-and-three`. -/
noncomputable abbrev model : Premodel Signature.pure ptCat.Ob := ptBase.model

theorem model_isModel : model.IsModel := ptBase.model_isModel

/-- The arrow `h₀ : W₀ → X`, `x ↦ 0`. -/
def h0 : ptBase.W₀ ⟶ (show ptCat.Ob from true) :=
  FunCat.arr (F := ptCat) (i := false) (j := true) (fun _ => (0 : Fin 3)) trivial

/-- The transposition of `1` and `2`, a symmetry at `X`. -/
def tau : (show ptCat.Ob from true) ⟶ (show ptCat.Ob from true) :=
  FunCat.arr (F := ptCat) (i := true) (j := true) (Equiv.swap (1 : Fin 3) 2) trivial

theorem tau_sym : tau ∈ ptBase.G (show ptCat.Ob from true) := (Equiv.swap (1 : Fin 3) 2).bijective

theorem h0_tau : h0 ≫ tau = h0 :=
  FunCat.hom_ext (funext fun _ => show (Equiv.swap (1 : Fin 3) 2) 0 = 0 by decide)

/-- **No property at `W₀` is necessarily uniquely instantiated while necessarily holding only
of individuals other than the image of `x` when there are such.** -/
theorem r6_no_unique_below (G : model.Dom ptBase.W₀ (.rel (.arr .e .t)))
    (hle : ∀ {V : ptCat.Ob} (k : ptBase.W₀ ⟶ V) (y : model.Dom V .e),
      (⟨V, (y, PUnit.unit), k⟩ : Tuple model.inner (.arr .e .t) ptBase.W₀) ∈ model.incl _ ptBase.W₀ G →
        (∃ z : model.Dom V .e, z ≠ (FunCat.fn k (show ptCat.X ptBase.W₀ from ()) : model.Dom V .e)) → y ≠ (FunCat.fn k (show ptCat.X ptBase.W₀ from ()) : model.Dom V .e))
    (hu : ∀ {V : ptCat.Ob} (k : ptBase.W₀ ⟶ V), ∃ x : model.Dom V .e,
      (⟨V, (x, PUnit.unit), k⟩ : Tuple model.inner (.arr .e .t) ptBase.W₀) ∈ model.incl _ ptBase.W₀ G ∧
      ∀ y : model.Dom V .e,
        (⟨V, (y, PUnit.unit), k⟩ : Tuple model.inner (.arr .e .t) ptBase.W₀) ∈ model.incl _ ptBase.W₀ G →
          y = x) : False := by
  obtain ⟨(y : Fin 3), hy, huniq⟩ := hu h0
  have hy0 : y ≠ 0 := hle h0 y hy ⟨(show Fin 3 from 1), fun e => (by decide : (1 : Fin 3) ≠ 0) e⟩
  have h1 := SymBase.model_domSym (S := ptBase) _ ptBase.W₀ G (show ptCat.Ob from true)
    (y, PUnit.unit) h0 tau tau_sym hy
  rw [h0_tau] at h1
  have e : (Equiv.swap (1 : Fin 3) 2) y = y := huniq _ h1
  revert hy0 e
  fin_cases y <;> decide

/-! ### Finite symmetric bases: extensional fullness and finitely many propositions

For any base with finitely many objects and finitely many individuals at each, every intension
is pinned down by the finite set of all individuals, so the domains hold exactly the symmetric
intensions; the orbit of a set of argument tuples under the symmetries is one, with that set
as its extension at the identity. -/

section FiniteBase

variable (S : SymBase)

local notation "SymTS" => SymT S.F.De S.G S.J

/-- The orbit of a set of argument tuples at `W`: `g ȳ` at each symmetry `g`. -/
def r6Orbit {ρ : RTy} {W : S.F.Ob} (E : Set (Args SymTS ρ W)) : Intension SymTS ρ W :=
  {p | ∃ g : W ⟶ W, g ∈ S.G W ∧ ∃ b ∈ E, p = (⟨W, Args.map SymTS ρ g b, g⟩ : Tuple SymTS ρ W)}

theorem r6Orbit_sym {ρ : RTy} {W : S.F.Ob} (E : Set (Args SymTS ρ W)) :
    SymCond S.F.De S.G S.J (r6Orbit S E) := by
  rintro V a k s hs ⟨g, hg, b, hb, he⟩
  cases he
  exact ⟨g ≫ s, S.G_comp hg hs, b, hb, by rw [Args.map_comp]⟩

theorem r6Orbit_mem (hX : ∀ i, Finite (S.F.X i)) {ρ : RTy} {W : S.F.Ob} (E : Set (Args SymTS ρ W)) :
    r6Orbit S E ∈ Set.range (S.model.incl ρ W) :=
  haveI : Finite (S.F.De.obj W) := hX W
  (mem_range_symIncl S.F.De S.G S.J ρ W _).2
    ⟨⟨Set.univ, S.J.finite (Set.toFinite _), fun _ h i ha => by
      rw [(FunCat.hom_ext (funext fun x => (ha x (Set.mem_univ x) : FunCat.fn h x = FunCat.fn i x)) :
        h = i)]⟩, r6Orbit_sym S E⟩

theorem r6_mem_orbit_id {ρ : RTy} {W : S.F.Ob} (E : Set (Args SymTS ρ W)) (a : Args SymTS ρ W) :
    (⟨W, a, 𝟙 W⟩ : Tuple SymTS ρ W) ∈ r6Orbit S E ↔ a ∈ E := by
  constructor
  · rintro ⟨g, -, b, hb, he⟩
    obtain ⟨-, he⟩ := Sigma.mk.inj_iff.1 he
    have he := eq_of_heq he
    obtain ⟨ha, hg⟩ := Prod.mk.inj he
    subst hg
    rw [ha, Args.map_id]; exact hb
  · intro ha
    exact ⟨𝟙 W, S.G_id W, a, ha, by rw [Args.map_id]⟩

/-- `extensionally-full`: any set of tuples at an identity is the extension there of its
orbit. -/
theorem r6_extFull_of (hX : ∀ i, Finite (S.F.X i)) : S.model.ExtFull := by
  intro ρ W E
  obtain ⟨x, hx⟩ := r6Orbit_mem S hX E
  refine ⟨x, ?_⟩
  ext a
  show (⟨W, a, 𝟙 W⟩ : Tuple SymTS ρ W) ∈ S.model.incl ρ W x ↔ a ∈ E
  rw [hx]
  exact r6_mem_orbit_id S E a

/-- `finitely-many-propositions-everywhere`: a proposition is a set of tuples, one for each of
the finitely many arrows. -/
theorem r6_finitely_many_propositions_everywhere_of (hX : ∀ i, Finite (S.F.X i)) [Finite S.F.Ob] :
    S.model.FinitelyManyPropositionsEverywhere := fun {V} _ => by
  have : ∀ U : S.F.Ob, Finite (V ⟶ U) := fun U => by
    have := hX V
    have := hX U
    have : Finite (S.F.X V → S.F.X U) := inferInstance
    exact Subtype.finite
  have : Finite (Set (Σ U : S.F.Ob, PUnit × (V ⟶ U))) := inferInstance
  show Finite {A : Set (Σ U : S.F.Ob, PUnit × (V ⟶ U)) // _}
  exact Subtype.finite

end FiniteBase

/-! ### The conditions the point and three meets -/

instance r6_finite_X (i : ptCat.Ob) : Finite (ptCat.X i) := by
  cases i
  · exact inferInstanceAs (Finite Unit)
  · exact inferInstanceAs (Finite (Fin 3))

instance r6_finite_Ob : Finite ptBase.F.Ob := inferInstanceAs (Finite Bool)

theorem r6_finitely_many_propositions_everywhere : model.FinitelyManyPropositionsEverywhere :=
  r6_finitely_many_propositions_everywhere_of ptBase r6_finite_X

theorem r6_finitely_many_propositions : model.FinitelyManyPropositions :=
  r6_finitely_many_propositions_everywhere (𝟙 _)

theorem r6_extFull : model.ExtFull := r6_extFull_of ptBase r6_finite_X

/-- `directed-arrows-everywhere`: every arrow leads to the map onto the point. -/
theorem r6_directed_everywhere : model.DirectedArrowsEverywhere := fun _ =>
  FunCat.directedAt_of_const (F := ptCat) (false : Bool) () fun _ => trivial

theorem r6_directed : model.DirectedArrows := r6_directed_everywhere (𝟙 _)

/-- `crossing-persistent-propositions-somewhere`: at `X`, the arrows identifying `0, 1` and those
identifying `1, 2` (maps of `X` merging `0, 1` but not `2`, and `1, 2` but not `0`). -/
theorem r6_crossing_somewhere : model.CrossingPersistentPropositionsSomewhere :=
  ⟨(true : Bool), h0, (symIdeal_crossing (Sig := Signature.pure) (De := ptCat.De) (G := ptSyms)
    (J := PinIdeal.fin ptCat.De) (ne := ptBase.ne) (I := fun c => nomatch c) (W₀ := (true : Bool))
    (0 : Fin 3) (1 : Fin 3) (2 : Fin 3)
    ⟨true, FunCat.arr (F := ptCat) (i := true) (j := true) SymFull.mergeLow3 trivial⟩
    ⟨true, FunCat.arr (F := ptCat) (i := true) (j := true) SymFull.mergeMid3 trivial⟩
    ⟨rfl, by show ¬ (SymFull.mergeLow3 1 = SymFull.mergeLow3 2); decide⟩
    ⟨rfl, by show ¬ (SymFull.mergeMid3 0 = SymFull.mergeMid3 1); decide⟩ :)⟩

end Classicism.Meta.Intensional.R6PointThree
