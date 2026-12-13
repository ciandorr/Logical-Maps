import Classicism.Models.R6PointThreeForward
import Classicism.Models.L6Facts

/-!
# Rigid haecceity disjunctions in finite symmetric models (R6, 12 December 2026)

The condition `rigid-haecceity-disjunctions` (agent L6's predicate) for symmetric ideally full
models with finitely many individuals at every object, on a category of functions: the
disjunction of the haecceities of the members of any set `E`, `k ↦ k · E` (`hInt E`), is
symmetric (a symmetry `g` sends `k · e` to `(k ≫ g) · e`) and pinned down by the finite set of
all individuals, so it is in the domain; L6's `eq_hInt_of_rigid` then makes every rigid
relation one of them.

Applied to the four members of `symmetry-constrained-full`: the point and three, its forward
form, all maps and the collapse model.

Claude Opus 5.5 (Anthropic), prompted by Cian Dorr (branch `cloud/r6-result-models`).
-/

namespace Classicism.Meta.Intensional

open CategoryTheory

section
variable {C : Type} [SmallCategory C] (De : C ⥤ Type) (G : ∀ V : C, Set (V ⟶ V)) (J : PinIdeal De)
  (W₀ : C) (ne : ∀ W : C, Nonempty (De.obj W))

/-- `k ↦ k · E` is in the domain of a symmetric ideally full model with finitely many individuals
at each object, on a category whose arrows are determined by their action on individuals. -/
theorem r6_hInt_mem_symIdeal (hfin : ∀ W : C, Finite (De.obj W))
    (hfaith : ∀ {V U : C} (h i : V ⟶ U), (∀ x, De.map h x = De.map i x) → h = i)
    {ρ : RTy} {W : C} (E : Set (Args (SymT De G J) ρ W)) :
    Premodel.hInt (A := Premodel.symIdeal De G J W₀ ne (fun c : Signature.pure.Const => nomatch c)) E ∈
      Set.range ((Premodel.symIdeal De G J W₀ ne (fun c : Signature.pure.Const => nomatch c)).incl ρ W) := by
  have := hfin W
  refine (mem_range_symIncl De G J ρ W _).2 ⟨⟨Set.univ, J.finite (Set.toFinite _), fun _ h i ha => ?_⟩, ?_⟩
  · rw [hfaith h i fun x => ha x (Set.mem_univ x)]
  · rintro V a k g _ ⟨e, he, hae⟩
    exact ⟨e, he, (congrArg (Args.map _ ρ g) hae).trans (Args.map_comp _ ρ k g e).symm⟩

/-- **`rigid-haecceity-disjunctions`** in such a model. -/
theorem r6_rhd_symIdeal (hfin : ∀ W : C, Finite (De.obj W))
    (hfaith : ∀ {V U : C} (h i : V ⟶ U), (∀ x, De.map h x = De.map i x) → h = i) :
    (Premodel.symIdeal De G J W₀ ne (fun c : Signature.pure.Const => nomatch c)).RigidHaecceityDisjunctions :=
  fun {W} _ ρ =>
    ⟨fun E => r6_hInt_mem_symIdeal De G J W₀ ne hfin hfaith E, fun Y hY =>
      ⟨_, Premodel.eq_hInt_of_rigid (B := (Premodel.symIdeal De G J W₀ ne (fun c : Signature.pure.Const => nomatch c)).reduct)
        (fun E => r6_hInt_mem_symIdeal De G J W₀ ne hfin hfaith E) Y (by
          have e : ((Premodel.symIdeal De G J W₀ ne (fun c : Signature.pure.Const => nomatch c)).inner (.rel ρ)).map (𝟙 W) Y = Y :=
            (Premodel.symIdeal De G J W₀ ne (fun c : Signature.pure.Const => nomatch c)).inner (.rel ρ) |>.map_id_apply W Y
          have := hY (𝟙 W)
          exact e ▸ this)⟩⟩

end

/-- Arrows of a category of functions are determined by their action. -/
theorem r6_funCat_faithful (F : FunCat) {V U : F.Ob} (h i : V ⟶ U)
    (hx : ∀ x, F.De.map h x = F.De.map i x) : h = i :=
  FunCat.hom_ext (funext hx)

namespace R6PointThree

theorem r6_rhd : model.RigidHaecceityDisjunctions :=
  r6_rhd_symIdeal ptCat.De ptSyms _ _ _ r6_finite_X (r6_funCat_faithful ptCat)

end R6PointThree

namespace R6PointThreeForward

theorem fwd_rhd : model.RigidHaecceityDisjunctions :=
  r6_rhd_symIdeal fwdCat.De fwdSyms _ _ _ R6PointThree.r6_finite_X (r6_funCat_faithful fwdCat)

end R6PointThreeForward

namespace SymFull

theorem r6_rhd (M : Maps3) : (model M).RigidHaecceityDisjunctions :=
  r6_rhd_symIdeal M.cat.De (perms M) _ _ _ (fun _ => inferInstanceAs (Finite (Fin 3)))
    (r6_funCat_faithful M.cat)

end SymFull

end Classicism.Meta.Intensional
