import Classicism.Models.R2Conditions
import Classicism.Models.R2Arrows
import Classicism.Models.FullActionModels
import Classicism.Models.SymmetricFull
import Classicism.Models.SmallFull

/-!
# The counting conditions of R2, met by the Lean models (R2, 12 December 2026)

Proofs, for the models whose records claim them, of the conditions of `Models/R2Conditions.lean`.
Most are instances of the general lemmas there: a category with finitely many objects and arrows
has finitely many arrows out of every object (`finitelyManyArrowsEverywhere_of_finite`), and one
individual at every world is finitely, and boundedly, many.

Claude Opus 5.5 (Anthropic), prompted by Cian Dorr (branch `cloud/r2-finite-counting`).
-/

namespace Classicism.Meta.Intensional

open CategoryTheory

namespace R2Meets

/-! ### The full M-set models on the idempotent monoid and the two-element group -/

instance : Finite Idem :=
  Finite.of_surjective (fun b : Bool => if b then Idem.one else Idem.k) (by
    intro x; cases x
    · exact ⟨true, rfl⟩
    · exact ⟨false, rfl⟩)

instance : Finite Invol :=
  Finite.of_surjective (fun b : Bool => if b then Invol.one else Invol.k) (by
    intro x; cases x
    · exact ⟨true, rfl⟩
    · exact ⟨false, rfl⟩)

/-- The one-object category of a finite monoid has finitely many arrows. -/
theorem mset_finitelyManyArrowsEverywhere (M : Type) [Monoid M] [Finite M] :
    (MSet.model M).FinitelyManyArrowsEverywhere := by
  exact Premodel.finitelyManyArrowsEverywhere_of_finite _ (inferInstanceAs (Finite Unit))
    fun _ _ => inferInstanceAs (Finite M)

/-- The full M-set model has one individual at every world. -/
theorem mset_oneIndividual (M : Type) [Monoid M] : (MSet.model M).OneIndividual :=
  fun _ => inferInstanceAs (Subsingleton Unit)

theorem idem_finitelyManyArrowsEverywhere : (MSet.model Idem).FinitelyManyArrowsEverywhere :=
  mset_finitelyManyArrowsEverywhere Idem

theorem invol_finitelyManyArrowsEverywhere : (MSet.model Invol).FinitelyManyArrowsEverywhere :=
  mset_finitelyManyArrowsEverywhere Invol

/-! ### The full action models on one individual -/

theorem unitModel_finitelyManyIndividualsEverywhere {C : Type} [SmallCategory C] (W₀ : C) :
    (FullActionModels.unitModel W₀).FinitelyManyIndividualsEverywhere :=
  (FullActionModels.unitModel_one_individual W₀).finitelyManyIndividualsEverywhere

theorem unitModel_boundedlyManyIndividuals {C : Type} [SmallCategory C] (W₀ : C) :
    (FullActionModels.unitModel W₀).BoundedlyManyIndividuals :=
  (FullActionModels.unitModel_one_individual W₀).boundedlyManyIndividuals

theorem chain_finitelyManyArrowsEverywhere :
    FullActionModels.chain.FinitelyManyArrowsEverywhere := by
  exact Premodel.finitelyManyArrowsEverywhere_of_finite _ inferInstance
    fun _ _ => inferInstanceAs (Finite (ULift (PLift _)))

theorem doubleRetraction_finitelyManyArrowsEverywhere :
    FullActionModels.doubleRetraction.FinitelyManyArrowsEverywhere := by
  refine Premodel.finitelyManyArrowsEverywhere_of_finite _ ?_
    FullActionModels.doubleRetraction_homs_finite
  exact
    Finite.of_surjective (fun b : Bool => if b then .w0 else .w1) (by
      intro x; cases x
      · exact ⟨true, rfl⟩
      · exact ⟨false, rfl⟩)

theorem retract_finitelyManyArrowsEverywhere :
    FullActionModels.retract.FinitelyManyArrowsEverywhere := by
  refine Premodel.finitelyManyArrowsEverywhere_of_finite _ (inferInstanceAs (Finite Bool))
    fun V U => ?_
  have : Finite (FullActionModels.retractCat.X V → FullActionModels.retractCat.X U) := by
    cases V <;> cases U
    · exact inferInstanceAs (Finite (Unit → Unit))
    · exact inferInstanceAs (Finite (Unit → Bool))
    · exact inferInstanceAs (Finite (Bool → Unit))
    · exact inferInstanceAs (Finite (Bool → Bool))
  exact Subtype.finite

/-! ### The symmetry-constrained full models on three individuals -/

theorem symFull_finitelyManyArrowsEverywhere (M : SymFull.Maps3) :
    (SymFull.model M).FinitelyManyArrowsEverywhere := by
  exact Premodel.finitelyManyArrowsEverywhere_of_finite _ (inferInstanceAs (Finite Unit))
    SymFull.homs_finite

theorem symFull_finitelyManyIndividualsEverywhere (M : SymFull.Maps3) :
    (SymFull.model M).FinitelyManyIndividualsEverywhere :=
  Premodel.finitelyManyIndividualsEverywhere_of _ fun _ => inferInstanceAs (Finite (Fin 3))

/-! ### The small full models on composition tables -/

/-- A table's category has finitely many objects and arrows. -/
theorem vtable_finitelyManyArrowsEverywhere {Sig : Signature} (T : SmallFull.VTable)
    (A : Premodel Sig T.Ob) : A.FinitelyManyArrowsEverywhere :=
  Premodel.finitelyManyArrowsEverywhere_of_finite A inferInstance (SmallFull.VTable.homFinite T)

/-- The chain `Fin n` has finitely many objects and arrows. -/
theorem fin_finitelyManyArrowsEverywhere {Sig : Signature} (n : ℕ) (A : Premodel Sig (Fin n)) :
    A.FinitelyManyArrowsEverywhere :=
  Premodel.finitelyManyArrowsEverywhere_of_finite A inferInstance
    fun _ _ => inferInstanceAs (Finite (ULift (PLift _)))

/-- Individuals that are subsets of a finite set are finitely many. -/
theorem inclDe_finitelyManyIndividualsEverywhere {P X : Type} [Preorder P] [Finite X]
    (S : P → Set X) (hS : Monotone S) (W₀ : P) (ne : ∀ W : P, Nonempty ((SmallFull.inclDe S hS).obj W)) :
    (SmallFull.fullModel (SmallFull.inclDe S hS) W₀ ne).FinitelyManyIndividualsEverywhere :=
  Premodel.finitelyManyIndividualsEverywhere_of _ fun V =>
    inferInstanceAs (Finite (S V))

theorem chainNew_finitelyManyIndividualsEverywhere :
    SmallFull.chainNewModel.FinitelyManyIndividualsEverywhere :=
  inclDe_finitelyManyIndividualsEverywhere _ _ _ _

theorem fan_finitelyManyIndividualsEverywhere :
    SmallFull.fanModel.FinitelyManyIndividualsEverywhere :=
  inclDe_finitelyManyIndividualsEverywhere _ _ _ _

/-- At `k` in the ω-chain there are the individuals `0, …, k`. -/
theorem omega_finitelyManyIndividualsEverywhere :
    SmallFull.omegaModel.FinitelyManyIndividualsEverywhere :=
  Premodel.finitelyManyIndividualsEverywhere_of _ fun V =>
    (Set.finite_le_nat V).to_subtype

theorem sections_finitelyManyIndividualsEverywhere :
    SmallFull.sectionsModel.FinitelyManyIndividualsEverywhere :=
  Premodel.finitelyManyIndividualsEverywhere_of _ fun V => by
    cases V
    · exact inferInstanceAs (Finite Unit)
    · exact inferInstanceAs (Finite Bool)

/-- Individuals that are subsets of a finite set are boundedly many. -/
theorem inclDe_boundedlyManyIndividuals {P X : Type} [Preorder P] [Finite X]
    (S : P → Set X) (hS : Monotone S) (W₀ : P) (ne : ∀ W : P, Nonempty ((SmallFull.inclDe S hS).obj W)) :
    (SmallFull.fullModel (SmallFull.inclDe S hS) W₀ ne).BoundedlyManyIndividuals :=
  ⟨Nat.card X, fun {V} _ => ⟨inferInstanceAs (Finite (S V)), Finite.card_subtype_le _⟩⟩

theorem chainNew_boundedlyManyIndividuals : SmallFull.chainNewModel.BoundedlyManyIndividuals :=
  inclDe_boundedlyManyIndividuals _ _ _ _

theorem fan_boundedlyManyIndividuals : SmallFull.fanModel.BoundedlyManyIndividuals :=
  inclDe_boundedlyManyIndividuals _ _ _ _

theorem sections_boundedlyManyIndividuals : SmallFull.sectionsModel.BoundedlyManyIndividuals :=
  ⟨2, fun {V} _ => by
    cases V
    · exact ⟨inferInstanceAs (Finite Unit), by
        show Nat.card Unit ≤ 2
        simp⟩
    · exact ⟨inferInstanceAs (Finite Bool), by
        show Nat.card Bool ≤ 2
        simp⟩⟩

theorem symFull_boundedlyManyIndividuals (M : SymFull.Maps3) :
    (SymFull.model M).BoundedlyManyIndividuals :=
  ⟨3, fun {V} _ => ⟨inferInstanceAs (Finite (Fin 3)), by
    show Nat.card (Fin 3) ≤ 3
    simp⟩⟩

/-- In the free loop with an exit, the exit's target `T` has finitely many propositions, whatever
the individuals: one arrow leaves it, its identity. -/
theorem loopExit_finitelyManyPropositionsSomewhere {D : SmallFull.LoopExit ⥤ Type}
    {nD : ∀ W : SmallFull.LoopExit, Nonempty (D.obj W)} :
    (SmallFull.fullModel D (SmallFull.LoopExit.r : SmallFull.LoopExit) nD).FinitelyManyPropositionsSomewhere := by
  refine ⟨SmallFull.LoopExit.t, SmallFull.loopExitF, ?_⟩
  have : ∀ U : SmallFull.LoopExit, Finite (SmallFull.LoopExit.t ⟶ U) := fun U => by
    cases U
    · exact inferInstanceAs (Finite Empty)
    · exact inferInstanceAs (Finite Unit)
  have : Finite SmallFull.LoopExit :=
    Finite.of_surjective (fun b : Bool => if b then .r else .t) (by
      intro x; cases x
      · exact ⟨true, rfl⟩
      · exact ⟨false, rfl⟩)
  exact Premodel.finite_prop_at _ inferInstance

/-! ### Fixed arrows and trivial left stabilisers -/

/-- In the idempotent monoid `k ∘ k = k` with `k ≠ 1`. -/
theorem idem_fixedArrow : (MSet.model Idem).FixedArrow :=
  ⟨SingleObj.star Idem, (Idem.k : SingleObj.star Idem ⟶ SingleObj.star Idem), Idem.k,
    Idem.mul_k Idem.k, fun e => Idem.k_ne_one e⟩

/-- In the retract `k ∘ h = h` with `k ≠ 1`. -/
theorem retract_fixedArrow : FullActionModels.retract.FixedArrow :=
  ⟨_, FullActionModels.rh, FullActionModels.rk, FullActionModels.rh_rk, FullActionModels.rk_ne_id⟩

/-- In the retract with two retractions `e_b ∘ h = h` with `e_b ≠ 1`. -/
theorem doubleRetraction_fixedArrow : FullActionModels.doubleRetraction.FixedArrow :=
  ⟨_, FullActionModels.drh, (some false : FullActionModels.DRHom .w1 .w1), rfl, fun e => by cases e⟩

/-- In the chain with a free loop `s ∘ h = h` with `s ≠ 1`, whatever the individuals. -/
theorem chainLoop_fixedArrow {D : SmallFull.ChainLoop ⥤ Type}
    {nD : ∀ W : SmallFull.ChainLoop, Nonempty (D.obj W)} :
    (SmallFull.fullModel D (SmallFull.ChainLoop.w0 : SmallFull.ChainLoop) nD).FixedArrow :=
  ⟨SmallFull.ChainLoop.w1, (() : SmallFull.ChainLoopHom .w0 .w1), (1 : ℕ), rfl, fun e => by cases e⟩

/-- In a preorder every endo-arrow is the identity, so every arrow is free. -/
theorem preorder_trivialLeftStabilisersEverywhere {P : Type} [Preorder P] {Sig : Signature}
    (A : Premodel Sig P) : A.TrivialLeftStabilisersEverywhere :=
  fun _ _ _ _ => Subsingleton.elim _ _

theorem omega_trivialLeftStabilisersEverywhere :
    SmallFull.omegaModel.TrivialLeftStabilisersEverywhere :=
  preorder_trivialLeftStabilisersEverywhere _

/-- In the free loop with an exit, `sᵐ ∘ sⁿ = sⁿ` only for `m = 0`, and the other objects have
only identities after them. -/
theorem loopExit_trivialLeftStabilisersEverywhere {D : SmallFull.LoopExit ⥤ Type}
    {nD : ∀ W : SmallFull.LoopExit, Nonempty (D.obj W)} :
    (SmallFull.fullModel D (SmallFull.LoopExit.r : SmallFull.LoopExit) nD).TrivialLeftStabilisersEverywhere := by
  intro V U _ k m e
  cases V <;> cases U
  · revert k m e
    show ∀ (m k : ℕ), Nat.add k m = k → m = Nat.zero
    intro m k e
    simp only [Nat.add_eq] at e
    show m = 0
    omega
  · rfl
  · exact Empty.elim k
  · rfl

/-- In a preorder every arrow is an epimorphism. -/
theorem preorder_relationallyEpicArrows {P : Type} [Preorder P] {Sig : Signature}
    (A : Premodel Sig P) : A.RelationallyEpicArrows :=
  fun _ _ => ⟨fun _ _ _ => Subsingleton.elim _ _⟩

end R2Meets

end Classicism.Meta.Intensional
