import Counting
import Exponential

/-! Interpretation of the Frege definitions from background/arithmetic.md.
    Each abstraction is formed in the context of its free parameters.
    In particular, a cardinality tests the entire class of a punctured
    relation, so its current extension alone cannot serve as the argument. -/
namespace Priority

noncomputable def removeOne (A : Space) (F : (rel A).Dom) (a : A.Dom) : (rel A).Dom :=
  (realize (G := (rel A).prod A) (A := A)
    (fun p x => extn (A := A) p.1 x ∧ x ≠ p.2)).val (F, a)

noncomputable def fregeZero (A : Space) : (rel (rel A)).Dom :=
  (realize (G := Space.one) (A := rel A)
    (fun _ F => ∀ x, ¬extn (A := A) F x)).val ()

noncomputable def fregeSucc (A : Space) (z : (rel (rel A)).Dom) : (rel (rel A)).Dom :=
  (realize (G := rel (rel A)) (A := rel A)
    (fun k F => ∃ a, extn (A := A) F a ∧ extn (A := rel A) k (removeOne A F a))).val z

theorem removeOne_iff (A : Space) (F : (rel A).Dom) (a x : A.Dom) :
    extn (A := A) (removeOne A F a) x ↔ extn (A := A) F x ∧ x ≠ a := by
  erw [removeOne, realize_val]

theorem fregeZero_iff (A : Space) (F : (rel A).Dom) :
    extn (A := rel A) (fregeZero A) F ↔ ∀ x, ¬extn (A := A) F x := by
  erw [fregeZero, realize_val]

theorem fregeSucc_iff (A : Space) (z : (rel (rel A)).Dom) (F : (rel A).Dom) :
    extn (A := rel A) (fregeSucc A z) F ↔
      ∃ a, extn (A := A) F a ∧ extn (A := rel A) z (removeOne A F a) := by
  rw [fregeSucc, realize_val]

noncomputable def FiniteRel (A : Space) (F : (rel A).Dom) : Prop :=
  FregeFinite (extn (A := rel A)) (extn (A := rel (rel A))) (fregeZero A) (fregeSucc A) F

theorem finiteRel_iff (A : Space) (F : (rel A).Dom) :
    FiniteRel A F ↔ ¬InfiniteExt (extn (A := A) F) :=
  frege_iff (extn (A := A)) (extn (A := rel A)) (extn (A := rel (rel A)))
    (fregeZero A) (fregeSucc A) (removeOne A)
    (removeOne_iff A) (fregeZero_iff A) (fregeSucc_iff A)
    (fun P => ⟨uniform (A := rel (rel A)) P, fun _ => Iff.rfl⟩) F

#print axioms Priority.finiteRel_iff
end Priority
