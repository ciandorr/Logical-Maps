import Arithmetic

/-! Frege counting with the final empty tuple retained, as in unary
    application and quantification in Logic.lean. A already represents
    the whole tuple of arguments of the relation being counted. -/
namespace Priority.Curried

abbrev Property (A : Space) := rel (A.prod Space.one)
abbrev Card (A : Space) := Property (rel A)

def holds (A : Space) (P : (Property A).Dom) (a : A.Dom) : Prop :=
  extn (A := A.prod Space.one) P (a, ())

def predicate (G A : Space) (p : G.Dom → A.Dom → Prop) : Hom G (Property A) :=
  realize (G := G) (A := A.prod Space.one) (fun g z => p g z.1)

theorem predicate_lam (G A : Space) (p : G.Dom → A.Dom → Prop) :
    predicate G A p =
      lam (realize (G := G.prod A) (A := Space.one) (fun z _ => p z.1 z.2)) := by
  apply Hom.ext_rel
  intro g
  funext z
  unfold predicate
  erw [realize_val, lam_val]
  dsimp only
  erw [realize_val]

theorem holds_predicate (G A : Space) (p : G.Dom → A.Dom → Prop) (g : G.Dom) (a : A.Dom) :
    holds A ((predicate G A p).val g) a ↔ p g a := by
  unfold holds predicate
  erw [realize_val]

theorem holds_full (A : Space) (P : A.Dom → Prop) :
    ∃ w : (Property A).Dom, ∀ a, holds A w a ↔ P a :=
  ⟨uniform (A := A.prod Space.one) (fun z => P z.1), fun _ => Iff.rfl⟩

noncomputable def fregeZero (A : Space) : (Card A).Dom :=
  (predicate Space.one (rel A) (fun _ F => ∀ x, ¬ extn (A := A) F x)).val ()

noncomputable def fregeSucc (A : Space) (z : (Card A).Dom) : (Card A).Dom :=
  (predicate (Card A) (rel A) (fun k F =>
    ∃ a, extn (A := A) F a ∧ holds (rel A) k (removeOne A F a))).val z

theorem fregeZero_iff (A : Space) (F : (rel A).Dom) :
    holds (rel A) (fregeZero A) F ↔ ∀ x, ¬ extn (A := A) F x := by
  erw [fregeZero, holds_predicate]

theorem fregeSucc_iff (A : Space) (z : (Card A).Dom) (F : (rel A).Dom) :
    holds (rel A) (fregeSucc A z) F ↔
      ∃ a, extn (A := A) F a ∧ holds (rel A) z (removeOne A F a) := by
  rw [fregeSucc, holds_predicate]

noncomputable def FiniteRel (A : Space) (F : (rel A).Dom) : Prop :=
  FregeFinite (holds (rel A)) (holds (Card A)) (fregeZero A) (fregeSucc A) F

theorem finiteRel_iff (A : Space) (F : (rel A).Dom) :
    FiniteRel A F ↔ ¬InfiniteExt (extn (A := A) F) :=
  frege_iff (extn (A := A)) (holds (rel A)) (holds (Card A))
    (fregeZero A) (fregeSucc A) (removeOne A)
    (removeOne_iff A) (fregeZero_iff A) (fregeSucc_iff A) (holds_full (Card A)) F

theorem finiteRel_iff_unpadded (A : Space) (F : (rel A).Dom) :
    FiniteRel A F ↔ Priority.FiniteRel A F :=
  (finiteRel_iff A F).trans (Priority.finiteRel_iff A F).symm

#print axioms Priority.Curried.finiteRel_iff
#print axioms Priority.Curried.finiteRel_iff_unpadded
end Priority.Curried
