import UniformForest
namespace Classicism.UniformEnd
open Forest Heights FinHist CurrentHeight Uniform UniformForest
set_option linter.unusedSectionVars false
variable {α σ : Type} [Ty α] [Ty σ] (g : Prop)
def linear (α : Type) := ∀ x y : Tree α, sound g x → sound g y → comp g x y
theorem branchAt (h : g → linear g α) : branch (α := α) g (sound g) := by
  refine ⟨fun _ d => ⟨d.1,d.2.1,stays g _ d⟩,initial g,?_⟩
  intro x y a b t
  exact (h a.1 x y a b).elim (fun e => False.elim (t e)) id
theorem branchThere (l : later g (linear g α)) : □ (branch (α := α) g (sound g)) :=
  modal_K _ _ (nec% (branchAt (α := α) g)) l
variable (K : Pred σ → Pred σ) (E : σ → Pred σ)
theorem noPoint (u : g) (a0 : ∃ x : σ, x = x) (v : BranchEnd.active g K E)
    (l : later g (linear g (Pred σ))) : ¬pack g (sound (α := Pred σ) g) := by
  intro w
  have h := branchThere g l
  let a := BranchEnd.endOf g K E (sound g)
  have r : segment g a = sound g := BranchEnd.cutId g K E _ a0 h v
  have z : sound g a := ⟨u,isRank g _ _,by rw [r]; exact w⟩
  exact BranchEnd.notIn g K E _ a0 h v z
theorem gap (u : g) (a0 : ∃ x : σ, x = x) (v : BranchEnd.active g K E) :
    ¬pack g (sound (α := Pred σ) g) := by
  intro w
  obtain ⟨x,_⟩ := a0
  have d : later g (¬later g (linear g (Pred σ))) :=
    mpG (mpG (mpG (mpG (carry (nec% (show g → (∃ y : σ, y = y) →
      BranchEnd.active g K E → pack g (sound (α := Pred σ) g) →
      ¬later g (linear g (Pred σ)) from
      fun b a r t f => noPoint g K E b a r f t))) (trueThere g))
      (carry (nec% (show ∃ y : σ, y = y from ⟨x,rfl⟩)))) (again v)) (pers g _ w)
  exact now u (wholeFamily g u w) d
theorem everywhere (a0 : ∃ x : σ, x = x) (v : BranchEnd.active g K E) :
    later g (¬pack g (sound (α := Pred σ) g)) := by
  obtain ⟨x,_⟩ := a0
  exact mpG (mpG (mpG (carry (nec% (gap g K E))) (trueThere g))
     (carry (nec% (show ∃ y : σ, y = y from ⟨x,rfl⟩)))) (again v)

#classicism_check branchAt branchThere noPoint gap everywhere
#classicism_types branchAt branchThere noPoint gap everywhere
end Classicism.UniformEnd
