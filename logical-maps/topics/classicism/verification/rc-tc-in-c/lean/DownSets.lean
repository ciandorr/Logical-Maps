import TruthBasis
import SplitFailure
namespace Classicism.DownSets
open FinHist FutureRec Protected TruthBasis Switches SplitFailure
abbrev Plane := Pred SetT
def meetAll (T : Plane) := FailedCell.single coex T ∧ ∀ X, down X → FailedCell.meets coex T X
def select (T : Plane) (K : Trial) (X : SetT) (p : Prop) :=
  ∃ Y, T Y ∧ coex Y X ∧ K Y p
theorem asDown (X Y : SetT) (h : coex Y X) (d : down X) : down Y := by
  obtain ⟨p,k⟩ := d.1
  exact ⟨⟨p,(h p).mpr k⟩,fun r w => d.2.1 r ((h r).mp w),fun r s i j l =>
    (h s).mpr (d.2.2 r s ((h r).mp i) j l)⟩
theorem useCover (T : Plane) (m : meetAll T) (K : Trial) (k : Selector K) :
    uniform (select T K) := by
  constructor
  · intro X t
    obtain ⟨Y,d,h⟩ := m.2 X t
    obtain ⟨p,u,v,_⟩ := k Y (asDown X Y h t).1
    exact ⟨p,⟨Y,d,h,v⟩,(h p).mp u⟩
  · rintro X Z t _ e p q ⟨Y,d,h,r⟩ ⟨U,b,j,a⟩
    have w := m.1 Y U d b (fun s => ((h s).trans (e s)).trans (j s).symm)
    rw [← w] at a
    obtain ⟨_,_,_,s⟩ := k Y (asDown X Y h t).1
    exact (s p r).trans (s q a).symm
theorem required (rc : RC Prop) (n : ¬∃ B W, basis B W) : ¬covers down := by
  obtain ⟨K,k⟩ := hasSelector rc
  rintro ⟨T,t⟩
  exact n (equivalence.mp ⟨_,useCover T t K k⟩)

#classicism_check asDown useCover required
#classicism_types asDown useCover required
end Classicism.DownSets
