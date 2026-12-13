import DenseSubset
import ProjectEnd
namespace Classicism.NarrowOverlap
open Forest Heights Uniform FutureRec GuardCompare CurrentHeight MaskTest
open Overlap DenseFilter SharedCut ProjectGap BothTests
set_option linter.unusedSectionVars false
variable {α : Type} [Ty α] (g c : Prop)
abbrev W (g : Prop) := permanent (α := α) g
abbrev J (g : Prop) := shared (α := α) g
variable (x : Tree α)
theorem tightCut (w : W g x) : later g (tight g (segment g x)) :=
  mpG (carry (nec% (show ready g x → tight g (segment g x) from
    fun t => ⟨stay g x,t.2⟩))) w.2.2
theorem covered (d : dense g c) (k : pack c (J (α := α) g))
    (w : W g x) (i : each (segment g x) (J g)) : J g x := by
  have l : later c (each (segment g x) (J g)) :=
    narrow d.1 ((stablePart g).2 _ w (J g) (fun y e => SharedCut.stays g y (i y e)))
  exact ⟨w,w.1,w.2.1,(DenseFilter.stable g c _ d (tightCut g x w)).mp
    (Uniform.subset c _ _ l k)⟩
theorem full (d : dense g c) (k : pack c (J (α := α) g)) : noLoss g α := by
  intro a b
  em_cases e : J g a
  · exact e
  · have m := (stablePart (α := α) g).1
    have l : BranchCore.stem g (W (α := α) g) :=
      ⟨fun y f => (m.1 y f).2.1,m.2⟩
    obtain ⟨t,i,n,h⟩ := BranchCore.minimum g _ l (fun z => ¬J g z) ⟨a,b,e⟩
    apply False.elim
    apply n
    apply covered g c t d k i
    intro y f
    em_cases r : J g y
    · exact r
    · rcases h y (m.2.1 _ _ i f) r with s|s
      · subst y
        exact False.elim (strict g _ f)
      · exact False.elim (strict g _ ((forestLaws g).1 _ _ _ f s))
theorem entire (d : dense g c) (k : pack c (J (α := α) g)) :
    later g (noLoss g α) :=
  mpG (mpG (carry (nec% (full g c))) (carry (kept _ _ d))) (carry (bare k))
theorem same (d : dense g c) : pack c (J (α := α) g) ↔ pack c (W (α := α) g) :=
  ⟨fun k => Uniform.subset c _ _ (narrow d.1 (entire g c d k)) k,
    Uniform.subset c _ _ (carry (nec% (show each (J (α := α) g) (W g) from fun _ h => h.1)))⟩

#classicism_check tightCut covered full entire same
#classicism_types tightCut covered full entire same
end Classicism.NarrowOverlap
