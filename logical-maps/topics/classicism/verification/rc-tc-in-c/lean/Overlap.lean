import MovingCut
namespace Classicism.Overlap
open Forest Heights FinHist FutureRec BranchJoin Uniform UniformForest Escape RegularNames CurrentHeight
set_option linter.unusedSectionVars false
variable {α σ : Type} [Ty α] [Ty σ] (g : Prop)
def permanent (x : Tree α) := BranchCore.core g (ready g) x
def part (D : Pred (Tree α)) (x : Tree α) := D x ∧ sound g x
def stable (D : Pred (Tree α)) := branch g D ∧ ∀ x, D x → wi g (segment g x)
variable (D : Pred (Tree α))
theorem stablePart : stable g (permanent (α := α) g) :=
  ⟨BranchCore.coreIsBranch g _ (carry (nec% (stem g))),
    fun x h => (BranchCore.inside g (ready g) x h).2⟩
theorem reduced (k : branch g D) : branch g (part g D) :=
  ⟨fun x d => ⟨(k.1 x d.1).1,(k.1 x d.1).2.1,
      both (k.1 _ d.1).2.2 (stays g _ d.2)⟩,
    fun _ _ h l => ⟨k.2.1 _ _ h.1 l,initial g _ _ h.2 l⟩,
    fun _ _ i j => k.2.2 _ _ i.1 j.1⟩
theorem least (k : stable g D) (l : pack g (part g D)) :
    ∀ x, D x → sound g x := by
  intro x e
  em_cases v : sound g x
  · exact v
  · apply False.elim
    have t : BranchCore.stem g D := ⟨fun y d => (k.1.1 y d).2.1,k.1.2⟩
    obtain ⟨a,m,n,w⟩ := BranchCore.minimum g D t (fun y => ¬sound g y) ⟨x,e,v⟩
    have r : ∀ b, segment g a b → later g (part g D b) := by
      intro b h
      have i := k.1.2.1 a b m h
      em_cases y : sound g b
      · exact both (k.1.1 b i).2.2 (stays g b y)
      · apply False.elim
        rcases w b i y with j|j
        · subst b
          exact strict g _ h
        · exact strict g _ ((forestLaws g).1 _ _ _ j h)
    have q := k.2 a m (part g D) r
    exact n ⟨(k.1.1 a m).1,(k.1.1 a m).2.1,Uniform.subset g _ _ q l⟩
theorem equivalent (k : later g (stable g D)) : pack g (part g D) ↔ pack g D := by
  constructor
  · intro l
    have u : later g (each D (part g D)) :=
      mpG (mpG (carry (nec% (show stable g D → pack g (part g D) → each D (part g D)
        from fun h p x d => ⟨d,least g D h p x d⟩))) k) (pers g _ l)
    exact Uniform.subset g _ _ u l
  · exact Uniform.subset g _ _
      (carry (nec% (show each (part g D) D from fun _ h => h.1)))
def common (x : Tree α) := part g (permanent g) x
theorem commonBranch : branch g (common (α := α) g) :=
  reduced g _ (stablePart g).1
theorem whole : pack g (common (α := α) g) ↔ pack g (permanent (α := α) g) :=
  equivalent g _ (carry (nec% (stablePart g)))
theorem packBelow (x : Tree α) (d : common g x) :
    wi g (segment g x) ∧ pack g (segment g x) :=
  ⟨(stablePart g).2 x d.1,d.2.2.2⟩

#classicism_check stablePart reduced least equivalent commonBranch whole packBelow
#classicism_types stablePart reduced least equivalent commonBranch whole packBelow
end Classicism.Overlap
