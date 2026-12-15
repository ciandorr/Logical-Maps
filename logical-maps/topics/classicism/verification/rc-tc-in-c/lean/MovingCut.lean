import Escape
namespace Classicism.MovingCut
open Forest Heights FinHist FutureRec BranchJoin Uniform UniformForest Escape RegularNames CurrentHeight
set_option linter.unusedSectionVars false
variable {α : Type} [Ty α] (g : Prop) (D P : Pred (Tree α)) (a b : Tree α)
def covered := ∀ x, D x → sound g x
def closed := ∀ x, D x → ∀ y, prior g y x → D y
def first (x : Tree α) :=
  D x ∧ ¬safe g P x ∧ ∀ y, D y → ¬safe g P y → x = y ∨ prior g x y
theorem cutWide (w : later g (closed g D)) (u : later g (D a))
    (z : pointwise g D P) : pointwise g (segment g a) P :=
  mpG (mpG (mpG (carry (nec% (show closed g D → D a → (∀ x, D x → firm g (P x)) →
    ∀ y, segment g a y → firm g (P y) from fun c k t y r => t y (c a k y r)))) w) u) z
theorem safeOften (w : later g (closed g D)) (u : steady g D) (e : covered g D)
    (z : pointwise g D P) (d : D a) : core g (safe g P a) := by
  have i := e a d
  have j := get g _ i.1 i.2.2 P (cutWide g D P a w (u a d) z)
  exact together (now i.1 z a d) j
theorem uniformStage (z : escaping g D P) (u : g) (h : wi g D) :
    ∃ x, D x ∧ ¬safe g P x := by
  em_cases k : ∃ x, D x ∧ ¬safe g P x
  · exact k
  · have l : ∀ x, D x → later g (P x) := by
      intro x d
      em_cases t : safe g P x
      · exact mpG (carry (nec% (show belowAll g P x → P x from And.left))) t
      · exact False.elim (k ⟨x,d,t⟩)
    have c := h P l
    exact False.elim (now u z.2 (mpG (carry (nec% (show each D P → ¬¬each D P from
      fun r y => y r))) c))
theorem existsFirst (t : BranchCore.stem g D) (z : escaping g D P) (u : g)
    (h : wi g D) : ∃ x, first g D P x :=
  BranchCore.minimum g D t (fun x => ¬safe g P x) (uniformStage g D P z u h)
theorem least (i : first g D P b) (d : D a) (k : safe g P a)
    (t : BranchCore.stem g D) : prior g a b := by
  have n : a ≠ b := fun e => i.2.1 (e ▸ k)
  exact (t.2.2 a b d i.1 n).elim id (fun l => False.elim (i.2.1 (downSafe g P _ _ k l)))
theorem nowHigher (t : BranchCore.stem g D) (z : escaping g D P) (u : g)
    (h : wi g D) (d : D a) (k : safe g P a) :
    ∃ x, first g D P x ∧ prior g a x := by
  obtain ⟨x,i⟩ := existsFirst g D P t z u h
  exact ⟨x,i,least g D P a x i d k t⟩
theorem attain (c : later g (BranchCore.stem g D)) (u : steady g D)
    (e : covered g D) (z : escaping g D P) (h : later g (wi g D)) (d : D a) :
    core g (∃ x, first g D P x ∧ prior g a x) := by
  have f := mpG (carry (nec% (show BranchCore.stem g D → closed g D from
    fun i x r y => i.2.1 x y r))) c
  have m := mpG (mpG (mpG (mpG (mpG (carry (nec% (nowHigher g D P a))) c)
    (escapeStays g D P z)) (trueThere g)) h) (u a d)
  have v := safeOften g D P a f u e z.1 d
  exact mpG (mpG (carry (nec% (show later g (safe g P a →
    ∃ x, first g D P x ∧ prior g a x) → poss g (safe g P a) →
    poss g (∃ x, first g D P x ∧ prior g a x) from liftPoss))) (again m)) v

#classicism_check cutWide safeOften uniformStage existsFirst least nowHigher attain
#classicism_types cutWide safeOften uniformStage existsFirst least nowHigher attain
end Classicism.MovingCut
