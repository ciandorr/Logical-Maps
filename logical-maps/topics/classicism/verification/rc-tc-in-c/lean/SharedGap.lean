import SharedDomain
namespace Classicism.SharedGap
open FutureRec Heights Forest CurrentHeight Uniform UniformForest MaskTest CutSwitch SharedCut Overlap
open RegularNames PersistentChain AtomicJoin
set_option linter.unusedSectionVars false
variable {α : Type} [Ty α] (g : Prop) (x y : Tree α)
def entry := sound g y ∧ later g (¬permanent g y) ∧ le (segment g y) (shared g)
def gap (x : Tree α) := permanent g x ∧ ¬prior g x y ∧ sub (segment g x) (segment g y)
theorem stay (d : entry g y) : later g (entry g y) :=
  both (UniformForest.stays _ _ d.1) (both (again d.2.1) (carry (modal_four _ d.2.2)))
theorem moves (d : entry g y) (h : shared g x) : core g (prior g x y) := by
  have u : later g (comp g x y → prior g x y) := by
    have b : shared g x → ¬permanent g y → comp g x y → prior g x y := by
      rintro m n (e|e|e)
      · exact False.elim (n (e ▸ m.1))
      · exact e
      · exact False.elim (n ((branched g).2.1 _ _ m e).1)
    exact mpG (mpG (carry (nec% b)) (SharedCut.stays g x h)) d.2.1
  have z := liftFirm u (comparison g x y h.2 d.1)
  exact mpG (mpG (carry (nec% (show g → poss g (later g (prior g x y)) →
    poss g (prior g x y) from fun _ t => liftPoss (mpG (carry (nec% (show g →
    later g (prior g x y) → prior g x y from now))) (trueThere g)) t))) (trueThere g)) z
theorem find (h : ∃ x, permanent g x ∧ ¬prior g x y) : ∃ x, gap g y x := by
  have b := (stablePart (α := α) g).1
  have t : BranchCore.stem g (permanent (α := α) g) :=
    ⟨fun i v => (b.1 i v).2.1,b.2⟩
  obtain ⟨z,v,n,j⟩ := BranchCore.minimum g _ t (fun i => ¬prior g i y) h
  refine ⟨z,v,n,?_⟩
  intro i w
  em_cases e : prior g i y
  · exact e
  · rcases j _ (t.2.1 _ _ v w) e with f|f
    · subst i
      exact False.elim (strict g _ w)
    · exact False.elim (strict g _ ((forestLaws g).1 _ _ _ w f))
theorem below (h : gap g y x) : le (segment g x) (segment g y) :=
  (CurrentHeight.whole g x (BranchCore.inside g (ready g) x h.1)).2 _
    (fun i w => CurrentHeight.stay g y i (h.2.2 i w))
theorem meet (d : entry g y) (h : gap g y x) : shared g x :=
  ⟨h.1,h.1.1,h.1.2.1,Uniform.subset g _ _ (carry (below g x y h)) d.1.2.2⟩
theorem equalHere (d : entry g y) (h : gap g y x) : sub (segment g y) (segment g x) := by
  intro i w
  have u := box_elim d.2.2 i w
  have b : i ≠ x := fun e => h.2.1 (e ▸ w)
  exact ((branched g).2.2 i x u (meet g x y d h) b).elim id
    (fun l => False.elim (h.2.1 ((forestLaws g).1 _ _ _ l w)))
theorem fails (d : entry g y) (h : gap g y x) : ¬wi g (segment g y) := by
  intro a
  have e := CurrentHeight.same g x y (BranchCore.inside _ _ _ h.1) ⟨d.1.2.1,a⟩
    h.2.2 (equalHere g x y d h)
  exact now d.1.1 d.2.1 (e ▸ h.1)

theorem increasing (d : entry g y) (z : Tree α) (k : gap g y z)
    (l : prior g x y) : prior g x z := equalHere g z y d k _ l
theorem aimed (d : entry g y) : ∀ a, shared g a → firm g (prior g a y) := by
  intro i h
  exact mpG (carry (nec% (show poss g (prior g i y) → poss g (later g (prior g i y))
    from liftPoss (carry (nec% (show prior g i y → later g (prior g i y) from fun p =>
      (priorPersistent g _ _ p).2)))))) (moves g i y d h)
theorem covers (d : entry g y) (p : pack (ι := Tree α) g (shared g)) :
    firm g (each (shared g) (segment g y)) :=
  get g _ d.1.1 p _ (mpG (carry (nec% (aimed g y))) (stay _ _ d))
theorem gapOften (d : entry g y) (s : later g (shared g ≠ segment g y)) :
    core g (∃ b, gap g y b) := by
  have j : entry g y → shared g ≠ segment g y → poss g (∃ b, gap g y b) := by
    intro k n t
    apply n
    apply anti _ k.2.2
    have f : ¬(∃ b, gap g y b) → sub (shared g) (segment g y) := by
      intro r i w
      em_cases m : prior g i y
      · exact m
      · exact False.elim (r (find g y ⟨i,w.1,m⟩))
    have w : (g → ¬∃ b, gap g y b) → sub (shared g) (segment g y) :=
      fun a i h => f (a h.1.1) i h
    exact modal_K _ _ (nec% w) t
  exact mpG (mpG (carry (nec% j)) (stay g y d)) s
theorem uniformFail (d : entry g y) (s : later g (shared g ≠ segment g y)) :
    ¬pack g (shared (α := α) g) := by
  intro p
  have j : later g (¬later g (each (shared g) (segment g y))) := by
    have h : entry g y → shared g ≠ segment g y → ¬later g (each (shared g) (segment g y)) := by
      intro a b t
      apply b
      apply anti _ a.2.2
      exact modal_K _ _ (nec% (show (g → each (shared g) (segment g y)) →
        sub (shared g) (segment g y) from fun w i k => w k.1.1 i k)) t
    exact mpG (mpG (carry (nec% h)) (stay g y d)) s
  exact now d.1.1 (covers g y d p) j

#classicism_check stay moves find below meet equalHere fails increasing aimed covers gapOften uniformFail
#classicism_types stay moves find below meet equalHere fails increasing aimed covers gapOften uniformFail
end Classicism.SharedGap
