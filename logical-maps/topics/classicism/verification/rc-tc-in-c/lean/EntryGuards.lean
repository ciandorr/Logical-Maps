import PresentLift
namespace Classicism.EntryGuards
open Heights Uniform FinHist CriticalCut PowerProxy WideCofinal PresentLift SettledParts
set_option linter.unusedSectionVars false
variable {α : Type} [Ty α] (g p : Prop) (B : Pred α)
def newPos (x : α) := poss g (B x) ∧ ¬∃ i, B i ∧ poss g (x = i)
def noNew := ∀ x, newPos g B x → later p (¬B x)
theorem reduce {q : Prop} (l : later p g) (a : later g q) : later p q :=
  mpG (carry a) l
theorem against (x : α) (h : newPos g B x) (i : α) (e : B i) :
    later g (x ≠ i) := byPoss (fun m => h.2 ⟨i,e,m⟩)
theorem excludes (l : later p g) (w : wi p B) : noNew g p B := by
  intro x h
  have t := w (fun i => x ≠ i) (fun i e => reduce g p l (against g B x h i e))
  exact mpG (carry (nec% (show (∀ i, B i → x ≠ i) → ¬B x from fun u e => u x e rfl))) t
theorem recover (l : later p g) (b : BF α p) (d : directed g) (s : steady g B)
    (r : later g (rigid g B)) (k : noNew g p B) : wi p B := by
  apply fixed p B b
  intro x u
  have z : poss g (B x) := fun a => u (reduce g p l a)
  em_cases t : ∃ i, B i ∧ poss g (x = i)
  · obtain ⟨i,e,h⟩ := t
    exact ⟨i,e,reduce g p l (PresentLift.together g B d s r x i e h)⟩
  · exact False.elim (u (k x ⟨z,t⟩))
theorem exactCriterion (l : later p g) (b : BF α p) (d : directed g) (s : steady g B)
    (r : later g (rigid g B)) : wi p B ↔ noNew g p B :=
  ⟨excludes g p B l,recover g p B l b d s r⟩
def represented := ∀ X : Pred α, ∃ Y, exactOn g B Y ∧ ∀ i, B i → (X i ↔ Y i)
def covers (F : Pred (Pred α)) :=
    ∀ X : Pred α, ∃ Y, F Y ∧ ∀ i, B i → (X i ↔ Y i)
def reps := ∃ F, covers B F ∧ ∀ Y Z, F Y → F Z → (∀ i, B i → (Y i ↔ Z i)) → Y = Z
theorem existReps (u : p) (l : later p g) (s : steady g B) (t : represented g B) (w : wi p B) : reps B := by
  refine ⟨part p B,?_,SettledParts.ext p B w⟩
  intro X
  obtain ⟨Y,j,k⟩ := t X
  refine ⟨mask p B Y,⟨nec% (show ∀ i, mask p B Y i → p ∧ B i from fun _ => And.left),?_⟩,
    fun i e => ⟨fun x => ⟨⟨u,e⟩,(k i e).mp x⟩,fun a => (k i e).mpr a.2⟩⟩
  intro i e
  constructor
  · intro a
    exact both (both (trueThere p) (reduce g p l (s i e))) (reduce g p l ((j i e).1 a.2))
  · intro a
    have h := reduce g p l ((j i e).2 (fun y => a ⟨⟨u,e⟩,y⟩))
    exact mpG (carry (nec% (show ¬Y i → ¬mask p B Y i from fun f z => f z.2))) h

theorem wide (u : p) (l : later p g) (b : BF α p) (d : directed g) (s : steady g B)
    (r : later g (rigid g B)) (t : represented g B) (h : ¬reps B) :
    ∃ x, newPos g B x ∧ poss p (B x) := by
  em_cases m : ∃ x, newPos g B x ∧ poss p (B x)
  · exact m
  · have j : noNew g p B := fun x a => byPoss (fun e => m ⟨x,a,e⟩)
    exact False.elim (h (existReps g p B u l s t (recover g p B l b d s r j)))
#classicism_check reduce against excludes recover exactCriterion existReps wide
#classicism_types reduce against excludes recover exactCriterion existReps wide
end Classicism.EntryGuards
