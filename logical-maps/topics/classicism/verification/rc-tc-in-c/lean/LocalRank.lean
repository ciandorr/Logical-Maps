import FiniteSignals
import StringLift
namespace Classicism.LocalRank
open Heights Uniform EntryGuards FinHist RankEvents RankCodes FiniteSignals
open PersistentChain CriticalCut StringLift
set_option linter.unusedSectionVars false
variable {α β : Type} [Ty α] [Ty β] (g c : Prop) (S D : Pred α)
def entry (m : α) := c ∧ ¬S m ∧ poss g (c ∧ S m)
theorem below (s : steady g S) (w : wi g D)
    (h : poss g (∃ m, D m ∧ entry g c S m)) :
    ∃ m, D m ∧ ¬S m ∧ poss g (c ∧ S m) := by
  obtain ⟨m,a,k⟩ := occurs g D (entry g c S) w h
  have l : entry g c S m → poss g (c ∧ S m) := fun u => u.2.2
  have j : S m → ¬entry g c S m := fun v r => r.2.1 v
  exact ⟨m,a,fun t => k (mpG (carry (nec% j)) (s m t)),flatten (liftPoss (carry (nec% l)) k)⟩
variable (U : α → Pred Prop)
theorem congruence (b : PowerProxy.BF Prop g)
    (s : steady g S) (t : represented g S) (n : ¬reps S)
    (d : exclusive g S U) (h : poss g (∃ x, seen g c S U x)) :
    ∃ x, ¬TCFor (same g S (fun i => U i x)) := by
  obtain ⟨x,v⟩ := one g c S U b h
  have a : (∀ i j, S i → S j → ∀ z, U i z → U j z → i = j) →
      ∀ i j, S i → S j → U i x → U j x → i = j := fun f i j l r => f i j l r x
  exact ⟨x,fun e => n (RankCodes.choose g S (fun i => U i x) (mpG (carry (nec% a)) d)
    s (FiniteSignals.each g c S U s x v) t e)⟩

variable (T : Pred (Pred α)) (f : Pred α → β)
def range (y : β) := ∃ X, T X ∧ f X = y
def sections (B : Pred β) := ∀ X, T X → ∃ Y, T Y ∧ agrees S X Y ∧ B (f Y) ∧
    ∀ Z, T Z → agrees S X Z → B (f Z) → f Y = f Z
theorem noSection (a : EntryGuards.covers S T) (n : ¬reps S)
    (i : ∀ X Y, T X → T Y → f X = f Y → X = Y) :
    ¬∃ B, sections S T f B := by
  rintro ⟨B,k⟩
  apply n
  apply project S T a
  refine ⟨fun X => T X ∧ B (f X),fun _ => And.left,?_,?_⟩
  · intro X t
    obtain ⟨Y,u,e,h,_⟩ := k X t
    exact ⟨Y,⟨u,h⟩,e⟩
  · intro Y Z t u e
    obtain ⟨W,_,_,_,m⟩ := k Y t.1
    exact i Y Z t.1 u.1 ((m Y t.1 (fun _ _ => Iff.rfl) t.2).symm.trans (m Z u.1 e u.2))
#classicism_check below congruence noSection
#classicism_types below congruence noSection
end Classicism.LocalRank
