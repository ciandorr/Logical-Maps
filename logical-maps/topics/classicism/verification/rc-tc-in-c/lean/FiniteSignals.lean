import RankCodes
import MissingCorner
namespace Classicism.FiniteSignals
open Heights Uniform FinHist EntryGuards PowerProxy CriticalCut RankCodes SettledParts
set_option linter.unusedSectionVars false
variable {α : Type} [Ty α] (g c : Prop) (S : Pred α) (U : α → Prop → Prop)
def whole (x : Prop) := ∀ i, S i → poss g (U i x)
def seen (x : Prop) := c ∧ whole g S U x
def signal (x : Prop) (i : α) := g ∧ U i x
theorem one (b : BF Prop g) (h : poss g (∃ x, seen g c S U x)) :
    ∃ x, poss g (seen g c S U x) := by
  em_cases j : ∃ x, poss g (seen g c S U x)
  · exact j
  · have d := b (fun x => ¬seen g c S U x) (fun x => byPoss (fun m => j ⟨x,m⟩))
    have v : (∀ x, ¬seen g c S U x) → ¬∃ x, seen g c S U x :=
      fun k t => t.elim fun y a => k y a
    exact False.elim (h (mpG (carry (nec% v)) d))
theorem each (s : steady g S) (x : Prop) (h : poss g (seen g c S U x)) :
    ∀ i, S i → poss g (U i x) := by
  intro i a
  have f : S i → seen g c S U x → poss g (U i x) := fun v m => m.2 i v
  exact flatten (liftPoss (mpG (carry (nec% f)) (s i a)) h)
theorem nonzero (x : Prop) (h : ∀ i, S i → poss g (U i x))
    (i : α) (a : S i) : ◇(signal g U x i) := by
  em_cases d : ◇(signal g U x i)
  · exact d
  · have k : ¬(g ∧ U i x) → g → ¬U i x := fun v m r => v ⟨m,r⟩
    exact False.elim (h i a (modal_K _ _ (nec% k) (box_not_of_not_dia _ d)))
theorem separate (x : Prop) (d : distinct g S (fun i => U i x)) (s : steady g S)
    (r : ∀ i j, S i → S j → i ≠ j → later g (i ≠ j))
    (i j : α) (a : S i) (e : S j) (k : i ≠ j) :
    later (signal g U x i) (¬signal g U x j) := by
  have t : (∀ i j, S i → S j → U i x → U j x → i = j) → S i → S j → i ≠ j →
      U i x → ¬signal g U x j := fun f v w l m n => l (f i j v w m n.2)
  exact modal_K _ _ (nec% (show (g → U i x → ¬signal g U x j) →
    signal g U x i → ¬signal g U x j from fun f v => f v.1 v.2))
    (mpG (mpG (mpG (carry (nec% t)) d) (s i a)) (s j e) |> fun u => mpG u (r i j a e k))
variable (E : α → Prop)
theorem bitTest (d : distinct g S E) (s : steady g S) (h : ∀ i, S i → poss g (E i))
    (X : Pred α) (c : exactOn g S X) (i : α) (a : S i) :
    X i ↔ reads g E (combine g S E X) i := by
  have t := picture g S E d s X i a
  constructor
  · have j : (E i → (combine g S E X ↔ X i)) → X i → E i → combine g S E X :=
      fun e z v => (e v).mpr z
    exact fun l => mpG (mpG (carry (nec% j)) t) ((c i a).1 l)
  · intro l
    em_cases m : X i
    · exact m
    · have f : (E i → (combine g S E X ↔ X i)) → (E i → combine g S E X) →
          ¬X i → ¬E i := fun e z v u => v ((e u).mp (z u))
      exact False.elim (h i a (mpG (mpG (mpG (carry (nec% f)) t) l) ((c i a).2 m)))

theorem inject (d : distinct g S E) (s : steady g S) (h : ∀ i, S i → poss g (E i))
    (w : wi g S) (X Y : Pred α) (a : part g S X) (b : part g S Y)
    (e : combine g S E X = combine g S E Y) : X = Y := by
  apply SettledParts.ext g S w X Y a b
  intro i v
  have t := bitTest g S E d s h X a.2 i v
  rw [e] at t
  exact t.trans (bitTest g S E d s h Y b.2 i v).symm

theorem support (l : later g (∀ i, S i → E i → c)) (X : Pred α) :
    later (combine g S E X) c := by
  have t : (g → ∀ i, S i → E i → c) → combine g S E X → c := by
    rintro j ⟨u,i,z,b,_⟩
    exact j u i z b
  exact modal_K _ _ (nec% t) l
#classicism_check one each nonzero separate bitTest inject support
#classicism_types one each nonzero separate bitTest inject support
end Classicism.FiniteSignals
