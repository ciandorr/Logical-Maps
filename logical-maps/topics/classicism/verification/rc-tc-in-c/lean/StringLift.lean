import EntryGuards
import NameTests
namespace Classicism.StringLift
open Heights Uniform FinHist CriticalCut PowerProxy SettledParts EntryGuards
set_option linter.unusedSectionVars false
variable {α : Type} [Ty α] (g : Prop) (A B : Pred α)
def plus (p : Prop) := poss g (later g p)
theorem yes (d : directed g) (p : Prop) (v : plus g p) : later g (plus g p) :=
  d _ (liftPoss (carry (nec% (show later g p → later g (later g p) from again))) v)
theorem no (p : Prop) (v : ¬plus g p) : later g (¬plus g p) :=
  mpG (carry (nec% (show later g (¬later g p) → ¬plus g p from fun a h => h a)))
    (again (byPoss v))
theorem decided (d : directed g) (p : Prop) : constant g (plus g p) :=
  ⟨yes g d p,no g p⟩
theorem recovers (v : g) (p : Prop) (e : constant g p) : p ↔ plus g p := by
  refine ⟨fun b => here v (e.1 b),?_⟩
  intro h
  em_cases a : p
  · exact a
  · exact False.elim (h (mpG (mpG (carry (nec% (show g → ¬p → ¬later g p from
      fun z l r => l (now z r)))) (trueThere g)) (e.2 a)))
def code (X : Pred α) := mask g A (fun i => plus g (X i))
theorem good (v : g) (s : steady g A) (d : directed g) (X : Pred α) :
    part g A (code g A X) := by
  refine ⟨nec% (show ∀ i, code g A X i → g ∧ A i from fun _ => And.left),?_⟩
  intro i a
  constructor
  · exact fun h => both (both (trueThere g) (s i a)) (yes g d _ h.2)
  · intro h
    have k : ¬plus g (X i) := fun q => h ⟨⟨v,a⟩,q⟩
    exact mpG (carry (nec% (show ¬plus g (X i) → ¬code g A X i from fun t l => t l.2)))
      (no g _ k)
def agrees (X Y : Pred α) := ∀ i, B i → (X i ↔ Y i)
theorem onto (v : g) (s : steady g A) (d : directed g) (j : ∀ i, B i → A i)
    (e : represented g B) : EntryGuards.covers B (part g A) := by
  intro X
  obtain ⟨Y,t,k⟩ := e X
  refine ⟨code g A Y,good g A v s d Y,?_⟩
  intro i b
  have r := recovers g v (Y i) (t i b)
  exact ⟨fun h => ⟨⟨v,j i b⟩,r.mp ((k i b).mp h)⟩,fun h => (k i b).mpr (r.mpr h.2)⟩

variable (T : Pred (Pred α))
def cross := ∃ F : Pred (Pred α), (∀ Y, F Y → T Y) ∧
  (∀ X, T X → ∃ Y, F Y ∧ agrees B X Y) ∧
  ∀ Y Z, F Y → F Z → agrees B Y Z → Y = Z
theorem project (u : EntryGuards.covers B T) (c : cross B T) : reps B := by
  obtain ⟨F,_,k,l⟩ := c
  refine ⟨F,?_,l⟩
  intro X
  obtain ⟨Y,t,m⟩ := u X
  obtain ⟨Z,w,n⟩ := k Y t
  exact ⟨Z,w,fun i b => (m i b).trans (n i b)⟩
variable (K : Pred (Pred α) → Pred (Pred α))
def req (X : Pred α) (Y : Pred α) := T Y ∧ agrees B X Y
def chosen (F : Pred (Pred α)) (Y : Pred α) :=
  ∃ X, F X ∧ K (req B T X) Y
theorem selected (u : EntryGuards.covers B T) (h : NameTests.choice K)
    (X Y : Pred α) (k : K (req B T X) Y) : T Y ∧ agrees B X Y := by
  obtain ⟨a,_,j,w⟩ := h (req B T X)
  exact (j Y k).symm ▸ w (u X)
theorem lift (u : EntryGuards.covers B T) (h : NameTests.choice K) (e : reps B) :
    cross B T := by
  obtain ⟨F,d,s⟩ := e
  refine ⟨chosen B T K F,?_,?_,?_⟩
  · rintro Y ⟨X,_,k⟩
    exact (selected B T K u h X Y k).1
  · intro Z _
    obtain ⟨X,t,a⟩ := d Z
    obtain ⟨Y,k,_,b⟩ := h (req B T X)
    exact ⟨Y,⟨X,t,k⟩,fun i m => (a i m).trans ((b (u X)).2 i m)⟩
  · rintro Y Z ⟨X,t,k⟩ ⟨W,r,l⟩ a
    have b := (selected B T K u h X Y k).2
    have c := (selected B T K u h W Z l).2
    have j := s X W t r (fun i m => (b i m).trans ((a i m).trans (c i m).symm))
    obtain ⟨z,_,n,_⟩ := h (req B T W)
    exact (n Y (j ▸ k)).trans (n Z l).symm
theorem criterion (v : g) (s : steady g A) (d : directed g) (j : ∀ i, B i → A i)
    (e : represented g B) (h : NameTests.choice K) : reps B ↔ cross B (part g A) :=
  ⟨lift B _ K (onto g A B v s d j e) h,project B _ (onto g A B v s d j e)⟩
#classicism_check yes no decided recovers good onto project selected lift criterion
#classicism_types yes no decided recovers good onto project selected lift criterion
end Classicism.StringLift
