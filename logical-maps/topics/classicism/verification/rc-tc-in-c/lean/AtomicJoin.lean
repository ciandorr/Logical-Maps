import AmbientGap
import FinHist
namespace Classicism.AtomicJoin
open FinHist Heights PersistentChain AmbientGap
set_option linter.unusedSectionVars false
variable {ι σ : Type} [Ty ι] [Ty σ]
variable (g : Prop) (A S : Pred ι)
def upperAt := ∀ i, A i → later g (S i)
def hull := upperAt g A S ∧ ∀ P, upperAt g A P → le S P
def point (i j : ι) := g ∧ i = j
theorem support (t : hull g A S) : le S (fun _ => g) := t.2 _ (fun _ _ => trueThere g)
theorem keep (t : hull g A S) : le S (fun i => later g (S i)) :=
  t.2 _ (fun i a => again (t.1 i a))
theorem unique (U : Pred ι) (t : hull g A S) (w : hull g A U) : S = U :=
  anti (t.2 _ w.1) (w.2 _ t.1)
theorem weak (t : hull g A S) (u : g) : wi g S := by
  intro P p
  exact carry (t.2 P (fun i k => p i (now u (t.1 i k))))
theorem ofWeak (d : steady g A) (w : wi g A) (s : le A (fun _ => g)) :
    hull g A A := by
  refine ⟨d,?_⟩
  intro P t
  exact modal_K _ _ (modal_K _ _ (nec% (show sub A (fun _ => g) → (g → sub A P) →
    sub A P from fun h v i k => v (h i k) i k)) s) (w P t)
theorem test (i : ι) : le (point g i) S ↔ later g (S i) := by
  constructor
  · exact modal_K _ _ (nec% (show sub (point g i) S → g → S i from
      fun z e => z i ⟨e,rfl⟩))
  · exact modal_K _ _ (nec% (show (g → S i) → sub (point g i) S from
      fun h _ n => n.2 ▸ h n.1))
theorem equivalent : hull g A S ↔ ambient (fun V => ∃ i, A i ∧ V = point g i) S := by
  constructor
  · intro t
    constructor
    · rintro _ ⟨i,w,rfl⟩
      exact (test g S i).mpr (t.1 i w)
    · exact fun P b => t.2 _ (fun i w => (test g P i).mp (b _ ⟨i,w,rfl⟩))
  · intro h
    refine ⟨fun i w => (test g S i).mp (h.1 _ ⟨i,w,rfl⟩),?_⟩
    intro P z
    apply h.2
    rintro _ ⟨i,w,rfl⟩
    exact (test g P i).mpr (z i w)
def read (F : ι → Pred σ) (y : σ) := ∃ i, S i ∧ F i y
theorem embeds (F : ι → Pred σ) (t : hull g A S) (i : ι) (w : A i)
    (l : le (F i) (fun _ => g)) : le (F i) (read S F) :=
  modal_K _ _ (modal_K _ _ (nec% (show (g → S i) → sub (F i) (fun _ => g) →
    sub (F i) (read S F) from fun d v y f => ⟨i,d (v y f),f⟩)) (t.1 i w)) l
theorem below (F : ι → Pred σ) (t : hull g A S) (P : Pred σ)
    (k : ∀ i, A i → le (F i) P) : le (read S F) P := by
  have u := t.2 (fun i => sub (F i) P) (fun i a => carry (k i a))
  exact modal_K _ _ (nec% (show sub S (fun i => sub (F i) P) → sub (read S F) P from
    fun j y m => m.elim fun i t => j i t.1 y t.2)) u
theorem mapping (F : ι → Pred σ) (t : hull g A S)
    (l : ∀ i, A i → le (F i) (fun _ => g)) :
    ambient (fun V => ∃ i, A i ∧ V = F i) (read S F) := by
  constructor
  · rintro _ ⟨i,w,rfl⟩
    exact embeds g A S F t i w (l i w)
  · exact fun P k => below g A S F t P (fun i w => k _ ⟨i,w,rfl⟩)


theorem towerGap (R : σ → σ → Prop) (K : (σ → Prop) → σ → Prop)
    (s : strictStep g R K) (U : Pred (Pred σ)) :
    ¬ hull g (allStages R g K) U := by
  intro h
  apply noJoin R g (read U (fun a => a)) K s
  refine ⟨?_,below g _ _ (fun a => a) h⟩
  intro a i
  have c := (family R g K).1 a i
  exact embeds g _ _ (fun b => b) h a i
    (modal_K _ _ (nec% (show PT R a ∧ (∀ x, a x → g) → sub a (fun _ => g)
      from And.right)) c)
theorem two (F : ι → ι → Prop) (t : hull g A S)
    (h : ∀ i j, A i → A j → later g (F i j)) :
    □ (∀ i j, S i → S j → F i j) := by
  have d := t.2 (fun i => ∀ j, S j → F i j)
    (fun i b => carry (t.2 (F i) (fun j c => h i j b c)))
  exact modal_K _ _ (nec% (show sub S (fun i => ∀ j, S j → F i j) →
    ∀ i j, S i → S j → F i j from fun k i j x y => k i x j y)) d

theorem witness (t : hull g A S) (x : ι) (k : S x) (u : Prop) (p : u) :
    ∃ i, A i ∧ ◇ (g ∧ u ∧ i = x) := by
  em_cases d : ∃ i, A i ∧ ◇ (g ∧ u ∧ i = x)
  · exact d
  · have h : upperAt g A (fun i => ¬(u ∧ i = x)) := by
      intro i b
      have z := box_not_of_not_dia _ (show ¬◇ (g ∧ u ∧ i = x) from fun m => d ⟨i,b,m⟩)
      exact modal_K _ _ (nec% (show ¬(g ∧ u ∧ i = x) → g → ¬(u ∧ i = x)
        from fun a y j => a ⟨y,j⟩)) z
    exact False.elim (box_elim (t.2 _ h) x k ⟨p,rfl⟩)

#classicism_check support keep unique weak ofWeak test equivalent embeds below mapping towerGap two witness
#classicism_types support keep unique weak ofWeak test equivalent embeds below mapping towerGap two witness
end Classicism.AtomicJoin
