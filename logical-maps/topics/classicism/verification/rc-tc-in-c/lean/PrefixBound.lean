import FirstBit
namespace Classicism.PrefixBound
open Heights Uniform FinHist CriticalCut SettledParts StringLift FirstBit
set_option linter.unusedSectionVars false
variable {α β : Type} [Ty α] [Ty β] (g : Prop)
theorem meet (p q : Prop) (x : constant g p) (y : constant g q) : constant g (p ∧ q) := by
  refine ⟨fun h => both (x.1 h.1) (y.1 h.2),?_⟩
  intro a
  em_cases b : p
  · exact mpG (carry (nec% (show ¬q → ¬(p ∧ q) from fun n w => n w.2)))
      (y.2 (fun v => a ⟨b,v⟩))
  · exact mpG (carry (nec% (show ¬p → ¬(p ∧ q) from fun n w => n w.1))) (x.2 b)
theorem some (D : Pred β) (s : steady g D) (w : wi g D) (P : Pred β)
    (e : exactOn g D P) : constant g (∃ i, D i ∧ P i) := by
  constructor
  · rintro ⟨i,a,b⟩
    exact mpG (carry (nec% (show D i ∧ P i → ∃ j, D j ∧ P j from fun f => ⟨i,f⟩)))
      (both (s i a) ((e i a).1 b))
  · intro t
    exact byPoss (fun l => by
      obtain ⟨i,a,b⟩ := occurs g D P w l
      exact b ((e i a).2 (fun v => t ⟨i,a,v⟩)))
variable (A : Pred α) (R : α → Pred α)
def last := least A (fun i j => R j i)
theorem lastOf (s : steady g A) (w : wi g A) (r : earlier g A R)
    (m : poss g (last A R)) (P : Pred α) (e : exactOn g A P) (u : ∃ i, A i ∧ P i) :
    ∃ i, A i ∧ P i ∧ ∀ j, A j → R i j → ¬P j := by
  let Z := fun i => P i ∧ ∀ j, A j → R i j → ¬P j
  have h : (∃ i, A i ∧ P i) → last A R → ∃ i, A i ∧ Z i := fun b f => f P b
  obtain ⟨i,a,b⟩ := occurs g A Z w (liftPoss (mpG (carry (nec% h)) ((some g A s w P e).1 u)) m)
  have k : P i := by
    em_cases c : P i
    · exact c
    · exact False.elim (b (mpG (carry (nec% (show ¬P i → ¬Z i from fun d t => d t.1)))
        ((e i a).2 c)))
  refine ⟨i,a,k,?_⟩
  intro j d t v
  have q : A j → R i j → P j → ¬Z i := fun c l z n => n.2 j c l z
  exact b (mpG (mpG (mpG (carry (nec% q)) (s j d)) ((r i a j d).1 t)) ((e j d).1 v))
variable (T : Pred (Pred α)) (S : Pred α → Pred (Pred α))
def marks (i : α) := ∃ X, T X ∧ ∃ Y, T Y ∧ S X Y ∧ starts A R X Y i
theorem settledMark (s : steady g A) (w : wi g A) (r : earlier g A R)
    (b : steady g T) (k : wi g T) (h : ∀ X, T X → part g A X)
    (d : ∀ X, T X → exactOn g T (S X)) : exactOn g A (marks A R T S) := by
  intro i t
  apply some g T b k
  intro X x
  apply some g T b k
  intro Y y
  apply meet g _ _ (d X x Y y)
  exact ⟨keep g A R X Y r w (h X x) (h Y y) i t,fun n =>
    byPoss (fun m => n (reflect g A R X Y r s (h X x) (h Y y) i t m))⟩
theorem bound (s : steady g A) (w : wi g A) (r : earlier g A R)
    (b : steady g T) (k : wi g T) (h : ∀ X, T X → part g A X)
    (d : ∀ X, T X → exactOn g T (S X)) (m : poss g (last A R))
    (u : ∃ i, A i ∧ marks A R T S i) :
    ∃ i, A i ∧ marks A R T S i ∧ ∀ j, A j → R i j → ¬marks A R T S j :=
  lastOf g A R s w r m _ (settledMark g A R T S s w r b k h d) u

#classicism_check meet some lastOf settledMark bound
#classicism_types meet some lastOf settledMark bound
end Classicism.PrefixBound
