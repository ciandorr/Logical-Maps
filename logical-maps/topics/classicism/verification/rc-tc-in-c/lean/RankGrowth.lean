import RankPull
import BranchJoin
namespace Classicism.RankGrowth
open Forest Heights FutureRec FinHist CurrentHeight ReadRank AtomicJoin RankPull JoinDomain
set_option linter.unusedSectionVars false
variable {α σ : Type} [Ty α] [Ty σ] (g p q : Prop) (D : Pred (Tree α))
theorem inject (s : later p g) (u : p) (k : Chain (prior g) D) :
    GuardCompare.mono D (readRank g p) := by
  intro x y a b h
  em_cases e : x = y
  · exact e
  · apply False.elim
    rcases k x y a b e with j|j
    · have t := readEdge g p x y s u j
      rw [h] at t
      exact strict p _ t
    · have t := readEdge g p y x s u j
      rw [h] at t
      exact strict p _ t
theorem restore (s : later p g) (k : later p (Chain (prior g) D))
    (e : upperAt p (ready g) D) (l : growth p g α) :
    existsAt (ready (α := α) g) p := by
  obtain ⟨b,t,h⟩ := l
  have m := mpG (mpG (mpG (carry (nec% (inject g p D))) (again s)) (trueThere p)) k
  exact ⟨_,pull p _ _ _ _ t.2 (stay p b) m h e⟩
theorem covered (s : later p g) (k : BranchJoin.cover g D (ready g)) (l : growth p g α) :
    existsAt (ready (α := α) g) p :=
  restore g p D s (carry (modal_K _ _
    (nec% (show branch g D → Chain (prior g) D from fun w => w.2.2)) k.1))
    (fun x i => GuardCompare.narrow s ((box_elim k.1).1 x (k.2 x i)).2.2) l

def reached (y : Tree (Tree α)) := ∃ x, ready g x ∧ readRank g p x = y
def allHit (α : Type) := ∀ y : Tree (Tree α), ready p y → reached g p y
theorem hereditary (y z : Tree (Tree α)) (k : reached g p z) (l : prior p y z) :
    reached g p y := by
  obtain ⟨x,d,rfl⟩ := k
  obtain ⟨b,h,t⟩ := lift g p x y l
  exact ⟨b,inheritCut g x b d h,t⟩
theorem first (s : later p g) (u : p) (v : ¬allHit g p α) : growth p g α := by
  have w : ∃ z : Tree (Tree α), ready p z ∧ ¬reached g p z := by
    em_cases n : ∃ z : Tree (Tree α), ready p z ∧ ¬reached g p z
    · exact n
    · apply False.elim
      apply v
      intro y k
      em_cases j : reached g p y
      · exact j
      · exact False.elim (n ⟨y,k,j⟩)
  obtain ⟨z,d,n,m⟩ := order p (fun a => ¬reached g p a) w
  refine ⟨z,d,?_⟩
  intro y
  constructor
  · intro h
    em_cases t : reached g p y
    · exact t
    · apply False.elim
      rcases m y (inheritCut p _ _ d h) t with e|k
      · subst z
        exact strict p _ h
      · exact strict p _ ((forestLaws p).1 _ _ _ h k)
  · rintro ⟨x,k,rfl⟩
    rcases CurrentHeight.compare p _ z (ReadRank.initial g p x s u k) d with e|e|e
    · exact False.elim (n ⟨x,k,e⟩)
    · exact e
    · exact False.elim (n (hereditary g p z _ ⟨x,k,rfl⟩ e))
theorem criterion (s : later p g) (u : p) : growth p g α ↔ ¬allHit g p α := by
  refine ⟨?_,first g p s u⟩
  rintro ⟨z,k,h⟩ w
  exact strict p _ ((h z).mpr (w z k))

variable (C : Pred (Tree (Pred σ))) (K : Pred σ → Pred σ) (E : σ → Pred σ)
theorem minimum (s : later p g) (t : later q g) (u : p) (v : q) (i : later g (p ∨ q))
    (k : BranchJoin.cover g C (ready g))
    (a0 : ∃ x : σ, x = x) (w : BranchEnd.active g K E) :
    allHit g p (Pred σ) ∨ allHit g q (Pred σ) := by
  em_cases l : allHit g p (Pred σ)
  · exact Or.inl l
  · em_cases r : allHit g q (Pred σ)
    · exact Or.inr r
    · have j := covered g p C s k (first g p s u l)
      have d := covered g q C t k (first g q t v r)
      exact False.elim (CurrentRegular.obstruction g K E (now u s) a0 w
        (JoinDomain.smaller _ _ _ i ((either _ p q).mpr ⟨j,d⟩)))
#classicism_check inject restore covered hereditary first criterion minimum
#classicism_types inject restore covered hereditary first criterion minimum
end Classicism.RankGrowth
