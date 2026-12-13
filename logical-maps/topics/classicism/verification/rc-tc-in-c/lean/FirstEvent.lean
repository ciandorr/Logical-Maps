import LocalRank
namespace Classicism.FirstEvent
open Heights Uniform FinHist EntryGuards PowerProxy CriticalCut RankCodes PersistentChain
set_option linter.unusedSectionVars false
variable {α β : Type} [Ty α] [Ty β] (g : Prop) (S : Pred α) (R : α → Pred α)
    (J E : Pred α)
def sub (i : α) := S i ∧ J i
def lead (i : α) := E i ∧ ∀ j, S j ∧ R j i → J j → ¬E j
def before := ∀ i, S i → wi g (fun j => S j ∧ R j i)
def linear := later g (∀ i j, S i → S j → R i j ∨ R j i ∨ i = j)
def apart := ∀ i j, S i ∧ J i → S j ∧ J j → R j i → later g (E i → ¬E j)
theorem steadySub (s : steady g S) (j : exactOn g S J) : steady g (sub S J) :=
  fun i a => both (s i a.1) ((j i a.1).1 a.2)
theorem inherited (t : represented g S) : represented g (sub S J) := by
  intro X
  obtain ⟨Y,a,b⟩ := t X
  exact ⟨Y,fun i u => a i u.1,fun i u => b i u.1⟩
theorem first (h : linear g S R) : distinct g (sub S J) (lead S R J E) := by
  have z : (∀ i j, S i → S j → R i j ∨ R j i ∨ i = j) →
      ∀ i j, sub S J i → sub S J j → lead S R J E i → lead S R J E j → i = j := by
    intro l i j a b e f
    rcases l i j a.1 b.1 with k|k|k
    · exact False.elim (f.2 i ⟨a.1,k⟩ a.2 e.1)
    · exact False.elim (e.2 j ⟨b.1,k⟩ b.2 f.1)
    · exact k
  exact mpG (carry (nec% z)) h
theorem retained (w : before g S R) (j : exactOn g S J) (d : apart g S R J E)
    (i : α) (a : sub S J i) : later g (E i → lead S R J E i) := by
  have y := w i a.1 (fun k => E i → J k → ¬E k)
  have b : ∀ k, S k ∧ R k i → later g (E i → J k → ¬E k) := by
    intro k c
    em_cases t : J k
    · exact mpG (carry (nec% (show (E i → ¬E k) → E i → J k → ¬E k from
        fun u v _ => u v))) (d i k a ⟨c.1,t⟩ c.2)
    · exact mpG (carry (nec% (show ¬J k → E i → J k → ¬E k from
        fun n _ z => False.elim (n z)))) ((j k c.1).2 t)
  have l : (∀ k, S k ∧ R k i → E i → J k → ¬E k) → E i → lead S R J E i :=
    fun f m => ⟨m,fun k r => f k r m⟩
  exact mpG (carry (nec% l)) (y b)
theorem selected (s : steady g S) (w : before g S R) (h : linear g S R)
    (j : exactOn g S J) (d : apart g S R J E)
    (p : ∀ i, sub S J i → poss g (E i)) (t : represented g S)
    (k : TCFor (same g (sub S J) (lead S R J E))) : reps (sub S J) :=
  RankCodes.choose g _ _ (first g S R J E h) (steadySub g S J s j)
    (fun i a => liftPoss (retained g S R J E w j d i a) (p i a))
    (inherited g S J t) k
variable (D : Pred β) (F : β → Pred α)
def relabel (X : Pred α) (i : β) := ∃ j, S j ∧ F i j ∧ X j
def image (Y : Pred β) (j : α) := ∃ i, D i ∧ F i j ∧ Y i
def pairsUp := (∀ i, D i → ∃ j, S j ∧ F i j) ∧
    (∀ j, S j → ∃ i, D i ∧ F i j) ∧
    (∀ i j k, D i → S j → S k → F i j → F i k → j = k) ∧
    (∀ i l j, D i → D l → S j → F i j → F l j → i = l)
theorem test (a : pairsUp S D F) (X : Pred α) (i : β) (j : α) (b : D i) (c : S j)
    (h : F i j) : relabel S F X i ↔ X j := by
  refine ⟨?_,fun v => ⟨j,c,h,v⟩⟩
  rintro ⟨k,s,f,t⟩
  exact a.2.2.1 _ _ _ b s c f h ▸ t
theorem turn (a : pairsUp S D F) (Y : Pred β) (i : β) (j : α) (b : D i) (c : S j)
    (h : F i j) : image D F Y j ↔ Y i := by
  refine ⟨?_,fun v => ⟨i,b,h,v⟩⟩
  rintro ⟨k,s,f,t⟩
  exact a.2.2.2 _ _ _ s b c f h ▸ t
theorem rename (a : pairsUp S D F) (r : reps S) : reps D := by
  obtain ⟨B,b,u⟩ := r
  refine ⟨fun Y => ∃ X, B X ∧ Y = relabel S F X,?_,?_⟩
  · intro Y
    obtain ⟨X,v,e⟩ := b (image D F Y)
    refine ⟨relabel S F X,⟨X,v,rfl⟩,?_⟩
    intro i c
    obtain ⟨j,d,h⟩ := a.1 i c
    exact ((turn S D F a Y i j c d h).symm.trans (e j d)).trans
      (test S D F a X i j c d h).symm
  · rintro _ _ ⟨X,z,rfl⟩ ⟨Y,t,rfl⟩ e
    have l : X = Y := by
      apply u X Y z t
      intro j c
      obtain ⟨i,d,h⟩ := a.2.1 j c
      exact ((test S D F a X i j d c h).symm.trans (e i d)).trans
        (test S D F a Y i j d c h)
    rw [l]
#classicism_check steadySub inherited first retained selected test turn rename
#classicism_types steadySub inherited first retained selected test turn rename
end Classicism.FirstEvent
