import ChangeRank
namespace Classicism.RankEvents
open Heights Uniform FinHist EntryGuards PowerProxy CriticalCut
set_option linter.unusedSectionVars false
variable {α β : Type} [Ty α] [Ty β]
variable (g : Prop) (S : Pred α) (R : α → Pred α) (E : α → Pred β)
def hits := later g (∀ i, S i → ∃ x, E i x)
def downward := later g (∀ i j, S i → S j → R i j → ∀ x, E j x → poss g (E i x))
def exclusive := later g (∀ i j, S i → S j → ∀ x, E i x → E j x → i = j)
def noRise := ∀ i, S i → ∀ x, E i x → later g (∀ j, S j → R i j → ¬E j x)
def initial := ∀ i, S i → wi g (fun j => S j ∧ ¬ R i j)
def allPossible (x : β) := ∀ i, S i → poss g (E i x)
def zone (x : β) := g ∧ ∃ i, S i ∧ E i x

theorem bound (s : steady g S) (d : downward g S R E) (x : β)
    (i : α) (a : S i) (m : ¬poss g (E i x)) :
    later g (∀ j, S j → R i j → ¬E j x) := by
  have f : (∀ i j, S i → S j → R i j → ∀ x, E j x → poss g (E i x)) →
      S i → later g (¬E i x) → ∀ j, S j → R i j → ¬E j x :=
    fun t b l j u r h => t i j b u r x h l
  exact mpG (mpG (mpG (carry (nec% f)) d) (s i a)) (again (byPoss m))
theorem bounded (b : BF β g) (h : hits g S E) (w : initial g S R)
    (f : ∀ x, ∃ i, S i ∧ later g (∀ j, S j → R i j → ¬E j x)) : wi g S := by
  intro P t
  have a : later g (∀ x, ∀ j, S j → E j x → P j) := by
    apply b
    intro y
    obtain ⟨k,v,d⟩ := f y
    have r := w k v P (fun j u => t j u.1)
    have l : (∀ j, S j → R k j → ¬E j y) → (∀ j, S j ∧ ¬ R k j → P j) →
        ∀ j, S j → E j y → P j :=
      fun e z j o p => z j ⟨o,fun c => e j o c p⟩
    exact mpG (mpG (carry (nec% l)) d) r
  have l : (∀ i, S i → ∃ x, E i x) → (∀ x, ∀ j, S j → E j x → P j) →
      ∀ i, S i → P i := by
    intro m q i z
    obtain ⟨x,p⟩ := m i z
    exact q x i z p
  exact mpG (mpG (carry (nec% l)) h) a
theorem single (b : BF β g) (h : hits g S E) (w : initial g S R)
    (s : steady g S) (d : downward g S R E) (n : ¬wi g S) : ∃ x, allPossible g S E x := by
  em_cases m : ∃ x, allPossible g S E x
  · exact m
  · apply False.elim
    apply n
    apply bounded g S R E b h w
    intro x
    em_cases c : ∃ i, S i ∧ ¬poss g (E i x)
    · obtain ⟨i,a,k⟩ := c
      exact ⟨i,a,bound g S R E s d x i a k⟩
    · apply False.elim
      apply m
      refine ⟨x,?_⟩
      intro i a
      em_cases t : poss g (E i x)
      · exact t
      · exact False.elim (c ⟨i,a,t⟩)

theorem falseHere (p : ∀ i, S i → ∃ j, S j ∧ R i j)
    (r : ∀ i j, S i → S j → R i j → later g (R i j)) (s : steady g S)
    (l : noRise g S R E) (x : β) (m : allPossible g S E x) : ¬zone g S E x := by
  rintro ⟨_,i,a,h⟩
  obtain ⟨j,c,v⟩ := p i a
  have f : (∀ j, S j → R i j → ¬E j x) → S j → R i j → ¬E j x :=
    fun z => z j
  exact m j c (mpG (mpG (mpG (carry (nec% f)) (l i a x h)) (s j c)) (r i j a c v))
#classicism_check bound bounded single falseHere
#classicism_types bound bounded single falseHere
end Classicism.RankEvents
