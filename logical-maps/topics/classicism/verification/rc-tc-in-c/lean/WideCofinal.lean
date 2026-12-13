import CriticalCut
namespace Classicism.WideCofinal
open Heights Uniform FutureRec FinHist CriticalCut
set_option linter.unusedSectionVars false
variable {α β : Type} [Ty α] [Ty β] (g P : Prop) (B : Pred α) (H : Pred β)
variable (R : α → Pred α) (F : β → Pred α)
def covers := ∀ a, B a → ∃ j, H j ∧ ∃ i, B i ∧ F j i ∧ R a i
def hits (j : β) (i : α) := poss g (P ∧ F j i)
def reflects := ∀ a, B a → ∀ i, B i → poss g (R a i) → R a i
theorem liftHits (d : steady g B) (s : reflects g B R) (k : wi g B)
    (t : wi g H) (v : poss g P) (w : later g (P → covers B H R F)) :
    covers B H R (hits g P F) := by
  intro a h
  have f : (P → covers B H R F) → B a → P →
      ∃ j, H j ∧ ∃ i, B i ∧ (P ∧ F j i) ∧ R a i := by
    intro c m p
    obtain ⟨j,e,i,l,b,y⟩ := c p a m
    exact ⟨j,e,i,l,⟨p,b⟩,y⟩
  obtain ⟨j,e,z⟩ := occurs g H (fun j => ∃ i, B i ∧ (P ∧ F j i) ∧ R a i) t
    (liftPoss (mpG (mpG (carry (nec% f)) w) (d a h)) v)
  obtain ⟨i,l,m⟩ := occurs g B (fun i => (P ∧ F j i) ∧ R a i) k z
  exact ⟨j,e,i,l,liftPoss (carry (nec% (show (P ∧ F j i) ∧ R a i → P ∧ F j i
    from And.left))) m,s a h i l (liftPoss (carry (nec% (show (P ∧ F j i) ∧ R a i →
      R a i from And.right))) m)⟩
def big (A : Pred α) := ∀ a, B a → ∃ i, (B i ∧ A i) ∧ R a i
def regular := ∀ T : β → Pred α, covers B H R T → ∃ j, H j ∧ big B R (T j)
def rigid := ∀ i, B i → ∀ u, B u → i ≠ u → later g (i ≠ u)
def single := ∀ j i u, F j i → F j u → i = u
def openCell (a : Prop) := later g (a → later g a)
def splits (A : Pred α) (T : α → Prop) :=
    (∀ i, B i → A i → poss g (T i) ∧ openCell g (T i)) ∧
    ∀ i, B i → ∀ u, B u → i ≠ u → later g (¬(T i ∧ T u))
theorem separated (z : rigid g B) (d : later g (P → single F))
    (j : β) (i : α) (h : B i) (u : α) (e : B u) (b : i ≠ u) :
    later g (¬((P ∧ F j i) ∧ (P ∧ F j u))) := by
  have t : (P → single F) → i ≠ u → ¬((P ∧ F j i) ∧ (P ∧ F j u)) :=
    fun f k a => k (f a.1.1 j i u a.1.2 a.2.2)
  exact mpG (mpG (carry (nec% t)) d) (z i h u e b)
theorem wide (d : steady g B) (s : reflects g B R) (k : wi g B)
    (t : wi g H) (v : poss g P) (w : later g (P → covers B H R F))
    (h : regular B H R) (z : rigid g B) (f : later g (P → single F))
    (o : ∀ j, H j → ∀ i, B i → openCell g (P ∧ F j i)) :
    ∃ j, H j ∧ big B R (hits g P F j) ∧ splits g B (hits g P F j) (fun i => P ∧ F j i) := by
  obtain ⟨j,y,q⟩ := h (hits g P F) (liftHits g P B H R F d s k t v w)
  exact ⟨j,y,q,fun i l m => ⟨m,o j y i l⟩,separated g P B F z f j⟩
#classicism_check liftHits separated wide
#classicism_types liftHits separated wide
end Classicism.WideCofinal
