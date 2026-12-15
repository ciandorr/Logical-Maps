import UniformEnd
namespace Classicism.Collision
open FinHist Heights PersistentChain AtomicJoin AmbientGap
set_option linter.unusedSectionVars false
variable {ι σ : Type} [Ty ι] [Ty σ]
variable (g : Prop) (A D : Pred ι) (F : ι → Pred σ) (Y : Pred σ)
def rows := fun B => ∃ i, A i ∧ B = F i
def live := ∀ i, A i → later g (∃ x, F i x)
def collision := ∃ i j x, D i ∧ D j ∧ Y x ∧ F i x ∧ F j x ∧ i ≠ j
def inverse (i : ι) := g ∧ D i ∧ ∃ x, Y x ∧ F i x
def may (P : Pred ι) (x : σ) := g → ∃ i, D i ∧ F i x ∧ P i
theorem inside (l : live g A F) (w : ambient (rows A F) Y) (u : upperAt g A D) :
    upperAt g A (inverse g D F Y) := by
  intro i a
  have k : le (F i) Y := w.1 _ ⟨i,a,rfl⟩
  exact both (trueThere g) (both (u i a) (mpG (mpG (carry (nec% (show sub (F i) Y →
    (∃ x, F i x) → ∃ x, Y x ∧ F i x from
      fun e h => h.elim fun x m => ⟨x,e x m,m⟩))) (carry k)) (l i a)))
theorem read (w : ambient (rows A F) Y) (u : upperAt g A D)
    (P : Pred ι) (k : upperAt g A P) : le Y (may g D F P) := by
  apply w.2
  rintro _ ⟨i,a,rfl⟩
  exact modal_K _ _ (modal_K _ _ (nec% (show (g → D i) → (g → P i) →
    sub (F i) (may g D F P) from fun l h x m t => ⟨i,l t,m,h t⟩)) (u i a)) (k i a)
theorem separates (P : Pred ι) (n : g → ¬collision D F Y) (m : sub Y (may g D F P)) :
    sub (inverse g D F Y) P := by
  rintro i ⟨t,d,x,y,h⟩
  obtain ⟨j,e,b,k⟩ := m x y t
  em_cases v : i = j
  · exact v.symm ▸ k
  · exact False.elim (n t ⟨i,j,x,d,e,y,h,b,v⟩)
theorem pull (l : live g A F) (w : ambient (rows A F) Y) (u : upperAt g A D)
    (n : later g (¬collision D F Y)) : hull g A (inverse g D F Y) :=
  ⟨inside g A D F Y l w u,fun P k => modal_K _ _ (modal_K _ _
    (nec% (separates g D F Y P)) n) (read g A D F Y w u P k)⟩
theorem forced (h : ¬JoinDomain.existsAt A g)
    (l : live g A F) (w : ambient (rows A F) Y) (u : upperAt g A D) :
    Uniform.poss g (collision D F Y) :=
  fun n => h ⟨_,pull g A D F Y l w u n⟩

#classicism_check inside read separates pull forced
#classicism_types inside read separates pull forced
end Classicism.Collision
