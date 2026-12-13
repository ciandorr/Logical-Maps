import Collision
namespace Classicism.SameChoice
open FinHist Heights PersistentChain AtomicJoin FutureRec Collision
set_option linter.unusedSectionVars false
variable {ι σ : Type} [Ty ι] [Ty σ]
variable (g : Prop) (A D : Pred ι) (F G : ι → Pred σ)
variable (P : Pred ι) (Y : Pred σ) (R : σ → Pred σ)
def alternate := ∀ i x, F i x → ∃ y, G i y ∧ Q R x y ∧ x ≠ y
def entry (i : ι) (x : σ) := (P i ∧ F i x) ∨ (¬P i ∧ G i x)
def answers (i : ι) := ∀ x, F i x → (P i ↔ Y x)
def reads := ∀ i, A i → later g (answers F P Y i)
def allTests := ∀ P : Pred ι, ∃ Y : Pred σ, reads g A F P Y
def agrees (i : ι) := D i ∧ answers F P Y i
def functional := ∀ i x y, F i x → F i y → x = y
theorem testAt (i : ι) (alt : alternate F G R) (a : PT R Y) (b : sub (entry F G P i) Y) : answers F P Y i := by
  intro x d
  constructor
  · exact fun p => b x (Or.inl ⟨p,d⟩)
  · intro t
    em_cases p : P i
    · exact p
    · obtain ⟨y,e,h,n⟩ := alt i x d
      exact False.elim (n (a x y t (b y (Or.inr ⟨p,e⟩)) h))
theorem test (alt : later g (alternate F G R)) (a : later g (PT R Y))
    (b : ∀ i, A i → le (entry F G P i) Y) : reads g A F P Y :=
  fun i k => mpG (mpG (mpG (carry (nec% (testAt F G P Y R i))) alt) a) (carry (b i k))
theorem refineAt (p : upperAt g A D) (b : reads g A F P Y) :
    upperAt g A (agrees D F P Y) := fun i k => both (p i k) (b i k)
theorem homogeneous (i j : ι) (x : σ) (b : agrees D F P Y i) (c : agrees D F P Y j)
    (h : F i x) (k : F j x) : P i ↔ P j :=
  (b.2 _ h).trans (c.2 _ k).symm

variable (S : Pred ι → Pred ι)
def fiber (x : σ) (i : ι) := D i ∧ F i x
def marked (i : ι) := ∃ x, F i x ∧ S (fiber D F x) i
def reduced := agrees D F (marked D F S) Y
def removed (x : σ) := ∃ y, fiber D F x y ∧ ¬reduced D F Y S y
theorem chosen (f : functional F) (i : ι) (x : σ) (d : F i x) :
    marked D F S i ↔ S (fiber D F x) i := by
  constructor
  · rintro ⟨z,e,l⟩
    exact f i z x e d ▸ l
  · exact fun l => ⟨x,d,l⟩
theorem oneLess (h : Selector S) (f : functional F) (x : σ) (i j : ι)
    (a : reduced D F Y S i) (b : reduced D F Y S j)
    (k : F i x) (l : F j x) (n : i ≠ j) : removed D F Y S x := by
  obtain ⟨z,d,e,u⟩ := h (fiber D F x) ⟨i,a.1,k⟩
  have m : ¬Y x := fun c => n (((u i ((chosen D F S f i x k).mp
    ((a.2 x k).mpr c)))).trans (u j ((chosen D F S f j x l).mp
      ((b.2 x l).mpr c))).symm)
  exact ⟨z,d,fun t => m ((t.2 x d.2).mp ((chosen D F S f z x d.2).mpr e))⟩
theorem thinner (r : allTests g A F) (p : upperAt g A D) :
    ∃ Z, upperAt g A (reduced D F Z S) := by
  obtain ⟨Z,k⟩ := r (marked D F S)
  exact ⟨Z,refineAt g A D F _ Z p k⟩

#classicism_check testAt test refineAt homogeneous chosen oneLess thinner
#classicism_types testAt test refineAt homogeneous chosen oneLess thinner
end Classicism.SameChoice
