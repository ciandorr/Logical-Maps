import UniformEnd
namespace Classicism.CutBound
open Heights FutureRec FinHist Forest BranchEnd Uniform UniformForest Compression
set_option linter.unusedSectionVars false
variable {ι σ τ : Type} [Ty ι] [Ty σ] [Ty τ] (g : Prop) (D : Pred ι)
variable (B : Pred τ) (F : ι → τ)
def onto := ∀ y, B y ↔ ∃ i, D i ∧ F i = y
theorem covered (P : Pred τ) (h : onto D B F) (u : each D (fun i => P (F i))) :
    each B P := by
  intro y t
  obtain ⟨i,d,rfl⟩ := (h y).mp t
  exact u i d
theorem rowAt (P : Pred τ) (h : onto D B F) (t : ∀ y, B y → firm g (P y)) :
    ∀ i, D i → firm g (P (F i)) :=
  fun i d => t _ ((h _).mpr ⟨i,d,rfl⟩)
theorem testImage (h : later g (onto D B F)) (w : test g D) : test g B := by
  intro P t
  have e := w (fun i => P (F i))
    (mpG (mpG (carry (nec% (rowAt g D B F P))) h) t)
  exact liftFirm (mpG (carry (nec% (covered D B F P))) h) e
theorem packImage (h : later g (onto D B F)) (w : pack g D) : pack g B :=
  mpG (mpG (carry (nec% (testImage g D B F))) (again h)) w
variable (r : ι → Pred ι)
def orderData := □ (field g r D) ∧ legal g r
theorem getAcc (w : legal g r) : ∀ a, accessible r a :=
  fun a => accProgress r a (modal_K _ _ (nec% (show laws g r →
    ∀ b, r b a → accessible r b from fun k b t => k.2.2.2 b a t)) w)
theorem getInduction (w : legal g r) : inductionOn r :=
  fun P p a => accAt r P p a (getAcc g r w a)
variable (K : Pred σ → Pred σ) (E : σ → Pred σ)
def coded := target r D (lab r D K E)
def top := rank g (coded D r K E) full
def lift (i : ι) := rank g (coded D r K E) (mask D (lab r D K E) i)
theorem labels (a0 : ∃ x : σ, x = x) (v : BranchEnd.active g K E) (w : orderData g D r) :
    □ (faithful D (lab r D K E)) := by
  obtain ⟨x,_⟩ := a0
  have h := modal_K _ _ (nec% (getInduction g r)) (modal_four _ w.2)
  exact modal_K _ _ (modal_K _ _ (modal_K _ _ (modal_K _ _
    (nec% (okLab g r D K E)) (nec% (show ∃ y : σ, y = y from ⟨x,rfl⟩)))
    (modal_four _ h)) w.1) (bare v)
theorem admissible (l : □ (faithful D (lab r D K E))) (w : orderData g D r) :
    legal g (coded D r K E) :=
  modal_K _ _ (modal_K _ _ (modal_K _ _ (modal_K _ _
    (nec% (lawsTarget g r D (lab r D K E))) (modal_four _ l))
    (modal_K _ _ (nec% (getAcc g r)) (modal_four _ w.2))) w.1) w.2

theorem exact (w : legal g (coded D r K E)) :
    onto D (CurrentHeight.segment g (top g D r K E)) (lift g D r K E) := by
  intro y
  constructor
  · intro t
    obtain ⟨z,b,rfl⟩ := liftRank g _ _ _ t
    obtain ⟨i,d,rfl⟩ := (preTop r D (lab r D K E) z).mp b
    exact ⟨i,d,rfl⟩
  · rintro ⟨i,d,rfl⟩
    exact rankLt g _ _ _ w (toTop r D (lab r D K E) i d)
theorem increases (w : legal g (coded D r K E)) (i j : ι)
    (d : D i) (e : D j) (t : r i j) : prior g (lift g D r K E i) (lift g D r K E j) :=
  rankLt g _ _ _ w (toEdge r D (lab r D K E) i j d e t)
theorem injects (w : legal g (coded D r K E)) (m : Chain r D) (i j : ι)
    (d : D i) (e : D j) (b : lift g D r K E i = lift g D r K E j) : i = j := by
  em_cases k : i = j
  · exact k
  · apply False.elim
    rcases m _ _ d e k with t|t
    · have q := increases g D r K E w i j d e t
      rw [b] at q
      exact strict _ _ q
    · have q := increases g D r K E w j i e d t
      rw [b] at q
      exact strict _ _ q
theorem bound (u : g) (a0 : ∃ x : σ, x = x) (v : BranchEnd.active g K E)
    (w : orderData g D r) (k : pack g D) : UniformForest.sound g (top g D r K E) := by
  have l := admissible g D r K E (labels g D r K E a0 v w) w
  exact ⟨u,isRank g _ _,packImage g D _ (lift g D r K E)
    (carry (modal_K _ _ (nec% (exact g D r K E)) (modal_four _ l))) k⟩
#classicism_check covered rowAt testImage packImage getAcc getInduction labels admissible exact increases injects bound
#classicism_types covered rowAt testImage packImage getAcc getInduction labels admissible exact increases injects bound
end Classicism.CutBound
