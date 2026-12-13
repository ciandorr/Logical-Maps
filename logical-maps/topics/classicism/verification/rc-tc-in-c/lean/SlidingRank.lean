import NarrowOverlap
namespace Classicism.SlidingRank
open Forest Heights Uniform FutureRec GuardCompare CurrentHeight MaskTest
open Overlap DenseFilter SharedCut BothTests
set_option linter.unusedSectionVars false
variable {α : Type} [Ty α] (g c : Prop) (A X : D (Tree α))
def atRank (x : Tree α) := permanent g x ∧ ∀ z, A z ↔ prior g z x
def valid := steady c A ∧ (∃ x, X x) ∧ ∀ x, X x → atRank g A x
def free := later c (∀ x, firm c (¬X x))
def sliding := later c (valid g c A X) ∧ free c X
variable (x y : Tree α)
theorem less (k : atRank g A y) (h : permanent g x) (t : each (segment g x) A)
    (n : x ≠ y) : A x := by
  apply (k.2 _).mpr
  exact ((stablePart g).1.2.2 _ _ h k.1 n).elim id
    (fun a => False.elim (strict g _ ((k.2 _).mp (t _ a))))

theorem lift (s : later c g) (h : valid g c A X) (k : atRank g A x) :
    later c (each (segment g x) A) :=
  relWI s _ ((stablePart g).2 _ k.1) A (fun z d => h.1 z ((k.2 z).mpr d))
theorem nowHigher (h : valid g c A X) (k : permanent g x)
    (t : each (segment g x) A) (n : ¬X x) : A x := by
  obtain ⟨y,b⟩ := h.2.1
  exact less g A x y (h.2.2 _ b) k t (fun e => n (e.symm ▸ b))
theorem passed (s : later c g) (u : c) (w : sliding g c A X) (b : X x) :
    firm c (A x) := by
  have h := now u w.1
  have k := h.2.2 _ b
  exact liftFirm (mpG (mpG (mpG (carry (nec% (nowHigher g c A X x))) w.1)
    (narrow s ((stablePart g).1.1 _ k.1).2.2)) (lift g c A X x s h k)) (now u w.2 x)
theorem fails (s : later c g) (u : c) (w : sliding g c A X) : ¬wi c A := by
  intro d
  have h := now u w.1
  obtain ⟨z,b⟩ := h.2.1
  have e := (h.2.2 z b).2
  have j := d (segment g z) (fun i t => narrow s (stay g z _ ((e _).mp t)))
  exact realize u (passed g c A X z s u w b) (mpG (carry (nec% (show
    (∀ i, A i → segment g z i) → ¬A z from fun a m => strict g _ (a _ m)))) j)
theorem forever (s : later c g) (w : sliding g c A X) : later c (¬wi c A) :=
  mpG (mpG (mpG (carry (nec% (fails g c A X))) (again s)) (trueThere c))
    (both (again w.1) (again w.2))
theorem descend (p : Prop) (d : dense c p) (w : sliding g c A X) : sliding g p A X := by
  have l : later p c → valid g c A X → valid g p A X :=
    fun e t => ⟨relSteady e _ t.1,t.2⟩
  have f : dense c p → (∀ x, firm c (¬X x)) → ∀ x, firm p (¬X x) :=
    fun e t i => forward _ _ _ e (t i)
  exact ⟨mpG (mpG (carry (nec% l)) (again d.1)) (narrow d.1 w.1),
    mpG (mpG (carry (nec% f)) (carry (kept _ _ d))) (narrow d.1 w.2)⟩

#classicism_check less lift nowHigher passed fails forever descend
#classicism_types less lift nowHigher passed fails forever descend
end Classicism.SlidingRank
