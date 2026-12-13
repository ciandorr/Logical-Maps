import CriticalCut
namespace Classicism.SettledParts
open Heights Uniform CriticalCut FinHist
set_option linter.unusedSectionVars false
variable {α : Type} [Ty α] (g : Prop) (D X Y : Pred α)
def supported := □ (∀ x, X x → g ∧ D x)
def part := supported g D X ∧ exactOn g D X
def injective := ∀ X Y, part g D X → part g D Y → (∀ x, D x → (X x ↔ Y x)) → X = Y
def mask (z : α) := (g ∧ D z) ∧ X z
def allD (z : α) := g ∧ D z
theorem position (k : later g (∀ z, D z → (X z ↔ Y z)))
    (s : supported g D X) (t : supported g D Y) : X = Y := by
  have h : (g → ∀ z, D z → (X z ↔ Y z)) → (∀ z, X z → g ∧ D z) →
      (∀ z, Y z → g ∧ D z) → ∀ z, X z ↔ Y z :=
    fun e a b z => ⟨fun m => (e (a z m).1 _ (a z m).2).mp m,
      fun m => (e (b z m).1 _ (b z m).2).mpr m⟩
  apply intensionality
  exact modal_K _ _ (modal_K _ _ (modal_K _ _ (nec% h) k) s) t
theorem one (p q : Prop) (i : constant g p) (j : constant g q) (e : p ↔ q) :
    later g (p ↔ q) := by
  em_cases h : p
  · exact mpG (mpG (carry (nec% (show p → q → (p ↔ q) from fun x y => ⟨fun _ => y, fun _ => x⟩)))
      (i.1 h)) (j.1 (e.mp h))
  · have r : ¬p → ¬q → (p ↔ q) :=
      fun x y => ⟨fun d => False.elim (x d),fun d => False.elim (y d)⟩
    exact mpG (mpG (carry (nec% r)) (i.2 h)) (j.2 (fun l => h (e.mpr l)))
theorem ext (w : wi g D) : injective g D := by
  intro A B t k h
  exact position g D A B
    (w (fun i => A i ↔ B i) (fun i a => one g _ _ (t.2 i a) (k.2 i a) (h i a))) t.1 k.1
theorem yes (p : Prop) (h : later g p) (e : p) : constant g p :=
  ⟨fun _ => h,fun t => False.elim (t e)⟩
theorem top (u : g) (s : steady g D) : part g D (allD g D) :=
  ⟨nec% (show ∀ z, allD g D z → g ∧ D z from fun _ => id),
    fun i h => yes g _ (both (trueThere g) (s i h)) ⟨u,h⟩⟩
theorem present (u : g) (s : steady g D) (h : ∀ z, D z → later g (X z)) :
    part g D (mask g D X) :=
  ⟨nec% (show ∀ z, mask g D X z → g ∧ D z from fun _ => And.left),
    fun i a => yes g _ (both (both (trueThere g) (s i a)) (h i a)) ⟨⟨u,a⟩,now u (h i a)⟩⟩
theorem full (u : g) (s : steady g D) (i : injective g D) : wi g D := by
  intro P h
  have e := i (allD g D) (mask g D P) (top g D u s) (present g D P u s h)
    (fun z a => ⟨fun b => ⟨b,now u (h z a)⟩,And.left⟩)
  have k : allD g D = mask g D P → g → ∀ z, D z → P z := by
    intro l t z a
    have b : allD g D z := ⟨t,a⟩
    rw [l] at b
    exact b.2
  exact modal_K _ _ (nec% k) (necessity_of_identity _ _ e)
theorem criterion (u : g) (s : steady g D) : wi g D ↔ injective g D :=
  ⟨ext g D,full g D u s⟩
theorem constNext (p : Prop) (h : constant g p) : later g (constant g p) := by
  em_cases e : p
  · exact mpG (mpG (carry (nec% (yes g p))) (again (h.1 e))) (h.1 e)
  · have k : later g (¬p) → ¬p → constant g p :=
      fun l n => ⟨fun f => False.elim (n f),fun _ => l⟩
    exact mpG (mpG (carry (nec% k)) (again (h.2 e))) (h.2 e)
theorem persist (w : wi g D) (h : part g D X) : later g (part g D X) :=
  both (carry (modal_four _ h.1)) (w (fun a => constant g (X a))
    (fun i m => constNext g _ (h.2 i m)))
theorem separated (w : wi g D) (h : part g D X) (k : part g D Y)
    (e : X ≠ Y) : later g (X ≠ Y) := by
  em_cases t : later g (X ≠ Y)
  · exact t
  · have a : ∀ i, D i → (X i ↔ Y i) := by
      intro i m
      constructor
      · intro b
        em_cases f : Y i
        · exact f
        · have d : X i → ¬Y i → X ≠ Y := fun j n v => n (v ▸ j)
          exact False.elim (t (mpG (mpG (carry (nec% d)) ((h.2 i m).1 b)) ((k.2 i m).2 f)))
      · intro b
        em_cases f : X i
        · exact f
        · have d : Y i → ¬X i → X ≠ Y := fun j n v => n (v.symm ▸ j)
          exact False.elim (t (mpG (mpG (carry (nec% d)) ((k.2 i m).1 b)) ((h.2 i m).2 f)))
    exact False.elim (e (ext g D w X Y h k a))
#classicism_check position one ext yes top present full criterion constNext persist separated
#classicism_types position one ext yes top present full criterion constNext persist separated
end Classicism.SettledParts
