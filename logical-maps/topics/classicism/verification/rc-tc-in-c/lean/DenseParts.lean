import SettledParts
import DenseCut
namespace Classicism.DenseParts
open Heights Uniform RegularNames FinHist SettledParts DenseCut
set_option linter.unusedSectionVars false
variable {α : Type} [Ty α] (g : Prop) (D X Y : Pred α)
def distinct := ∀ A B, part g D A → part g D B → (∀ i, D i → (A i ↔ B i)) →
  rd g A = rd g B
def follows (i : α) := X i → Y i
theorem persists (d : supported g D X) : □ (supported g D X) := modal_four _ d
theorem transfer (w : dwi g D) (h : ∀ i, D i → later g (X i → Y i)) :
    pointwise g D (follows X Y) :=
  w (fun i => later g (X i → Y i)) (fun i t => again (h i t))
theorem closed (u : g) (x y : Prop) (t : firm g (x → y)) : ¬bad g x y := by
  rintro ⟨b,d⟩
  have v : (x → y) → ¬y → ¬x := fun j k l => k (j l)
  have a : g → core g x → later g (¬y) → ¬later g (x → y) :=
    fun r h p f => now r h (mpG (mpG (carry (nec% v)) f) p)
  exact now u t (mpG (mpG (mpG (carry (nec% a)) (trueThere g)) (corePersist g x b)) (again d))
theorem exclude (u : g) (s : supported g D X)
    (k : pointwise g D (follows X Y)) : ¬RegularNames.witness g X Y := by
  rintro ⟨i,h⟩
  have r : g → supported g D X → pointwise g D (follows X Y) →
      bad g (X i) (Y i) → ¬X i :=
    fun v a z b e => closed g v _ _ (now v z i (box_elim a i e).2) b
  exact now u h.1 (mpG (mpG (mpG (mpG (carry (nec% r)) (trueThere g))
    (carry (persists g D X s))) (again k)) (badPersists g _ _ h))
theorem safe (w : dwi g D) (s : supported g D X)
    (h : ∀ i, D i → later g (X i → Y i)) : later g (¬RegularNames.witness g X Y) :=
  mpG (mpG (mpG (carry (nec% (exclude g D X Y))) (trueThere g))
    (carry (persists g D X s))) (again (transfer g D X Y w h))
theorem extensional (w : dwi g D) : distinct g D := by
  intro A B h k e
  have d : ∀ i, D i → later g (A i ↔ B i) :=
    fun i m => one g _ _ (h.2 i m) (k.2 i m) (e i m)
  exact RegularNames.equality g A B
    (safe g D A B w h.1 (fun i m =>
      mpG (carry (nec% (show (A i ↔ B i) → A i → B i from Iff.mp))) (d i m)))
    (safe g D B A w k.1 (fun i m =>
      mpG (carry (nec% (show (A i ↔ B i) → B i → A i from Iff.mpr))) (d i m)))
theorem hit (u : g) (s : steady g D) (e : rd g (allD g D) = rd g (mask g D X)) :
    ∀ i, D i → core g (X i) := by
  intro i d
  have b : rd g (allD g D) i := ⟨u,intoCore g _ (both (trueThere g) (s i d))⟩
  rw [e] at b
  exact liftCore g _ _ (carry (nec% (show mask g D X i → X i from And.right))) b.2
theorem recoverFull (u : g) (s : later g (steady g D)) (e : distinct g D) : dwi g D := by
  intro P h
  have k := e _ _ (top g D u (now u s)) (present g D P u (now u s) h)
    (fun i d => ⟨fun a => ⟨a,now u (h i d)⟩,And.left⟩)
  exact mpG (mpG (mpG (carry (nec% (hit g D P))) (trueThere g)) s)
    (carry (necessity_of_identity _ _ k))
theorem criterion (u : g) (s : later g (steady g D)) :
    dwi g D ↔ distinct g D := ⟨extensional g D,recoverFull g D u s⟩
#classicism_check persists transfer closed exclude safe extensional hit recoverFull criterion
#classicism_types persists transfer closed exclude safe extensional hit recoverFull criterion
end Classicism.DenseParts
