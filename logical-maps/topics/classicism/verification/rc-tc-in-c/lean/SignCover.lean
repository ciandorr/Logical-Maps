import PresentLift
import DecideFields
namespace Classicism.SignCover
open Heights Uniform RegularNames FinHist DenseCut
set_option linter.unusedSectionVars false
variable {α : Type} [Ty α] (g r c : Prop) (D P : Pred α)
def fixes (b : Prop) := later g (c → b) ∨ later g (c → ¬b)
def fixedAt (i : α) := fixes g c (P i)
def pattern (X : Pred α) := r ∧ ∀ i, D i → (P i ↔ rd g X i)
def misses := later g (∀ X, ¬core g (pattern g r D P X))
def readback (i : α) := c ∧ P i
theorem holds (b : Prop) (k : fixes g c b) : later g (fixes g c b) := by
  rcases k with k|k
  · exact mpG (carry (nec% (show later g (c → b) → fixes g c b from Or.inl))) (again k)
  · exact mpG (carry (nec% (show later g (c → ¬b) → fixes g c b from Or.inr))) (again k)
theorem exactBit (b : Prop) (u : g) (e : c) (d : core g c) (k : fixes g c b) :
    b ↔ g ∧ core g (c ∧ b) := by
  rcases k with k|k
  · have h : later g (c → c ∧ b) :=
      mpG (carry (nec% (show (c → b) → c → c ∧ b from fun j a => ⟨a,j a⟩))) k
    exact ⟨fun _ => ⟨u,liftCore g _ _ h d⟩,fun _ => now u k e⟩
  · have l : later g (¬(c ∧ b)) :=
      mpG (carry (nec% (show (c → ¬b) → ¬(c ∧ b) from fun j a => j a.1 a.2))) k
    exact ⟨fun t => False.elim (now u k e t),fun t => False.elim (now u t.2 l)⟩
theorem matchHere (u : g) (s : c → r) (d : core g c) (k : each D (fixedAt g c P)) :
    c → pattern g r D P (readback c P) :=
  fun e => ⟨s e,fun i a => exactBit g c _ u e d (k i a)⟩
theorem matchOften (s : later g (c → r)) (d : core g c)
    (k : later g (each D (fixedAt g c P))) :
    core g (pattern g r D P (readback c P)) :=
  liftCore g _ _ (mpG (mpG (mpG (mpG (carry (nec% (matchHere g r c D P)))
    (trueThere g)) s) (again d)) k) d
theorem reject (u : g) (s : later g (c → r)) (d : core g c)
    (k : later g (each D (fixedAt g c P))) (a : misses g r D P) : False :=
  now u a _ (matchOften g r c D P s d k)
theorem joint (k : dwi g D) (h : pack g D) (u : g)
    (e : each D (fixedAt g c P)) : firm g (each D (fixedAt g c P)) :=
  get g D u h _ (k (fun i => later g (fixedAt g c P i))
    (fun i b => again (holds g c _ (e i b))))

theorem noDense (s : later g (c → r)) (a : misses g r D P)
    (k : firm g (each D (fixedAt g c P))) : later g (¬core g c) := by
  have t : g → later g (c → r) → misses g r D P →
      firm g (each D (fixedAt g c P)) → ¬core g c := by
    intro u b w e d
    have f : g → later g (c → r) → core g c → misses g r D P →
        ¬later g (each D (fixedAt g c P)) := fun v l j m q => reject g r c D P v l j q m
    exact now u e (mpG (mpG (mpG (mpG (carry (nec% f)) (trueThere g)) (again b))
      (again d)) (again w))
  exact mpG (mpG (mpG (mpG (carry (nec% t)) (trueThere g)) (again s)) (again a)) (again k)
theorem fades (s : later g (c → r)) (a : misses g r D P)
    (k : firm g (each D (fixedAt g c P))) : firm g (¬c) :=
  mpG (carry (nec% (show ¬core g c → poss g (later g (¬c)) from fun h j => h j)))
    (noDense g r c D P s a k)
theorem allBounds (u : g) (s : later g (c → r)) (a : misses g r D P)
    (k : dwi g D) (h : pack g D) (e : each D (fixedAt g c P)) : firm g (¬c) :=
  fades g r c D P s a (joint g c D P k h u e)
theorem wiBounds (s : later g (c → r)) (a : misses g r D P)
    (k : wi g D) (e : each D (fixedAt g c P)) : firm g (¬c) :=
  fades g r c D P s a (certain (k _ (fun i b => holds g c _ (e i b))))

#classicism_check holds exactBit matchHere matchOften reject joint noDense fades allBounds wiBounds
#classicism_types holds exactBit matchHere matchOften reject joint noDense fades allBounds wiBounds
end Classicism.SignCover
