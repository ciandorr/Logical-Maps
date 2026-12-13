import RegularSup
import DenseSubset
import PresentLift
namespace Classicism.DenseRestriction
open Heights Uniform RegularNames FinHist DenseCut DenseFilter GuardCompare
set_option linter.unusedSectionVars false
variable {α β : Type} [Ty α] [Ty β] (g c : Prop) (D : Pred α)
theorem forwardD (d : dense g c) (h : dwi g D) : dwi c D := by
  intro Q a
  have s := h (fun i => later c (Q i)) (fun i q => carry (bare (a i q)))
  have j : c → dense g c → (∀ i, D i → core g (later c (Q i))) →
      ∀ i, D i → core c (Q i) := by
    intro u b r i e
    have k : firm g (c → Q i) := liftCore g _ _
      (carry (nec% (show later c (Q i) → later g (c → Q i) from carry))) (r i e)
    have f := forward g c _ b k
    exact liftCore c _ _ (mpG (carry (nec% (show c → later c (c → Q i) → Q i from
      fun w v => now w v w))) (trueThere c)) f
  exact mpG (mpG (mpG (carry (nec% j)) (trueThere c)) (carry (kept _ _ d))) (narrow d.1 s)
theorem returnD (d : dense g c) (w : later g (steady g D)) (h : dwi c D) : dwi g D := by
  intro Q a
  have z := h Q (fun i e => narrow d.1 (a i e))
  have t : dense g c → steady g D → later c (∀ i, D i → core c (Q i)) →
      ∀ i, D i → core g (Q i) := by
    intro b v l i e
    have m : later g (c → poss g (Q i)) :=
      mpG (mpG (mpG (carry (nec% (show later c g → D i →
        (c → ∀ i, D i → core c (Q i)) → c → poss g (Q i) from
          fun s y k u => higher g c _ s (now u (k u i y))))) (carry (bare b.1)))
        (v i e)) (carry l)
    exact mpG (mpG (carry (nec% (show later g (c → poss g (Q i)) → poss g c →
      poss g (Q i) from fun f r => flatten (liftPoss f r)))) (again m)) b.2
  exact mpG (mpG (mpG (carry (nec% t)) (carry (kept _ _ d))) w) (carry (bare z))
theorem same (d : dense g c) (w : later g (steady g D)) : dwi c D ↔ dwi g D :=
  ⟨returnD g c D d w,forwardD g c D d⟩

variable (S : Pred β) (f : α → β)
def onto := ∀ y, S y → ∃ i, D i ∧ f i = y
def lands := ∀ i, D i → S (f i)
theorem transfer (l : lands D S f) (t : later g (onto D S f)) (w : dwi g D) : dwi g S := by
  intro P m
  have h := w (fun i => P (f i)) (fun i a => m _ (l _ a))
  have z : onto D S f → (∀ i, D i → core g (P (f i))) → ∀ y, S y → core g (P y) := by
    intro k b y e
    obtain ⟨i,v,rfl⟩ := k y e
    exact b i v
  exact mpG (mpG (carry (nec% z)) t) h
def rangeAt (x : β) := ∃ i, D i ∧ f i = x
theorem imageD (w : dwi g D) : dwi g (rangeAt D f) :=
  transfer g D (rangeAt D f) f (fun i h => ⟨i,h,rfl⟩)
    (carry (nec% (show onto D (rangeAt D f) f from fun _ t => t))) w
theorem hereCode (X Y : Pred α) (d : CriticalCut.directed g)
    (b : Decode.regular g X) (e : Decode.regular g Y)
    (u : poss g (X = Y)) : X = Y :=
  Decode.fixed g X Y b e (d _ (liftPoss (carry (nec% (show X = Y → later g (X = Y)
    from fun l => carry (necessity_of_identity _ _ l)))) u))
theorem exactHere (T : Pred (Pred α)) (h : dwi g T) (d : CriticalCut.directed g)
    (r : ∀ X, T X → Decode.regular g X) (X : Pred α) (e : Decode.regular g X)
    (b : poss g (T X)) : T X := by
  obtain ⟨Y,u,m⟩ := PresentLift.needed g T h X b
  exact (hereCode g X Y d e (r Y u) m).symm ▸ u

#classicism_check forwardD returnD same transfer imageD hereCode exactHere
#classicism_types forwardD returnD same transfer imageD hereCode exactHere
end Classicism.DenseRestriction
