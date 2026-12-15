import UniformEnd
namespace Classicism.Decode
open Heights FinHist RegularNames Uniform
set_option linter.unusedSectionVars false
variable {ι : Type} [Ty ι] (g : Prop) (X Y : Pred ι)
def regular := rd g X = X
def code (x : ι) := rd g (fun y => y = x)
def decode (P : Pred (Pred ι)) (z : ι) := g ∧ ∃ V, P V ∧ rd g V z
theorem noBad (u : g) (h : core g (X = Y)) : ¬witness g X Y := by
  rintro ⟨x,k,l⟩
  have d : later g (X = Y → False) :=
    mpG (mpG (mpG (carry (nec% (show g → core g (X x) → later g (¬Y x) →
      X = Y → False from fun u f m e => now u f (e.symm ▸ m)))) (trueThere g))
      (corePersist g _ k)) (again l)
  exact now u h d
theorem same (h : core g (X = Y)) : rd g X = rd g Y := by
  have r : core g (Y = X) :=
    mpG (carry (nec% (show poss g (X = Y) → poss g (Y = X) from
      liftPoss (carry (nec% (show X = Y → Y = X from Eq.symm)))))) h
  exact RegularNames.equality g X Y
    (mpG (mpG (carry (nec% (noBad g X Y))) (trueThere g)) (corePersist g _ h))
    (mpG (mpG (carry (nec% (noBad g Y X))) (trueThere g)) (corePersist g _ r))
theorem fixed (l : regular g X) (k : regular g Y) (h : core g (X = Y)) : X = Y :=
  l.symm.trans ((same g X Y h).trans k)
theorem persists (l : regular g X) : □ (regular g X) :=
  necessity_of_identity _ _ l

theorem unit (x : ι) (u : g) : code g x x :=
  ⟨u,intoCore g _ (carry (nec% (Eq.refl x)))⟩
theorem coreCodes (x y : ι) (u : g) (k : code g x = code g y) : core g (x = y) := by
  have v := unit g x u
  rw [k] at v
  exact v.2
theorem inject (u : g) (l : regular g X) (k : regular g Y) (e : code g X = code g Y) :
    X = Y := fixed g X Y l k (coreCodes g _ _ u e)
theorem valueAt : ∀ z, decode g (code g X) z ↔ rd g X z := by
  intro z
  constructor
  · rintro ⟨_,V,h,d⟩
    rw [same g V X h.2] at d
    exact d
  · intro h
    exact ⟨h.1,X,unit g X h.1,h⟩
theorem value : decode g (code g X) = rd g X :=
  intensionality _ _ (nec% (valueAt g X))
theorem read (l : regular g X) : decode g (code g X) = X :=
  (value g X).trans l
theorem unique (P : Pred (Pred ι)) (l : regular g X) (h : P = code g X) :
    decode g P = X := h.symm ▸ (read g X l)

#classicism_check noBad same fixed persists unit coreCodes inject valueAt value read unique
#classicism_types noBad same fixed persists unit coreCodes inject valueAt value read unique
end Classicism.Decode
