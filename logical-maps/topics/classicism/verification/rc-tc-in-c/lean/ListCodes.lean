import FiniteRows
import FrozenLists
namespace Classicism.ListCodes
open FinHist FiniteRows DecisionTasks FrozenLists Heights
set_option linter.unusedSectionVars false
variable {ι α : Type} [Ty ι] [Ty α] (c : Prop)
def same (P Q : Pred ι) := ∀ z, P z ↔ Q z
def mask (P : Pred ι) (z : ι) := c ∧ P z
theorem maskEqual (P Q : Pred ι) (d : later c (same P Q)) : mask c P = mask c Q := by
  apply intensionality
  exact modal_K _ _ (nec% (show (c → same P Q) → ∀ z, mask c P z ↔ mask c Q z
    from fun f z => ⟨fun w => ⟨w.1,(f w.1 z).mp w.2⟩,fun w => ⟨w.1,(f w.1 z).mpr w.2⟩⟩)) d
theorem maskNow (P : Pred ι) (u : c) : same (mask c P) P :=
  fun _ => ⟨fun w => w.2,fun w => ⟨u,w⟩⟩
theorem compose (P Q V : Pred ι) (p : same P Q) (q : same Q V) : same P V :=
  fun z => (p z).trans (q z)
theorem turn (P Q : Pred ι) (p : same P Q) : same Q P := fun z => (p z).symm
variable (Z : Pred (Pred α)) (R : α → Pred ι)
def flat (X : Pred α) (z : ι) := ∃ x, X x ∧ R x z
def readout (x : α) (P : Pred ι) :=
  ∃ X, Z X ∧ out X x ∧ P = mask c (flat R X)
def tested :=
  ∀ X Y, Z X → Z Y → commit (same (flat R X) (flat R Y)) c
theorem total (x : α) (h : entries Z x) : ∃ P, readout c Z R x P := by
  obtain ⟨X,a,t⟩ := h
  exact ⟨_,X,a,t,rfl⟩
theorem current (x : α) (X : Pred α) (k : out X x) : same (flat R X) (R x) :=
  fun _ => ⟨fun h => h.elim fun y p => k.2 y p.1 ▸ p.2,fun a => ⟨x,k.1,a⟩⟩
theorem exactNow (u : c) (x : α) (P : Pred ι) (h : readout c Z R x P) :
    same P (R x) := by
  obtain ⟨X,_,k,t⟩ := h
  rw [t]
  exact compose _ _ _ (maskNow c _ u) (current R _ _ k)
theorem equalIff (u : c) (t : tested c Z R) (x y : α) (P Q : Pred ι)
    (h : readout c Z R x P) (k : readout c Z R y Q) : P = Q ↔ same (R x) (R y) := by
  constructor
  · intro w
    rw [w] at h
    exact compose _ _ _ (turn _ _ (exactNow c Z R u x Q h)) (exactNow c Z R u y Q k)
  · intro w
    obtain ⟨X,a,b,d⟩ := h
    obtain ⟨Y,f,g,j⟩ := k
    rw [d,j]
    apply maskEqual
    exact keepSign c _ u (t X Y a f)
      (compose _ _ _ (current R x X b) (compose _ _ _ w (turn _ _ (current R y Y g))))
theorem functional (u : c) (t : tested c Z R) (x : α) (P Q : Pred ι)
    (h : readout c Z R x P) (k : readout c Z R x Q) : P = Q :=
  (equalIff c Z R u t x x P Q h k).mpr (fun _ => Iff.rfl)
theorem finite (s : small Z) (u : c) (t : tested c Z R) :
    finiteNow (rangeOn (readout c Z R) (entries Z)) :=
  fromFinite _ _ (list Z s) (fun x _ P Q => functional c Z R u t x P Q)

def point (x z : α) := z = x
theorem injective (u : c) (x y : α) (P : Pred α)
    (h : readout c Z point x P) (k : readout c Z point y P) : x = y :=
  (exactNow c Z point u y P k x).mp ((exactNow c Z point u x P h x).mpr rfl)
theorem oneName (X : Pred α) : flat point X = X := by
  apply intensionality
  exact nec% (show ∀ z, flat point X z ↔ X z from fun z =>
    ⟨fun h => h.elim fun _ t => Eq.symm t.2 ▸ t.1, fun h => ⟨z,h,rfl⟩⟩)

#classicism_check maskEqual maskNow compose turn total current exactNow equalIff functional finite injective oneName
#classicism_types maskEqual maskNow compose turn total current exactNow equalIff functional finite injective oneName
end Classicism.ListCodes
