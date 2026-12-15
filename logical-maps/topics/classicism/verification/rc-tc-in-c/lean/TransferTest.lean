import DenseFilter
import SharedDomain
import RemoteMap
namespace Classicism.TransferTest
open Heights Uniform GuardCompare BothTests MaskTest
set_option linter.unusedSectionVars false
variable {ι τ : Type} [Ty ι] [Ty τ]
variable (c : Prop) (A : D ι) (B : D τ) (F : ι → τ)
def bij := CutBound.onto A B F ∧ GuardCompare.mono A F
def read (P : D ι) (y : τ) := ∀ i, A i → F i = y → P i
theorem safe (i : ι) (P : D ι) (m : mono A F) (d : A i) (v : P i) :
    read A F P (F i) := fun _ k e => (m _ _ k d e).symm ▸ v
theorem readAt (P : D ι) (s : steady c A) (m : later c (bij A B F)) (u : c)
    (h : pointwise c A P) : ∀ y, B y → firm c (read A F P y) := by
  intro y b
  obtain ⟨i,d,rfl⟩ := ((now u m).1 _).mp b
  have l : later c (mono A F) :=
    mpG (carry (nec% (show bij A B F → mono A F from And.right))) m
  exact liftFirm (mpG (mpG (carry (nec% (safe A F i P))) l) (s _ d)) (now u h i d)
theorem all (P : D ι) (m : bij A B F) (d : each B (read A F P)) : each A P :=
  fun i t => d _ ((m.1 _).mpr ⟨i,t,rfl⟩) i t rfl
theorem pullAt (s : later c (steady c A)) (m : later c (bij A B F)) (k : test c B) :
    test c A := by
  intro P h
  have j : pointwise c B (read A F P) :=
    mpG (mpG (mpG (mpG (carry (nec% (readAt c A B F P))) s) (again m)) (trueThere c)) (again h)
  exact liftFirm (mpG (carry (nec% (all A B F P))) m) (k _ j)
theorem reflect (s : later c (steady c A)) (m : later c (bij A B F)) (k : pack c B) :
    pack c A :=
  mpG (mpG (mpG (carry (nec% (pullAt c A B F))) (again s)) (again m)) k
theorem wiPull (s : steady c A) (m : later c (bij A B F)) (u : c) (k : wi c B) :
    wi c A := by
  intro P h
  have l : later c (mono A F) :=
    mpG (carry (nec% (show bij A B F → mono A F from And.right))) m
  have t : ∀ y, B y → later c (read A F P y) := by
    intro y b
    obtain ⟨i,d,rfl⟩ := ((now u m).1 _).mp b
    exact mpG (mpG (mpG (carry (nec% (safe A F i P))) l) (s _ d)) (h _ d)
  exact mpG (mpG (carry (nec% (all A B F P))) m) (k _ t)

theorem wiPush (m : later c (CutBound.onto A B F)) (u : c) (k : wi c A) : wi c B := by
  intro P h
  have w := k (fun i => P (F i)) (fun i t => h _ ((now u m _).mpr ⟨i,t,rfl⟩))
  exact mpG (mpG (carry (nec% (CutBound.covered A B F P))) m) w
theorem eqPack (s : later c (steady c A)) (m : later c (bij A B F)) :
    pack c B ↔ pack c A :=
  ⟨reflect c A B F s m,CutBound.packImage c A B F
    (mpG (carry (nec% (show bij A B F → CutBound.onto A B F from And.left))) m)⟩
theorem eqWi (s : steady c A) (m : later c (bij A B F)) (u : c) : wi c B ↔ wi c A :=
  ⟨wiPull c A B F s m u,wiPush c A B F
    (mpG (carry (nec% (show bij A B F → CutBound.onto A B F from And.left))) m) u⟩
theorem permanent (s : later c (steady c A)) (m : later c (bij A B F)) :
    later c (wi c B) ↔ later c (wi c A) := by
  have j := mpG (mpG (mpG (carry (nec% (eqWi c A B F))) s) (again m)) (trueThere c)
  exact ⟨mpG (mpG (carry (nec% (show (wi c B ↔ wi c A) → wi c B → wi c A from
    Iff.mp))) j),mpG (mpG (carry (nec% (show (wi c B ↔ wi c A) → wi c A → wi c B
      from Iff.mpr))) j)⟩

#classicism_check safe readAt all pullAt reflect wiPull wiPush eqPack eqWi permanent
#classicism_types safe readAt all pullAt reflect wiPull wiPush eqPack eqWi permanent
end Classicism.TransferTest
