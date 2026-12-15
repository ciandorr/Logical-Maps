import SplitFailure
namespace Classicism.SplitSigns
open FinHist FinPower Switches SwitchGuard SplitPairs SplitFailure FailedCell PersistentChain
set_option linter.unusedSectionVars false
variable {σ : Type} [Ty σ]
abbrev ListP (σ : Type) := Pred (Pred (Item σ))
abbrev Sign (σ : Type) := Pair (ListP σ) (ListP σ)
def valid (H : ListP σ) (z : Sign σ) := ∃ U V, z = kv U V ∧ colors H U V
def signs (z : Sign σ) (x : Item σ) :=
  ∀ U V, z = kv U V → (∀ Y, U Y → Y x) ∧ ∀ Y, V Y → ¬Y x

variable (H : ListP σ)
theorem palette (t : small H) : ∃ C, small C ∧ ∀ z, C z ↔ valid H z := by
  have a : inside (cross (power H) (power H)) (valid H) := by
    rintro z ⟨U,V,k,s⟩
    exact ⟨U,V,s.1,s.2.1,k⟩
  obtain ⟨C,s,z⟩ := contains (crossSmall (powerFin t) (powerFin t)) _ a
  exact ⟨C,s.1,z⟩
theorem colored (t : small H) (x : Item σ) : ∃ z, valid H z ∧ signs z x := by
  obtain ⟨U,p,b⟩ := allParts (fun Y => Y x) t
  obtain ⟨V,q,w⟩ := allParts (fun Y => ¬U Y) t
  refine ⟨kv U V,⟨U,V,rfl,p,q,w⟩,?_⟩
  intro A B h
  obtain ⟨i,j⟩ := coords _ _ _ _ h
  rw [← i,← j]
  exact ⟨fun Y m => ((b Y).mp m).2,fun Y m y => ((w Y).mp m).2
    ((b Y).mpr ⟨((w Y).mp m).1,y⟩)⟩

theorem fixed (z : Sign σ) (k : valid H z) (Y : Pred (Item σ)) (a : H Y) :
    □ (∀ x, signs z x → Y x) ∨ □ (∀ x, signs z x → ¬Y x) := by
  obtain ⟨U,V,rfl,s⟩ := k
  em_cases u : U Y
  · exact Or.inl (modal_K _ _ (nec% (show U Y → ∀ x, signs (kv U V) x → Y x
      from fun v _ h => (h U V rfl).1 Y v)) (immOf s.1.1 Y u))
  · exact Or.inr (modal_K _ _ (nec% (show V Y → ∀ x, signs (kv U V) x → ¬Y x
      from fun v _ h => (h U V rfl).2 Y v)) (immOf s.2.1.1 Y ((s.2.2 Y).mpr ⟨a,u⟩)))
theorem splitSigns (t : small H) (p : Prop) (v : p) (n : ¬vicinity)
    (k : ¬TCFor (coex (σ := σ))) :
    ∃ D W : Pred (Item σ), ¬covers D ∧
      (∀ Y, H Y → □ (∀ x, W x → Y x) ∨ □ (∀ x, W x → ¬Y x)) ∧
      ∀ x, D x → W x ∧ ∃ y, D y ∧ coex y x ∧ ◇ (p ∧ ¬coex x y ∧ W x ∧ W y) := by
  obtain ⟨C,f,r⟩ := palette H t
  have h : ∀ x, ∃ z, C z ∧ signs z x := by
    intro x
    obtain ⟨z,i,j⟩ := colored H t x
    exact ⟨z,(r z).mpr i,j⟩
  obtain ⟨c,D,l,o,w⟩ := failedPairs p signs C n v f h k
  exact ⟨D,signs c,o,fixed H c ((r c).mp l),w⟩

#classicism_check palette colored fixed splitSigns
#classicism_types palette colored fixed splitSigns
end Classicism.SplitSigns
