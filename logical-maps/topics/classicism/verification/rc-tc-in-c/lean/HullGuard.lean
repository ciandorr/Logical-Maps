import FiniteGuard
namespace Classicism.HullGuard
open FinHist FinPower FiniteGuard
set_option linter.unusedSectionVars false
variable {σ : Type} [Ty σ]
abbrev Defs (σ : Type) := Pred (σ → Pred Prop)
def row (x : σ) (L : Defs σ) (Y : Pred Prop) := ∃ F, L F ∧ Y = F x
theorem rowZero (x : σ) : row x nilH = nilH :=
  intensionality _ _ (nec% (show ∀ Y, row x nilH Y ↔ nilH Y from
    fun _ => ⟨fun t => t.elim fun _ h => h.1,False.elim⟩))
theorem rowAdd (x : σ) (L : Defs σ) (F : σ → Pred Prop) :
    row x (addH L F) = addH (row x L) (F x) := by
  apply intensionality
  exact nec% (show ∀ Y, row x (addH L F) Y ↔ addH (row x L) (F x) Y from by
    intro Y
    constructor
    · rintro ⟨G,(k|k),v⟩
      · exact Or.inl ⟨G,k,v⟩
      · rw [k] at v
        exact Or.inr v
    · rintro (⟨G,k,v⟩|v)
      · exact ⟨G,Or.inl k,v⟩
      · exact ⟨F,Or.inr rfl,v⟩)
theorem rowStart (x : σ) : small (row x nilH) := by
  rw [rowZero]
  exact smallZero
theorem rowStep (x : σ) (L : Defs σ) (F : σ → Pred Prop) (h : small (row x L)) :
    small (row x (addH L F)) := by
  rw [rowAdd]
  exact smallAdd _ _ h
theorem rowSmall (x : σ) {L : Defs σ} (l : small L) : small (row x L) :=
  recH l (fun S => small (row x S)) ⟨nec% (rowStart x),nec% (rowStep x)⟩

variable (H : Pred (Pred σ)) (p : Prop) (L : Defs σ) (x : σ)
def record (T : Pred Prop) :=
  small T ∧ shared (named (row x L)) (fun q => q) T
def strong (u : Prop) := ∃ q T, guards H p x q ∧ record L x T ∧ u = guard q T
theorem existsStrong (h : small H) (l : small L) : ∃ u, strong H p L x u := by
  obtain ⟨q,a⟩ := guardExists h p x
  obtain ⟨S,t,b⟩ := nameOutputs (rowSmall x l)
  obtain ⟨T,w,c⟩ := allParts (fun r => r) t
  refine ⟨guard q T,q,T,a,⟨w.1,?_⟩,rfl⟩
  exact fun r => (c r).trans ⟨fun k => ⟨(b r).mp k.1,k.2⟩,fun k => ⟨(b r).mpr k.1,k.2⟩⟩
theorem uniqueStrong (u v : Prop) (i : strong H p L x u) (j : strong H p L x v) : u = v := by
  obtain ⟨q,A,a,t,rfl⟩ := i
  obtain ⟨r,B,b,s,rfl⟩ := j
  have e := guardUnique H p x q r a b
  have f := extH t.1 s.1 (fun z => (t.2 z).trans (s.2 z).symm)
  rw [e,f]
theorem keepsStrong (u : Prop) (k : strong H p L x u) (v : p) :
    u ∧ □ (u → p) ∧
    (∀ Y, H Y → (Y x → □ (u → Y x)) ∧ (¬Y x → □ (u → ¬Y x))) ∧
    (∀ F, L F → ∀ r, one (F x) r → r → □ (u → r)) := by
  obtain ⟨q,T,a,b,rfl⟩ := k
  obtain ⟨w,d,e⟩ := exactTest H p x q a v
  have m : ∀ r : Prop, □ (q → r) → □ (guard q T → r) := fun r =>
    modal_K _ _ (nec% (show (q → r) → guard q T → r from fun f g => f g.1))
  refine ⟨⟨w,fun r t => ((b.2 r).mp t).2⟩,m p d,
    fun Y h => ⟨fun y => m _ ((e Y h).1 y),fun y => m _ ((e Y h).2 y)⟩,?_⟩
  intro F l r s t
  have i := (b.2 r).mpr ⟨⟨F x,⟨F,l,rfl⟩,s⟩,t⟩
  exact modal_K _ _ (nec% (show T r → guard q T → r from fun h g => g.2 r h))
    (immOf b.1 r i)

#classicism_check rowZero rowAdd rowStart rowStep rowSmall existsStrong uniqueStrong keepsStrong
#classicism_types rowZero rowAdd rowStart rowStep rowSmall existsStrong uniqueStrong keepsStrong
end Classicism.HullGuard
