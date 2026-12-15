import GateWords
import OrderedCovers
namespace Classicism.LongWords
open Support SetChoices FutureRec MaskTest MaskBasis OutputBlocks GateWords LexOrder Switches
set_option linter.unusedSectionVars false
variable {σ : Type} [Ty σ]
abbrev Sym (σ : Type) := D σ → Prop → Prop
abbrev Seq (σ : Type) := Prop → Sym σ → Prop
def symb (x : D σ) (p : Prop) : Sym σ := fun y q => y = x ∧ q = p
def tape : Seq σ → Prop := words refineAt active
def storeAt (H : Seq σ) (p : Prop) (X : Seq σ) :=
  tape X ∧ wordAdd refineAt active (symb nilSet p) X H
def unitAt (x : D σ) (Y : Seq σ) :=
    tape Y ∧ wordAdd refineAt active (symb x True) (noneAt Prop (Sym σ)) Y
theorem symbolUnique (x y : D σ) (p q : Prop) (d : symb x p = symb y q) :
    x = y ∧ p = q := by
  have k : symb x p x p := ⟨rfl,rfl⟩
  rw [d] at k
  exact k
theorem alphabetData (n : ¬vicinity) :
    alphabet (tape (σ := σ)) (wordAdd refineAt active) :=
  wordsAlphabet refineAt active asym order (unbounded n) ⟨True,trivial⟩
theorem ready (n : ¬vicinity) : room (tape (σ := σ)) storeAt := by
  intro p x v
  obtain ⟨w,h,k⟩ := (alphabetData n).1 (symb nilSet p) x v
  refine ⟨w,h,⟨v,k⟩,?_⟩
  intro q y j
  obtain ⟨a,b⟩ := (alphabetData n).2 _ _ _ _ _ v j.1 h k j.2
  exact ⟨(symbolUnique _ _ _ _ a).2,b⟩
theorem register (n : ¬vicinity) (x : D σ) :
    ∃ Y, unitAt x Y ∧ ∀ z, unitAt z Y → x = z := by
  have e : tape (noneAt Prop (Sym σ)) := SetChoices.nil _ _
  obtain ⟨Y,h,k⟩ := (alphabetData n).1 (symb x True) _ e
  refine ⟨Y,⟨h,k⟩,?_⟩
  intro y d
  have l := (alphabetData n).2 _ _ _ _ _ e e h k d.2
  exact (symbolUnique _ _ _ _ l.1).1
def translate (F : D σ → D (D (Seq σ))) (Y : Seq σ) (P : D (Seq σ)) :=
     ∃ X, unitAt X Y ∧ F X P
theorem overPred (n : ¬vicinity) (c : Prop) (d : large (tape (σ := σ)) c) :
    tooLong (fun _ : D σ => True) (small (tape (σ := σ)) c) := by
  intro F h
  apply d
  refine ⟨translate F,?_⟩
  intro P v
  obtain ⟨X,_,p,k⟩ := h P v
  obtain ⟨Y,l,u⟩ := register n X
  refine ⟨Y,l.1,⟨X,l,p⟩,?_⟩
  rintro Q ⟨Z,w,j⟩
  rw [← u Z w] at j
  exact k Q j
def everyFalse (T : D σ) (g : Prop) :=
    ∀ p : Prop, p → ordered (small T (g ∧ ¬p))
def above (A : D (D (Seq σ))) := ordered A ∧ tooLong (fun _ : D σ => True) A
theorem largeOrder (n : ¬vicinity) (rc : RC (Table (Seq σ))) (g : Prop)
    (u : g) (l : everyFalse (tape (σ := σ)) g) :
    ∃ A : D (D (Seq σ)), above A := by
  obtain ⟨p,v,b⟩ := Support.split _ g _ n u (ready (σ := σ) n) rc
  exact ⟨_,l p v,overPred n _ b⟩

#classicism_check symbolUnique alphabetData ready register overPred largeOrder
#classicism_types symbolUnique alphabetData ready register overPred largeOrder
end Classicism.LongWords
