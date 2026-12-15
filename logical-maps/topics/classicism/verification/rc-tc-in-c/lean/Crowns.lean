import CrossCodes
import SetChoices
namespace Classicism.Crowns
open FinHist FutureRec SetChoices
set_option linter.unusedSectionVars false
variable {ι τ σ : Type} [Ty ι] [Ty τ] [Ty σ]
abbrev Tree (ι τ : Type) := ι → τ → Prop
variable (W : Pred τ) (L : ι → τ → Pred τ) (z : τ)
def proper := alphabet W L ∧ W z ∧ ∀ i w, W w → ¬ L i w z
def tidy (T : Tree ι τ) := □ (∀ i w, T i w → proper W L z ∧ W w)
def clean (T : Tree ι τ) (i : ι) (w : τ) := proper W L z ∧ W w ∧ T i w
def child (T : Tree ι τ) (i j : ι) (w : τ) :=
  proper W L z ∧ W w ∧ ∃ v, W v ∧ L j w v ∧ T i v
variable (I : Pred ι)
def edge (Y T : Tree ι τ) := ∃ i, I i ∧ T i z ∧ Y = child W L z T i
def good (T : Tree ι τ) := tidy W L z T ∧ accessible (edge W L z I) T
variable (H : ι → Tree ι τ)
def root (i : ι) (w : τ) :=
  proper W L z ∧ W w ∧ ((w = z ∧ good W L z I (H i)) ∨
    ∃ j u, W u ∧ L j u w ∧ H i j u)
theorem tidyClean (T : Tree ι τ) : tidy W L z (clean W L z T) :=
  nec% (show ∀ i w, clean W L z T i w → proper W L z ∧ W w from
    fun _ _ a => ⟨a.1,a.2.1⟩)
theorem cleaned (T : Tree ι τ) (d : tidy W L z T) : clean W L z T = T := by
  apply intensionality
  exact modal_K _ _ (nec% (show (∀ i w, T i w → proper W L z ∧ W w) →
    ∀ i w, clean W L z T i w ↔ T i w from fun k i w =>
      ⟨fun a => a.2.2,fun a => ⟨(k i w a).1,(k i w a).2,a⟩⟩)) d
theorem tidyChild (T : Tree ι τ) (i : ι) : tidy W L z (child W L z T i) :=
  nec% (show ∀ j w, child W L z T i j w → proper W L z ∧ W w from
    fun _ _ a => ⟨a.1,a.2.1⟩)
theorem tidyRoot : tidy W L z (root W L z I H) :=
  nec% (show ∀ i w, root W L z I H i w → proper W L z ∧ W w from
    fun _ _ a => ⟨a.1,a.2.1⟩)
theorem readAt (i j : ι) (w : τ) :
    child W L z (root W L z I H) i j w ↔ clean W L z (H i) j w := by
  constructor
  · rintro ⟨m,t,v,h,l,_,_,⟨e,_⟩|⟨k,u,x,y,b⟩⟩
    · exact False.elim (m.2.2 j w t (e ▸ l))
    · obtain ⟨rfl,rfl⟩ := m.1.2 j k w u v t x h l y
      exact ⟨m,t,b⟩
  · rintro ⟨m,t,b⟩
    obtain ⟨v,h,l⟩ := m.1.1 j w t
    exact ⟨m,t,v,h,l,m,h,Or.inr ⟨j,w,t,l,b⟩⟩
theorem readBack (i : ι) :
    child W L z (root W L z I H) i = clean W L z (H i) :=
  intensionality _ _ (nec% (readAt W L z I H i))
theorem rootEdge (Y : Tree ι τ) :
    edge W L z I Y (root W L z I H) →
    ∃ i, I i ∧ good W L z I (H i) ∧ Y = H i := by
  rintro ⟨i,d,⟨m,_,⟨_,b⟩|⟨k,u,x,y,_⟩⟩,e⟩
  · exact ⟨i,d,b,e.trans ((readBack W L z I H i).trans (cleaned W L z _ b.1))⟩
  · exact False.elim (m.2.2 k u x y)
theorem rootGood : good W L z I (root W L z I H) := by
  refine ⟨tidyRoot W L z I H,accProgress _ _ ?_⟩
  exact nec% (show ∀ Y, edge W L z I Y (root W L z I H) →
    accessible (edge W L z I) Y from by
      intro Y e
      obtain ⟨i,_,b,rfl⟩ := rootEdge W L z I H Y e
      exact b.2)
theorem includeChild (m : proper W L z) (i : ι) (d : I i) (b : good W L z I (H i)) :
    edge W L z I (H i) (root W L z I H) :=
  ⟨i,d,⟨m,m.2.1,Or.inl ⟨rfl,b⟩⟩,((readBack W L z I H i).trans
     (cleaned W L z _ b.1)).symm⟩
#classicism_check tidyClean cleaned tidyChild tidyRoot readAt readBack rootEdge rootGood includeChild
#classicism_types tidyClean cleaned tidyChild tidyRoot readAt readBack rootEdge rootGood includeChild
end Classicism.Crowns
