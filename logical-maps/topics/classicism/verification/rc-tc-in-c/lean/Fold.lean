import CrossCodes
namespace Classicism.Fold
open FinHist FutureRec
set_option linter.unusedSectionVars false
variable {ι σ : Type} [Ty ι] [Ty σ]
variable (I : Pred ι) (L : ι → ι → Pred ι) (z : ι) (g : Prop)
def pack :=
  I z ∧ (∀ i w, I i → I w → ∃ v, I v ∧ L i w v) ∧
  (∀ i j w u v, I i → I j → I w → I u → I v → L i w v → L j u v →
    i = j ∧ w = u) ∧ (∀ i w, I i → I w → ¬L i w z)
def guard := g ∧ pack I L z
def label (i : ι) := □ (guard I L z g → I i)
def tidy (T : Pred ι) := □ (∀ w, T w → guard I L z g ∧ I w)
def sub (T : Pred ι) (i w : ι) :=
  guard I L z g ∧ I w ∧ ∃ v, I v ∧ L i w v ∧ T v
def edge (Y T : Pred ι) := ∃ i, I i ∧ Y z ∧ Y = sub I L z g T i
def safe (T : Pred ι) := tidy I L z g T ∧ accessible (edge I L z g) T
def good (T : Pred ι) := T z ∧ safe I L z g T
variable (H : ι → Pred ι)
def root (v : ι) := guard I L z g ∧ I v ∧
    (v = z ∨ ∃ i w, I i ∧ I w ∧ L i w v ∧ label I L z g i ∧
      safe I L z g (H i) ∧ H i w)
theorem cleanRoot : tidy I L z g (root I L z g H) :=
  nec% (show ∀ w, root I L z g H w → guard I L z g ∧ I w from
    fun _ a => ⟨a.1,a.2.1⟩)
theorem persistent (T : Pred ι) (h : safe I L z g T) : □ (safe I L z g T) :=
  modal_K _ _ (modal_K _ _ (nec% (show tidy I L z g T →
    accessible (edge I L z g) T → safe I L z g T from And.intro))
    (modal_four _ h.1)) (modal_four _ h.2)
theorem find (i w : ι) (d : I i) (h : sub I L z g (root I L z g H) i w) :
    label I L z g i ∧ safe I L z g (H i) ∧ H i w := by
  obtain ⟨m,t,v,b,l,_,_,e|⟨j,u,p,a,k,x,y,o⟩⟩ := h
  · exact False.elim (m.2.2.2.2 i w d t (e ▸ l))
  · obtain ⟨rfl,rfl⟩ := m.2.2.2.1 i j w u v d p t a b l k
    exact ⟨x,y,o⟩
theorem read (i : ι) (a : label I L z g i) (b : safe I L z g (H i)) :
    ∀ w, sub I L z g (root I L z g H) i w ↔ H i w := by
  intro w
  constructor
  · intro h
    exact (find I L z g H i w (box_elim a h.1) h).2.2
  · intro h
    obtain ⟨m,t⟩ := box_elim b.1 w h
    have d := box_elim a m
    obtain ⟨v,j,l⟩ := m.2.2.1 i w d t
    exact ⟨m,t,v,j,l,m,j,Or.inr ⟨i,w,d,t,l,a,b,h⟩⟩
theorem readBack (i : ι) (a : label I L z g i) (b : safe I L z g (H i)) :
    sub I L z g (root I L z g H) i = H i :=
  intensionality _ _ (modal_K _ _ (modal_K _ _ (nec% (read I L z g H i))
    (modal_four _ a)) (persistent I L z g _ b))
theorem rootEdge (Y : Pred ι) (h : edge I L z g Y (root I L z g H)) :
    ∃ i, I i ∧ good I L z g (H i) ∧ Y = H i := by
  obtain ⟨i,d,p,rfl⟩ := h
  obtain ⟨a,b,k⟩ := find I L z g H i z d p
  exact ⟨i,d,⟨k,b⟩,readBack I L z g H i a b⟩
theorem rootSafe : safe I L z g (root I L z g H) := by
  refine ⟨cleanRoot I L z g H,accProgress _ _ ?_⟩
  exact nec% (show ∀ Y, edge I L z g Y (root I L z g H) →
    accessible (edge I L z g) Y from by
      intro Y e
      obtain ⟨i,_,b,rfl⟩ := rootEdge I L z g H Y e
      exact b.2.2)
theorem rootGood (m : guard I L z g) : good I L z g (root I L z g H) :=
  ⟨⟨m,m.2.1,Or.inl rfl⟩,rootSafe I L z g H⟩
theorem includeChild (i : ι) (d : I i) (a : label I L z g i) (b : good I L z g (H i)) :
    edge I L z g (H i) (root I L z g H) :=
  ⟨i,d,b.1,(readBack I L z g H i a b.2).symm⟩
#classicism_check cleanRoot persistent find read readBack rootEdge rootSafe rootGood includeChild
#classicism_types cleanRoot persistent find read readBack rootEdge rootSafe rootGood includeChild
end Classicism.Fold
