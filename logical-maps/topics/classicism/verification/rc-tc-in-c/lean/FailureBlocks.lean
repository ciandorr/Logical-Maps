import RangeChoice
namespace Classicism.FailureBlocks
open ParityGuard Heights TestJoins FutureRec Blocks MaskTest
set_option linter.unusedSectionVars false
variable {ι : Type} [Ty ι]
variable (A : D ι) (q : ι → D ι) (P H : ι → D Prop)
def meets (d v : Prop) := ¬later (d ∧ v) False
theorem touch (d v : Prop) : meets d v ↔ ¬later v (¬d) := by
  constructor
  · intro b h
    exact b (modal_K _ _ (nec% (show (v → ¬d) → (d ∧ v) → False
      from fun w a => w a.2 a.1)) h)
  · intro b h
    exact b (modal_K _ _ (nec% (show (d ∧ v → False) → v → ¬d
      from fun w a z => w ⟨z,a⟩)) h)
theorem up (d v e r : Prop) (m : meets d v) (h : later d e) (t : later v r) :
    meets e r := by
  intro w
  apply m
  have a : later (d ∧ v) d := nec% (show d ∧ v → d from And.left)
  have b : later (d ∧ v) v := nec% (show d ∧ v → v from And.right)
  exact bTrans (both (bTrans a h) (bTrans b t)) w
theorem outside (o : internalWF q A) (c : cuts A q P H)
    (v : Prop) (u : ¬bound A P v) :
    ∃ j, A j ∧ ∃ d, cellAt P H j d ∧ meets d v := by
  em_cases w : ∃ j, A j ∧ ∃ d, cellAt P H j d ∧ meets d v
  · exact w
  · apply False.elim
    apply u
    apply lowerOfMiss A q P H o c
    intro i a d f
    em_cases t : later v (¬d)
    · exact t
    · exact False.elim (w ⟨i,a,d,f,(touch d v).mpr t⟩)
variable (I : D ι) (L : ι → ι → D ι) (R : ι → D Prop)
    (D' : ι → ι → D Prop) (E : D ι)
def hits (i k : ι) := ∃ e r, D' i k e ∧ R i r ∧ meets e r
def block (j : ι) := ∀ i, I i → ∃ k, A k ∧ L i j k ∧ E k
def links (v : Prop) :=
    ∀ j, A j → ∀ d, cellAt P H j d → meets d v →
      ∀ i, I i → ∃ k, A k ∧ L i j k ∧ ∃ e, D' i k e ∧ later d e
theorem interval (o : internalWF q A) (c : cuts A q P H) (v : Prop)
    (u : ¬bound A P v) (l : links A P H I L D' v)
    (z : ∀ i, I i → ∃ r, R i r ∧ later v r)
    (t : ∀ i k, I i → A k → hits R D' i k → E k) :
    ∃ j, A j ∧ block A I L E j := by
  obtain ⟨j,a,d,w,h⟩ := outside A q P H o c v u
  refine ⟨j,a,?_⟩
  intro i b
  obtain ⟨k,f,g,e,y,m⟩ := l j a d w h i b
  obtain ⟨r,o',p⟩ := z i b
  exact ⟨k,f,g,t i k b f ⟨e,r,y,o',up d v e r h m p⟩⟩

#classicism_check touch up outside interval
#classicism_types touch up outside interval
end Classicism.FailureBlocks
