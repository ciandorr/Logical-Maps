import PositionWindow
namespace Classicism.WindowRec
open FinHist FutureRec Heights Protected Reaching LexOrder OrderReach StrongReach PositionReach PositionWindow
set_option linter.unusedSectionVars false
variable {σ : Type} [Ty σ]
variable (r : σ → Pred σ) (G : Patch σ) (p : Prop)
def active := p ∧ rankOrder r ∧ strong r G ∧ later p (irr r)
def step (i j : Pred σ) := active r G p ∧ before r G p i j
def lifted (v : Node σ) :=
  ∀ x, v = tag p x → initial r G p x → accessible (step r G p) (code r p x)
theorem transfer (x : σ) (b : initial r G p x)
    (k : ∀ v, edge r G v (tag p x) → lifted r G p v)
    (i : Pred σ) (h : step r G p i (code r p x)) : accessible (step r G p) i := by
  obtain ⟨⟨d,o,s,t⟩,l⟩ := h
  have u : window r G p x := ⟨p,d,trueThere p,b⟩
  obtain ⟨y,w,e,m⟩ := backward r G o s p (dia_intro p d) t i x u l
  subst i
  have j := inside r G p y w
  have a := introEdge r G p p x y d (trueThere p) (now d j.1.2) m
  exact k _ a y rfl j
theorem prog (v : Node σ) (h : below (edge r G) (lifted r G p) v) :
    lifted r G p v := by
  intro x e b
  subst v
  exact accProgress _ _ (modal_K _ _ (modal_K _ _ (nec% (transfer r G p x))
    (initAt r G p x b)) h)
theorem access (x : σ) (b : initial r G p x) :
    accessible (step r G p) (code r p x) :=
  accAt _ (lifted r G p) (nec% (prog r G p)) _ b.1.1 x rfl b
theorem accessAll (i j : Pred σ) (m : step r G p i j) : accessible (step r G p) i := by
  obtain ⟨_,x,_,w,_,e,_⟩ := m
  subst i
  exact access r G p x (inside r G p x w)
theorem accessWhole (i : Pred σ) : accessible (step r G p) i :=
  accProgress _ _ (nec% (show ∀ j, step r G p j i → accessible (step r G p) j from
    fun j => accessAll r G p j i))
#classicism_check transfer prog access accessAll accessWhole
#classicism_types transfer prog access accessAll accessWhole
end Classicism.WindowRec
