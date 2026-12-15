import StrongReach
namespace Classicism.PositionReach
open FinHist FutureRec Heights Protected Reaching LexOrder OrderReach StrongReach
set_option linter.unusedSectionVars false
variable {σ : Type} [Ty σ]
variable (r : σ → Pred σ) (G : Patch σ)
def stable (p : Prop) (x : σ) := good r G p x ∧ later p (ready G p x)
def spans (p : Prop) (x : σ) := ∀ y, r y x → ∃ z, stable r G p z ∧ twin r y z
def initial (p : Prop) (x : σ) := stable r G p x ∧ later p (spans r G p x)
theorem stableAt (p : Prop) (x : σ) (h : stable r G p x) : □ (stable r G p x) :=
  modal_K _ _ (modal_K _ _ (nec% (show good r G p x → later p (ready G p x) →
    stable r G p x from And.intro)) (modal_four _ h.1)) (bare h.2)
theorem initAt (p : Prop) (x : σ) (h : initial r G p x) : □ (initial r G p x) :=
  modal_K _ _ (modal_K _ _ (nec% (show stable r G p x → later p (spans r G p x) →
    initial r G p x from And.intro)) (stableAt r G p x h.1)) (bare h.2)
theorem readyMono (p q : Prop) (x : σ) (l : later q p) (_ : q) (h : ready G p x) :
    ready G q x := by
  obtain ⟨g,a,b,c⟩ := h
  exact ⟨g,a,b,implications _ _ _ l c⟩
theorem stableMono (p q : Prop) (x : σ) (l : later q p) (h : stable r G p x) :
    stable r G q x := by
  refine ⟨shrink r G p q x l h.1,?_⟩
  exact mpG (mpG (mpG (carry (nec% (readyMono G p q x))) (again l)) (trueThere q))
    (implications _ _ _ l h.2)
theorem spansMono (p q : Prop) (x : σ) (l : later q p) (h : spans r G p x) :
    spans r G q x := by
  intro y m
  obtain ⟨z,a,e⟩ := h y m
  exact ⟨z,stableMono r G p q z l a,e⟩
theorem initMono (p q : Prop) (x : σ) (l : later q p) (h : initial r G p x) :
    initial r G q x :=
  ⟨stableMono r G p q x l h.1,mpG (mpG (carry (nec% (spansMono r G p q x))) (again l))
    (implications _ _ _ l h.2)⟩
def transitive := ∀ x y z, r x y → r y z → r x z
theorem lower (p : Prop) (x y : σ) (t : transitive r) (k : r y x)
    (h : spans r G p x) : spans r G p y := fun z m => h z (t _ _ _ m k)
theorem bring (p : Prop) (x y : σ) (t : later p (transitive r)) (s : strong r G)
    (a : p) (i : initial r G p x) (b : stable r G p y) (k : r y x) :
    initial r G p y := by
  have u := compare r G s p x y (now a i.1.2) (now a b.2) k
  exact ⟨b,mpG (mpG (mpG (carry (nec% (lower r G p x y))) t) u) i.2⟩
theorem initialSection (p : Prop) (x y : σ) (t : later p (transitive r)) (s : strong r G)
    (v : respects r) (a : p) (i : initial r G p x) (k : r y x) :
    ∃ z, initial r G p z ∧ twin r y z := by
  obtain ⟨z,b,e⟩ := now a i.2 y k
  have m := v z y x (fun u => (e u).symm) k
  exact ⟨z,bring r G p x z t s a i b m,e⟩
theorem pin (p : Prop) (x : σ) (h : useAt r G x p) :
    stable r G (p ∧ ready G p x) x := by
  have l := nec% (show p ∧ ready G p x → p from And.left)
  refine ⟨shrink r G p _ x l h.2.2,?_⟩
  exact mpG (mpG (mpG (carry (nec% (readyMono G p (p ∧ ready G p x) x)))
    (again l)) (trueThere _)) (nec% (show p ∧ ready G p x → ready G p x from And.right))
theorem commonStable (t : total G) (u : boundedWO) (rc : RC Prop)
    (A : Pred σ) (w : ordered A) (h : ∀ z, A z → OrderReach.reached r G z) :
    ∃ q : Prop, q ∧ ∀ z, A z → stable r G q z := by
  obtain ⟨p,d,b⟩ := OrderReach.together r G t u rc A w h
  let F := fun z q => q = (p ∧ ready G p z)
  have l : ∀ z i j, A z → F z i → F z j → i = j :=
    fun _ _ _ _ e f => Eq.trans e (Eq.symm f)
  have s : ∀ z i, A z → F z i → i := by
    intro z i a e
    change i = _ at e
    subst i
    exact ⟨d,(b z a).2.1⟩
  obtain ⟨q,k,m⟩ := boundGraph A u w F l s
  exact ⟨q,k,fun z a => stableMono r G _ q z (m z _ a rfl) (pin r G p z (b z a))⟩
theorem allInitial (t : total G) (u : boundedWO) (rc : RC Prop)
    (a : protects r G) (f : internalWF r (fun _ => True))
    (s : sections r (fun _ => True)) (x : σ) :
    ∃ p : Prop, p ∧ initial r G p x := by
  have h := allReached r G _ a t u rc f s
  obtain ⟨A,w,_,j⟩ := s x trivial
  obtain ⟨v,d,b⟩ := commonStable r G t u rc A w (fun z _ => h z trivial)
  have m : spans r G v x := by
    intro y k
    obtain ⟨z,l,e⟩ := j y k
    exact ⟨z,b z l,e⟩
  obtain ⟨q,c⟩ := useOne r G t x (h x trivial)
  let p := (q ∧ ready G q x) ∧ v ∧ spans r G v x
  have l := nec% (show p → v from fun y => y.2.1)
  have k := nec% (show p → spans r G v x from fun y => y.2.2)
  refine ⟨p,⟨⟨c.1,c.2.1⟩,d,m⟩,stableMono r G _ p x
    (nec% (show p → q ∧ ready G q x from And.left)) (pin r G q x c),?_⟩
  exact mpG (mpG (carry (nec% (spansMono r G v p x))) (again l)) k
#classicism_check stableAt initAt readyMono stableMono spansMono initMono lower bring initialSection pin commonStable allInitial
#classicism_types stableAt initAt readyMono stableMono spansMono initMono lower bring initialSection pin commonStable allInitial
end Classicism.PositionReach
