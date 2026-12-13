import Reaching
import Protected
namespace Classicism.OrderReach
open FinHist FutureRec Heights Protected Reaching LexOrder
set_option linter.unusedSectionVars false
variable {σ : Type} [Ty σ]
abbrev Node (σ : Type) := Prop → Pred σ
def tag (p : Prop) (x : σ) : Node σ := fun q y => p = q ∧ x = y
theorem read (p q : Prop) (x y : σ) (w : tag p x = tag q y) : q = p ∧ y = x := by
  have h : tag p x p x := ⟨rfl,rfl⟩
  rw [w] at h
  exact h
variable (r : σ → Pred σ) (G : Patch σ)
def twin (x y : σ) := ∀ z, r z x ↔ r z y
def protects :=
  ∀ x y, twin r x y → ∀ p q, G x p → p → G y q → q → later (p ∧ q) (twin r x y)
def ready (q : Prop) (y : σ) := ∃ h, G y h ∧ h ∧ later q h
def edge (v w : Node σ) :=
  ∃ p q x y, w = tag p x ∧ v = tag q y ∧ q ∧ later q p ∧ ready G q y ∧ r y x
def good (p : Prop) (x : σ) := accessible (edge r G) (tag p x)
theorem introEdge (p q : Prop) (x y : σ) (t : q) (k : later q p) (a : ready G q y)
    (l : r y x) : edge r G (tag q y) (tag p x) :=
  ⟨p,q,x,y,rfl,rfl,t,k,a,l⟩
theorem elimEdge (p : Prop) (x : σ) (v : Node σ) (h : edge r G v (tag p x)) :
    ∃ q y, v = tag q y ∧ q ∧ later q p ∧ ready G q y ∧ r y x := by
  obtain ⟨s,q,u,y,e,k,t,l,a,m⟩ := h
  obtain ⟨b,d⟩ := read _ _ _ _ e
  subst s
  subst u
  exact ⟨q,y,k,t,l,a,m⟩
theorem implications (a b c : Prop) (s : later a b) (t : later b c) : later a c :=
  modal_K _ _ (modal_K _ _ (nec% (show (a → b) → (b → c) → a → c from
    fun u v x => v (u x))) s) t
theorem incl (p q : Prop) (x y : σ) (l : later q p) (e : later q (twin r y x))
    (v : Node σ) (h : edge r G v (tag q y)) : edge r G v (tag p x) := by
  obtain ⟨a,z,k,t,b,d,m⟩ := elimEdge r G q y v h
  subst v
  exact introEdge r G p a x z t (implications _ _ _ b l) d
    ((now (now t b) e z).mp m)
theorem belowAt (p q : Prop) (x y : σ) (l : later q p) (e : later q (twin r y x))
    (a : good r G p x) : good r G q y := by
  have u : □ (∀ v, edge r G v (tag q y) → edge r G v (tag p x)) :=
    modal_K _ _ (modal_K _ _ (nec% (incl r G p q x y)) (bare l)) (bare e)
  exact accProgress _ _ (modal_K _ _ (modal_K _ _ (nec% (show
    (∀ v, edge r G v (tag q y) → edge r G v (tag p x)) →
    (∀ v, edge r G v (tag p x) → accessible (edge r G) v) →
    ∀ v, edge r G v (tag q y) → accessible (edge r G) v from fun b c v t =>
      c v (b v t))) u) (TowerRec.accDown _ _ a))
theorem shrink (p q : Prop) (x : σ) (l : later q p) (a : good r G p x) :
    good r G q x := belowAt r G p q x x l (nec% (show q → twin r x x from
      fun _ _ => Iff.rfl)) a

def wraps (v : Prop) (x : σ) :=
  ∀ y, r y x → ∃ z, twin r y z ∧ ready G v z ∧ good r G v z
def cap (v : Prop) (x : σ) := v ∧ protects r G ∧ wraps r G v x
theorem agreeAt (a : protects r G) (v q : Prop) (y z : σ) (l : later q v)
    (e : twin r y z) (d : ready G q y) (b : ready G v z) :
    later q (twin r y z) := by
  obtain ⟨p,f,t,u⟩ := d
  obtain ⟨w,j,i,k⟩ := b
  exact implications q _ _ (both u (implications q v w l k)) (a y z e p w f t j i)
theorem capStep (v : Prop) (x : σ) (a : Node σ)
    (h : edge r G a (tag (cap r G v x) x)) : accessible (edge r G) a := by
  obtain ⟨q,y,k,t,l,d,m⟩ := elimEdge r G _ _ _ h
  subst a
  have s := now t l
  obtain ⟨z,e,b,u⟩ := s.2.2 y m
  have qv : later q v := implications _ _ _ l
    (nec% (show cap r G v x → v from And.left))
  exact belowAt r G v q z y qv (agreeAt r G s.2.1 v q y z qv e d b) u
theorem capGood (v : Prop) (x : σ) : good r G (cap r G v x) x :=
  accProgress _ _ (nec% (capStep r G v x))
def reached (x : σ) := ∃ v : Prop, v ∧ good r G v x
def useAt (z : σ) (p : Prop) := p ∧ ready G p z ∧ good r G p z
theorem useOne (t : total G) (x : σ) (h : reached r G x) :
    ∃ p, useAt r G x p := by
  obtain ⟨v,w,b⟩ := h
  obtain ⟨u,d,m⟩ := t x
  exact ⟨v ∧ u,⟨w,m⟩,⟨u,d,m,nec% (show v ∧ u → u from And.right)⟩,
    shrink r G v _ x (nec% (show v ∧ u → v from And.left)) b⟩
theorem strengthen (p q : Prop) (z : σ) (h : useAt r G z p) (l : later q p) (d : q) :
    useAt r G z q := by
  obtain ⟨_,⟨u,b,t,k⟩,m⟩ := h
  exact ⟨d,⟨u,b,t,implications _ _ _ l k⟩,shrink r G p q z l m⟩
theorem together (t : total G) (u : boundedWO) (rc : RC Prop)
    (A : Pred σ) (w : ordered A) (h : ∀ z, A z → reached r G z) :
    ∃ q : Prop, q ∧ ∀ z, A z → useAt r G z q := by
  obtain ⟨K,s⟩ := hasSelector rc
  let F := fun z p => useAt r G z p ∧ K (useAt r G z) p
  have l : ∀ z p q, A z → F z p → F z q → p = q := by
    intro z p q d g f
    obtain ⟨i,_,_,m⟩ := s _ (useOne r G t z (h z d))
    exact (m p g.2).trans (m q f.2).symm
  obtain ⟨q,d,b⟩ := boundGraph A u w F l (fun _ _ _ a => a.1.1)
  refine ⟨q,d,?_⟩
  intro z a
  obtain ⟨i,e,j,_⟩ := s _ (useOne r G t z (h z a))
  exact strengthen r G i q z e (b z i a ⟨e,j⟩) d
def sections (D : Pred σ) :=
  ∀ x, D x → ∃ A, ordered A ∧ (∀ z, A z → r z x) ∧
    ∀ y, r y x → ∃ z, A z ∧ twin r y z
theorem allReached (D : Pred σ) (a : protects r G) (t : total G)
    (u : boundedWO) (rc : RC Prop) (f : internalWF r D) (s : sections r D) :
    ∀ x, D x → reached r G x := by
  apply f (reached r G)
  intro x m h
  obtain ⟨A,w,k,j⟩ := s x m
  obtain ⟨q,d,b⟩ := together r G t u rc A w (fun z l => h z (k z l))
  refine ⟨cap r G q x,⟨d,a,?_⟩,capGood r G q x⟩
  intro y g
  obtain ⟨z,i,e⟩ := j y g
  exact ⟨z,e,(b z i).2⟩

#classicism_check read introEdge elimEdge implications incl belowAt shrink agreeAt capStep capGood useOne strengthen together allReached
#classicism_types read introEdge elimEdge implications incl belowAt shrink agreeAt capStep capGood useOne strengthen together allReached
end Classicism.OrderReach
