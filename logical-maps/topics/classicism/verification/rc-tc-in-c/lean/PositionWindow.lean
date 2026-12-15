import PositionReach
namespace Classicism.PositionWindow
open FinHist FutureRec Heights Protected Reaching LexOrder OrderReach StrongReach PositionReach
set_option linter.unusedSectionVars false
variable {σ : Type} [Ty σ]
variable (r : σ → Pred σ) (G : Patch σ)
def irr := ∀ x, ¬ r x x
def rankOrder := irr r ∧ transitive r ∧ respects r ∧
    ∀ x y, r x y ∨ twin r x y ∨ r y x
def window (c : Prop) (x : σ) :=
  ∃ p : Prop, p ∧ later c p ∧ initial r G p x
theorem narrow (c d : Prop) (x : σ) (m : later d c) (w : window r G c x) :
    window r G d x := by
  obtain ⟨p,a,k,b⟩ := w
  exact ⟨p,a,implications _ _ _ m k,b⟩
theorem inside (c : Prop) (x : σ) (w : window r G c x) : initial r G c x := by
  obtain ⟨p,_,k,b⟩ := w
  exact initMono r G p c x k b
theorem inBoth (c : Prop) (x y : σ) (w : window r G c x) (u : window r G c y) :
    ∃ p : Prop, p ∧ later c p ∧ initial r G p x ∧ initial r G p y := by
  obtain ⟨p,a,k,b⟩ := w
  obtain ⟨q,d,l,e⟩ := u
  exact ⟨p ∧ q,⟨a,d⟩,both k l,
    initMono r G p _ x (nec% (show p ∧ q → p from And.left)) b,
    initMono r G q _ y (nec% (show p ∧ q → q from And.right)) e⟩
theorem prior (o : rankOrder r) (s : strong r G) (c : Prop) (x y : σ)
    (t : later c (transitive r)) (w : window r G c x) (k : r y x) :
    ∃ z, window r G c z ∧ twin r y z := by
  obtain ⟨p,a,l,b⟩ := w
  let q := p ∧ transitive r
  have u := initMono r G p q x (nec% (show q → p from And.left)) b
  obtain ⟨z,d,e⟩ := initialSection r G q x y (nec% (show q → transitive r from And.right))
    s o.2.2.1 ⟨a,o.2.1⟩ u k
  exact ⟨z,⟨q,⟨a,o.2.1⟩,both l t,d⟩,e⟩
def code (c : Prop) (x : σ) := fragment (fun x y => r y x) c x
theorem agrees (s : strong r G) (c : Prop) (x y : σ)
    (w : window r G c x) (u : window r G c y) (e : twin r x y) :
    code r c x = code r c y := by
  obtain ⟨p,d,l,b,a⟩ := inBoth r G c x y w u
  have k := agreeAt r G s.1 p p x y (trueThere p) e (now d b.1.2) (now d a.1.2)
  exact exchange _ _ _ _ (implications c p _ l k)
theorem persistsLt (s : strong r G) (c : Prop) (x y : σ)
    (w : window r G c x) (u : window r G c y) (e : r x y) :
    later c (r x y) := by
  obtain ⟨p,d,l,b,a⟩ := inBoth r G c x y w u
  exact implications _ _ _ l (compare r G s p y x (now d a.1.2) (now d b.1.2) e)
theorem distinct (s : strong r G) (c : Prop) (x y : σ) (d : ◇ c) (k : later c (irr r))
    (w : window r G c x) (u : window r G c y) (e : r x y) :
    code r c x ≠ code r c y := by
  intro h
  have a : code r c x x := Protected.self _ c _
  rw [h] at a
  have j : later c (twin r y x) := a
  have m := nec% (show irr r → twin r y x → r x y → False from
    fun i t f => i x ((t x).mp f))
  exact not_dia_of_box_not _ (mpG (mpG (mpG (carry m) k) j)
    (persistsLt r G s c x y w u e)) d
theorem reflects (o : rankOrder r) (s : strong r G) (c : Prop) (x y : σ)
    (d : ◇ c) (k : later c (irr r)) (w : window r G c x) (u : window r G c y)
    (e : code r c x = code r c y) : twin r x y := by
  rcases o.2.2.2 x y with m|m|m
  · exact False.elim (distinct r G s c x y d k w u m e)
  · exact m
  · exact False.elim (distinct r G s c y x d k u w m e.symm)
def fieldAt (c : Prop) (i : Pred σ) := ∃ x, window r G c x ∧ code r c x = i
def before (c : Prop) (i j : Pred σ) :=
  ∃ x y, window r G c x ∧ window r G c y ∧ code r c x = i ∧ code r c y = j ∧ r x y
theorem backward (o : rankOrder r) (s : strong r G) (c : Prop) (d : ◇ c)
    (k : later c (irr r)) (i : Pred σ) (y : σ) (u : window r G c y)
    (l : before r G c i (code r c y)) :
    ∃ x, window r G c x ∧ code r c x = i ∧ r x y := by
  obtain ⟨x,z,w,v,e,f,m⟩ := l
  exact ⟨x,w,e,(reflects r G o s c z y d k v u f x).mp m⟩
theorem readsLt (o : rankOrder r) (s : strong r G) (c : Prop) (d : ◇ c)
    (k : later c (irr r)) (x y : σ) (w : window r G c x) (u : window r G c y)
    (l : before r G c (code r c x) (code r c y)) : r x y := by
  obtain ⟨z,v,e,m⟩ := backward r G o s c d k _ y u l
  exact o.2.2.1 _ _ _ (reflects r G o s c x z d k w v e.symm) m
theorem orderedWindow (o : rankOrder r) (s : strong r G) (c : Prop) (d : ◇ c)
    (k : later c (irr r)) (a : internalWF r (fun _ => True)) :
    wo (fieldAt r G c) (before r G c) := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · rintro _ ⟨x,w,rfl⟩ h
    exact o.1 x (readsLt r G o s c d k x x w w h)
  · rintro _ _ _ ⟨x,w,rfl⟩ ⟨y,u,rfl⟩ ⟨z,v,rfl⟩ h j
    exact ⟨x,z,w,v,rfl,rfl,o.2.1 _ _ _
      (readsLt r G o s c d k x y w u h) (readsLt r G o s c d k y z u v j)⟩
  · rintro _ _ ⟨x,w,rfl⟩ ⟨y,u,rfl⟩ n
    rcases o.2.2.2 x y with m|m|m
    · exact Or.inl ⟨x,y,w,u,rfl,rfl,m⟩
    · exact False.elim (n (agrees r G s c x y w u m))
    · exact Or.inr ⟨y,x,u,w,rfl,rfl,m⟩
  · intro P b
    have h : ∀ x, True → (window r G c x → P (code r c x)) := by
      apply a (fun x => window r G c x → P (code r c x))
      intro x _ j w
      apply b _ ⟨x,w,rfl⟩
      intro i l
      obtain ⟨z,v,e,m⟩ := backward r G o s c d k i x w l
      subst i
      exact j z m v
    rintro _ ⟨x,w,rfl⟩
    exact h x trivial w
def request (c : Prop) (i : Pred σ) (p : Prop) :=
  p ∧ later c p ∧ ∃ x, initial r G p x ∧ code r c x = i
theorem askAt (c : Prop) (i : Pred σ) (a : fieldAt r G c i) :
    ∃ p, request r G c i p := by
  obtain ⟨x,⟨p,h,j,k⟩,e⟩ := a
  exact ⟨p,h,j,x,k,e⟩
theorem attained (c : Prop) (w : ordered (fieldAt r G c)) (u : boundedWO) (rc : RC Prop) :
    ∃ v : Prop, v ∧ later c v ∧ ∀ i, fieldAt r G c i →
      ∃ x, initial r G v x ∧ code r c x = i := by
  obtain ⟨K,s⟩ := hasSelector rc
  let F := fun i p => request r G c i p ∧ K (request r G c i) p
  have j : ∀ i p q, fieldAt r G c i → F i p → F i q → p = q := by
    intro i p q a h k
    obtain ⟨_,_,_,l⟩ := s _ (askAt r G c i a)
    exact (l _ h.2).trans (l _ k.2).symm
  obtain ⟨q,t,b⟩ := boundGraph _ u w F j (fun _ _ _ f => f.1.1)
  refine ⟨q ∨ c,Or.inl t,nec% (show c → q ∨ c from Or.inr),?_⟩
  intro i a
  obtain ⟨p,h,k,_⟩ := s _ (askAt r G c i a)
  have m := b i p a ⟨h,k⟩
  obtain ⟨_,n,x,z,e⟩ := h
  have l : later (q ∨ c) p :=
    modal_K _ _ (modal_K _ _ (nec% (show (q → p) → (c → p) → q ∨ c → p from
      fun f g s => s.elim f g)) m) n
  exact ⟨x,initMono r G p _ x l z,e⟩
#classicism_check narrow inside inBoth prior agrees persistsLt distinct reflects backward readsLt orderedWindow askAt attained
#classicism_types narrow inside inBoth prior agrees persistsLt distinct reflects backward readsLt orderedWindow askAt attained
end Classicism.PositionWindow
