import Bisim
import Heights
namespace Classicism.Forest
open FutureRec Bisim Heights
set_option linter.unusedSectionVars false
variable {α β : Type} [Ty α] [Ty β] (g : Prop)
def transitive (r : α → α → Prop) := ∀ a b c, r a b → r b c → r a c
def progress (r : α → α → Prop) := ∀ a b, r a b → accessible r a
def persistent (r : α → α → Prop) := ∀ a b, r a b → g ∧ later g (r a b)
def laws (r : α → α → Prop) := transitive r ∧ linearCuts r ∧ persistent g r ∧ progress r
def legal (r : α → α → Prop) := □ (laws g r)
abbrev Raw (α : Type) := (α → α → Prop) → α → Prop
abbrev Tree (α : Type) := Raw α → Prop
def tag (s : α → α → Prop) (a : α) : Raw α := fun r x => s = r ∧ a = x
def base (X Y : Raw α) := ∃ s a b, legal g s ∧ s a b ∧ tag s a = X ∧ tag s b = Y
def rank (s : α → α → Prop) (a : α) := node (base g) (tag s a)
def member (X : Tree α) := ∃ z, node (base g) z = X
def prior (X Y : Tree α) := edge (base g) X Y
variable (s : α → α → Prop) (a b : α)
theorem distinct {r : α → α → Prop} {x : α} (e : tag s a = tag r x) : s = r ∧ a = x := by
  have h : tag r x r x := ⟨rfl,rfl⟩
  rw [←e] at h
  exact h
theorem back : Compression.back s (base g) (tag s) := by
  rintro x y ⟨t,z,w,_,p,rfl,k⟩
  obtain ⟨rfl,rfl⟩ := distinct t w k
  exact ⟨z,p,rfl⟩
theorem baseProg : progress (base g (α := α)) := by
  rintro _ _ ⟨t,x,y,h,l,rfl,rfl⟩
  exact Compression.transport t (base g) (tag t) (nec% (back g t)) x
    ((box_elim h).2.2.2 _ _ l)
theorem baseTrans : transitive (base g (α := α)) := by
  rintro _ _ _ ⟨t,x,y,h,l,rfl,rfl⟩ ⟨u,z,w,_,d,e,rfl⟩
  obtain ⟨rfl,rfl⟩ := distinct u z e
  exact ⟨_,_,_,h,(box_elim h).1 _ _ _ l d,rfl,rfl⟩
theorem baseLinear : linearCuts (base g (α := α)) := by
  rintro _ _ _ ⟨t,x,y,h,l,rfl,rfl⟩ ⟨u,z,w,_,d,rfl,e⟩
  obtain ⟨rfl,rfl⟩ := distinct u w e
  rcases (box_elim h).2.1 _ _ _ l d with j|k|m
  · exact Or.inl (congrArg (tag _) j)
  · exact Or.inr (Or.inl ⟨_,_,_,h,k,rfl,rfl⟩)
  · exact Or.inr (Or.inr ⟨_,_,_,h,m,rfl,rfl⟩)
theorem basePersistent : persistent g (base g (α := α)) := by
  rintro _ _ ⟨t,x,y,h,l,rfl,rfl⟩
  have e := (box_elim h).2.2.1 x y l
  exact ⟨e.1,mpG (mpG (carry (nec% (show legal g t → t x y → base g (tag t x) (tag t y)
    from fun i j => ⟨_,_,_,i,j,rfl,rfl⟩))) (carry (modal_four _ h))) e.2⟩
theorem priorPersistent : persistent g (prior g (α := α)) := by
  rintro _ _ ⟨x,y,h,rfl,rfl⟩
  have e := basePersistent g x y h
  exact ⟨e.1,mpG (carry (nec% (forward (base g) x y))) e.2⟩
theorem forestLaws : laws g (prior g (α := α)) :=
  ⟨quotientTrans (base g) (baseTrans g), quotientLinear (base g) (baseLinear g),
    priorPersistent g, accessibleAll (base g) (baseProg g)⟩
theorem wellFounded : ∀ u : Tree α, accessible (prior g) u :=
  whole (base g) (nec% (baseProg (α := α) g))
theorem useInduction : inductionOn (prior g (α := α)) :=
  fun P t a => accAt (prior g) P t _ (wellFounded g a)
theorem strict (X : Tree α) : ¬prior g X X := noCycle (base g) X (baseProg g)
theorem isRank : member g (rank g s a) := ⟨_,rfl⟩
theorem rankLt (h : legal g s) (t : s a b) : prior g (rank g s a) (rank g s b) :=
  forward (base g) _ _ ⟨_,_,_,h,t,rfl,rfl⟩
theorem liftRank : Compression.back s (prior g) (rank g s) := by
  intro x y e
  obtain ⟨z,u,rfl⟩ := backward (base g) (tag s x) y e
  obtain ⟨b,v,rfl⟩ := back g s x z u
  exact ⟨b,v,rfl⟩
theorem priorMember (X Y : Tree α) (h : prior g X Y) : member g X ∧ member g Y := by
  obtain ⟨a,b,_,p,q⟩ := h
  exact ⟨⟨a,p⟩,⟨b,q⟩⟩
theorem ext (X Y : Tree α) (p : member g X) (q : member g Y)
    (h : □ (∀ z, prior g z X ↔ prior g z Y)) : X = Y := by
  obtain ⟨x,rfl⟩ := p
  obtain ⟨y,rfl⟩ := q
  exact byComparison (base g) x y h


variable (D : Tree α → Prop) (f : Tree α → Tree α)
def down := ∀ a b, D a → prior g b a → D b
def branch :=
  (∀ x, D x → g ∧ member g x ∧ later g (D x)) ∧ down g D ∧ Chain (prior g) D
def isoAt (a : Tree α) := member g (f a) ∧
  ∀ y, prior g y (f a) ↔ ∃ b, prior g b a ∧ f b = y
def fixes (a : Tree α) := D a → f a = a
theorem prevEq (a : Tree α) (u : branch g D) (e : ∀ x, D x → isoAt g f x)
    (v : D a → ∀ b, prior g b a → fixes D f b)
    (w : g → D a) : ∀ y, prior g y (f a) ↔ prior g y a := by
  have l := (forestLaws (α := α) g).2.2.1
  intro y
  constructor
  · intro t
    have d := w (l _ _ t).1
    obtain ⟨b,k,rfl⟩ := ((e a d).2 y).mp t
    rw [v d b k (u.2.1 a b d k)]
    exact k
  · intro t
    have d := w (l _ _ t).1
    exact ((e a d).2 y).mpr ⟨y,t,v d y t (u.2.1 a y d t)⟩
theorem fixStep (u : □ (branch g D)) (j : □ (∀ x, D x → isoAt g f x)) :
    ∀ a, below (prior g) (fixes D f) a → fixes D f a := by
  intro a h d
  have v := (box_elim u).1 a d
  apply ext g _ _ (box_elim j a d).1 v.2.1
  have z := modal_K _ _ (nec% (show (∀ b, prior g b a → fixes D f b) →
    D a → ∀ b, prior g b a → fixes D f b from fun x _ => x)) h
  exact modal_K _ _ (modal_K _ _ (modal_K _ _ (modal_K _ _
    (nec% (prevEq g D f a)) u) j) z) v.2.2
theorem fixAll (u : □ (branch g D)) (j : □ (∀ x, D x → isoAt g f x)) :
    ∀ a, D a → f a = a :=
  useInduction g (fixes D f) (modal_K _ _ (modal_K _ _
    (nec% (fixStep g D f)) (modal_four _ u)) (modal_four _ j))
theorem imageExact (c : Tree α) (u : □ (branch g D)) (j : □ (∀ x, D x → isoAt g f x))
    (k : ∀ y, prior g y c ↔ ∃ b, D b ∧ f b = y) :
    ∀ y, prior g y c ↔ D y := by
  intro y
  constructor
  · intro h
    obtain ⟨b,p,rfl⟩ := (k y).mp h
    rw [fixAll g D f u j b p]
    exact p
  · intro h
    exact (k y).mpr ⟨y,h,fixAll g D f u j y h⟩

theorem cutBranch (c : Tree α) : branch g (fun x => prior g x c) := by
  have t := forestLaws (α := α) g
  refine ⟨fun x h => ⟨(t.2.2.1 _ _ h).1,(priorMember g x c h).1,(t.2.2.1 _ _ h).2⟩,
    fun a b h k => t.1 _ _ _ k h,?_⟩
  intro a b l m n
  exact (t.2.1 a b c l m).elim (fun w => False.elim (n w)) id

#classicism_check distinct back baseProg baseTrans baseLinear basePersistent priorPersistent forestLaws wellFounded useInduction strict isRank rankLt liftRank priorMember ext prevEq fixStep fixAll imageExact cutBranch
#classicism_types distinct back baseProg baseTrans baseLinear basePersistent priorPersistent forestLaws wellFounded useInduction strict isRank rankLt liftRank priorMember ext prevEq fixStep fixAll imageExact cutBranch
end Classicism.Forest
