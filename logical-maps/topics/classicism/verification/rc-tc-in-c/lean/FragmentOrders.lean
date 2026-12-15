import LevelTests
namespace Classicism.FragmentOrders
open FutureRec MaskTest Protected PersistentChain TwinFields LexOrder
open RegularCut GuardSize LevelTests CurrentLevels
set_option linter.unusedSectionVars false
variable {σ : Type} [Ty σ]
abbrev Rel (σ : Type) := σ → D σ
def minimalOn (L : Rel σ) (U : D σ) :=
    ∀ S : D σ, (∃ x, U x ∧ S x) → ∃ x, U x ∧ S x ∧ ∀ y, U y → S y → ¬L y x
def order (U : D σ) (L : Rel σ) := Chain L U ∧ minimalOn L U
theorem smallerOrder (U T : D σ) (d : ∀ x, U x → T x)
    (a : ordered T) : ∃ L, order U L := by
  obtain ⟨L,o,c,w⟩ := a
  refine ⟨L,fun x y i j => c x y (d x i) (d y j),?_⟩
  rintro S ⟨z,h,k⟩
  obtain ⟨x,t,⟨u,v⟩,e⟩ := minOfWF _ _ c w (fun a => U a ∧ S a) ⟨z,d z h,h,k⟩
  refine ⟨x,u,v,?_⟩
  intro y i j b
  rcases e y (d y i) ⟨i,j⟩ with l|l
  · subst y
    exact o.1 x t b
  · exact o.1 x t (o.2 _ _ _ t (d y i) t l b)
variable (B : D Prop) (E : Rel σ) (T : D σ)
def possible := ∀ p, B p → p → ∀ x, T x → ∃ L, order (req E T p x) L
theorem localOrders (e : equivR E) (a : ∀ x, T x → ordered (fun z => T z ∧ E x z)) :
    possible B E T :=
  fun p _ h x i => smallerOrder (req E T p x) _ (fun z k =>
    ⟨k.1,implies E e p h x z k.2⟩) (a x i)
variable (K : D (Rel σ) → D (Rel σ))
def orient (p : Prop) (x y : σ) := B p ∧ p ∧ T x ∧ req E T p x y ∧
  ∃ L, K (order (req E T p x)) L ∧ L x y
theorem gives (s : Selector K) (v : possible B E T) (p : Prop) (b : B p) (h : p)
    (x : σ) (a : T x) :
    ∃ L, order (req E T p x) L ∧ ∀ y z, req E T p x y → req E T p x z →
      (orient B E T K p y z ↔ L y z) := by
  obtain ⟨L,m,k,l⟩ := s _ (v p b h x a)
  refine ⟨L,m,?_⟩
  intro y z i j
  unfold orient
  rw [← congrReq E T p x y i.2]
  constructor
  · rintro ⟨_,_,_,_,P,t,u⟩
    rw [← l _ t]
    exact u
  · exact fun t => ⟨b,h,i.1,j,L,k,t⟩
theorem separates (s : Selector K) (v : possible B E T) (e : equivR E)
    (x y : σ) (d : T x) (k : T y) (m : E x y) (a : x ≠ y) :
    separate B (orient B E T K) x y := by
  refine ⟨Q E x y,rowEq E e x y m,?_⟩
  intro p i j b
  obtain ⟨L,f,t⟩ := gives B E T K s v p i j x d
  have l : req E T p x x := ⟨d,self E p x⟩
  have r : req E T p x y := ⟨k,b⟩
  exact (f.1 _ _ l r a).elim (fun h => Or.inl ((t x y l r).mpr h))
    (fun h => Or.inr ((t y x r l).mpr h))
theorem wfAt (s : Selector K) (v : possible B E T) (p : Prop) :
    inductionR (orient B E T K p) := by
  intro P step a
  em_cases f : P a
  · exact f
  · apply False.elim
    have h : ∀ x, ¬P x → ∃ y, orient B E T K p y x ∧ ¬P y := by
      intro x l
      em_cases g : ∃ y, orient B E T K p y x ∧ ¬P y
      · exact g
      · apply False.elim
        apply l
        apply step
        intro y t
        em_cases i : P y
        · exact i
        · exact False.elim (g ⟨y,t,i⟩)
    obtain ⟨_,i,_⟩ := h a f
    have d := i.2.2.2.1.1
    obtain ⟨L,j,k⟩ := gives B E T K s v p i.1 i.2.1 a d
    obtain ⟨x,m,n,t⟩ := j.2 (fun z => ¬P z) ⟨a,⟨d,self E p a⟩,f⟩
    obtain ⟨y,l,b⟩ := h x n
    have r : req E T p a y :=
      ⟨l.2.2.1,TwinFields.trans E p a x y m.2 (symmetric E p y x l.2.2.2.1.2)⟩
    exact t y r b ((k y x r m).mp l)

#classicism_check smallerOrder localOrders gives separates wfAt
#classicism_types smallerOrder localOrders gives separates wfAt
end Classicism.FragmentOrders
