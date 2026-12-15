import ArrayRows
namespace Classicism.TwinFields
open FutureRec MaskTest Protected PersistentChain CoverLift FailedCell
open GuardSize LexOrder PositiveType GateWords Unavoidable Heights
set_option linter.unusedSectionVars false
variable {σ : Type} [Ty σ]
variable (E : σ → D σ) (T : D σ) (p : Prop)
def many (x : σ) := T x ∧ ∃ y, T y ∧ x ≠ y ∧ fragment E p x y
theorem symmetric (x y : σ) (a : fragment E p x y) : fragment E p y x := by
  rw [← exchange _ _ _ _ a]
  exact self E p x
theorem trans (x y z : σ) (a : fragment E p x y) (b : fragment E p y z) :
    fragment E p x z := by
  rw [exchange _ _ _ _ a]
  exact b
theorem refineMany (q : Prop) (k : later q p) (x : σ) (b : many E T p x) :
    many E T q x := by
  obtain ⟨v,y,t,d,m⟩ := b
  exact ⟨v,y,t,d,link _ _ _ k m⟩
theorem transfer (e : equivR E) (Z : D σ) (b : ¬doable E T)
    (v : ∀ x, T x → meets E Z x) : ¬doable E Z := by
  rintro ⟨Y,a,c⟩
  apply b
  refine ⟨Y,a,?_⟩
  intro x i
  obtain ⟨z,j,r⟩ := v x i
  obtain ⟨y,h,l⟩ := c z j
  exact ⟨y,h,e.2.2 _ _ _ l r⟩
def req (x z : σ) := T z ∧ fragment E p x z
variable (K : D σ → D σ)
def picks (x : σ) := T x ∧ K (req E T p x) x
theorem congrReq (x y : σ) (a : fragment E p x y) : req E T p x = req E T p y := by
  unfold req
  rw [exchange _ _ _ _ a]
theorem thin (s : Selector K) : single (fragment E p) (picks E T p K) := by
  rintro x y ⟨i,k⟩ ⟨_,l⟩ m
  rw [← congrReq _ _ _ _ _ m] at l
  obtain ⟨_,_,_,j⟩ := s (req E T p x) ⟨x,i,self E p x⟩
  exact (j x k).trans (j y l).symm
theorem within (s : Selector K) (x : σ) (d : T x) :
    ∃ y, picks E T p K y ∧ fragment E p x y := by
  obtain ⟨y,⟨t,f⟩,v,_⟩ := s (req E T p x) ⟨x,d,self E p x⟩
  rw [congrReq _ _ _ _ _ f] at v
  exact ⟨y,⟨t,v⟩,f⟩
theorem shrink (e : equivR E) (a : p) (s : Selector K) (b : ¬doable E T) :
    ¬doable E (picks E T p K) := by
  apply transfer E T e _ b
  intro x i
  obtain ⟨y,t,f⟩ := within E T p K s x i
  exact ⟨y,t,e.2.1 _ _ (implies E e p a _ _ f)⟩
def movable (x : σ) := picks E T p K x ∧ many E T p x
theorem pickedMany (s : Selector K) (x : σ) (d : many E T p x) :
    ∃ y, movable E T p K y ∧ fragment E p x y := by
  obtain ⟨y,t,f⟩ := within E T p K s x d.1
  refine ⟨y,⟨t,?_⟩,f⟩
  em_cases l : y = x
  · exact l.symm ▸ d
  · exact ⟨t.1,x,d.1,l,symmetric E p _ _ f⟩
theorem positiveMove (e : equivR E) (a : p) (s : Selector K) (b : ¬doable E (many E T p)) :
    ¬doable E (movable E T p K) := by
  apply transfer E _ e _ b
  intro x i
  obtain ⟨y,t,f⟩ := pickedMany E T p K s x i
  exact ⟨y,t,e.2.1 _ _ (implies E e p a _ _ f)⟩
def other (x y : σ) := T y ∧ x ≠ y ∧ fragment E p x y
def twin (x y : σ) := other E T p x y ∧ K (other E T p x) y
theorem pair (s : Selector K) (x : σ) (a : movable E T p K x) :
    ∃ y, twin E T p K x y ∧ ∀ z, twin E T p K x z → z = y := by
  obtain ⟨y,b,k,l⟩ := s (other E T p x) a.2.2
  exact ⟨y,⟨b,k⟩,fun z m => l z m.2⟩
theorem apart (s : Selector K) (x y : σ) (a : movable E T p K x)
    (t : twin E T p K x y) : ¬picks E T p K y :=
  fun i => t.1.2.1 (thin E T p K s x y a.1 i t.1.2.2)
theorem inj (s : Selector K) (x y z : σ) (a : movable E T p K x)
    (b : movable E T p K y) (u : twin E T p K x z) (v : twin E T p K y z) :
    x = y :=
  thin E T p K s x y a.1 b.1 (trans E p x z y u.1.2.2 (symmetric E p y z v.1.2.2))

def mobile (x : σ) := T x ∧ ∃ y, T y ∧ x ≠ y ∧ E x y
theorem needed (e : equivR E) (b : ¬doable E T) : ¬doable E (mobile E T) := by
  intro d
  apply avoid E T e b _ d
  refine ⟨fun x => T x ∧ ¬mobile E T x,?_,fun x i => ⟨x,i,e.1 x⟩⟩
  intro x y i j v
  em_cases k : x = y
  · exact k
  · exact False.elim (i.2 ⟨i.1,y,j.1,k,v⟩)
def rare := ∀ q : Prop, q → doable E (many E T q)
variable (B : D Prop)
def lone (x : σ) := T x ∧ ∀ q, B q → q → ¬many E T q x
theorem residue (e : equivR E) (b : ¬doable E T) (rc : RC (D σ))
    (r : rare E T) (o : ordered B) : ¬doable E (lone E T B) := by
  let Y := fun x => ∃ q, B q ∧ q ∧ many E T q x
  have v : doable E Y := by
    apply combine E B Y (fun q x => q ∧ many E T q x) e rc o (fun _ t => t)
    intro q _
    em_cases z : q
    · exact smaller E _ _ (r q z) (fun _ t => t.2)
    · exact ⟨fun _ => False,fun _ _ h => False.elim h,fun _ t => False.elim (z t.1)⟩
  intro d
  apply avoid E T e b _ v
  exact smaller E _ _ d (fun _ t => ⟨t.1,fun q u a m => t.2 ⟨q,u,a,m⟩⟩)
theorem rowEq (e : equivR E) (x y : σ) (m : E x y) : Q E x y :=
  fun _ => ⟨e.2.2 _ _ _ (e.2.1 _ _ m),e.2.2 _ _ _ m⟩
theorem escape (e : equivR E) (b : ¬doable E T) (rc : RC (D σ))
    (r : rare E T) (o : ordered B) :
    ∃ x y, T x ∧ T y ∧ x ≠ y ∧ E x y ∧ misses B (Q E x y) := by
  have d := residue E T B e b rc r o
  obtain ⟨x,i,y,j,k,m⟩ := occurs E _ (needed E _ e d)
  exact ⟨x,y,i.1,j.1,k,m,rowEq E e _ _ m,fun q t a v =>
    i.2 q t a ⟨i.1,y,j.1,k,v⟩⟩
theorem collision (e : equivR E) (b : ¬doable E T) (rc : RC (D σ))
    (o : ordered B) (h : enough B) : ∃ q : Prop, q ∧ ¬doable E (many E T q) := by
  em_cases k : ∃ q : Prop, q ∧ ¬doable E (many E T q)
  · exact k
  · apply False.elim
    have r : rare E T := by
      intro q a
      em_cases z : doable E (many E T q)
      · exact z
      · exact False.elim (k ⟨q,a,z⟩)
    obtain ⟨_,_,_,_,_,_,m,f⟩ := escape E T B e b rc r o
    obtain ⟨q,c,j,l⟩ := h _ m
    exact f q c j l
theorem unguarded (e : equivR E) (b : ¬doable E T) (r : rare E T) (a : p) :
    ¬doable E (fun x => mobile E T x ∧ ¬many E T p x) :=
  avoid E _ e (needed E T e b) _ (r p a)
#classicism_check symmetric trans refineMany transfer congrReq thin within shrink pickedMany positiveMove pair apart inj needed residue rowEq escape collision unguarded
#classicism_types symmetric trans refineMany transfer congrReq thin within shrink pickedMany positiveMove pair apart inj needed residue rowEq escape collision unguarded
end Classicism.TwinFields
