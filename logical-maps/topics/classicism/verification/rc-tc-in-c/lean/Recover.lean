import CurrentRegular
namespace Classicism.Recover
open FinHist Heights Forest FutureRec CurrentHeight AtomicJoin
set_option linter.unusedSectionVars false
variable {ι α σ : Type} [Ty ι] [Ty α] [Ty σ]
variable (g : Prop) (A S : Pred ι) (F : ι → Pred α)
def image (y : Pred α) := ∃ i, S i ∧ F i = y
def hits (D : Pred (Pred α)) :=
  (∀ i, A i → D (F i)) ∧ (∀ x, D x → ∃ i, A i ∧ F i = x)
theorem transfer (D : Pred (Pred α)) (h : hull g A S) (m : hits A F D) :
    hull g D (image S F) := by
  constructor
  · intro x k
    obtain ⟨i,a,rfl⟩ := m.2 x k
    exact mpG (carry (nec% (show S i → image S F (F i) from fun t => ⟨i,t,rfl⟩)))
      (h.1 i a)
  · intro P u
    have h' := h.2 (fun i => P (F i)) (fun i a => u _ (m.1 i a))
    exact modal_K _ _ (nec% (show (∀ i, S i → P (F i)) →
      ∀ y, image S F y → P y from fun k y e =>
        e.elim fun i p => p.2 ▸ k i p.1)) h'
variable (r : ι → Pred ι) (i : ι)
def row (j : ι) := r j i
theorem accessibleHere (h : hull g A (row r i))
    (k : ∀ j, A j → accessible r j) : accessible r i :=
  accProgress r i (h.2 (accessible r) (fun j t => carry (modal_four _ (k j t))))
theorem exactTrim (h : hull g A (row r i))
    (k : ∀ j, A j → accessible r j) : hull g A (row (trim r) i) :=
  ⟨fun j t => both (h.1 j t) (carry (modal_four _ (k j t))),
    fun P e => modal_K _ _ (nec% (show (∀ j, r j i → P j) →
      ∀ j, trim r j i → P j from fun l j y => l j y.1)) (h.2 _ e)⟩
theorem imageIff (H J : ι → Pred α) (e : ∀ a, S a → H a = J a) :
    ∀ y, image S H y ↔ image S J y := by
  intro y
  constructor
  · rintro ⟨a,b,h⟩
    exact ⟨a,b,(e a b).symm.trans h⟩
  · rintro ⟨a,b,h⟩
    exact ⟨a,b,(e a b).trans h⟩
variable (K : Pred σ → Pred σ) (E : σ → Pred σ)
def step (H : ι → Tree (Pred σ)) (a : ι) :=
  BranchEnd.endOf g K E (image (row (trim r) a) H)
theorem locality : localAt (trim r) (step g r K E) :=
  fun H J a e => congrArg (BranchEnd.endOf g K E)
    (intensionality _ _ (modal_K _ _ (nec% (imageIff (row (trim r) a) H J)) e))
def run := merge (trim r) (step g r K E)
theorem equation : run g r K E i =
    BranchEnd.endOf g K E (image (row (trim r) i) (run g r K E)) :=
  recursive _ _ (nec% (trimInduction r)) (nec% (locality g r K E)) i
variable (J : ι → Pred (Tree (Pred σ))) (D : ι → Pred ι)
def showsCut (x : Tree (Pred σ)) :=
  (∀ j, D i j → ∃ y, J j y ∧ prior g y x) ∧
  (∀ y, prior g y x → ∃ j, D i j ∧ J j y)
def displays := ∀ a x, J a x →
  hull g (D a) (row r a) ∧ showsCut g a J D x
def success (x : Tree (Pred σ)) :=
  ready g x → ∀ i, J i x → accessible r i ∧ run g r K E i = x
theorem recoverStep (a0 : ∃ x : σ, x = x) (v : BranchEnd.active g K E)
    (p : displays g r J D) (x : Tree (Pred σ)) (h : ∀ y, prior g y x → success g r K E J y) :
    success g r K E J x := by
  intro a k u
  obtain ⟨l,t,q⟩ := p k x u
  have n : ∀ j, D k j → accessible r j ∧ segment g x (run g r K E j) := by
    intro j d
    obtain ⟨y,b,c⟩ := t j d
    obtain ⟨ac,e⟩ := h y c (inheritCut g x y a c) j b
    exact ⟨ac,e.symm ▸ c⟩
  have ac := fun j d => (n j d).1
  refine ⟨accessibleHere g _ r k l ac,?_⟩
  have cover : hits (D k) (run g r K E) (segment g x) := by
    refine ⟨fun j d => (n j d).2,?_⟩
    intro y b
    obtain ⟨j,d,z⟩ := q y b
    exact ⟨j,d,(h y b (inheritCut g x y a b) j z).2⟩
  have eq := AtomicJoin.unique g _ _ _
    (transfer g _ _ _ _ (exactTrim g _ r k l ac) cover) (whole g x a)
  rw [equation g r k K E,eq]
  exact BranchEnd.roundTrip g K E a0 v x a.1
theorem correct (a0 : ∃ x : σ, x = x) (v : BranchEnd.active g K E)
    (p : displays g r J D) (x : Tree (Pred σ)) : success g r K E J x :=
  BranchCore.ordinary (prior g) (wellFounded g) (success g r K E J)
    (fun y _ => recoverStep g r K E J D a0 v p y) x True.intro
def wholeDisplay :=
  (∀ i, A i → ∃ x, ready g x ∧ J i x) ∧
  (∀ x, ready g x → ∃ i, A i ∧ J i x)
theorem limit (m : g) (a0 : ∃ x : σ, x = x) (v : BranchEnd.active g K E)
    (p : displays g r J D) (w : wholeDisplay g A J) :
    ¬ hull g A S := by
  intro h
  apply impossible g (image S (run g r K E)) K E m a0 v
  apply transfer g _ _ _ _ h
  constructor
  · intro j t
    obtain ⟨x,b,u⟩ := w.1 j t
    rw [(correct g r K E J D a0 v p x b j u).2]
    exact b
  · intro x b
    obtain ⟨j,t,u⟩ := w.2 x b
    exact ⟨j,t,(correct g r K E J D a0 v p x b j u).2⟩
theorem constraint (m : g) (a0 : ∃ x : σ, x = x) (v : BranchEnd.active g K E)
    (p : displays g r J D) (w : ∀ i, A i → ∃ x, ready g x ∧ J i x)
    (h : JoinDomain.existsAt A g) :
    ∃ y, ready g y ∧ ∀ i, A i → ∀ x, ready g x → J i x → x = y ∨ prior g x y := by
  have q : ∀ i, A i → ready g (run g r K E i) := by
    intro j t
    obtain ⟨x,b,u⟩ := w j t
    rw [(correct g r K E J D a0 v p x b j u).2]
    exact b
  obtain ⟨y,b,l⟩ := CurrentRegular.bounded g A K E m a0 v _ q h
  refine ⟨y,b,?_⟩
  intro j t x a k
  have n := l j t
  rw [(correct g r K E J D a0 v p x a j k).2] at n
  exact n
#classicism_check transfer accessibleHere exactTrim imageIff locality equation recoverStep correct limit constraint
#classicism_types transfer accessibleHere exactTrim imageIff locality equation recoverStep correct limit constraint
end Classicism.Recover
