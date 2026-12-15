import Contract
namespace Classicism.Eventual
open Forest Heights FinHist FutureRec CurrentHeight AtomicJoin JoinDomain CurrentRegular
set_option linter.unusedSectionVars false
variable {ι α σ : Type} [Ty ι] [Ty α] [Ty σ]
variable (g p : Prop) (D : Pred ι)
def upper (F : ι → Pred (Tree α)) :=
  ∀ i, D i → ∃ y, ready g y ∧ later p (PersistentChain.sub (F i) (segment g y))
def lower (F : ι → Pred (Tree α)) :=
  ∀ x, ready g x → ∃ i, D i ∧ later p (F i x)
theorem sandwich (F : ι → Pred (Tree α)) (c : later p g) (k : existsAt D p)
    (l : lower g p D F) (u : upper g p D F) :
    existsAt (ready (α := α) g) p := by
  obtain ⟨S,t⟩ := k
  refine ⟨fun x => p ∧ AtomicJoin.read S F x,?_,?_⟩
  · intro x h
    obtain ⟨i,w,b⟩ := l x h
    exact both (trueThere p) (mpG (mpG (carry (nec% (show S i → F i x →
        AtomicJoin.read S F x from fun a z => ⟨i,a,z⟩))) (t.1 i w)) b)
  · intro P h
    have r : upperAt p D (fun i => PersistentChain.sub (F i) P) := by
      intro i d
      obtain ⟨y,m,o⟩ := u i d
      have b := GuardCompare.relWI c _ m.2 P (fun x q => h x (inheritCut g y x m q))
      exact mpG (mpG (carry (nec% (show PersistentChain.sub (F i) (segment g y) →
        PersistentChain.sub (segment g y) P → PersistentChain.sub (F i) P
        from fun v w x j => w x (v x j)))) o) b
    exact modal_K _ _ (nec% (show PersistentChain.sub S (fun i => PersistentChain.sub (F i) P) →
      PersistentChain.sub (fun x => p ∧ AtomicJoin.read S F x) P from
      fun v x z => z.2.elim fun i b => v i b.1 x b.2)) (t.2 _ r)

variable (r : ι → Pred ι) (J : ι → Pred (Tree α))
def monotone := ∀ i j, D i → D j → r i j →
  PersistentChain.sub (sectionOf g J i) (sectionOf g J j)
def received (i : ι) (y : Tree α) := later p (∀ z, J i z ↔ z = y)
def often := ∀ i, D i → ∃ j y, D j ∧ r i j ∧ J j y ∧ ready g y ∧ received p J j y
def viable := ∀ i, D i → later p (D i)
def edges := ∀ i j, D i → D j → r i j → later p (r i j)
theorem onRow (i : ι) (y : Tree α) (h : received p J i y) :
    later p (∀ x, sectionOf g J i x ↔ segment g y x) := by
  have w : (∀ b, J i b ↔ b = y) → ∀ x, sectionOf g J i x ↔ segment g y x := by
    intro t x
    constructor
    · rintro ⟨b,j,z⟩
      rw [(t b).mp j] at z
      exact z
    · exact fun z => ⟨y,(t y).mpr rfl,z⟩
  exact mpG (carry (nec% w)) h

theorem high (o : often g p D r J) (w : viable p D) (s : edges p D r)
    (m : later p (monotone g D r J)) : upper g p D (sectionOf g J) := by
  intro i a
  obtain ⟨j,y,b,t,_,h,l⟩ := o i a
  have inc := mpG (mpG (mpG (mpG (carry (nec% (show monotone g D r J →
    D i → D j → r i j → PersistentChain.sub (sectionOf g J i) (sectionOf g J j)
    from fun k => k i j))) m) (w i a)) (w j b)) (s i j a b t)
  refine ⟨y,h,?_⟩
  exact mpG (mpG (carry (nec% (show PersistentChain.sub (sectionOf g J i) (sectionOf g J j) →
    (∀ x, sectionOf g J j x ↔ segment g y x) → PersistentChain.sub (sectionOf g J i) (segment g y)
    from fun z d x k => (d x).mp (z x k)))) inc) (onRow g p J j y l)

theorem low (c : later p g) (j : p) (o : often g p D r J)
    (m : later p (monotone g D r J)) (k : actual g D J) :
    lower g p D (sectionOf g J) := by
  intro x a
  obtain ⟨i,y,b,l,q⟩ := k.2 x a
  obtain ⟨f,z,d,t,_,_,h⟩ := o i b
  have e := onRow g p J f z h
  have u := (now j e x).mp (now j m i f b d t x ⟨y,l,q⟩)
  exact ⟨f,d,mpG (mpG (carry (nec% (show (∀ w, sectionOf g J f w ↔ segment g z w) →
    segment g z x → sectionOf g J f x from fun n => (n x).mpr))) e)
    (GuardCompare.narrow c (stay g z x u))⟩
theorem recover (c : later p g) (j : p) (o : often g p D r J) (w : viable p D)
    (s : edges p D r) (m : later p (monotone g D r J)) (k : actual g D J)
    (t : existsAt D p) : existsAt (ready (α := α) g) p :=
  sandwich g p D (sectionOf g J) c t (low g p D r J c j o m k) (high g p D r J o w s m)
variable (K : Pred σ → Pred σ) (E : σ → Pred σ)
theorem increase (c : later p g) (j : p) (o : often g p D r J) (w : viable p D)
    (s : edges p D r) (m : later p (monotone g D r J)) (k : actual g D J)
    (t : existsAt D p) (a0 : ∃ x : σ, x = x) (v : BranchEnd.active p K E) :
    Contract.longer g p α σ :=
  Contract.larger g p K E c j (recover g p D r J c j o w s m k t) a0 v
theorem escape (c : later p g) (j : p) (w : viable p D) (s : edges p D r)
    (m : later p (monotone g D r J)) (k : actual g D J)
    (t : existsAt D p) (a0 : ∃ x : σ, x = x) (v : BranchEnd.active p K E)
    (n : ¬Contract.longer g p α σ) :
    ∃ i, D i ∧ ∀ f y, D f → r i f → J f y → ready g y → ¬received p J f y := by
  em_cases q : ∃ i, D i ∧ ∀ f y, D f → r i f → J f y → ready g y → ¬received p J f y
  · exact q
  · apply False.elim
    apply n
    apply increase g p D r J K E c j _ w s m k t a0 v
    intro i b
    em_cases l : ∃ f y, D f ∧ r i f ∧ J f y ∧ ready g y ∧ received p J f y
    · exact l
    · exact False.elim (q ⟨i,b,fun f y e z a h u => l ⟨f,y,e,z,a,h,u⟩⟩)

#classicism_check sandwich onRow high low recover increase escape
#classicism_types sandwich onRow high low recover increase escape
end Classicism.Eventual
