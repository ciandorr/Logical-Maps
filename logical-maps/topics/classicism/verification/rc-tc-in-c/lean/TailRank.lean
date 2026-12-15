import Segments
namespace Classicism.TailRank
open Forest Heights FinHist FutureRec CurrentHeight AtomicJoin JoinDomain CurrentRegular Eventual
set_option linter.unusedSectionVars false
variable {ι α σ : Type} [Ty ι] [Ty α] [Ty σ]
variable (g : Prop) (D : Pred ι) (r : ι → Pred ι) (J : ι → Pred (Tree α))
def after (p : Prop) (i : ι) :=
  ∀ f y, D f → r i f → J f y → ready g y → ¬received p J f y
def first (p : Prop) (i : ι) :=
  D i ∧ after g D r J p i ∧ ∀ j, D j → after g D r J p j → i = j ∨ r i j
def flat (α σ : Type) :=
  ∀ p : Prop, p → later p g → ¬Contract.longer g p α σ
theorem reverse (p q : Prop) (t : later p q) (i : ι) (e : after g D r J p i) :
    after g D r J q i :=
  fun j y d b l h w => e j y d b l h (GuardCompare.narrow t w)
theorem laterRank (p q : Prop) (t : later p q) (i j : ι)
    (h : first g D r J p i) (k : first g D r J q j) :
    j = i ∨ r j i := k.2.2 _ h.1 (reverse g D r J p q t i h.2.1)
theorem single (d : Blocks.Asym r D) (p : Prop) (i j : ι)
    (h : first g D r J p i) (k : first g D r J p j) : i = j := by
  rcases h.2.2 _ k.1 k.2.1 with m|m
  · exact m
  · rcases k.2.2 _ h.1 h.2.1 with n|n
    · exact n.symm
    · exact False.elim (d _ _ h.1 k.1 m n)
variable (K : Pred σ → Pred σ) (E : σ → Pred σ)
theorem existsRank (u : g) (w : viable g D) (s : edges g D r)
    (m : monotone g D r J) (k : actual g D J)
    (t : existsAt D g) (a0 : ∃ x : σ, x = x) (v : BranchEnd.active g K E)
    (n : flat g α σ) (h : Blocks.Minima r D) (p : Prop) (e : p) :
    ∃ i, first g D r J p i := by
  let q := p ∧ g ∧ monotone g D r J
  have z : later q g := nec% (show q → g from fun o => o.2.1)
  have f : q := ⟨e,u,m⟩
  have l := escape g q D r J K E z f (fun i b => GuardCompare.narrow z (w i b))
    (fun i j a b c => GuardCompare.narrow z (s i j a b c))
    (nec% (show q → monotone g D r J from fun o => o.2.2)) k
    (smaller D g q z t) a0 (GuardCompare.narrow z v) (n q f z)
  obtain ⟨i,b,a⟩ := l
  exact h (after g D r J p) ⟨i,b,reverse g D r J q p
    (nec% (show q → p from And.left)) i a⟩

def functional := ∀ i, D i → ∀ y, J i y → ∀ z, J i z ↔ z = y
def next := ∀ i, D i → ∃ j, D j ∧ r i j
def ordered := Blocks.Asym r D ∧ (∀ i j k, D i → D j → D k → r i j → r j k → r i k) ∧
    Chain r D
def base (B : Pred Prop) := ∀ q : Prop, q → ∃ p : Prop, B p ∧ p ∧ later p q
theorem tailBeyond (a : ordered D r) (p : Prop) (i f y) (d : D i) (b : D f)
    (l : r i f) (m : J f y) (z : ready g y) (t : received p J f y) (j : ι)
    (v : first g D r J p j) : r i j := by
  have w : ¬r j f := fun h => v.2.1 f y b h m z t
  em_cases e : i = j
  · exact False.elim (w (e ▸ l))
  · exact (a.2.2 i j d v.1 e).elim id (fun h => False.elim
      (w (a.2.1 j i f v.1 d b h l)))
theorem cofinal (a : ordered D r) (f : functional D J) (b : next D r)
    (k : actual g D J) (B : Pred Prop) (c : base B)
    (w : ∀ p : Prop, p → ∃ i, first g D r J p i) :
    ∀ i, D i → ∃ p j, B p ∧ p ∧ first g D r J p j ∧ r i j := by
  intro i d
  obtain ⟨o,t,l⟩ := b i d
  obtain ⟨y,m,z⟩ := k.1 o t
  obtain ⟨p,s,e,h⟩ := c _ (f o t y m)
  obtain ⟨j,v⟩ := w p e
  exact ⟨p,j,s,e,v,tailBeyond g D r J a p i o y d t l m z h j v⟩

theorem ranks (u : g) (w : viable g D) (s : edges g D r) (m : monotone g D r J)
    (k : actual g D J) (t : existsAt D g) (a0 : ∃ x : σ, x = x) (v : BranchEnd.active g K E)
    (n : flat g α σ) (h : Blocks.Minima r D)
    (a : ordered D r) (f : functional D J) (b : next D r) :
    ∃ L : Prop → Pred ι, (∀ p : Prop, p → ∃ i, L p i) ∧ (∀ p i, L p i → D i) ∧
      (∀ p i j, L p i → L p j → i = j) ∧
      (∀ (p q : Prop) i j, later p q → L p i → L q j → j = i ∨ r j i) ∧
      ∀ B, base B → ∀ i, D i → ∃ p j, B p ∧ p ∧ L p j ∧ r i j := by
  have z := existsRank g D r J K E u w s m k t a0 v n h
  exact ⟨first g D r J,z,fun _ _ t => t.1,single g D r J a.1,
    fun p q i j d => laterRank g D r J p q d i j,fun B c => cofinal g D r J a f b k B c z⟩

#classicism_check reverse laterRank single existsRank tailBeyond cofinal ranks
#classicism_types reverse laterRank single existsRank tailBeyond cofinal ranks
end Classicism.TailRank
