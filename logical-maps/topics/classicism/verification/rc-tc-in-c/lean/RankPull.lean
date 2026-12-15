import JointMono
namespace Classicism.RankPull
open Forest Heights FutureRec FinHist CurrentHeight ReadRank AtomicJoin JointMono JoinDomain
set_option linter.unusedSectionVars false
variable {α ι τ σ : Type} [Ty σ] [Ty α] [Ty ι] [Ty τ]
variable (p : Prop) (A D : Pred ι) (F : ι → τ) (B : Pred τ)
def hits := ∀ y, B y ↔ ∃ x, A x ∧ F x = y
def preimage (x : ι) := p ∧ D x ∧ B (F x)
theorem pull (w : wi p B) (k : steady p B) (m : later p (GuardCompare.mono D F))
    (j : hits A F B) (e : upperAt p A D) : hull p A (preimage p D F B) := by
  refine ⟨fun x d => both (trueThere p) (both (e x d) (k _ ((j _).mpr ⟨x,d,rfl⟩))),?_⟩
  intro P h
  let Q := fun y => ∀ x, D x → F x = y → P x
  have z : ∀ y, B y → later p (Q y) := by
    intro y a
    obtain ⟨x,d,rfl⟩ := (j y).mp a
    exact mpG (mpG (mpG (carry (nec% (show GuardCompare.mono D F → D x → P x →
      ∀ b, D b → F b = F x → P b from
        fun f i u b r l => (f b x r i l).symm ▸ u))) m) (e x d)) (h x d)
  exact modal_K _ _ (nec% (show (p → ∀ y, B y → Q y) →
    PersistentChain.sub (preimage p D F B) P from
    fun l x t => l t.1 _ t.2.2 _ t.2.1 rfl)) (w Q z)

variable (g q : Prop) (c d : Tree (Tree α))
def gate (x : Tree α) := member g x ∧ (q → prior q (readRank g q x) d)
def growth (α : Type) :=
  ∃ z : Tree (Tree α), ready p z ∧ hits (ready g) (readRank g p) (segment p z)
theorem inject (s : split g p q) (u : p) : GuardCompare.mono (gate g q d) (readRank g p) := by
  intro x y a b h
  exact joint g p q x s y (now u s.1) a.1 b.1
    ⟨fun _ => h,fun v => other g p q x y s.1 s.2.1 u v h d (a.2 v) (b.2 v)⟩
theorem covers
    (l : hits (ready g) (readRank g q) (segment q d)) :
    upperAt p (ready g) (gate g q d) := by
  intro x a
  have h := (l _).mpr ⟨x,a,rfl⟩
  exact both (carry (BranchCore.keepMember g x a.1))
    (carry (priorPersistent q _ _ h).2)
theorem oneSide (s : split g p q) (l : growth p g α) (r : growth q g α) :
    existsAt (ready (α := α) g) p := by
  obtain ⟨b,k,h⟩ := l
  obtain ⟨a,_,j⟩ := r
  have m := mpG (mpG (carry (nec% (inject p g q a))) (carry (againSplit g p q s)))
    (trueThere p)
  exact ⟨_,pull p _ _ _ _ k.2 (stay p b) m h (covers p g q a j)⟩
theorem reverseSplit (s : split g p q) : split g q p :=
  ⟨s.2.1,s.1,mpG (carry (nec% (show p ∨ q → q ∨ p from Or.symm)))
    s.2.2.1,s.2.2.2.2,s.2.2.2.1⟩
theorem pasteBoth (s : split g p q) (l : growth p g α) (r : growth q g α) :
    existsAt (ready (α := α) g) g :=
  JoinDomain.smaller _ _ _ s.2.2.1 ((either _ p q).mpr
    ⟨oneSide p g q s l r,oneSide q g p (reverseSplit p g q s) r l⟩)
variable (K : Pred σ → Pred σ) (E : σ → Pred σ)
theorem minimum (s : split g p q) (u : p)
    (a0 : ∃ x : σ, x = x) (w : BranchEnd.active g K E) :
    ¬ (growth p g (Pred σ) ∧ growth q g (Pred σ)) :=
  fun h => CurrentRegular.obstruction g K E (now u s.1) a0 w (pasteBoth p g q s h.1 h.2)
#classicism_check pull inject covers oneSide reverseSplit pasteBoth minimum
#classicism_types pull inject covers oneSide reverseSplit pasteBoth minimum
end Classicism.RankPull
