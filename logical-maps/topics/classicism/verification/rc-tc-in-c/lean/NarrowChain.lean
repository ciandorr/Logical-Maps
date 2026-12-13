import ChainReturn
import Contract
namespace Classicism.NarrowChain
open FutureRec Heights Forest CurrentHeight MaskTest DenseCut CutSwitch BranchEnd
open Reaching PersistentOrder GuardChain ChainReturn
set_option linter.unusedSectionVars false
variable {σ ι : Type} [Ty σ] [Ty ι]
variable (g c q p : Prop) (A : D (N σ)) (r : N σ → D (N σ)) (x y : N σ)
variable (K : D σ → D σ) (E : σ → D σ)
def reduced := ForceFit.top p (fun z => Contract.cut q p z y) (Contract.cut q p) K E
theorem field (s : later p q) :
    BranchEnd.field p (Contract.cut q p) (fun z => Contract.cut q p z y) := by
  refine ⟨fun i h => (Contract.cutLaws q p s).2.2.1 i _ h,?_⟩
  intro i j m n e
  exact ((cutBranch q y).2.2 _ _ m.2 n.2 e).imp (fun t => ⟨m.1,t⟩) (fun t => ⟨m.1,t⟩)
theorem represent (s : later p q) (u : p) (a0 : ∃ a : σ, a = a) (v : active q K E) :
    ∃ F, depicts (segment q y) (prior q) p (reduced q p y K E) F := by
  have t := ForceFit.embedding p (fun z => Contract.cut q p z y) (Contract.cut q p) K E
    (modal_K _ _ (nec% (Contract.cutLaws q p)) (bare s))
    (modal_K _ _ (nec% (field q p y)) (bare s)) a0 (GuardCompare.narrow s v)
  refine ⟨_,?_,fun i j a b d => t.2 i j ⟨u,a⟩ ⟨u,b⟩ ⟨u,d⟩⟩
  intro i
  refine (t.1 i).trans ?_
  exact ⟨fun e => e.elim fun z h => ⟨z,h.1.2,h.2⟩,fun e => e.elim fun z h => ⟨z,⟨u,h.1⟩,h.2⟩⟩
theorem equality (m : q = p) (a0 : ∃ a : σ, a = a) (v : active q K E)
    (a : member q y) : reduced q p y K E = y := by
  subst p
  have t : Contract.cut (α := D σ) q q = prior q :=
    intensionality _ _ (nec% (show ∀ i j : N σ, Contract.cut q q i j ↔ prior q i j from
      fun i j => ⟨And.right,fun l => ⟨(priorPersistent q _ _ l).1,l⟩⟩))
  unfold reduced
  rw [t]
  exact roundTrip q K E a0 v y a
theorem same (m : later c (q = p)) (a0 : ∃ a : σ, a = a) (v : active q K E)
    (a : member q y) : later c (reduced q p y K E = y) := by
  obtain ⟨b,_⟩ := a0
  exact mpG (mpG (mpG (mpG (carry (nec% (equality q p y K E))) m)
    (carry (nec% (show ∃ a : σ, a = a from ⟨b,rfl⟩))))
    (carry (bare v))) (carry (BranchCore.keepMember q y a))
def window := q ∧ later q g ∧ later c q
def atGuard := ∃ y : N σ, member q y ∧ later c (y = x) ∧ ∃ F, depicts A r q y F
theorem monotone (k : □ (keeps g c)) (a0 : ∃ a : σ, a = a) (v : active g K E)
    (b : window g c q) (d : window g c p) (s : later p q) (w : atGuard c q A r x) :
    atGuard c p A r x := by
  obtain ⟨z,a,e,F,j⟩ := w
  have l := GuardCompare.narrow b.2.1 v
  have m := guards g c q b.2.1 b.2.2 k
  have n := guards g c p d.2.1 d.2.2 k
  have t := same c q p z K E (mpG (mpG (carry (nec% (show q = g → p = g → q = p from
    fun i h => i.trans h.symm))) m) n) a0 l a
  obtain ⟨H,h⟩ := represent q p z K E s d.1 a0 l
  exact ⟨_,isRank _ _ _,mpG (mpG (carry (nec% (show reduced q p z K E = z → z = x →
    reduced q p z K E = x from Eq.trans))) t) e,_,composeDepicts p A r _ _ _ F H j h⟩

variable (J : D ι) (W : ι → D Prop)
def decreases := ∀ i, J i → ∀ r s, window g c r → window g c s → later s r → W i r → W i s
def works (t : Prop) := ∀ i, J i → (∃ q, window g c q ∧ W i q) → W i t
theorem common (s : later c g) (u : g) (b : boundedWO) (o : LexOrder.ordered J)
    (z : RC Prop) (d : decreases g c J W) :
    ∃ p, window g c p ∧ works g c J W p := by
  obtain ⟨L,l⟩ := hasSelector z
  let req := fun i q => window g c q ∧ W i q
  let R := fun i q => req i q ∧ L (req i) q
  have m : ∀ i a h, J i → R i a → R i h → a = h := by
    intro i a h _ t j
    obtain ⟨_,_,_,k⟩ := l _ ⟨a,t.1⟩
    exact (k a t.2).trans (k h j.2).symm
  obtain ⟨t,v,f⟩ := boundGraph J b o R m (fun _ _ _ k => k.1.1.1)
  let p := (g ∧ t) ∨ c
  have w : window g c p := ⟨Or.inl ⟨u,v⟩,
    modal_K _ _ (nec% (show (c → g) → p → g from fun i e => e.elim And.left i)) s,
    nec% (show c → p from Or.inr)⟩
  refine ⟨p,w,?_⟩
  intro i e a
  obtain ⟨h,j,k,_⟩ := l _ a
  have r := f i h e ⟨j,k⟩
  have n : later p h :=
    modal_K _ _ (modal_K _ _ (nec% (show (t → h) → (c → h) → p → h from
      fun m1 m2 i => i.elim (fun y => m1 y.2) m2)) r) j.1.2.2
  exact d i e h p j.1 w n j.2
variable (B : ι → D (N σ)) (t : ι → N σ → D (N σ)) (X : ι → N σ)
theorem family (s : later c g) (u : g) (b : boundedWO) (o : LexOrder.ordered J)
    (z : RC Prop) (k : □ (keeps g c)) (a0 : ∃ a : σ, a = a) (v : active g K E) :
    ∃ p, window g c p ∧ ∀ i, J i → realizes g c (B i) (t i) (X i) →
       atGuard c p (B i) (t i) (X i) := by
  let T := fun i a => atGuard c a (B i) (t i) (X i)
  have d : decreases g c J T := fun i _ q p w h l =>
    monotone g c q p _ _ _ K E k a0 v w h l
  obtain ⟨p,w,l⟩ := common g c J T s u b o z d
  refine ⟨p,w,?_⟩
  rintro i h ⟨q,a,e,j,m⟩
  exact l i h ⟨q,⟨a,e,j⟩,m⟩

#classicism_check field represent equality same monotone common family
#classicism_types field represent equality same monotone common family
end Classicism.NarrowChain
