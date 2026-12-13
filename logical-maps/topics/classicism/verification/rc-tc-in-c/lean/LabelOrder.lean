import FixedRegion
namespace Classicism.LabelOrder
open FutureRec Heights Forest CurrentHeight MaskTest CutSwitch PersistentChain BranchTower AtomicJoin
open Catalogue BranchEnd RemoteTower
set_option linter.unusedSectionVars false
variable {σ : Type} [Ty σ]
variable (g c : Prop) (K : D σ → D σ) (E : σ → D σ)
variable (B Q : D (N σ)) (x y : N σ)
def down (x y : N σ) := lt (segment c x) (segment c y)
def lower (x : N σ) := ∃ A, stages c K E A ∧ lt A B ∧ x = endOf c K E A
theorem recover (a0 : ∃ a : σ, a = a) (v : active c K E) (h : stages c K E B) :
    segment c (endOf c K E B) = B :=
  cutId c K E B a0 (branchAt c K E B a0 v h) v
theorem invert (a0 : ∃ a : σ, a = a) (v : active c K E) (h : lower c K E B x) :
    stages c K E (segment c x) ∧ lt (segment c x) B ∧ x = endOf c K E (segment c x) := by
  obtain ⟨A,t,l,rfl⟩ := h
  rw [recover c K E A a0 v t]
  exact ⟨t,l,rfl⟩
theorem minima (a0 : ∃ a : σ, a = a) (v : active c K E) :
    Blocks.Minima (down c) (lower c K E B) := by
  rintro P ⟨u,t,d⟩
  have h := invert c K E B u a0 v t
  let L := fun Q => lt Q B ∧ P (endOf c K E Q)
  have i : L (segment c u) := ⟨h.2.1,by rw [← h.2.2]; exact d⟩
  obtain ⟨Q,k,⟨w,r⟩,m⟩ := RemoteTower.order c K E a0 v L ⟨_,h.1,i⟩
  refine ⟨_,⟨Q,k,w,rfl⟩,r,?_⟩
  intro z j p
  have e := invert c K E B z a0 v j
  rcases m _ e.1 ⟨e.2.1,by rw [← e.2.2]; exact p⟩ with f|f
  · exact Or.inl ((congrArg (endOf c K E) f).trans e.2.2.symm)
  · right
    unfold down
    rw [recover c K E Q a0 v k]
    exact f
def rel := LexOrder.trim (lower c K E B) (down c)
theorem wo (a0 : ∃ a : σ, a = a) (v : active c K E) :
    LexOrder.wo (lower c K E B) (rel c K E B) := by
  have m := minima c K E B a0 v
  have d : Blocks.OrderLaws (down c) (lower c K E B) :=
    ⟨fun _ _ e => e.2 e.1,fun _ _ _ _ _ _ i j =>
      ⟨PersistentChain.trans i.1 j.1,fun h => i.2 (PersistentChain.trans j.1 h)⟩⟩
  refine ⟨⟨fun i a t => d.1 i a t.2,fun i j k a b e t u =>
    ⟨a,d.2 i j k a b e t.2 u.2⟩⟩,?_,LexOrder.induction _ _ d m⟩
  intro i j a b h
  exact (LexOrder.chain _ _ m _ _ a b h).imp (fun k => ⟨a,k⟩) (fun k => ⟨b,k⟩)
theorem eligible (s : later c g) (k : □ (keeps g c))
    (a0 : ∃ a : σ, a = a) (v : active c K E) (h : stages c K E B)
    (e : later c (x = endOf c K E B)) :
    GuardChain.eligible g c (lower c K E B) (rel c K E B) x := by
  have l := ChainReturn.guards g c c s (trueThere c) k
  constructor
  · rintro _ ⟨A,t,j,rfl⟩
    let y := endOf c K E A
    exact mpG (mpG (mpG (carry (nec% (show c = g → x = endOf c K E B →
      prior c y (endOf c K E B) → prior g y x from
        fun u w d => by rw [w,← u]; exact d))) l) e) (RemoteTower.forced c K E A B a0 v t h j)
  · rintro i j ⟨A,t,_,rfl⟩ ⟨V,w,_,rfl⟩ m
    have d := m.2
    unfold down at d
    rw [recover c K E A a0 v t,recover c K E V a0 v w] at d
    let z := endOf c K E A
    let y := endOf c K E V
    exact mpG (mpG (carry (nec% (show c = g → prior c z y → prior g z y from
      fun u r => u ▸ r))) l) (RemoteTower.forced c K E A V a0 v t w d)

theorem enough (s : later c g) (k : □ (keeps g c))
    (a0 : ∃ a : σ, a = a) (v : active c K E) (p : ◇ c) (h : stages c K E B)
    (e : later c (x = endOf c K E B)) (P : D (N σ))
    (w : upperAt c (lower c K E B) P) : later c (sub (segment g x) P) := by
  have t := (wholeCut c K E B a0 v p h).2 P w
  rw [← recover c K E B a0 v h] at t
  have f : c = g → x = endOf c K E B → sub (segment c (endOf c K E B)) P →
      sub (segment g x) P := by
    intro l q j
    rw [q,← l]
    exact j
  exact mpG (mpG (mpG (carry (nec% f)) (ChainReturn.guards g c c s (trueThere c) k)) e) (carry t)

#classicism_check recover invert minima wo eligible enough
#classicism_types recover invert minima wo eligible enough
end Classicism.LabelOrder
