import BothTests
namespace Classicism.SharedCut
open FutureRec Forest Heights Uniform UniformForest CurrentHeight Overlap BothTests MaskTest CutSwitch
set_option linter.unusedSectionVars false
variable {ι α σ : Type} [Ty ι] [Ty α] [Ty σ] (g : Prop)
def shared (x : Tree α) := part g (permanent g) x
def closed (x : Tree α) := plus g (segment g x) x
variable (x y : Tree α)
theorem branched : branch (α := α) g (shared g) :=
  reduced g _ (stablePart g).1
theorem stays (h : shared g x) : later g (shared g x) := ((branched g).1 _ h).2.2
theorem priorSmall (h : shared g x) : small g (segment g x) := by
  refine ⟨h.2.2.2,?_⟩
  exact mpG (carry (nec% (show ready g x → tight g (segment g x) from
    fun i => ⟨stay g x,i.2⟩))) h.1.2.2
theorem belongs (u : g) (m : member g x) (d : small g (segment g x)) : shared g x :=
  ⟨⟨u,m,mpG (mpG (carry (nec% (show member g x → tight g (segment g x) → ready g x from
    fun i t => ⟨i,t.2⟩))) (carry (BranchCore.keepMember _ _ m))) d.2⟩,⟨u,m,d.1⟩⟩
theorem complete (h : shared g x) : small g (closed g x) := plusSmall g _ x (priorSmall g x h)
theorem closedIn (h : shared g x) (t : closed g x y) : shared g y :=
  t.elim (fun k => (branched g).2.1 _ _ h k) (fun e => e.2.symm ▸ h)
theorem againClosed (h : shared g x) : branch g (closed g x) :=
  BranchTower.appendBranch g _ _ h.1.2.1 (cutBranch g x) (fun _ => Iff.rfl)
variable (A : D ι) (H : ι → D (Tree α))
def good := ∀ a, A a → ∃ y, shared g y ∧ H a = closed g y
def update (i : ι) (z : Tree α) := g ∧ A i ∧ H i z
def out := total A (update g A H)
theorem rowEq (d : steady g A) (t : good g A H) (i : ι) (h : A i) :
    ∃ y, shared g y ∧ H i = closed g y ∧ update g A H i = closed g y := by
  obtain ⟨z,m,e⟩ := t _ h
  refine ⟨z,m,e,intensionality _ _ ?_⟩
  have f : H i = closed g z → (g → A i) → ∀ w, update g A H i w ↔ closed g z w := by
    intro r b w
    unfold update
    rw [r]
    exact ⟨fun a => a.2.2,fun a => ⟨a.elim (fun l => (priorPersistent g _ _ l).1) And.left,
      b (a.elim (fun l => (priorPersistent g _ _ l).1) And.left),a⟩⟩
  exact modal_K _ _ (modal_K _ _ (nec% f) (necessity_of_identity _ _ e)) (d i h)
theorem allRows (d : steady g A) (t : good g A H) : rows g A (update g A H) := by
  intro i h
  obtain ⟨z,m,_,j⟩ := rowEq g A H d t i h
  rw [j]
  exact complete g z m
theorem smallOut (d : small g A) (t : later g (good g A H)) : small g (out g A H) :=
  BothTests.sum g A _ d (mpG (mpG (carry (nec% (allRows g A H)))
    (mpG (carry (nec% (show tight g A → steady g A from And.left))) d.2)) t)

theorem within (t : g → good g A H) (w : out g A H x) : shared g x := by
  obtain ⟨i,a,u,_,f⟩ := w
  obtain ⟨z,j,m⟩ := t u i a
  rw [m] at f
  exact closedIn g _ _ j f
theorem lower (t : g → good g A H) (w : out g A H x) (e : prior g y x) :
    out g A H y := by
  obtain ⟨i,a,u,_,f⟩ := w
  obtain ⟨z,j,m⟩ := t u i a
  refine ⟨i,a,u,a,?_⟩
  rw [m] at f ⊢
  exact (againClosed g z j).2.1 x y f e
theorem branchOf (t : g → good g A H) (w : g → tight g (out g A H)) :
    branch g (out g A H) := by
  refine ⟨?_,fun i j => lower g i j A H t,?_⟩
  · intro z b
    have h := within g z A H t b
    exact ⟨h.1.1,h.1.2.1,(w h.1.1).1 z b⟩
  · exact fun i j e f => (branched g).2.2 i j (within g i A H t e) (within g j A H t f)
theorem branchOut (d : small g A) (t : later g (good g A H)) : □ (branch g (out g A H)) :=
  modal_K _ _ (modal_K _ _ (nec% (branchOf g A H)) t) (smallOut g A H d t).2
variable (B : ι → D (N σ)) (K : D σ → D σ) (E : σ → D σ)
def bound := BranchEnd.endOf g K E (out g A B)
theorem bounded (u : g) (a0 : ∃ a : σ, a = a) (v : BranchEnd.active g K E)
    (d : small g A) (t : later g (good g A B)) : shared g (bound g A B K E) := by
  apply belongs g (bound g A B K E) u (isRank _ _ _)
  have m : segment g (bound g A B K E) = out g A B :=
    BranchEnd.cutId g K E _ a0 (branchOut g A B d t) v
  rw [m]
  exact smallOut g A B d t
theorem bounds (u : g) (a0 : ∃ a : σ, a = a) (v : BranchEnd.active g K E)
    (d : small g A) (t : later g (good g A B)) (i : ι) (h : A i) (z : N σ)
    (e : B i = closed g z) : prior g z (bound g A B K E) := by
  apply (box_elim (BranchEnd.represents g K E _ a0 (branchOut g A B d t) v) z).mpr
  refine ⟨i,h,u,h,?_⟩
  rw [e]
  exact Or.inr ⟨u,rfl⟩
theorem advance (u : g) (a0 : ∃ a : σ, a = a) (v : BranchEnd.active g K E)
    (z : N σ) (h : shared g z) : ∃ b, shared g b ∧ prior g z b := by
  have k : □ (branch g (closed g z)) := by
    have e : (g → shared g z) → branch g (closed g z) := by
      intro i
      em_cases a : g
      · exact againClosed g z (i a)
      · have f : ∀ j, closed g z j → False := fun j l =>
          a (l.elim (fun y => (priorPersistent g _ _ y).1) And.left)
        exact ⟨fun j l => False.elim (f j l),fun j _ l => False.elim (f j l),
          fun j _ l => False.elim (f j l)⟩
    exact modal_K _ _ (nec% e) (stays g z h)
  let b := BranchEnd.endOf g K E (closed g z)
  have j : segment g b = closed g z := BranchEnd.cutId g K E _ a0 k v
  refine ⟨b,belongs g _ u (isRank _ _ _) (by rw [j]; exact complete g z h),?_⟩
  exact (box_elim (BranchEnd.represents g K E _ a0 k v) z).mpr (Or.inr ⟨u,rfl⟩)
theorem bottom (u : g) (a0 : ∃ a : σ, a = a) (v : BranchEnd.active g K E) :
    ∃ z : N σ, shared g z := by
  let b := BranchEnd.endOf g K E FinHist.nilH
  have h := nec% (show branch (α := D σ) g FinHist.nilH from
    ⟨fun _ k => False.elim k,fun _ _ k => False.elim k,fun _ _ k => False.elim k⟩)
  have j : segment g b = FinHist.nilH := BranchEnd.cutId g K E _ a0 h v
  exact ⟨b,belongs g b u (isRank _ _ _) (by rw [j]; exact BothTests.zero g)⟩

#classicism_check branched stays priorSmall belongs complete closedIn againClosed rowEq allRows smallOut within lower branchOf branchOut bounded bounds advance bottom
#classicism_types branched stays priorSmall belongs complete closedIn againClosed rowEq allRows smallOut within lower branchOf branchOut bounded bounds advance bottom
end Classicism.SharedCut
