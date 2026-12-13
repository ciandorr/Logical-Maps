import BranchJoin
namespace Classicism.BranchTower
open Forest Heights FinHist FutureRec CurrentHeight AtomicJoin PersistentChain BranchJoin
set_option linter.unusedSectionVars false
variable {α σ : Type} [Ty α] [Ty σ] (g : Prop)
def dom (S : Pred (Tree α)) := □ (branch g S)
def good (S : Pred (Tree α)) := dom g S ∧ wi g S
variable (Z : Pred (Pred (Tree α))) (S : Pred (Tree α))
theorem inTrim (Q P : Pred (Tree α)) (h : good g Q) (w : le Q S)
    (t : upperAt g S P) : le Q (trim g P S) := by
  have j := h.2 P (fun i b => t _ (box_elim w i b))
  have k : □ (sub Q P) := modal_K _ _ (modal_K _ _
    (nec% (show branch g Q → (g → sub Q P) → sub Q P
      from fun b c i d => c (b.1 i d).1 i d)) h.1) j
  have m : □ (branch g Q) → □ (sub Q P) → sub Q (safe g P) := by
    intro b d x z
    exact mpG (mpG (mpG (carry (nec% (show branch g Q → sub Q P → Q x →
      belowAll g P x from fun c u v => ⟨u _ v,fun _ r => u _ (c.2.1 _ _ v r)⟩)))
        (carry b)) (carry d)) ((box_elim b).1 _ z).2.2
  have e := modal_K _ _ (modal_K _ _ (nec% m) (modal_four _ h.1)) (modal_four _ k)
  exact modal_K _ _ (modal_K _ _ (nec% (show sub Q S → sub Q (safe g P) →
    sub Q (trim g P S) from fun u v i d => ⟨u i d,v i d⟩)) w) e
theorem limitGood (h : ∀ Q, Z Q → good g Q) (l : Lub (dom g) Z S) : good g S := by
  refine ⟨l.1,?_⟩
  intro P p
  have d := modal_K _ _ (nec% (branchTrim g P S)) l.1
  exact carry (PersistentChain.trans (l.2.2 _ d
    (fun Q t => inTrim g S Q P (h Q t) (l.2.1 Q t) p)) (trimBelow g P S l.1))
def add (x y : Tree α) := S y ∨ (g ∧ y = x)
theorem appendBranch (x : Tree α) (m : member g x) (h : branch g S)
    (e : ∀ y, prior g y x ↔ S y) : branch g (add g S x) := by
  refine ⟨?_,?_,?_⟩
  · rintro y (k|⟨u,r⟩)
    · have t := h.1 _ k
      exact ⟨t.1,t.2.1,mpG (carry (nec% (show S y → add g S x y from Or.inl))) t.2.2⟩
    · subst y
      exact ⟨u,m,nec% (show g → add g S x x from fun z => Or.inr ⟨z,rfl⟩)⟩
  · rintro a b (w|⟨_,rfl⟩) l
    · exact Or.inl (h.2.1 a b w l)
    · exact Or.inl ((e b).mp l)
  · rintro a b (w|⟨_,p⟩) (z|⟨_,q⟩) n
    · exact h.2.2 a b w z n
    · rw [q]
      exact Or.inl ((e _).mpr w)
    · rw [p]
      exact Or.inr ((e _).mpr z)
    · exact False.elim (n (p.trans q.symm))
theorem appendWeak (x : Tree α) (u : g) (w : wi g S) : wi g (add g S x) := by
  intro P p
  have j := w P (fun i d => p i (Or.inl d))
  have k := p x (Or.inr ⟨u,rfl⟩)
  exact mpG (mpG (carry (nec% (show sub S P → P x → sub (add g S x) P from
    fun f t i d => d.elim (f i) (fun b => b.2.symm ▸ t)))) j) k
variable (K : Pred σ → Pred σ) (E : σ → Pred σ) (B : Pred (Tree (Pred σ)))
def next := add g B (BranchEnd.endOf g K E B)
def stages := T (dom g) (next g K E)
theorem advance (a0 : ∃ x : σ, x = x) (v : BranchEnd.active g K E)
    (d : dom g B) : dom g (next g K E B) := by
  let x := BranchEnd.endOf g K E B
  have t : member g x := isRank g _ _
  exact modal_K _ _ (modal_K _ _ (modal_K _ _ (nec% (appendBranch g B x))
    (BranchCore.keepMember g x t)) d) (BranchEnd.represents g K E B a0 d v)
theorem allGood (u : g) (a0 : ∃ x : σ, x = x) (v : BranchEnd.active g K E)
    (l : stages g K E B) : good g B :=
  l (good g) ⟨fun Q d => ⟨advance g K E Q a0 v d.1,appendWeak g Q _ u d.2⟩,
    fun _ _ h k => limitGood g _ _ h k⟩
variable (a b : Tree (Pred σ))
def belowSteps (Q : Pred (Tree (Pred σ))) :=
  ∃ x, prior g x a ∧ Q = next g K E (segment g x)
theorem under (a0 : ∃ x : σ, x = x) (v : BranchEnd.active g K E) (h : prior g b a) :
    le (next g K E (segment g b)) (segment g a) := by
  unfold next segment
  rw [BranchEnd.roundTrip g K E a0 v b (priorMember g _ _ h).1]
  have d : (g → prior g b a) → sub (add g (segment g b) b) (segment g a) := by
    rintro p i (k|⟨t,r⟩)
    · exact (forestLaws g).1 _ _ _ k (p (priorPersistent g _ _ k).1)
    · rw [r]
      exact p t
  exact modal_K _ _ (nec% d) (priorPersistent g _ _ h).2
theorem leastCut (a0 : ∃ x : σ, x = x) (v : BranchEnd.active g K E) (d : ready g a) :
    Lub (dom g) (belowSteps g K E a) (segment g a) := by
  refine ⟨nec% (cutBranch g a),?_,?_⟩
  · rintro _ ⟨x,h,rfl⟩
    exact under g K E a x a0 v h
  · intro Q _ t
    apply (whole g a d).2
    intro x h
    have l := t _ ⟨x,h,rfl⟩
    unfold next segment at l
    rw [BranchEnd.roundTrip g K E a0 v x (priorMember g _ _ h).1] at l
    exact modal_K _ _ (nec% (show sub (add g (segment g x) x) Q → g → Q x from
      fun j p => j x (Or.inr ⟨p,rfl⟩))) l
theorem everyCut (a0 : ∃ x : σ, x = x) (v : BranchEnd.active g K E) :
    ∀ x, ready g x → stages g K E (segment g x) := by
  have ord := BranchCore.wf (prior (α := Pred σ) g) (ready g) (inheritCut g)
    (fun x _ => wellFounded g x)
  apply ord (fun x => stages g K E (segment g x))
  intro x d t
  apply limitT _ _ _ _ _ (leastCut g K E x a0 v d)
  rintro _ ⟨y,m,rfl⟩
  exact stepT _ _ _ (t y m)
theorem characterize (u : g) (a0 : ∃ x : σ, x = x) (v : BranchEnd.active g K E) :
    stages g K E B ↔ good g B := by
  refine ⟨allGood g K E B u a0 v,?_⟩
  intro k
  let x := BranchEnd.endOf g K E B
  have l : segment g x = B := BranchEnd.cutId g K E B a0 k.1 v
  have t : ready g x := ⟨isRank g _ _,by rw [l]; exact k.2⟩
  exact l ▸ everyCut g K E a0 v x t
theorem exactly (u : g) (a0 : ∃ x : σ, x = x) (v : BranchEnd.active g K E) :
    stages g K E B ↔ ∃ x, ready g x ∧ segment g x = B := by
  constructor
  · intro z
    have t := allGood g K E B u a0 v z
    let x := BranchEnd.endOf g K E B
    have d : segment g x = B := BranchEnd.cutId g K E B a0 t.1 v
    exact ⟨x,⟨isRank g _ _,by rw [d]; exact t.2⟩,d⟩
  · rintro ⟨x,d,rfl⟩
    exact everyCut g K E a0 v x d
#classicism_check inTrim limitGood appendBranch appendWeak advance allGood under leastCut everyCut characterize exactly
#classicism_types inTrim limitGood appendBranch appendWeak advance allGood under leastCut everyCut characterize exactly
end Classicism.BranchTower
