import MoveSpine
namespace Classicism.DenseFill
open FutureRec Heights Forest CurrentHeight MaskTest DenseCut CutSwitch BranchEnd
open PersistentOrder GuardChain JoinOrder ForceFit NarrowChain RegularNames
set_option linter.unusedSectionVars false
variable {σ : Type} [Ty σ]
variable (g c p : Prop) (A : D (N σ)) (r : N σ → D (N σ)) (x i : N σ)
variable (K : D σ → D σ) (E : σ → D σ)
def enough := ∀ P : D (N σ), (∀ a, A a → later c (P a)) →
   later c (∀ z, prior g z x → core c (P z))
def copy := ∃ q, window g c q ∧ ∃ y : N σ, member q y ∧ later c (y = x) ∧ sound q c y
theorem labFix (a0 : ∃ a : σ, a = a) (v : active g K E) (d : prior g i x) :
    ForceFit.label g (segment g x) (prior g) K E i = i := by
  let S := segment g x
  have u : □ (branch g S) := nec% (cutBranch g x)
  let J := lab (prior g) S K E
  have t := selectCode g K E S a0 u v
  have w := codeLegal g S J u t
  have j := modal_K _ _ (modal_K _ _ (modal_K _ _ (nec% (iso g S J)) u) t) (modal_four _ w)
  exact fixAll g S (encoded g S J) u j i d
def fn := ForceFit.label (p ∨ c) (JoinOrder.domain g c A x) (combined g c r) K E i
theorem identityAt (w : profile g c p A r x) (u : c) (a0 : ∃ a : σ, a = a)
    (v : active g K E) (d : prior g i x) : fn g c p A r x i K E = i := by
  unfold fn
  rw [atCond g c p w.1 u,relCond g c p r w.1 u w.2.1,domCond g c p A r x w.1 u w.2.2.2.1]
  exact labFix g x i K E a0 v d
theorem across (w : profile g c p A r x) (a0 : ∃ a : σ, a = a)
    (v : active g K E) (h : A i) :
    later c (fn g c p A r x i K E = i) := by
  obtain ⟨a,_⟩ := a0
  exact mpG (mpG (mpG (mpG (mpG (carry (nec% (identityAt g c p A r x i K E)))
    (carry (JoinOrder.stays g c p A r x w))) (trueThere c))
    (carry (nec% (show ∃ a : σ, a = a from ⟨a,rfl⟩)))) (carry (bare v)))
    ((box_elim w.2.2.2.2).1 i h)
theorem atStart (w : profile g c p A r x) (a0 : ∃ a : σ, a = a)
    (v : active g K E) (h : A i) :
    prior (p ∨ c) (fn g c p A r x i K E) (ForceFit.endpoint g c p A r x K E) := by
  have m := embedding _ _ _ K E (allLaws g c p A r x w) (allField g c p A r x w)
    a0 (GuardCompare.narrow (inside g c p w.1) v)
  exact (m.1 _).mpr ⟨i,Or.inl h,rfl⟩
theorem push (w : profile g c p A r x) (a0 : ∃ a : σ, a = a) (m : member g x)
    (v : active g K E) (h : enough g c A x) :
    sound (p ∨ c) c (ForceFit.endpoint g c p A r x K E) := by
  intro P t
  let y := ForceFit.endpoint g c p A r x K E
  have l : ∀ i, A i → later c (P i) := by
    intro j b
    exact mpG (mpG (carry (nec% (show fn g c p A r x j K E = j →
       P (fn g c p A r x j K E) → P j from fun e a => e ▸ a)))
       (across g c p A r x j K E w a0 v b)) (t _ (atStart g c p A r x j K E w a0 v b))
  have e : later c ((p ∨ c) = g) :=
    mpG (mpG (carry (nec% (atCond g c p))) (carry (transfer g c p w.1))) (trueThere c)
  have z : (p ∨ c) = g → y = x → (∀ i, prior g i x → core c (P i)) →
      ∀ i, prior (p ∨ c) i y → core c (P i) := by
    intro b j z'
    rw [b,j]
    exact z'
  exact mpG (mpG (mpG (carry (nec% z)) e) (matchAtC g c p A r x K E w a0 v m)) (h P l)

theorem fromOrdered (s : later c g) (k : □ (keeps g c)) (f : ¬c) (u : g)
    (a0 : ∃ a : σ, a = a) (v : active g K E) (m : member g x)
    (b : Reaching.boundedWO) (o : LexOrder.wo A r) (z : RC Prop) (h : eligible g c A r x)
    (l : enough g c A x) : copy g c x := by
  obtain ⟨t,w,_,j⟩ := allAtOnce A r g b o z u
  let p := live g c A r x t
  have a : p := ⟨⟨w,j⟩,u,f,h⟩
  have d := start g c A r x t s k
  have i : enough g c (items g c A r x t) x := fun P y => l P (fun r m => y r ⟨a,m⟩)
  exact ⟨p ∨ c,⟨Or.inl a,inside _ _ _ d.1,nec% (show c → p ∨ c from Or.inr)⟩,_,
    isRank _ _ _,matchAtC _ _ _ _ _ _ K E d a0 v m,push _ _ _ _ _ _ K E d a0 m v i⟩
open DenseSpine MoveSpine RegularCut
def earlierCode (z : N σ) := union g c x (code c z)
def complete := enough g c (earlierCode g c x) x
theorem lies (w : earlierCode g c x i) (k : □ (keeps g c)) : forced g c i x := by
  obtain ⟨q,h,j,d,e⟩ := w
  have l := fromCode c j i e
  have a := MoveSpine.translate g c q h k
  have m : q = g → j = i → prior q j x → prior g i x := by
    intro b t r
    rw [← b,← t]
    exact r
  exact mpG (mpG (mpG (carry (nec% m)) a) l) d.2.1
theorem chooseCodes (z : RC (N σ)) :
    ∃ F, tracked (union g c x) F ∧ ∀ M y, F M y → code c y = M := by
  obtain ⟨L,b⟩ := hasSelector z
  let Q := fun M (y : N σ) => code c y = M
  let F := fun M y => Q M y ∧ L (Q M) y
  refine ⟨F,⟨?_,fun _ _ _ _ _ i j => i.1.symm.trans j.1⟩,fun _ _ t => t.1⟩
  rintro M ⟨_,_,a,_,k⟩
  obtain ⟨y,t,w,e⟩ := b (Q M) ⟨a,k⟩
  exact ⟨y,⟨t,w⟩,fun j v => e j v.2⟩
theorem obtainCopy (s : later c g) (k : □ (keeps g c)) (f : ¬c) (u : g)
    (a0 : ∃ a : σ, a = a) (v : active g K E) (m : member g x)
    (b : Reaching.boundedWO) (z : RC Prop) (n : ◇ c) (t : RC (N σ))
    (l : complete g c x) : copy g c x := by
  obtain ⟨F,j,r⟩ := chooseCodes g c x t
  let U := union g c x
  let T := cmp g c x
  have o := MoveSpine.order g c x K E k a0 v n
  have w : LexOrder.wo (rangeG U F) (pushed T U F) :=
    ⟨rangeLaws T U F j o.1,rangeLinear T U F j o.2.1,rangeWF T U F j o.2.2⟩
  apply fromOrdered g c _ _ x K E s k f u a0 v m b w z
  · constructor
    · rintro i ⟨M,d,e⟩
      exact lies g c x i (by unfold earlierCode; rw [r M i e]; exact d) k
    · rintro i y _ _ ⟨M,L,_,_,e,h,a⟩
      apply (DenseSpine.compare _ _ _ _).mp
      rw [r M i e,r L y h]
      exact a.2
  · intro P j'
    apply l
    intro y d
    obtain ⟨a,i,_⟩ := j.1 _ d
    have e := fromCode c a y (r _ _ i)
    exact mpG (mpG (carry (nec% (show a = y → P a → P y from fun t w => t ▸ w))) e)
      (j' a ⟨_,d,i⟩)

#classicism_check labFix identityAt across atStart push fromOrdered lies chooseCodes obtainCopy
#classicism_types labFix identityAt across atStart push fromOrdered lies chooseCodes obtainCopy
end Classicism.DenseFill
