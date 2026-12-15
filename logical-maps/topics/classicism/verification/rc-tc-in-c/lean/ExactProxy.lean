import LabelOrder
namespace Classicism.ExactProxy
open FutureRec Heights Forest CurrentHeight MaskTest CutSwitch PersistentChain BranchTower AtomicJoin
open BranchEnd GuardChain JoinOrder ForceFit NarrowChain DenseFill PersistentOrder
set_option linter.unusedSectionVars false
variable {σ : Type} [Ty σ]
variable (g c p : Prop) (A : D (N σ)) (r : N σ → D (N σ)) (x : N σ)
variable (K : D σ → D σ) (E : σ → D σ)
def exact := ∀ P, upperAt c A P → later c (sub (segment g x) P)
def proxy := ∃ q, window g c q ∧ ∃ y : N σ, member q y ∧ later c (y = x) ∧ wi c (segment q y)
def stage := ∃ B, stages c K E B ∧ later c (x = endOf c K E B)
theorem push (w : profile g c p A r x) (a0 : ∃ a : σ, a = a) (m : member g x)
    (v : active g K E) (h : exact g c A x) :
    wi c (segment (p ∨ c) (ForceFit.endpoint g c p A r x K E)) := by
  intro P t
  let y := ForceFit.endpoint g c p A r x K E
  have l : upperAt c A P := by
    intro j b
    exact mpG (mpG (carry (nec% (show fn g c p A r x j K E = j →
       P (fn g c p A r x j K E) → P j from fun e a => e ▸ a)))
       (across g c p A r x j K E w a0 v b)) (t _ (atStart g c p A r x j K E w a0 v b))
  have e : later c ((p ∨ c) = g) :=
    mpG (mpG (carry (nec% (atCond g c p))) (carry (JoinOrder.transfer g c p w.1))) (trueThere c)
  have z : (p ∨ c) = g → y = x → sub (segment g x) P →
      ∀ i, segment (p ∨ c) y i → P i := by
    intro b j z'
    rw [b,j]
    exact z'
  exact mpG (mpG (mpG (carry (nec% z)) e) (matchAtC g c p A r x K E w a0 v m)) (h P l)
theorem fromOrdered (s : later c g) (k : □ (keeps g c)) (f : ¬c) (u : g)
    (a0 : ∃ a : σ, a = a) (v : active g K E) (m : member g x)
    (b : Reaching.boundedWO) (o : LexOrder.wo A r) (z : RC Prop) (h : eligible g c A r x)
    (l : exact g c A x) : proxy g c x := by
  obtain ⟨t,w,_,j⟩ := allAtOnce A r g b o z u
  let p := live g c A r x t
  have a : p := ⟨⟨w,j⟩,u,f,h⟩
  have d := start g c A r x t s k
  have i : exact g c (items g c A r x t) x := fun P y => l P (fun r m => y r ⟨a,m⟩)
  exact ⟨p ∨ c,⟨Or.inl a,JoinOrder.inside _ _ _ d.1,nec% (show c → p ∨ c from Or.inr)⟩,_,
    isRank _ _ _,matchAtC _ _ _ _ _ _ K E d a0 v m,push _ _ _ _ _ _ K E d a0 m v i⟩
theorem forward (s : later c g) (k : □ (keeps g c)) (f : ¬c) (u : g)
    (a0 : ∃ a : σ, a = a) (v : active g K E) (m : member g x)
    (b : Reaching.boundedWO) (z : RC Prop) (j : ◇ c) (w : stage c x K E) : proxy g c x := by
  obtain ⟨B,h,e⟩ := w
  have t := GuardCompare.narrow s v
  exact fromOrdered g c _ _ x K E s k f u a0 v m b (LabelOrder.wo c K E B a0 t) z
    (LabelOrder.eligible g c K E B x s k a0 t h e) (LabelOrder.enough g c K E B x s k a0 t
      j h e)

variable (q : Prop) (i y : N σ)
theorem fixed (a0 : ∃ a : σ, a = a) (v : active c K E)
    (l : later c (q = c)) (m : member q i) :
    later c (endOf c K E (segment c i) = i) := by
  have t := mpG (mpG (carry (nec% (show q = c → member q i → member c i from
    fun e h => e ▸ h))) l) (carry (BranchCore.keepMember q i m))
  exact mpG (mpG (mpG (carry (nec% (show (∃ a : σ, a = a) → active c K E →
    member c i → endOf c K E (segment c i) = i from fun b w => roundTrip c K E b w i)))
    (carry (SmallRank.nonempty a0))) (carry (bare v))) t
theorem least (a0 : ∃ a : σ, a = a) (v : active c K E) (s : later c q)
    (l : later c (q = c)) (w : wi c (segment q y)) :
    Lub (dom c) (Catalogue.chain c K E (segment q y) (fun i => i)) (segment c y) := by
  refine ⟨nec% (cutBranch c y),?_,?_⟩
  · rintro _ ⟨a,t,rfl⟩
    have e := fixed c K E q a a0 v l (priorMember q _ _ t).1
    have z := mpG (mpG (carry (nec% (show q = c → prior q a y → prior c a y from
      fun e h => e ▸ h))) l) (DenseCut.guardEdge q c s a y t)
    let b := endOf c K E (segment c a)
    have d : (c → prior c a y) → (c → b = a) →
        sub (BranchTower.next c K E (segment c a)) (segment c y) := by
      rintro u f j (m|⟨i,r⟩)
      · exact (forestLaws c).1 _ _ _ m (u (priorPersistent c _ _ m).1)
      · rw [r]
        change prior c b y
        rw [f i]
        exact u i
    exact modal_K _ _ (modal_K _ _ (nec% d) z) e
  · intro Q _ h
    have f : ∀ a, segment q y a → later c (Q a) := by
      intro a t
      have e := fixed c K E q a a0 v l (priorMember q _ _ t).1
      let b := endOf c K E (segment c a)
      have j := h _ ⟨a,t,rfl⟩
      exact modal_K _ _ (modal_K _ _ (nec% (show (c → b = a) →
        sub (BranchTower.next c K E (segment c a)) Q → c → Q a from
         fun m n u => n _ (Or.inr ⟨u,(m u).symm⟩))) e) j
    have j : (c → q = c) → (c → sub (segment q y) Q) → sub (segment c y) Q := by
      intro u b a t
      have k := (priorPersistent c _ _ t).1
      apply b k
      rw [u k]
      exact t
    exact modal_K _ _ (modal_K _ _ (nec% j) l) (w Q f)
theorem segmentStage (a0 : ∃ a : σ, a = a) (v : active c K E) (s : later c q)
    (l : later c (q = c)) : ∀ a : N σ, wi c (segment q a) → stages c K E (segment c a) := by
  have d : internalWF (prior (α := D σ) q) (fun a => wi c (segment q a)) :=
    BranchCore.wf _ _ (fun a b => NoLanding.inherits c q s a b) (fun a _ => wellFounded q a)
  apply d (fun a => stages c K E (segment c a))
  intro a w t
  apply limitT _ _ _ _ _ (least c K E q a a0 v s l w)
  rintro _ ⟨b,m,rfl⟩
  exact stepT _ _ _ (t b m)
theorem backward (s : later c g) (k : □ (keeps g c)) (a0 : ∃ a : σ, a = a)
    (v : active g K E) (h : proxy g c x) : stage c x K E := by
  obtain ⟨d,b,t,m,e,w⟩ := h
  have l := ChainReturn.guards g c d b.2.1 b.2.2 k
  have n := ChainReturn.guards g c c s (trueThere c) k
  have j := mpG (mpG (carry (nec% (show d = g → c = g → d = c from
    fun a u => a.trans u.symm))) l) n
  have y' := GuardCompare.narrow s v
  exact ⟨_,segmentStage c K E d a0 y' b.2.2 j t w,
    mpG (mpG (carry (nec% (show t = x → endOf c K E (segment c t) = t →
      x = endOf c K E (segment c t) from fun a u => a.symm.trans u.symm))) e)
        (fixed c K E d t a0 y' j m)⟩

#classicism_check push fromOrdered forward fixed least segmentStage backward
#classicism_types push fromOrdered forward fixed least segmentStage backward
end Classicism.ExactProxy
