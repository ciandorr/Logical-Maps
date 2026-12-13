import SmallRank
namespace Classicism.Catalogue
open FutureRec Heights Forest CurrentHeight MaskTest CutSwitch PersistentChain BranchTower AtomicJoin
set_option linter.unusedSectionVars false
variable {ι σ : Type} [Ty ι] [Ty σ]
variable (c : Prop) (K : D σ → D σ) (E : σ → D σ)
variable (A : D ι) (r : ι → D ι) (F : ι → N σ) (i j : ι)
def terms (x : N σ) := ∃ z, A z ∧ F z = x
def part := fun z => A z ∧ r z i
def exactAt := member c (F i) ∧ hull c (terms (part A r i) F) (segment c (F i))
def list := ∀ z, A z → exactAt c A r F z
def chain (B : D (N σ)) := ∃ z, A z ∧ B = BranchTower.next c K E (segment c (F z))
theorem under (a0 : ∃ a : σ, a = a) (v : BranchEnd.active c K E)
    (m : member c (F i)) (u : later c (prior c (F i) (F j))) :
    le (BranchTower.next c K E (segment c (F i))) (segment c (F j)) := by
  unfold BranchTower.next segment
  rw [BranchEnd.roundTrip c K E a0 v _ m]
  have d : (c → prior c (F i) (F j)) →
      sub (add c (segment c (F i)) (F i)) (segment c (F j)) := by
    rintro p k (h|⟨t,e⟩)
    · exact (forestLaws c).1 _ _ _ h (p (priorPersistent c _ _ h).1)
    · rw [e]
      exact p t
  exact modal_K _ _ (nec% d) u
theorem least (a0 : ∃ a : σ, a = a) (v : BranchEnd.active c K E)
    (w : list c A r F) (k : A i) :
    Lub (dom c) (chain c K E (part A r i) F) (segment c (F i)) := by
  refine ⟨nec% (cutBranch c (F i)),?_,?_⟩
  · rintro _ ⟨z,h,rfl⟩
    exact under c K E F z i a0 v (w z h.1).1 ((w i k).2.1 _ ⟨z,h,rfl⟩)
  · intro Q _ u
    apply (w i k).2.2
    rintro _ ⟨z,h,rfl⟩
    have t := u _ ⟨z,h,rfl⟩
    unfold BranchTower.next segment at t
    rw [BranchEnd.roundTrip c K E a0 v _ (w z h.1).1] at t
    exact modal_K _ _ (nec% (show sub (add c (segment c (F z)) (F z)) Q → c → Q (F z)
       from fun f y => f _ (Or.inr ⟨y,rfl⟩))) t
theorem recognize (a0 : ∃ a : σ, a = a) (v : BranchEnd.active c K E)
    (w : list c A r F) (l : Blocks.OrderLaws r A) (o : Blocks.Minima r A) :
    ∀ z, A z → stages c K E (segment c (F z)) := by
  apply LexOrder.induction A r l o (fun z => stages c K E (segment c (F z)))
  intro z k h
  apply limitT _ _ _ _ _ (least c K E A r F z a0 v w k)
  rintro _ ⟨b,d,rfl⟩
  exact stepT _ _ _ (h b d)
theorem strict (a0 : ∃ a : σ, a = a) (v : BranchEnd.active c K E)
    (p : ◇ c) (w : list c A r F) (e : A i) (d : A j) (t : r i j) :
    lt (segment c (F i)) (segment c (F j)) := by
  have z := (w j d).2.1 _ ⟨i,⟨e,t⟩,rfl⟩
  have m := under c K E F i j a0 v (w i e).1 z
  have k : dom c (segment c (F i)) := nec% (cutBranch c (F i))
  refine ⟨PersistentChain.trans ((RemoteTower.steps c K E a0 v _ k).2) m,?_⟩
  intro l
  apply not_dia_of_box_not _ _ p
  exact modal_K _ _ (modal_K _ _ (nec% (show sub (segment c (F j)) (segment c (F i)) →
    (c → segment c (F j) (F i)) → ¬c from fun u b f => Forest.strict c _ (u _ (b f)))) l) z

variable (B : D (N σ))
theorem initial (a0 : ∃ a : σ, a = a) (v : BranchEnd.active c K E)
    (w : list c A r F) (l : Blocks.OrderLaws r A) (o : Blocks.Minima r A)
    (k : stages c K E B) (h : A i) (u : lt B (segment c (F i))) :
    ∃ j, A j ∧ r j i ∧ B = segment c (F j) := by
  obtain ⟨z,d,b,m⟩ := o (fun j => lt B (segment c (F j))) ⟨i,h,u⟩
  em_cases f : ∃ j, A j ∧ r j z ∧ B = segment c (F j)
  · obtain ⟨j,t,r',y⟩ := f
    refine ⟨j,t,?_,y⟩
    exact (m _ h u).elim (fun e => e ▸ r') (l.2 j z i t d h r')
  · apply False.elim
    apply b.2
    apply (least c K E A r F z a0 v w d).2.2 B (RemoteTower.branchAt c K E B a0 v k)
    rintro _ ⟨j,⟨e,t⟩,rfl⟩
    have a := recognize c K E A r F a0 v w l o j e
    apply (pivots _ _ (RemoteTower.steps c K E a0 v) k).2 _ a
    have y := LexOrder.chain _ _ (RemoteTower.order c K E a0 v) _ _ k a
      (fun b => f ⟨j,e,t,b⟩)
    rcases y with y|y
    · rcases m _ e y with n|n
      · subst j
        exact False.elim (l.1 z d t)
      · exact False.elim (l.1 z d (l.2 z j z d e d n t))
    · exact y
def covers := ∀ Q, stages c K E Q → ∃ i, A i ∧ Q = segment c (F i)
theorem first (a0 : ∃ a : σ, a = a) (v : BranchEnd.active c K E) (p : ◇ c)
    (w : list c A r F) (l : Blocks.OrderLaws r A) (o : Blocks.Minima r A)
    (t : ¬covers c K E A F) :
    ∃ Q, stages c K E Q ∧ hull c (terms A F) Q := by
  let M := fun Q => ¬∃ i, A i ∧ Q = segment c (F i)
  have u : ∃ Q, stages c K E Q ∧ M Q := by
    em_cases h : ∃ Q, stages c K E Q ∧ M Q
    · exact h
    · apply False.elim
      apply t
      intro Q k
      em_cases e : ∃ i, A i ∧ Q = segment c (F i)
      · exact e
      · exact False.elim (h ⟨Q,k,e⟩)
  obtain ⟨Q,d,y,j⟩ := RemoteTower.order c K E a0 v M u
  have h := RemoteTower.wholeCut c K E Q a0 v p d
  have f : sub (terms A F) (RemoteTower.earlier c K E Q) := by
    rintro _ ⟨i,e,rfl⟩
    have n := recognize c K E A r F a0 v w l o i e
    have b := LexOrder.chain _ _ (RemoteTower.order c K E a0 v) _ _ d n
      (fun a => y ⟨i,e,a⟩)
    rcases b with k|k
    · obtain ⟨r',s,_,m⟩ := initial c K E A r F i Q a0 v w l o d e k
      exact False.elim (y ⟨r',s,m⟩)
    · exact ⟨_,n,k,(BranchEnd.roundTrip c K E a0 v _ (w i e).1).symm⟩
  refine ⟨Q,d,fun x b => h.1 _ (f x b),?_⟩
  intro P t'
  apply h.2
  rintro _ ⟨V,b,r',rfl⟩
  em_cases a : ∃ i, A i ∧ V = segment c (F i)
  · obtain ⟨i,e,rfl⟩ := a
    exact t' _ ⟨i,e,(BranchEnd.roundTrip c K E a0 v _ (w i e).1).symm⟩
  · rcases j V b a with n|n
    · subst V
      exact False.elim (r'.2 r'.1)
    · exact False.elim (r'.2 n.1)
theorem noJoin (a0 : ∃ a : σ, a = a) (v : BranchEnd.active c K E) (p : ◇ c)
    (w : list c A r F) (l : Blocks.OrderLaws r A) (o : Blocks.Minima r A) :
    covers c K E A F ↔ ¬JoinDomain.existsAt (terms A F) c := by
  constructor
  · rintro b ⟨Q,k⟩
    apply RemoteTower.impossible c K E a0 v p
    refine ⟨Q,?_,?_⟩
    · rintro _ ⟨V,h,rfl⟩
      obtain ⟨i,e,rfl⟩ := b V h
      exact k.1 _ ⟨i,e,(BranchEnd.roundTrip c K E a0 v _ (w i e).1).symm⟩
    · intro P u
      apply k.2
      rintro _ ⟨i,e,rfl⟩
      exact u _ ⟨_,recognize c K E A r F a0 v w l o i e,
        (BranchEnd.roundTrip c K E a0 v _ (w i e).1).symm⟩
  · intro n
    em_cases h : covers c K E A F
    · exact h
    · obtain ⟨Q,_,k⟩ := first c K E A r F a0 v p w l o h
      exact False.elim (n ⟨Q,k⟩)

#classicism_check under least recognize strict initial first noJoin
#classicism_types under least recognize strict initial first noJoin
end Classicism.Catalogue
