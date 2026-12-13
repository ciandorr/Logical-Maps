import ConditionalCut
import BranchTower
namespace Classicism.RemoteTower
open FutureRec Heights Forest CurrentHeight MaskTest CutSwitch PersistentChain BranchTower AtomicJoin
set_option linter.unusedSectionVars false
variable {σ : Type} [Ty σ]
variable (c : Prop) (K : D σ → D σ) (E : σ → D σ)
variable (A B S : D (N σ))
def labels (x : N σ) := ∃ Q, stages c K E Q ∧ x = BranchEnd.endOf c K E Q
def earlier (x : N σ) := ∃ Q, stages c K E Q ∧ lt Q B ∧ x = BranchEnd.endOf c K E Q
theorem steps (a0 : ∃ a : σ, a = a) (v : BranchEnd.active c K E) :
    Steps (dom c) (BranchTower.next c K E) :=
  fun Q h => ⟨advance c K E Q a0 v h,nec% (show sub Q (BranchTower.next c K E Q)
    from fun _ u => Or.inl u)⟩
theorem branchAt (a0 : ∃ a : σ, a = a) (v : BranchEnd.active c K E)
    (h : stages c K E A) : dom c A := inside _ _ (steps c K E a0 v) h
theorem larger (a0 : ∃ a : σ, a = a) (v : BranchEnd.active c K E) (p : ◇ c)
    (h : stages c K E A) : lt A (BranchTower.next c K E A) := by
  have t := branchAt c K E A a0 v h
  refine ⟨(steps c K E a0 v _ t).2,?_⟩
  intro f
  have n := BranchEnd.represents c K E A a0 t v
  apply not_dia_of_box_not _ _ p
  exact modal_K _ _ (modal_K _ _ (nec% (show (∀ y, prior c y (BranchEnd.endOf c K E A) ↔ A y) →
    sub (BranchTower.next c K E A) A → ¬ c from
      fun u w d => strict c _ ((u _).mpr (w _ (Or.inr ⟨d,rfl⟩))))) n) f
theorem order (a0 : ∃ a : σ, a = a) (v : BranchEnd.active c K E) :
    Blocks.Minima lt (stages c K E) := by
  rintro P ⟨a,t,j⟩
  obtain ⟨b,⟨u,k⟩,l⟩ := woT _ _ (steps c K E a0 v) (fun z => stages c K E z ∧ P z)
    (fun _ i => i.1) a t ⟨t,j⟩
  refine ⟨b,u,k,?_⟩
  intro z d e
  have w := l z ⟨d,e⟩
  em_cases n : le z b
  · exact Or.inl (anti w n)
  · exact Or.inr ⟨w,n⟩
theorem law : Blocks.OrderLaws lt (stages c K E) :=
  ⟨fun _ _ e => e.2 e.1,fun _ _ _ _ _ _ i j =>
   ⟨PersistentChain.trans i.1 j.1,fun h => i.2 (PersistentChain.trans j.1 h)⟩⟩
theorem within (a0 : ∃ a : σ, a = a) (v : BranchEnd.active c K E)
    (h : stages c K E B) : upperAt c (earlier c K E B) B := by
  rintro _ ⟨Q,k,t,rfl⟩
  have f := (pivots _ _ (steps c K E a0 v) h).2 Q k t
  exact modal_K _ _ (nec% (show sub (BranchTower.next c K E Q) B →
    c → B (BranchEnd.endOf c K E Q) from fun m d => m _ (Or.inr ⟨d,rfl⟩))) f
theorem forced (a0 : ∃ a : σ, a = a) (v : BranchEnd.active c K E)
    (h : stages c K E A) (k : stages c K E B) (t : lt A B) :
    later c (prior c (BranchEnd.endOf c K E A) (BranchEnd.endOf c K E B)) := by
  have f := within c K E B a0 v k _ ⟨A,h,t,rfl⟩
  rw [← BranchEnd.cutId c K E B a0 (branchAt c K E B a0 v k) v] at f
  exact f

theorem trim (P : D (N σ)) (t : dom c A) (m : le A B) (k : le A P) :
    le A (BranchJoin.trim c P B) := by
  have j : □ (branch c A) → □ (sub A P) → sub A (BranchJoin.safe c P) := by
    intro b d x z
    exact mpG (mpG (mpG (carry (nec% (show branch c A → sub A P → A x →
      BranchJoin.belowAll c P x from fun f u w => ⟨u _ w,fun _ r => u _ (f.2.1 _ _ w r)⟩)))
        (carry b)) (carry d)) ((box_elim b).1 _ z).2.2
  have e := modal_K _ _ (modal_K _ _ (nec% j) (modal_four _ t)) (modal_four _ k)
  exact modal_K _ _ (modal_K _ _ (nec% (show sub A B → sub A (BranchJoin.safe c P) →
    sub A (BranchJoin.trim c P B) from fun u v i d => ⟨u i d,v i d⟩)) m) e
def complete := stages c K E B ∧ hull c (earlier c K E B) B
theorem subEarlier (l : le A B) : sub (earlier c K E A) (earlier c K E B) := by
  rintro x ⟨Q,t,h,d⟩
  exact ⟨Q,t,⟨PersistentChain.trans h.1 l,fun w => h.2 (PersistentChain.trans l w)⟩,d⟩
theorem wholeCut (a0 : ∃ a : σ, a = a) (v : BranchEnd.active c K E) (p : ◇ c)
    (k : stages c K E B) : hull c (earlier c K E B) B := by
  suffices complete c K E B from this.2
  apply k (complete c K E)
  constructor
  · intro Q h
    have t := stepT _ _ _ h.1
    have l := larger c K E Q a0 v p h.1
    refine ⟨t,within c K E _ a0 v t,?_⟩
    intro P u
    have w := h.2.2 P (fun i b => u i (subEarlier c K E _ _ l.1 i b))
    let y := BranchEnd.endOf c K E Q
    have e : later c (P y) := u _ ⟨Q,h.1,l,rfl⟩
    exact modal_K _ _ (modal_K _ _ (nec% (show sub Q P → (c → P y) →
      sub (BranchTower.next c K E Q) P from
       fun m n i d => d.elim (m i) (fun r => r.2.symm ▸ n r.1))) w) e
  · intro Z Q h l
    have t := limitT _ _ Z Q (fun i b => (h i b).1) l
    refine ⟨t,within c K E _ a0 v t,?_⟩
    intro P u
    have j := modal_K _ _ (nec% (BranchJoin.branchTrim c P Q)) l.1
    apply PersistentChain.trans (l.2.2 _ j _) (BranchJoin.trimBelow c P Q l.1)
    intro A m
    have d := l.2.1 A m
    exact trim c A Q P (branchAt c K E _ a0 v (h A m).1) d
      ((h A m).2.2 _ (fun i b => u _ (subEarlier c K E _ _ d i b)))

theorem dominates (a0 : ∃ a : σ, a = a) (v : BranchEnd.active c K E) (p : ◇ c)
    (k : stages c K E B) (u : upperAt c (labels c K E) S) : le B S :=
  (wholeCut c K E B a0 v p k).2 _ (by
    rintro i ⟨Q,t,_,d⟩
    exact u _ ⟨Q,t,d⟩)
theorem comparable (a0 : ∃ a : σ, a = a) (v : BranchEnd.active c K E) :
    ∀ i j, labels c K E i → labels c K E j → later c (comp c i j) := by
  rintro _ _ ⟨Q,t,rfl⟩ ⟨V,w,rfl⟩
  let i := BranchEnd.endOf c K E Q
  let j := BranchEnd.endOf c K E V
  em_cases d : Q = V
  · subst V
    exact carry (nec% (show comp c i i from Or.inl rfl))
  · rcases LexOrder.chain _ _ (order c K E a0 v) _ _ t w d with h|h
    · exact mpG (carry (nec% (show prior c i j → comp c i j from fun b => Or.inr (Or.inl b))))
        (forced c K E _ _ a0 v t w h)
    · exact mpG (carry (nec% (show prior c j i → comp c i j from fun b => Or.inr (Or.inr b))))
        (forced c K E _ _ a0 v w t h)
theorem closed (a0 : ∃ a : σ, a = a) (v : BranchEnd.active c K E) (p : ◇ c)
    (k : hull c (labels c K E) S) : dom c S := by
  have m := k.2 (member c) (by
    rintro _ ⟨Q,_,rfl⟩
    exact carry (BranchCore.keepMember c _ (isRank c _ _)))
  have d := k.2 (fun a => ∀ b, prior c b a → S b) (by
    rintro _ ⟨Q,t,rfl⟩
    have w := dominates c K E Q S a0 v p t k.1
    rw [← BranchEnd.cutId c K E Q a0 (branchAt c K E Q a0 v t) v] at w
    exact carry w)
  have l := two c _ S (comp c) k (comparable c K E a0 v)
  have i : sub S (fun _ => c) → sub S (fun a => later c (S a)) →
      sub S (member c) → sub S (fun a => ∀ b, prior c b a → S b) →
      (∀ x y, S x → S y → comp c x y) → branch c S :=
    fun u q r t z => ⟨fun a b => ⟨u a b,r a b,q a b⟩,fun a b h => t a h b,
      fun x y f j n => Or.elim (z x y f j) (fun h => False.elim (n h)) id⟩
  exact modal_K _ _ (modal_K _ _ (modal_K _ _ (modal_K _ _
    (modal_K _ _ (nec% i) (AtomicJoin.support _ _ _ k)) (keep _ _ _ k)) m) d) l
theorem impossible (a0 : ∃ a : σ, a = a) (v : BranchEnd.active c K E) (p : ◇ c) :
    ¬ JoinDomain.existsAt (labels c K E) c := by
  rintro ⟨Q,k⟩
  have t : stages c K E Q := by
    refine limitT _ _ (stages c K E) _ (fun _ h => h)
      ⟨closed c K E Q a0 v p k,fun A h => dominates c K E A Q a0 v p h k.1,?_⟩
    intro B _ u
    apply k.2
    rintro _ ⟨A,h,rfl⟩
    exact modal_K _ _ (nec% (show sub (BranchTower.next c K E A) B →
      c → B (BranchEnd.endOf c K E A) from fun m d => m _ (Or.inr ⟨d,rfl⟩)))
      (u _ (stepT _ _ _ h))
  exact (larger c K E Q a0 v p t).2
    (dominates c K E _ Q a0 v p (stepT _ _ _ t) k.1)

#classicism_check steps branchAt larger order law within forced trim subEarlier wholeCut dominates comparable closed impossible
#classicism_types steps branchAt larger order law within forced trim subEarlier wholeCut dominates comparable closed impossible
end Classicism.RemoteTower
