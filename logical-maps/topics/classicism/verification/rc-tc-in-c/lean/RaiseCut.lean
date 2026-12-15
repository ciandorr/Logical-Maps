import UniformCuts
namespace Classicism.RaiseCut
open FutureRec Heights Forest BranchEnd Latent MaskTest CutSwitch MaskClosure
open OpenCone Bisim GateWords Switches
set_option linter.unusedSectionVars false
variable {σ : Type} [Ty σ]
variable (g c : Prop) (K : (σ → Prop) → σ → Prop) (E : σ → σ → Prop)
variable (x t u : N σ)
def up (w : N σ) := prior g w u ∨ (g ∧ w = u) ∨ (prior g u x ∧ prior g w x)
def carryUp := endOf g K E (up g x u)
theorem below (k : prior g u x) (w : N σ) : up g x u w ↔ prior g w x := by
  constructor
  · rintro (h|⟨_,e⟩|⟨_,v⟩)
    · exact (forestLaws g).1 _ _ _ h k
    · exact e.symm ▸ k
    · exact v
  · exact fun v => Or.inr (Or.inr ⟨k,v⟩)
theorem ok (h : member g u) : branch g (up g x u) := by
  refine ⟨?_,?_,?_⟩
  · rintro a (v|⟨j,e⟩|⟨j,v⟩)
    · exact ⟨(priorPersistent g _ _ v).1,(priorMember g _ _ v).1,
        mpG (carry (nec% (show prior g a u → up g x u a from Or.inl)))
          (priorPersistent g _ _ v).2⟩
    · exact ⟨j,e.symm ▸ h,mpG (carry (nec% (show g ∧ a = u → up g x u a from
        fun k => Or.inr (Or.inl k)))) (both (trueThere g) (carry (necessity_of_identity _ _ e)))⟩
    · exact ⟨(priorPersistent g _ _ v).1,(priorMember g _ _ v).1,
        mpG (carry (nec% (show prior g u x ∧ prior g a x → up g x u a from
          fun k => Or.inr (Or.inr k)))) (both (priorPersistent g _ _ j).2 (priorPersistent g _ _ v).2)⟩
  · rintro a b (v|⟨_,e⟩|⟨m,v⟩) i
    · exact Or.inl ((forestLaws g).1 _ _ _ i v)
    · subst a
      exact Or.inl i
    · exact Or.inr (Or.inr ⟨m,(forestLaws g).1 _ _ _ i v⟩)
  · em_cases k : prior g u x
    · exact fun a b v w => (cutBranch g x).2.2 _ _ ((below g x u k a).mp v)
        ((below g x u k b).mp w)
    · rintro a b (v|⟨_,e⟩|⟨m,_⟩) (w|⟨_,f⟩|⟨n,_⟩) j
      · exact (cutBranch g u).2.2 a b v w j
      · subst b
        exact Or.inl v
      · exact False.elim (k n)
      · subst a
        exact Or.inr w
      · exact False.elim (j (e.trans f.symm))
      · exact False.elim (k n)
      · exact False.elim (k m)
      · exact False.elim (k m)
      · exact False.elim (k m)
theorem always (h : member g u) : □ (member g u) := by
  obtain ⟨w,r⟩ := h
  exact modal_K _ _ (nec% (show Bisim.node (base g) w = u → member g u from
    fun i => ⟨w,i⟩)) (necessity_of_identity _ _ r)
theorem describe (a0 : ∃ a : σ, a = a) (l : active g K E) (h : member g u) :
    □ (∀ w, prior g w (carryUp g K E x u) ↔ up g x u w) :=
  represents g K E _ a0 (modal_K _ _ (nec% (ok g x u)) (always g u h)) l
theorem raised (a0 : ∃ a : σ, a = a) (l : active g K E) (h : member g u) (v : g) :
    prior g u (carryUp g K E x u) :=
  (box_elim (describe g K E x u a0 l h) u).mpr (Or.inr (Or.inl ⟨v,rfl⟩))
theorem onEdge (a0 : ∃ a : σ, a = a) (l : active g K E) (h : member g u)
    (k : later c (prior g u x)) : later c (carryUp g K E x u = x) := by
  let y := carryUp g K E x u
  have r : □ (∀ w, prior g w y ↔ up g x u w) → prior g u x → y = x := by
    intro d m
    apply Forest.ext g _ _ (isRank g _ _) (priorMember g _ _ m).2
    have e : (∀ w, prior g w y ↔ up g x u w) → (g → prior g u x) →
        ∀ w, prior g w y ↔ prior g w x := by
      intro b p w
      refine ⟨fun v => ?_,fun v => ?_⟩
      · exact (below g x u (p (priorPersistent g w y v).1) w).mp ((b w).mp v)
      · exact (b w).mpr ((below g x u (p (priorPersistent g w x v).1) w).mpr v)
    exact modal_K _ _ (modal_K _ _ (nec% e) d) (priorPersistent g _ _ m).2
  exact mpG (carry (modal_K _ _ (nec% r) (modal_four _ (describe g K E x u a0 l h)))) k
theorem equivalence (a0 : ∃ a : σ, a = a) (l : active g K E) (v : g)
    (h : member g u) (d : later c g) :
    later c (prior g u x) ↔ ∃ y, prior g u y ∧ later c (y = x) := by
  refine ⟨fun k => ⟨_,raised g K E x u a0 l h v,onEdge g c K E x u a0 l h k⟩,?_⟩
  rintro ⟨y,b,r⟩
  exact mpG (mpG (carry (nec% (show y = x → prior g u y → prior g u x from
    fun e t => e ▸ t))) r) (link _ _ _ d (priorPersistent g _ _ b).2)

#classicism_check below ok always describe raised onEdge equivalence
#classicism_types below ok always describe raised onEdge equivalence
end Classicism.RaiseCut
