import ForceSwitch
namespace Classicism.JoinOrder
open FutureRec Heights Forest CurrentHeight MaskTest DenseCut CutSwitch
set_option linter.unusedSectionVars false
variable {σ : Type} [Ty σ]
variable (g c p : Prop) (A : D (N σ)) (r : N σ → D (N σ)) (x i j : N σ)
def fit := (∀ y, A y → forced g c y x) ∧ (∀ y z, r y z → forced g c y z)
def combined (y z : N σ) := r y z ∨ (c ∧ prior g y z)
def domain (y : N σ) := A y ∨ (c ∧ prior g y x)
def aside := p → g ∧ ¬c
def params := later c g ∧ □ (keeps g c) ∧ □ (aside g c p)
theorem transfer (l : params g c p) : □ (params g c p) := by
  have m : later c g → □ (keeps g c) → □ (aside g c p) → params g c p :=
    fun u v w => ⟨u,v,w⟩
  exact modal_K _ _ (modal_K _ _ (modal_K _ _ (nec% m) (bare l.1))
    (modal_four _ l.2.1)) (modal_four _ l.2.2)
theorem inside (l : params g c p) : later (p ∨ c) g :=
  modal_K _ _ (modal_K _ _ (nec% (show (c → g) → aside g c p → p ∨ c → g from
    fun u v e => e.elim (fun k => (v k).1) u)) l.1) l.2.2
theorem atCond (l : params g c p) (k : c) : (p ∨ c) = g := by
  apply modalized_fregean
  exact modal_K _ _ (modal_K _ _ (nec% (show (p ∨ c → g) → (g → c) → (p ∨ c ↔ g) from
    fun t h => ⟨t,fun u => Or.inr (h u)⟩)) (inside g c p l)) (box_elim l.2.1 k)
theorem relCond (l : params g c p) (k : c) (w : legal p r) :
    combined g c r = prior g := by
  apply intensionality
  have t : laws p r → aside g c p → (g → c) → ∀ i j, combined g c r i j ↔ prior g i j := by
    intro b d h i j
    exact ⟨fun e => e.elim (fun m => False.elim
      ((d (b.2.2.1 i j m).1).2 (h (d (b.2.2.1 i j m).1).1))) And.right,
      fun m => Or.inr ⟨h (priorPersistent g _ _ m).1,m⟩⟩
  exact modal_K _ _ (modal_K _ _ (modal_K _ _ (nec% t) w) l.2.2) (box_elim l.2.1 k)
theorem domCond (l : params g c p) (k : c) (w : □ (BranchEnd.field p r A)) :
    domain g c A x = segment g x := by
  apply intensionality
  have t : BranchEnd.field p r A → aside g c p → (g → c) →
      ∀ i, domain g c A x i ↔ prior g i x := by
    intro b d h a
    exact ⟨fun e => e.elim (fun m => False.elim
      ((d (b.1 a m).1).2 (h (d (b.1 a m).1).1))) And.right,
      fun m => Or.inr ⟨h (priorPersistent g _ _ m).1,m⟩⟩
  exact modal_K _ _ (modal_K _ _ (modal_K _ _ (nec% t) w) l.2.2) (box_elim l.2.1 k)
theorem progressStep (l : params g c p) (w : legal p r) :
    ∀ y, below r (accessible (combined g c r)) y → accessible (combined g c r) y := by
  intro y h
  apply accProgress
  have t : params g c p → legal p r → (∀ z, r z y → accessible (combined g c r) z) →
      ∀ z, combined g c r z y → accessible (combined g c r) z := by
    rintro a b f z (v|⟨u,_⟩)
    · exact f z v
    · rw [relCond g c p r a u b]
      exact wellFounded g z
  exact modal_K _ _ (modal_K _ _ (modal_K _ _ (nec% t) (transfer g c p l))
    (modal_four _ w)) h
theorem accessibleAll (l : params g c p) (w : legal p r) (h : inductionOn r) :
    ∀ y, accessible (combined g c r) y :=
  h _ (modal_K _ _ (modal_K _ _ (nec% (progressStep g c p r)) (transfer g c p l))
    (modal_four _ w))

theorem persistPair (u v : Prop) (h : later p u) (k : later c v) :
    later (p ∨ c) (u ∨ (c ∧ v)) :=
  modal_K _ _ (modal_K _ _ (nec% (show (p → u) → (c → v) → p ∨ c → u ∨ (c ∧ v) from
    fun i j e => e.elim (fun m => Or.inl (i m)) (fun m => Or.inr ⟨m,j m⟩))) h) k
theorem jointLaws (l : params g c p) (w : legal p r) (h : inductionOn r)
    (b : ∀ y z, r y z → forced g c y z) : laws (p ∨ c) (combined g c r) := by
  em_cases k : c
  · rw [atCond g c p l k,relCond g c p r l k w]
    exact forestLaws g
  · have t : ∀ i j, combined g c r i j → r i j :=
      fun _ _ v => v.elim id (fun m => False.elim (k m.1))
    have a := box_elim w
    refine ⟨fun y z i m n => Or.inl (a.1 y z i (t _ _ m) (t _ _ n)),?_,?_,
      fun y _ _ => accessibleAll g c p r l w h y⟩
    · intro i j z m n
      rcases a.2.1 i j z (t _ _ m) (t _ _ n) with e|d|d
      · exact Or.inl e
      · exact Or.inr (Or.inl (Or.inl d))
      · exact Or.inr (Or.inr (Or.inl d))
    · intro i j m
      have v := a.2.2.1 i j (t i j m)
      exact ⟨Or.inl v.1,persistPair c p _ _ v.2 (b i j (t _ _ m))⟩
theorem jointField (l : params g c p) (w : legal p r) (d : □ (BranchEnd.field p r A))
    (b : ∀ y, A y → forced g c y x) :
    BranchEnd.field (p ∨ c) (combined g c r) (domain g c A x) := by
  em_cases k : c
  · rw [atCond g c p l k,relCond g c p r l k w,domCond g c p A r x l k d]
    exact ⟨fun _ m => priorPersistent g _ _ m,(cutBranch g x).2.2⟩
  · have t : ∀ i, domain g c A x i → A i :=
      fun _ v => v.elim id (fun m => False.elim (k m.1))
    constructor
    · intro i m
      have v := (box_elim d).1 i (t i m)
      exact ⟨Or.inl v.1,persistPair c p _ _ v.2 (b i (t _ m))⟩
    · intro i j m n u
      exact ((box_elim d).2 i j (t i m) (t j n) u).imp Or.inl Or.inl

def profile := params g c p ∧ legal p r ∧ □ (inductionOn r) ∧
    □ (BranchEnd.field p r A) ∧ □ (fit g c A r x)
theorem stays (u : profile g c p A r x) : □ (profile g c p A r x) := by
  have l : params g c p → legal p r → □ (inductionOn r) → □ (BranchEnd.field p r A) →
      □ (fit g c A r x) → profile g c p A r x := fun a b d e f => ⟨a,b,d,e,f⟩
  exact modal_K _ _ (modal_K _ _ (modal_K _ _ (modal_K _ _ (modal_K _ _ (nec% l)
    (transfer g c p u.1)) (modal_four _ u.2.1)) (modal_four _ u.2.2.1))
    (modal_four _ u.2.2.2.1)) (modal_four _ u.2.2.2.2)
theorem allLaws (u : profile g c p A r x) : legal (p ∨ c) (combined g c r) :=
  modal_K _ _ (nec% (show profile g c p A r x → laws (p ∨ c) (combined g c r) from
    fun l => jointLaws g c p r l.1 l.2.1 (box_elim l.2.2.1) (box_elim l.2.2.2.2).2))
    (stays g c p A r x u)
theorem allField (u : profile g c p A r x) :
    □ (BranchEnd.field (p ∨ c) (combined g c r) (domain g c A x)) :=
  modal_K _ _ (nec% (show profile g c p A r x →
      BranchEnd.field (p ∨ c) (combined g c r) (domain g c A x) from
    fun l => jointField g c p A r x l.1 l.2.1 l.2.2.2.1 (box_elim l.2.2.2.2).1))
    (stays g c p A r x u)

#classicism_check transfer inside atCond relCond domCond progressStep accessibleAll persistPair jointLaws jointField stays allLaws allField
#classicism_types transfer inside atCond relCond domCond progressStep accessibleAll persistPair jointLaws jointField stays allLaws allField
end Classicism.JoinOrder
