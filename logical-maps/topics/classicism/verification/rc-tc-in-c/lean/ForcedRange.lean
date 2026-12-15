import DenseExact
namespace Classicism.ForcedRange
open FutureRec Heights Forest CurrentHeight MaskTest DenseCut CutSwitch
set_option linter.unusedSectionVars false
variable {α σ : Type} [Ty α] [Ty σ]
variable (r : α → D α) (x y : α)
theorem introA (h : ∀ i, r i x → accNow r i) : accNow r x :=
  fun P f => f x (fun i v => h i v P f)
theorem belowA (h : accNow r x) (t : r y x) : accNow r y := by
  have p := h (fun z => ∀ w, r w z → accNow r w) (fun _ i w d => introA r w (i w d))
  exact p y t
theorem next (h : ¬accNow r x) : ∃ i, r i x ∧ ¬accNow r i := by
  em_cases w : ∃ i, r i x ∧ ¬accNow r i
  · exact w
  · apply False.elim
    apply h
    apply introA
    intro i d
    em_cases q : accNow r i
    · exact q
    · exact False.elim (w ⟨i,d,q⟩)

variable (g c : Prop) (K : (σ → Prop) → σ → Prop) (E : σ → σ → Prop)
variable (x y a b : N σ)
def ill (z : N σ) := ¬accNow (forced g c) z
def within (x z : N σ) := later c (z = x) ∨ forced g c z x
def range (z t : N σ) := ∃ w, member g w ∧ later c (w = z) ∧ CurrentLevels.le (prior g) t w
def gap (x b : N σ) := member g b ∧ ∃ z, within g c x z ∧ ill g c z ∧ ¬range g c z b
def first (x b : N σ) :=
    gap g c x b ∧ ∀ v, gap g c x v → CurrentLevels.le (prior g) b v
def stuck (x b z : N σ) := within g c x z ∧ ill g c z ∧ ¬range g c z b
theorem move (e : later c (a = y)) (h : forced g c y x) : forced g c a x :=
  mpG (mpG (carry (nec% (show a = y → prior g y x → prior g a x from
    fun w t => w.symm ▸ t))) e) h
theorem keep (e : later c (a = x)) (h : ill g c x) : ill g c a := by
  intro w
  apply h
  apply introA
  intro i v
  exact belowA (forced g c) a i w
    (mpG (mpG (carry (nec% (show a = x → prior g i x → prior g i a from
      fun m t => m.symm ▸ t))) e) v)
theorem also (w : within g c x y) (t : forced g c a y) : forced g c a x := by
  rcases w with k|k
  · exact mpG (mpG (carry (nec% (show y = x → prior g a y → prior g a x from
      fun m v => m ▸ v))) k) t
  · exact mpG (mpG (carry (nec% ((forestLaws g).1 a y x))) t) k
theorem more (a0 : ∃ a : σ, a = a) (v : BranchEnd.active g K E) (p : g)
    (s : later c g) (t : forced g c y x) (h : range g c y a) :
    ∃ w, member g w ∧ later c (w = x) ∧ CurrentLevels.lt (prior g) a w := by
  obtain ⟨u,d,m,w⟩ := h
  obtain ⟨z,b,e⟩ := (RaiseCut.equivalence g c K E x u a0 v p d s).mp (move g c x y u m t)
  exact ⟨z,(priorMember g _ _ b).2,e,u,b,w⟩
theorem priorMissing (a0 : ∃ a : σ, a = a) (v : BranchEnd.active g K E) (p : g)
    (s : later c g) (t : forced g c y x) (h : ¬range g c x a) : ¬range g c y a := by
  intro m
  obtain ⟨w,u,j,b⟩ := more g c K E x y a a0 v p s t m
  exact h ⟨w,u,j,CurrentLevels.weak _ (ordinary g) _ _ b⟩
theorem belowStuck (a0 : ∃ a : σ, a = a) (v : BranchEnd.active g K E) (p : g)
    (s : later c g) (h : stuck g c x b y) :
    ∃ z, forced g c z y ∧ stuck g c x b z := by
  obtain ⟨z,t,u⟩ := next _ _ h.2.1
  exact ⟨z,t,Or.inr (also g c x y z h.1 t),u,priorMissing g c K E y z b a0 v p s t h.2.2⟩
theorem atLimit (a0 : ∃ a : σ, a = a) (v : BranchEnd.active g K E) (p : g)
    (s : later c g) (h : first g c x b) (l : stuck g c x b y)
    (d : member g a) (m : CurrentLevels.lt (prior g) a b) :
    ∃ w, member g w ∧ later c (w = y) ∧ CurrentLevels.lt (prior g) a w ∧
      CurrentLevels.lt (prior g) w b := by
  obtain ⟨z,t,u⟩ := belowStuck g c K E x y b a0 v p s l
  have r : range g c z a := by
    em_cases j : range g c z a
    · exact j
    · exact False.elim (CurrentLevels.excludes _ (ordinary g) _ _
        (h.2 a ⟨d,z,u.1,u.2.1,j⟩) m)
  obtain ⟨w,i,e,f⟩ := more g c K E y z a a0 v p s t r
  refine ⟨w,i,e,f,?_⟩
  rcases CurrentLevels.total _ (ordinary g) w b with d'|d'
  · exact False.elim (l.2.2 ⟨w,i,e,d'⟩)
  · exact d'

theorem selectGap (i : ill g c x) (d : member g a) (h : ¬range g c x a) :
    ∃ b, first g c x b :=
  CurrentLevels.minimum _ (ordinary g) (gap g c x)
    ⟨a,d,x,Or.inl (carry (nec% (show x = x from rfl))),i,h⟩
theorem anyMatch (a0 : ∃ a : σ, a = a) (v : BranchEnd.active g K E)
    (s : later c g) (h : forced g c y x) :
    ∃ w, member g w ∧ later c (w = y) := by
  let w := BranchEnd.endOf g K E (segment g y)
  have m : later c (member g y) :=
    mpG (carry (nec% (show prior g y x → member g y from
      fun t => (priorMember g y x t).1))) h
  have j : □ (∃ a : σ, a = a) := by
    obtain ⟨z,_⟩ := a0
    exact nec% (show ∃ a : σ, a = a from ⟨z,rfl⟩)
  have r : later c (BranchEnd.active g K E) := GuardCompare.narrow s (again v)
  exact ⟨w,isRank g _ _,mpG (mpG (mpG (carry (nec% (show (∃ a : σ, a = a) →
    BranchEnd.active g K E → member g y → w = y from fun i t => BranchEnd.roundTrip g K E i t y)))
    (carry j)) r) m⟩
theorem lowerExists (a0 : ∃ a : σ, a = a) (v : BranchEnd.active g K E) (p : g)
    (s : later c g) (h : first g c x b) :
    ∃ a, member g a ∧ CurrentLevels.lt (prior g) a b := by
  obtain ⟨y,w⟩ := h.1.2
  obtain ⟨z,t,u⟩ := belowStuck g c K E x y b a0 v p s w
  obtain ⟨a,d,e⟩ := anyMatch g c K E y z a0 v s t
  refine ⟨a,d,?_⟩
  exact (CurrentLevels.total _ (ordinary g) a b).elim
    (fun l => False.elim (u.2.2 ⟨a,d,e,l⟩)) id
theorem limitGap (a0 : ∃ a : σ, a = a) (v : BranchEnd.active g K E) (p : g)
    (s : later c g) (h : first g c x b) :
    ∀ a, member g a → CurrentLevels.lt (prior g) a b →
      ∃ w, member g w ∧ CurrentLevels.lt (prior g) a w ∧ CurrentLevels.lt (prior g) w b := by
  intro t d m
  obtain ⟨y,j⟩ := h.1.2
  obtain ⟨w,i,_,r,f⟩ := atLimit g c K E x y t b a0 v p s h j d m
  exact ⟨w,i,r,f⟩
theorem keepStuck (u : stuck g c x b y) (t : later c (a = y)) : stuck g c x b a := by
  refine ⟨u.1.elim (fun i => Or.inl ?_) (fun i => Or.inr (move g c x y a t i)),
    keep g c y a t u.2.1,?_⟩
  · exact mpG (mpG (carry (nec% (show a = y → y = x → a = x from Eq.trans))) t) i
  · rintro ⟨w,i,e,j⟩
    exact u.2.2 ⟨w,i,mpG (mpG (carry (nec% (show w = a → a = y → w = y
      from Eq.trans))) e) t,j⟩
def level (a z : N σ) :=
    member g z ∧ CurrentLevels.le (prior g) a z ∧ CurrentLevels.le (prior g) z a
def fullRange := ∀ z : N σ, ∀ i, member g i → range g c z i →
    ∃ y, level g i y ∧ later c (y = z)
theorem exactBelow (f : fullRange (σ := σ) g c) (h : first g c x b)
    (u : stuck g c x b y) (d : member g a) (m : CurrentLevels.lt (prior g) a b) :
    ∃ w, level g a w ∧ later c (w = y) ∧ stuck g c x b w := by
  have r : range g c y a := by
    em_cases j : range g c y a
    · exact j
    · exact False.elim (CurrentLevels.excludes _ (ordinary g) _ _
        (h.2 a ⟨d,y,u.1,u.2.1,j⟩) m)
  obtain ⟨w,i,e⟩ := f _ _ d r
  exact ⟨w,i,e,keepStuck g c x y w b u e⟩
theorem sameLevel (a0 : ∃ a : σ, a = a) (v : BranchEnd.active g K E) (p : g)
    (s : later c g) (f : fullRange (σ := σ) g c) (h : first g c x b)
    (d : member g a) (m : CurrentLevels.lt (prior g) a b) :
    (∃ y, level g a y ∧ stuck g c x b y) ∧
    ∀ y, stuck g c x b y → ∃ w, level g a w ∧ forced g c w y ∧ stuck g c x b w := by
  constructor
  · obtain ⟨y,j⟩ := h.1.2
    obtain ⟨w,i,_,k⟩ := exactBelow g c x y a b f h j d m
    exact ⟨w,i,k⟩
  · intro y j
    obtain ⟨z,t,u⟩ := belowStuck g c K E x y b a0 v p s j
    obtain ⟨w,i,e,k⟩ := exactBelow g c x z a b f h u d m
    exact ⟨w,i,move g c y z w e t,k⟩

#classicism_check introA belowA next move keep also more priorMissing belowStuck atLimit selectGap anyMatch lowerExists limitGap keepStuck exactBelow sameLevel
#classicism_types introA belowA next move keep also more priorMissing belowStuck atLimit selectGap anyMatch lowerExists limitGap keepStuck exactBelow sameLevel
end Classicism.ForcedRange
