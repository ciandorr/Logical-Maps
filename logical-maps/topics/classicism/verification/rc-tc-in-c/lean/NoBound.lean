import Unavoidable
namespace Classicism.NoBound
open Blocks Switches MaskTest Support FutureRec PersistentChain FailedCell LexOrder
open RegularCut LongWords Unavoidable OutputBlocks CoverLift
set_option linter.unusedSectionVars false
variable {β ι : Type} [Ty β] [Ty ι]
abbrev V := D Prop
def truths (p : Prop) := p
def allP (_ : Prop) := True
def off (p : Prop) : V := fun _ => ¬p
theorem inject (x y : Prop) (h : off x = off y) : x = y := by
  have q : off x = off y → (x ↔ y) := by
    intro k
    constructor
    · intro u
      em_cases v : y
      · exact v
      · have d : off y True := v
        rw [← k] at d
        exact False.elim (d u)
    · intro v
      em_cases u : x
      · exact u
      · have d : off x True := u
        rw [k] at d
        exact False.elim (d v)
  exact modalized_fregean _ _ (modal_K _ _ (nec% q) (necessity_of_identity _ _ h))
variable (E : Prop → V)
theorem boundedSet (a : everyFalse allP True) (p : Prop) (w : p) (R : V)
    (v : ∀ x, R x → □ (p → x)) : ordered R := by
  let S := small allP (True ∧ ¬p)
  have f : displays R S S (fun u _ y => off y = u) := by
    constructor
    · intro x h
      have k : (p → x) → ∀ z, off x z → allP z ∧ True ∧ ¬p :=
        fun r _ d => ⟨trivial,trivial,fun t => d (r t)⟩
      have j : S (off x) := modal_K _ _ (nec% k) (v x h)
      exact ⟨_,_,j,j,rfl⟩
    · exact fun _ _ x y _ _ l m => inject x y (l.trans m.symm)
  exact orderRange S S R _ (a p w) (a p w) f
theorem unbounded (e : equivR E) (a : everyFalse allP True) (R : V)
    (b : ¬doable E R) (p : Prop) (w : p) : ∃ x, R x ∧ ◇ (p ∧ ¬x) := by
  em_cases k : ∃ x, R x ∧ ◇ (p ∧ ¬x)
  · exact k
  · apply False.elim
    apply b
    apply fromOrder E e R
    apply boundedSet a p w
    intro x h
    have f : ¬ (p ∧ ¬x) → p → x := by
      intro l d
      em_cases z : x
      · exact z
      · exact False.elim (l ⟨d,z⟩)
    exact modal_K _ _ (nec% f) (box_not_of_not_dia _ (fun l => k ⟨x,h,l⟩))
theorem badDomain (e : equivR E) (h : ∀ x y, E x y → truths x ∨ x = y)
    (d : ¬TCFor E) : ¬doable E truths := by
  rintro ⟨Y,m,v⟩
  apply d
  apply allDone E e
  refine ⟨fun x => Y x ∨ ¬truths x,?_,?_⟩
  · rintro x y (l|l) (k|k) t
    · exact m x y l k t
    · exact (h y x (e.2.1 _ _ t)).elim (fun z => False.elim (k z)) Eq.symm
    · exact (h x y t).elim (fun z => False.elim (l z)) id
    · exact (h x y t).elim (fun z => False.elim (l z)) id
  · intro x _
    em_cases k : truths x
    · obtain ⟨y,j,z⟩ := v x k
      exact ⟨y,Or.inl j,z⟩
    · exact ⟨x,Or.inr k,e.1 x⟩

open MaskBasis SliceLift
variable (B : D β) (q : β → D β) (F : β → V → V) (g : Prop)
theorem spread (n : ¬vicinity) (f : everyFalse (tape (σ := Prop)) True)
    (a : everyFalse allP True) (rc : RC (Table (Seq Prop))) (z : RC V)
    (k : ¬restricted truths) (w : wo B q) (s : ∀ i, B i → Selector (F i)) (u : g) :
    ∃ X, small truths g X ∧ (∃ x, X x) ∧
      ∀ i, B i → ∀ p : Prop, p → ∃ x, outputs truths g F X i x ∧ ◇ (p ∧ ¬x) := by
  em_cases m : ∃ R : Prop → V,
      equivR R ∧ (∀ x y, R x y → truths x ∨ x = y) ∧ ¬TCFor R
  · obtain ⟨R,e,l,d⟩ := m
    obtain ⟨J,⟨r,o⟩,t⟩ := largeOrder n rc True trivial f
    obtain ⟨X,b,y,h⟩ := allBad R truths g J r B q F e u o
      (Lookup.overBase J truths t) z (badDomain R e l d) w s
    exact ⟨X,b,y,fun i j => unbounded R e a _ (h i j)⟩
  · apply False.elim
    apply k
    intro R e h
    em_cases j : TCFor R
    · exact j
    · exact False.elim (m ⟨R,e,h,j⟩)

#classicism_check inject boundedSet unbounded badDomain spread
#classicism_types inject boundedSet unbounded badDomain spread
end Classicism.NoBound
