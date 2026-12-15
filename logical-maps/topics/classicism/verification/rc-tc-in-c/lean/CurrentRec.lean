import RegularCut
namespace Classicism.CurrentRec
open Blocks FutureRec
set_option linter.unusedSectionVars false
variable {ι σ : Type} [Ty ι] [Ty σ]
abbrev History (ι σ : Type) := ι → σ → Prop
variable (q : ι → ι → Prop) (A : ι → Prop)
    (U : ι → History ι σ → σ → Prop)
def good (H : History ι σ) (i : ι) := ∀ x, H i x ↔ U i H x
def part (H : History ι σ) (i : ι) :=
    ∀ j, A j → j = i ∨ q j i → good U H j
def series (i : ι) (x : σ) := ∃ H, part q A U H i ∧ H i x
variable (H J : History ι σ) (i j : ι)
theorem belowPart (o : OrderLaws q A) (d : A i) (e : A j) (r : q j i)
    (h : part q A U H i) : part q A U H j := by
  intro k b t
  rcases t with t|t
  · subst k
    exact h j e (Or.inr r)
  · exact h k b (Or.inr (o.2 k j i b e d t r))
theorem agree (o : OrderLaws q A) (w : internalWF q A) (l : Local q A U) :
    ∀ i, A i → ∀ H J, part q A U H i → part q A U J i →
      ∀ x, H i x ↔ J i x := by
  apply w (fun i => ∀ H J, part q A U H i → part q A U J i →
      ∀ x, H i x ↔ J i x)
  intro i d ih H J h k x
  have p : ∀ j, A j → q j i → ∀ z, H j z ↔ J j z := by
    intro j e t
    exact ih j t H J (belowPart q A U H i j o d e t h) (belowPart q A U J i j o d e t k)
  have b := h i d (Or.inl rfl) x
  have c := k i d (Or.inl rfl) x
  exact ⟨fun r => c.mpr (l i d H J p x (b.mp r)),
    fun r => b.mpr (l i d J H (fun y a u z => (p y a u z).symm) x (c.mp r))⟩
def append (k : ι) (x : σ) :=
  (k = i ∧ U i (series q A U) x) ∨ (k ≠ i ∧ series q A U k x)
theorem prior (r : j ≠ i) (x : σ) : append q A U i j x ↔ series q A U j x :=
  ⟨fun h => h.elim (fun t => False.elim (r t.1)) And.right,fun h => Or.inr ⟨r,h⟩⟩
theorem last (x : σ) : append q A U i i x ↔ U i (series q A U) x :=
  ⟨fun h => h.elim And.right (fun t => False.elim (t.1 rfl)),fun h => Or.inl ⟨rfl,h⟩⟩
theorem transfer (l : Local q A U) (d : A j) (h : good U H j)
    (k : ∀ x, J j x ↔ H j x) (p : ∀ b, A b → q b j → ∀ x, J b x ↔ H b x) :
    good U J j := by
  intro x
  exact ⟨fun a => l j d H J (fun b e t z => (p b e t z).symm) x ((h x).mp ((k x).mp a)),
    fun a => (k x).mpr ((h x).mpr (l j d J H p x a))⟩

theorem extend (o : OrderLaws q A) (l : Local q A U) (d : A i)
    (v : ∀ j, q j i → good U (series q A U) j) : part q A U (append q A U i) i := by
  have f : ∀ k, q k i → k ≠ i := by
    intro k a e
    subst k
    exact o.1 i d a
  intro j e t
  rcases t with t|t
  · subst j
    intro x
    have b : ∀ k, A k → q k i → ∀ z, append q A U i k z ↔ series q A U k z :=
      fun k _ a => prior q A U i k (f k a)
    exact ⟨fun h => l i d _ _ (fun k a u z => (b k a u z).symm) x ((last q A U i x).mp h),
      fun h => (last q A U i x).mpr (l i d _ _ b x h)⟩
  · exact transfer q A U _ _ j l e (v j t) (prior q A U i j (f j t))
      (fun k b r => prior q A U i k (f k (o.2 k j i b e d r t)))
theorem solve (o : OrderLaws q A) (w : internalWF q A) (l : Local q A U) :
    ∀ i, A i → good U (series q A U) i := by
  apply w (good U (series q A U))
  intro i d ih
  have h := extend q A U i o l d ih
  intro x
  constructor
  · rintro ⟨G,t,p⟩
    exact (last q A U i x).mp ((agree q A U o w l i d G _ t h x).mp p)
  · exact fun r => ⟨_,h,(last q A U i x).mpr r⟩

#classicism_check belowPart agree prior last transfer extend solve
#classicism_types belowPart agree prior last transfer extend solve
end Classicism.CurrentRec
