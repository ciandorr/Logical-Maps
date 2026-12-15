import SignCover
namespace Classicism.SignMeet
open Heights Uniform FinHist CriticalCut SignCover
set_option linter.unusedSectionVars false
variable {α : Type} [Ty α] (g r c : Prop) (D P Y : Pred α)
def signs := ∀ i, D i → (P i → later g (c → P i)) ∧ (¬P i → later g (c → ¬P i))
def sameHere := ∀ i, D i → (P i ↔ Y i)
def event := r ∧ sameHere D P Y
def bounds := later g (c → r) ∧ signs g c D P
def greatest := bounds g r c D P ∧ ∀ q, bounds g r q D P → later g (q → c)
theorem determines (a : signs g c D P) : each D (fixedAt g c P) := by
  intro i h
  em_cases k : P i
  · exact Or.inl ((a i h).1 k)
  · exact Or.inr ((a i h).2 k)
theorem eventTrue (v : r) (h : sameHere D P Y) : event r D P Y := ⟨v,h⟩
theorem tests (d : steady g D) (s : exactOn g D Y)
    (h : sameHere D P Y) : bounds g r (event r D P Y) D P := by
  refine ⟨carry (nec% (show event r D P Y → r from And.left)),?_⟩
  intro i t
  constructor
  · intro y
    have f : D i → Y i → event r D P Y → P i :=
      fun j b e => (e.2 i j).mpr b
    exact mpG (mpG (carry (nec% f)) (d i t)) ((s i t).1 ((h i t).mp y))
  · intro y
    have f : D i → ¬Y i → event r D P Y → ¬P i :=
      fun j b e z => b ((e.2 i j).mp z)
    exact mpG (mpG (carry (nec% f)) (d i t)) ((s i t).2 (fun z => y ((h i t).mpr z)))
theorem onBits (s : exactOn g D Y) (h : sameHere D P Y) (a : signs g c D P)
    (i : α) (t : D i) : later g (c → (P i ↔ Y i)) := by
  em_cases b : P i
  · have e : (c → P i) → Y i → c → (P i ↔ Y i) :=
      fun z m u => ⟨fun _ => m,fun _ => z u⟩
    exact mpG (mpG (carry (nec% e)) ((a i t).1 b)) ((s i t).1 ((h i t).mp b))
  · have e : (c → ¬P i) → ¬Y i → c → (P i ↔ Y i) :=
      fun z m u => ⟨fun w => False.elim (z u w),fun w => False.elim (m w)⟩
    exact mpG (mpG (carry (nec% e)) ((a i t).2 b)) ((s i t).2 (fun f => b ((h i t).mpr f)))
theorem dominates (w : wi g D) (s : exactOn g D Y)
    (h : sameHere D P Y) (a : bounds g r c D P) :
    later g (c → event r D P Y) := by
  have f : (c → r) → (∀ i, D i → c → (P i ↔ Y i)) → c → event r D P Y :=
    fun l b v => ⟨l v,fun i t => b i t v⟩
  exact mpG (mpG (carry (nec% f)) a.1)
    (w (fun i => c → (P i ↔ Y i)) (onBits g c D P Y s h a.2))
theorem meet (w : wi g D) (d : steady g D) (s : exactOn g D Y)
    (h : sameHere D P Y) : greatest g r (event r D P Y) D P :=
  ⟨tests g r D P Y d s h,fun q => dominates g r q D P Y w s h⟩
theorem cutOut (w : wi g D) (d : steady g D) (s : exactOn g D Y)
    (h : sameHere D P Y) (m : misses g r D P) : firm g (¬event r D P Y) :=
  wiBounds g r _ D P (tests g r D P Y d s h).1 m w
    (determines g _ D P (tests g r D P Y d s h).2)

#classicism_check determines eventTrue tests onBits dominates meet cutOut
#classicism_types determines eventTrue tests onBits dominates meet cutOut
end Classicism.SignMeet
