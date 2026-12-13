import MaximumHeight
import ClassLabels
import OpenClass
import Unavoidable
namespace Classicism.PositiveType
open FutureRec Blocks Switches LexOrder MaskTest PersistentChain FailedCell
open CoverLift Unavoidable OrderedCovers Heights
set_option linter.unusedSectionVars false
variable {σ ι : Type} [Ty σ] [Ty ι]
variable (E : σ → D σ) (T : D σ)
theorem occurs (h : ¬doable E T) : ∃ x, T x := by
  em_cases v : ∃ x, T x
  · exact v
  · exact False.elim (h ⟨fun _ => False,fun _ _ a => False.elim a,
      fun x t => False.elim (v ⟨x,t⟩)⟩)
theorem avoid (e : equivR E) (h : ¬doable E T) (U : D σ) (v : doable E U) :
    ¬doable E (fun x => T x ∧ ¬U x) := by
  rintro ⟨Y,b,k⟩
  obtain ⟨Z,z,l⟩ := v
  apply h
  refine ⟨priority E Y Z,mergeSingle E e Y Z b z,?_⟩
  intro x i
  apply meetsBoth E e
  em_cases d : U x
  · exact Or.inr (l x d)
  · exact Or.inl (k x ⟨i,d⟩)
theorem decide (e : equivR E) (h : ¬doable E T) (U : D σ) :
    (¬doable E (fun x => T x ∧ U x)) ∨ ¬doable E (fun x => T x ∧ ¬U x) := by
  em_cases d : doable E (fun x => T x ∧ U x)
  · exact Or.inr fun k => avoid E T e h _ d (smaller E _ _ k
      (fun _ a => ⟨a.1,fun z => a.2 ⟨a.1,z⟩⟩))
  · exact Or.inl d
theorem miss (e : equivR E) (h : ¬doable E T) (U : D σ) (v : single E U) :
    ¬doable E (rem E T U) :=
  avoid E T e h (meets E U) ⟨U,v,fun _ k => k⟩
variable (J : D ι) (F : σ → D ι)
theorem cell (e : equivR E) (rc : RC (D σ)) (h : ¬doable E T) (o : ordered J)
    (c : ∀ x, T x → ∃ i, J i ∧ F x i) :
    ∃ i, J i ∧ ¬doable E (fun x => T x ∧ F x i) := by
  em_cases k : ∃ i, J i ∧ ¬doable E (fun x => T x ∧ F x i)
  · exact k
  · apply False.elim
    apply h
    apply combine E J T (fun i x => T x ∧ F x i) e rc o
    · intro x t
      obtain ⟨i,a,b⟩ := c x t
      exact ⟨i,a,t,b⟩
    · intro i a
      em_cases s : doable E (fun x => T x ∧ F x i)
      · exact s
      · exact False.elim (k ⟨i,a,s⟩)
theorem stabilize (e : equivR E) (rc : RC (D σ)) (h : ¬doable E T) (o : ordered J) :
    (¬doable E (fun x => T x ∧ ¬∃ i, J i ∧ F x i)) ∨
    ∃ i, J i ∧ ¬doable E (fun x => T x ∧ F x i) := by
  rcases decide E T e h (fun x => ∃ i, J i ∧ F x i) with k|k
  · obtain ⟨i,j,b⟩ := cell E _ J F e rc k o (fun _ a => a.2)
    exact Or.inr ⟨i,j,fun d => b (smaller E _ _ d (fun _ a => ⟨a.1.1,a.2⟩))⟩
  · exact Or.inl k

variable (p : Prop)
def stableRow (x : σ) := T x ∧ ∀ y, T y → E x y →
  later p (T y → T x ∧ Q E x y)
def named (x z : σ) := T x ∧ E x z
theorem own (x : σ) (b : stableRow E T p x) :
    ClassLabels.coversClass E (stableRow E T p) (named E T) x :=
  ⟨x,b,fun _ => ⟨fun k => k.2,fun k => ⟨b.1,k⟩⟩⟩
theorem agree (e : equivR E) :
    ClassLabels.protectedAt E (stableRow E T p) (named E T) p := by
  intro a x y i j
  have xy := (j.2 x).mpr ((i.2 x).mp ⟨i.1.1,e.1 x⟩)
  have b := j.1.2 x i.1.1 xy.2
  have c := i.1.2 y j.1.1 (e.2.1 _ _ xy.2)
  have k : (T x → T y ∧ Q E y x) ∧ (T y → T x ∧ Q E x y) →
      ∀ z, named E T x z ↔ named E T y z := fun h z =>
    ⟨fun l => ⟨(h.1 l.1).1,((h.1 l.1).2 z).mpr l.2⟩,
     fun l => ⟨(h.2 l.1).1,((h.2 l.1).2 z).mpr l.2⟩⟩
  exact mpG (carry (nec% k)) (both b c)
theorem localCover (e : equivR E) (rc : RC σ) (u : p) : doable E (stableRow E T p) := by
  obtain ⟨K,h⟩ := hasSelector rc
  refine ⟨ClassLabels.picked E K _ _ p,
    ClassLabels.canonical E K _ _ p e h u (agree E T p e),?_⟩
  intro x i
  obtain ⟨y,c,l⟩ := ClassLabels.represented E K _ _ p e h u x (own E T p x i)
  exact ⟨y,l,e.2.1 _ _ c⟩
def canMove (x : σ) := ∃ y, T y ∧ E x y ∧ ◇ (p ∧ T y ∧ ¬(T x ∧ E x y))
theorem force (x : σ) (i : T x) (k : ¬canMove E T p x) :
    stableRow E T (p ∧ equivR E) x := by
  refine ⟨i,?_⟩
  intro y t r
  have m : ¬◇ (p ∧ T y ∧ ¬(T x ∧ E x y)) := fun z => k ⟨y,t,r,z⟩
  have v : ¬(p ∧ T y ∧ ¬(T x ∧ E x y)) → p ∧ equivR E → T y → T x ∧ Q E x y := by
    intro a b d
    em_cases c : T x ∧ E x y
    · exact ⟨c.1,fun z => ⟨b.2.2.2 _ _ _ (b.2.2.1 _ _ c.2),b.2.2.2 _ _ _ c.2⟩⟩
    · exact False.elim (a ⟨b.1,d,c⟩)
  exact modal_K _ _ (nec% v) (box_not_of_not_dia _ m)
theorem exceptional (e : equivR E) (rc : RC σ) (u : p) :
    doable E (fun x => T x ∧ ¬canMove E T p x) :=
  smaller E _ _ (localCover E T _ e rc ⟨u,e⟩) (fun x h => force E T p x h.1 h.2)
theorem split (e : equivR E) (rc : RC σ) (u : p) (h : ¬doable E T) :
    ¬doable E (fun x => T x ∧ canMove E T p x) := by
  intro k
  apply avoid E T e h _ (exceptional E T p e rc u)
  apply smaller E _ _ k
  intro x a
  em_cases j : canMove E T p x
  · exact ⟨a.1,j⟩
  · exact False.elim (a.2 ⟨a.1,j⟩)

#classicism_check occurs avoid decide miss cell stabilize own agree localCover force exceptional split
#classicism_types occurs avoid decide miss cell stabilize own agree localCover force exceptional split
end Classicism.PositiveType
