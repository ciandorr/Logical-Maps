import ExtendGuard
import NoBound
namespace Classicism.Reaching
open FutureRec Blocks Switches LexOrder MaskTest LongWords MaskBasis Support OutputBlocks
open ExtendGuard PersistentChain OrderedCovers
set_option linter.unusedSectionVars false
variable {σ ι : Type} [Ty σ] [Ty ι]
def wide (B : D Prop) :=
  (∀ p, B p → p) ∧ ¬ ∃ q : Prop, q ∧ ∀ p, B p → □ (q → p)
def boundedWO := ∀ B : D Prop, ordered B → ¬ wide B
variable (A : D ι) (r : ι → D ι)
theorem boundGraph (u : boundedWO) (a : ordered A) (F : ι → D Prop)
    (d : ∀ i p q, A i → F i p → F i q → p = q)
    (w : ∀ i p, A i → F i p → p) :
    ∃ q : Prop, q ∧ ∀ i p, A i → F i p → □ (q → p) := by
  let B := fun p => ∃ i, A i ∧ F i p
  have o : ordered B := by
    apply orderRange A A B (fun i _ p => F i p) a a
    constructor
    · rintro p ⟨i,k,h⟩
      exact ⟨i,i,k,k,h⟩
    · exact fun i _ p q z _ => d i p q z
  em_cases h : ∃ q : Prop, q ∧ ∀ p, B p → □ (q → p)
  · obtain ⟨q,k,m⟩ := h
    exact ⟨q,k,fun i p t v => m p ⟨i,t,v⟩⟩
  · exact False.elim (u B o ⟨fun p k => k.elim fun i z => w i p z.1 z.2,h⟩)
def ask (i : ι) (p : Prop) := p ∧ reached r p i
theorem together (u : boundedWO) (o : ordered A) (rc : RC Prop) :
    ∃ q : Prop, q ∧ ∀ i, A i → can r i → reached r q i := by
  obtain ⟨K,s⟩ := hasSelector rc
  let F := fun i p => ask r i p ∧ K (ask r i) p
  have d : ∀ i p q, A i → F i p → F i q → p = q := by
    intro i p q _ h k
    obtain ⟨b,_,_,f⟩ := s _ ⟨p,h.1⟩
    exact (f p h.2).trans (f q k.2).symm
  obtain ⟨q,v,t⟩ := boundGraph A u o F d (fun _ _ _ h => h.1.1)
  refine ⟨q,v,?_⟩
  intro i a k
  obtain ⟨b,j,l,_⟩ := s (ask r i) k
  exact keep r _ _ i (t i b a ⟨j,l⟩) j.2
theorem realize (u : boundedWO) (o : wo A r) (rc : RC Prop) :
    ∃ q : Prop, q ∧ ∀ i, A i → reached r q i := by
  obtain ⟨q,t,w⟩ := together A r u ⟨r,o⟩ rc
  refine ⟨q,t,?_⟩
  apply o.2.2
  intro i a s
  exact w i a ⟨_,And.intro t s,step r q i⟩

variable (E : σ → D σ)
theorem none (e : equivR E) (n : ¬TCFor E) : NoTransversal E := by
  rintro ⟨Y,s,w⟩
  apply n
  apply CoverLift.allDone E e
  refine ⟨Y,s,?_⟩
  intro x _
  obtain ⟨y,k,t⟩ := w x
  exact ⟨y,k,e.2.1 _ _ t⟩
theorem defeats (e : equivR E) (n : ¬TCFor E) (z : RC σ) (rc : RC Prop)
    (w : ordered A) (d : tooLong (fun _ : σ => True) A) : ¬boundedWO := by
  intro u
  obtain ⟨s,h⟩ := w
  obtain ⟨q,t,k⟩ := realize A s u h rc
  have c : Chain (dep s q) A := fun i j a b m =>
    (h.2.1 i j a b m).imp (fun v => ⟨t,v⟩) (fun v => ⟨t,v⟩)
  obtain ⟨H,o,l,_⟩ := classesForAccessible (dep s q) E (fun _ => False) A
    (fun _ _ => True) c k z e (none E e n)
    (fun _ _ v => False.elim v) (fun _ _ x => ⟨x,trivial,e.1 _⟩)
  apply d (fun x i => A i ∧ H i x)
  intro i a
  obtain ⟨x,v,_⟩ := o i a
  exact ⟨x,trivial,⟨a,v⟩,fun j b => (l.2 i j x x a b.1 v b.2 (e.1 _)).1⟩
theorem getWide (u : ¬boundedWO) : ∃ B, ordered B ∧ wide B := by
  em_cases h : ∃ B, ordered B ∧ wide B
  · exact h
  · exact False.elim (u (fun B o t => h ⟨B,o,t⟩))
theorem wideOfLong (e : equivR E) (n : ¬TCFor E) (z : RC σ) (rc : RC Prop)
    (w : ordered A) (d : tooLong (fun _ : σ => True) A) :
    ∃ B, ordered B ∧ wide B := getWide (defeats A E e n z rc w d)
theorem wideOfFalse (e : equivR E) (n : ¬TCFor E) (z : RC σ) (rc : RC Prop)
    (v : ¬vicinity) (m : RC (Table (Seq σ))) (g : Prop) (h : g)
    (f : everyFalse (tape (σ := σ)) g) : ∃ B, ordered B ∧ wide B := by
  obtain ⟨J,o,d⟩ := largeOrder v m g h f
  exact wideOfLong J E e n z rc o (Lookup.overBase J _ d)

#classicism_check boundGraph together realize none defeats getWide wideOfLong wideOfFalse
#classicism_types boundGraph together realize none defeats getWide wideOfLong wideOfFalse
end Classicism.Reaching
