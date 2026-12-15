import CutTest
namespace Classicism.LooseBranch
open FutureRec Forest Heights FinHist Uniform UniformForest CurrentHeight RegularNames Overlap
open PersistentChain BranchJoin Escape MaskTest CutTest
set_option linter.unusedSectionVars false
variable {α : Type} [Ty α] (g : Prop) (S P : D (Tree α))
abbrev base := Overlap.part g S
abbrev B := BranchJoin.trim g P (base g S)
theorem active (k : CutTest.order g S) : □ (branch g (base g S)) :=
  modal_K _ _ (nec% (show stable g S → branch g (base g S) from fun u =>
    reduced _ _ u.1)) k
theorem fits (k : CutTest.order g S) : piece g S (B g S P) :=
  ⟨modal_K _ _ (nec% (branchTrim g P (base g S))) (active g S k),
    nec% (show sub (B g S P) S from fun _ t => t.1.1)⟩
theorem hits (k : CutTest.order g S) (t : escaping g (base g S) P) (x : Tree α)
    (h : base g S x) : core g (safe g P x) :=
  MovingCut.safeOften g _ P x
    (carry (modal_K _ _ (nec% (show branch g (base g S) → MovingCut.closed g (base g S)
      from fun b x t y => b.2.1 x y t)) (active g S k))) (fun _ i => ((box_elim (active _ _ k)).1 _ i).2.2)
    (fun _ i => i.2) t.1 h
theorem notCovers (u : g) (k : CutTest.order g S) (t : escaping g (base g S) P)
    (w : later g (each (base g S) (B g S P))) : False := by
  have h := trimBelow g P _ (active g S k)
  have j := mpG (mpG (carry (nec% (show each (base g S) (B g S P) → sub (B g S P) P →
    ¬¬each (base g S) P from fun a b n => n (fun i m => b i (a i m))))) w) (carry h)
  exact now u t.2 j
theorem noEdge (k : CutTest.order g S) (t : escaping g (base g S) P)
    (x : Tree α) (e : B g S P = segment g x) : ¬base g S x := by
  intro h
  have d := (box_elim (active g S k)).1 x h
  have n : base g S x → B g S P = segment g x → ¬safe g P x := by
    intro b w r
    have j : B g S P x := ⟨b,r⟩
    rw [w] at j
    exact strict g _ j
  exact now d.1 (hits g S P k t x h)
    (mpG (mpG (carry (nec% n)) d.2.2) (carry (necessity_of_identity _ _ e)))
theorem ifBelow (k : CutTest.order g S) (t : escaping g (base g S) P)
    (x : Tree α) (h : S x) (e : B g S P = segment g x) : each (base g S) (B g S P) := by
  have n := noEdge g S P k t x e
  have d := (box_elim k).1
  intro i m
  have y : i ≠ x := fun f => n (f ▸ m)
  rw [e]
  exact (d.2.2 i x m.1 h y).elim id
    (fun z => False.elim (n ((reduced _ _ d).2.1 i x m z)))

theorem ifExact (k : CutTest.order g S) (t : escaping g (base g S) P)
    (e : CutTest.exact g S (B g S P)) : each (base g S) (B g S P) := by
  rcases e with e|⟨x,d,e⟩
  · rw [e]
    exact fun _ w => w.1
  · exact ifBelow g S P k t x d e
theorem lost (u : g) (k : CutTest.order g S) (t : escaping g (base g S) P) :
    ¬ CutTest.exact g S (B g S P) := by
  intro e
  exact notCovers g S P u k t
    (mpG (mpG (mpG (carry (nec% (ifExact g S P))) (persOrder _ _ k))
      (escapeStays g _ _ t)) (CutTest.persists g S _ k e))
def complete := ∀ A, piece g S A → poss g (CutTest.exact g S A)
theorem noLoss (k : CutTest.order g S) (h : complete g S) :
    ¬found g (base g S) := by
  rintro ⟨Q,r⟩
  exact h _ (fits g S Q k)
    (mpG (mpG (mpG (carry (nec% (lost g S Q))) (trueThere g))
      (persOrder g S k)) (escapeStays g _ _ r))
theorem classify (k : CutTest.order g S) : pack g S ↔ later g (complete g S) := by
  constructor
  · intro d
    have h : CutTest.order g S → pack g S → g → complete g S :=
      fun a b u _ f => now u (recover _ _ _ f a u b)
    exact mpG (mpG (mpG (carry (nec% h)) (persOrder _ _ k)) (pers g _ d)) (trueThere g)
  · intro w
    have a := (Escape.classified g (base g S)).mpr
      (mpG (mpG (carry (nec% (noLoss g S))) (persOrder _ _ k)) w)
    exact (Overlap.equivalent g S (carry k)).mp a

#classicism_check active fits hits notCovers noEdge ifBelow ifExact lost noLoss classify
#classicism_types active fits hits notCovers noEdge ifBelow ifExact lost noLoss classify
end Classicism.LooseBranch
