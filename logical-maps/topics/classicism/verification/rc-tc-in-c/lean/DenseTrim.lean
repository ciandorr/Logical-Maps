import DenseCut
import BranchJoin
namespace Classicism.DenseTrim
open FutureRec Heights Forest CurrentHeight RegularNames Uniform MaskTest DenseCut CutSwitch
set_option linter.unusedSectionVars false
variable {α : Type} [Ty α] (g c : Prop)
variable (x a y : Tree α) (P : D (Tree α))
def row (w : Tree α) := core c (P w) ∧ ∀ v, prior g v w → core c (P v)
def safe (w : Tree α) := later c (row g c P w)
def bounded (w : Tree α) := prior g w x ∧ safe g c P w
theorem previous (w : Tree α) (r : row g c P y) (h : prior g w y) : row g c P w :=
  ⟨r.2 w h,fun v k => r.2 v ((forestLaws g).1 _ _ _ k h)⟩
theorem downSafe (w : Tree α) (s : later c g) (r : safe g c P y) (h : prior g w y) :
    safe g c P w :=
  mpG (mpG (carry (nec% (previous g c y P w))) r) (guardEdge g c s _ _ h)
theorem isBranch (s : later c g) : branch g (bounded g c x P) :=
  ⟨fun _ h => ⟨(priorPersistent g _ _ h.1).1,(priorMember g _ _ h.1).1,
    both (priorPersistent g _ _ h.1).2 (carry (bare h.2))⟩,
   fun w v h e => ⟨(forestLaws g).1 _ _ _ e h.1,downSafe g c w P v s h.2 e⟩,
   fun w v h k => (cutBranch g x).2.2 w v h.1 k.1⟩
theorem includes (i : ∀ w, prior g w x → sound g c w)
    (p : ∀ w, prior g w x → later c (P w)) (h : prior g y x) : bounded g c x P y :=
  ⟨h,both (corePersist c _ (intoCore c _ (p y h)))
    (i y h P (fun w d => p w ((forestLaws g).1 _ _ _ d h)))⟩
def belowOK (w : Tree α) := prior g w x → core c (P w)
def present (y : Tree α) := below (prior g) (belowOK g c x P) y
theorem allPrior (z : Tree α) (s : later c g) (h : prior g y x)
    (b : present g c x P y) (w : prior g z y) : bounded g c x P z := by
  refine ⟨(forestLaws g).1 _ _ _ w h,?_⟩
  have m : prior g z y → prior g y x → (∀ v, prior g v y → belowOK g c x P v) →
      row g c P z := by
    intro d t e
    have v : ∀ i, prior g i y → core c (P i) := fun i j => e i j ((forestLaws g).1 _ _ _ j t)
    exact ⟨v z d,fun i j => v i ((forestLaws g).1 _ _ _ j d)⟩
  exact mpG (mpG (mpG (carry (nec% m)) (guardEdge g c s _ _ w)) (guardEdge g c s _ _ h)) (carry b)
theorem boundary (s : later c g) (u : c) (h : prior g y x) (b : present g c x P y)
    (k : later c (¬P y)) : ∀ z, bounded g c x P z ↔ prior g z y := by
  intro z
  refine ⟨?_,allPrior g c x y P z s h b⟩
  intro t
  have n : ¬safe g c P y := fun m => now u (now u m).1 k
  rcases (forestLaws g).2.1 z y x t.1 h with r|r|r
  · exact False.elim (n (r ▸ t.2))
  · exact r
  · exact False.elim (n (downSafe g c z P y s t.2 r))
def cut := ∀ z, prior g z a ↔ bounded g c x P z

theorem boundaryAt (s : later c g) (h : g → prior g y x) (b : present g c x P y)
    (k : later c (¬P y)) (q : cut g c x a P) (w : g → c) :
    ∀ z, prior g z a ↔ prior g z y := by
  intro z
  refine (q z).trans ?_
  em_cases u : g
  · exact boundary g c x y P s (w u) (h u) b k z
  · exact ⟨fun e => False.elim (u (priorPersistent g _ _ e.1).1),
      fun e => False.elim (u (priorPersistent g _ _ e).1)⟩
theorem obtainEdge (s : later c g) (f : keeps g c) (u : c) (h : prior g y x)
    (b : present g c x P y) (k : later c (¬P y)) (q : □ (cut g c x a P))
    (m : member g a) : prior g a x := by
  have e := Forest.ext g a y m (priorMember g _ _ h).1
    (modal_K _ _ (modal_K _ _ (modal_K _ _ (modal_K _ _ (modal_K _ _ (modal_K _ _
      (nec% (boundaryAt g c x a y P)) (bare s)) (priorPersistent g _ _ h).2)
      (modal_four _ b)) (bare k)) q) (f u))
  exact e.symm ▸ h
theorem progress (s : later c g) (f : □ (keeps g c)) (q : □ (cut g c x a P))
    (m : □ (member g a)) (z : later c (¬prior g a x)) :
    ∀ y, present g c x P y → belowOK g c x P y := by
  intro y b h
  have t : later c g → keeps g c → c → prior g y x → present g c x P y →
      □ (cut g c x a P) → member g a → ¬prior g a x → ¬later c (¬P y) :=
    fun r j u v l d n i k => i (obtainEdge g c x a y P r j u v l k d n)
  exact mpG (mpG (mpG (mpG (mpG (mpG (mpG (mpG (carry (nec% t)) (again s))
    (carry f)) (trueThere c)) (guardEdge g c s _ _ h)) (carry (modal_four _ b)))
    (carry (modal_four _ q))) (carry m)) z
theorem entire (s : later c g) (f : □ (keeps g c)) (q : □ (cut g c x a P))
    (m : member g a) (z : later c (¬prior g a x)) :
    later c (∀ y, prior g y x → core c (P y)) := by
  have t : later c g → □ (keeps g c) → □ (cut g c x a P) → □ (member g a) →
      later c (¬prior g a x) → ∀ y, prior g y x → core c (P y) := by
    intro l b d r n
    apply useInduction g (belowOK g c x P)
    exact modal_K _ _ (modal_K _ _ (modal_K _ _ (modal_K _ _ (modal_K _ _
      (nec% (progress g c x a P)) (bare l)) (modal_four _ b)) (modal_four _ d))
      (modal_four _ r)) (bare n)
  exact mpG (mpG (mpG (mpG (mpG (carry (nec% t)) (again s))
    (carry (modal_four _ f))) (carry (modal_four _ q)))
    (carry (modal_four _ (BranchCore.keepMember g a m)))) (again z)

#classicism_check previous downSafe isBranch includes allPrior boundary boundaryAt obtainEdge progress entire
#classicism_types previous downSafe isBranch includes allPrior boundary boundaryAt obtainEdge progress entire
end Classicism.DenseTrim
