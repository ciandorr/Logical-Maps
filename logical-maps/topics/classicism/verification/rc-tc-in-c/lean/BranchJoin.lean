import CurrentRegular
namespace Classicism.BranchJoin
open Forest Heights FinHist FutureRec CurrentHeight AtomicJoin PersistentChain
set_option linter.unusedSectionVars false
variable {α σ : Type} [Ty α] [Ty σ] (g : Prop) (P S : Pred (Tree α))
def belowAll (x : Tree α) := P x ∧ ∀ y, prior g y x → P y
def safe (x : Tree α) := later g (belowAll g P x)
def trim (x : Tree α) := S x ∧ safe g P x
def cover (A : Pred (Tree α)) := □ (branch g S) ∧ sub A S
theorem back (x y : Tree α) (a : belowAll g P x) (b : prior g y x) :
    belowAll g P y := ⟨a.2 _ b,fun _ h => a.2 _ ((forestLaws g).1 _ _ _ h b)⟩
theorem downSafe (x y : Tree α) (a : safe g P x) (b : prior g y x) :
    safe g P y :=
  mpG (mpG (carry (nec% (back g P x y))) a) (priorPersistent g _ _ b).2
theorem branchTrim (h : branch g S) : branch g (trim g P S) := by
  refine ⟨?_,?_,fun x y d e => h.2.2 x y d.1 e.1⟩
  · intro x d
    have t := h.1 x d.1
    exact ⟨t.1,t.2.1,both t.2.2 (again d.2)⟩
  · intro x y t b
    exact ⟨h.2.1 _ _ t.1 b,downSafe g P _ _ t.2 b⟩
theorem trimBelow (h : □ (branch g S)) : le (trim g P S) P :=
  modal_K _ _ (nec% (show branch g S → sub (trim g P S) P from
    fun b x t => (now (b.1 x t.1).1 t.2).1)) h
theorem smaller : le (trim g P S) S :=
  nec% (show sub (trim g P S) S from fun _ h => h.1)
theorem still (x : Tree α) (a : ready g x) (h : upperAt g (ready g) P) :
    safe g P x :=
  both (h _ a) (a.2 _ (fun y k => h y (inheritCut g x y a k)))
theorem covers (h : cover g S (ready g)) (t : upperAt g (ready g) P) :
    cover g (trim g P S) (ready g) :=
  ⟨modal_K _ _ (nec% (branchTrim g P S)) h.1,
    fun x a => ⟨h.2 x a,still g P x a t⟩⟩
theorem noSmaller (h : cover g S (ready g))
    (w : ∀ Q, cover g Q (ready g) → le Q S → le S Q) :
    hull g (ready g) S := by
  refine ⟨fun x a => ((box_elim h.1).1 x (h.2 x a)).2.2,?_⟩
  exact fun P t => PersistentChain.trans
    (w _ (covers g P S h t) (smaller g P S)) (trimBelow g P S h.1)

theorem subCut (y : Tree α) (h : □ (branch g S)) (d : S y) : le (segment g y) S := by
  have q := ((box_elim h).1 y d).2.2
  exact modal_K _ _ (modal_K _ _ (nec% (show branch g S → (g → S y) →
    sub (segment g y) S from fun a b z t => a.2.1 y z (b (priorPersistent g z y t).1) t)) h) q
theorem exactCover (h : cover g S (ready g)) :
    ∃ T, cover g T (ready g) ∧ sub T (ready g) ∧ le T S := by
  em_cases q : ∃ x, S x ∧ ¬ ready g x
  · have b := box_elim h.1
    have t : BranchCore.stem g S := ⟨fun _ d => (b.1 _ d).2.1,b.2⟩
    obtain ⟨y,d,n,j⟩ := BranchCore.minimum g S t (fun x => ¬ready g x) q
    refine ⟨segment g y,⟨nec% (cutBranch g y),?_⟩,?_,subCut g S y h.1 d⟩
    · intro z w
      have l : z ≠ y := fun e => n (e ▸ w)
      exact (b.2.2 z y (h.2 z w) d l).elim id
        (fun k => False.elim (n (inheritCut g z y w k)))
    · intro z w
      em_cases k : ready g z
      · exact k
      · apply False.elim
        rcases j z (b.2.1 y z d w) k with e|p
        · subst y
          exact strict g _ w
        · exact strict g _ ((forestLaws g).1 _ _ _ p w)
  · refine ⟨S,h,?_,PersistentChain.refl S⟩
    intro x a
    em_cases k : ready g x
    · exact k
    · exact False.elim (q ⟨x,a,k⟩)

variable (C : Pred (Tree (Pred σ))) (K : Pred σ → Pred σ) (E : σ → Pred σ)
theorem strictDecrease (h : cover g C (ready g)) (u : g)
    (a0 : ∃ x : σ, x = x) (v : BranchEnd.active g K E) :
    ∃ T, cover g T (ready g) ∧ lt T C := by
  em_cases e : ∃ T, cover g T (ready g) ∧ lt T C
  · exact e
  · apply False.elim
    apply impossible g C K E u a0 v
    apply noSmaller g C h
    intro Q r w
    em_cases z : le C Q
    · exact z
    · exact False.elim (e ⟨Q,r,w,z⟩)
theorem strictExact (h : cover g C (ready g)) (u : g)
    (a0 : ∃ x : σ, x = x) (v : BranchEnd.active g K E) :
    ∃ T, cover g T (ready g) ∧ sub T (ready g) ∧ lt T C := by
  obtain ⟨Q,r,w,z⟩ := strictDecrease g C K E h u a0 v
  obtain ⟨T,k,t,p⟩ := exactCover g Q r
  exact ⟨T,k,t,PersistentChain.trans p w,fun j => z (PersistentChain.trans j p)⟩
#classicism_check back downSafe branchTrim trimBelow smaller still covers noSmaller subCut exactCover strictDecrease strictExact
#classicism_types back downSafe branchTrim trimBelow smaller still covers noSmaller subCut exactCover strictDecrease strictExact
end Classicism.BranchJoin
