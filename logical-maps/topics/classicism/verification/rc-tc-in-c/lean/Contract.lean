import CurrentRegular
import GuardCompare
import ExtendGuard
namespace Classicism.Contract
open Forest Heights FinHist FutureRec CurrentHeight AtomicJoin BranchEnd
set_option linter.unusedSectionVars false
variable {α σ : Type} [Ty α] [Ty σ]
variable (g p : Prop) (S : Pred (Tree α))
def cut (x y : Tree α) := p ∧ prior g x y
theorem accessibleCut (x : Tree α) : accessible (cut g p) x :=
  ExtendGuard.mono (prior g) (cut g p) x
    (nec% (show ExtendGuard.inc (prior g) (cut g p) from fun _ _ t => t.2))
    (wellFounded g x)
theorem cutLaws (s : later p g) : laws p (cut (α := α) g p) := by
  refine ⟨fun _ _ _ t u => ⟨t.1,(forestLaws g).1 _ _ _ t.2 u.2⟩,?_,?_,
    fun x _ _ => accessibleCut g p x⟩
  · intro x y z t u
    rcases (forestLaws g).2.1 _ _ _ t.2 u.2 with e|e|e
    · exact Or.inl e
    · exact Or.inr (Or.inl ⟨t.1,e⟩)
    · exact Or.inr (Or.inr ⟨t.1,e⟩)
  · intro x y t
    exact ⟨t.1,both (trueThere p) (GuardCompare.narrow s (priorPersistent g _ _ t.2).2)⟩
theorem atCut (s : later p g) (j : p) (x : Tree α) (h : ready g x) :
    wi p (fun y => cut g p y x) := by
  intro P w
  have u := GuardCompare.relWI s _ h.2 P (fun y l => w y ⟨j,l⟩)
  exact mpG (carry (nec% (show (∀ y, segment g x y → P y) → ∀ y, cut g p y x → P y
    from fun t y k => t y k.2))) u

theorem pair (s : later p g) (k : hull p (ready g) S) :
    □ (∀ x y, S x → S y → comp g x y) :=
  two _ _ _ _ k (fun x y a b => GuardCompare.narrow s
    (persistComp _ _ _ (CurrentHeight.compare g x y a b)))
theorem correct (s : later p g) (j : p) (k : hull p (ready g) S) :
    ∀ x, S x ↔ ready g x := by
  intro x
  refine ⟨?_,fun a => now j (k.1 x a)⟩
  intro t
  em_cases a : ready g x
  · exact a
  · have z : upperAt p (ready g) (segment g x) := by
      intro y d
      rcases box_elim (pair g p S s k) y x (now j (k.1 y d)) t with e|e|e
      · exact False.elim (a (e ▸ d))
      · exact GuardCompare.narrow s (priorPersistent g _ _ e).2
      · exact False.elim (a (inheritCut g _ _ d e))
    exact False.elim (strict g x (box_elim (k.2 _ z) x t))
theorem presentation (s : later p g) (k : hull p (ready g) S) :
    □ (BranchEnd.field p (cut g p) S) := by
  have h : PersistentChain.sub S (fun _ => p) →
      PersistentChain.sub S (fun x => later p (S x)) →
      (∀ x y, S x → S y → comp g x y) → BranchEnd.field p (cut g p) S := by
    intro u v l
    refine ⟨fun x a => ⟨u x a,v x a⟩,?_⟩
    intro x y a b d
    rcases l x y a b with e|e|e
    · exact False.elim (d e)
    · exact Or.inl ⟨u x a,e⟩
    · exact Or.inr ⟨u x a,e⟩
  exact modal_K _ _ (modal_K _ _ (modal_K _ _ (nec% h)
    (AtomicJoin.support p _ _ k)) (keep p _ _ k)) (pair g p S s k)

theorem induction : inductionOn (cut (α := α) g p) :=
  fun P t a => accAt _ P t a (accessibleCut g p a)
variable (K : Pred σ → Pred σ) (E : σ → Pred σ)
def rows := lab (cut g p) S K E
def rel := target (cut g p) S (rows g p S K E)
def pos (x : Tree α) := rank p (rel g p S K E) (Compression.mask S (rows g p S K E) x)
def top := rank p (rel g p S K E) (BranchEnd.full (σ := σ))
theorem good (s : later p g) (k : hull p (ready g) S)
    (a0 : ∃ x : σ, x = x) (v : BranchEnd.active p K E) : legal p (rel g p S K E) := by
  obtain ⟨x,_⟩ := a0
  have w := presentation g p S s k
  have t := modal_K _ _ (modal_K _ _ (modal_K _ _ (modal_K _ _
    (nec% (okLab p (cut g p) S K E)) (nec% (show ∃ x : σ, x = x from ⟨x,rfl⟩)))
    (nec% (nec% (induction (α := α) g p)))) w) (bare v)
  have l := modal_K _ _ (nec% (cutLaws (α := α) g p)) (bare s)
  exact modal_K _ _ (modal_K _ _ (modal_K _ _ (modal_K _ _
    (nec% (lawsTarget p (cut g p) S (rows g p S K E))) (modal_four _ t))
    (nec% (accessibleCut g p))) w) l
theorem pre (l : legal p (rel g p S K E)) (y : Tree (Pred σ)) :
    prior p y (top g p S K E) ↔ ∃ x, S x ∧ pos g p S K E x = y := by
  constructor
  · intro h
    obtain ⟨z,k,rfl⟩ := liftRank p _ _ _ h
    obtain ⟨x,a,rfl⟩ := (preTop (cut g p) S (rows g p S K E) z).mp k
    exact ⟨x,a,rfl⟩
  · rintro ⟨x,a,rfl⟩
    exact rankLt p _ _ _ l (toTop (cut g p) S (rows g p S K E) x a)
theorem isReady (l : legal p (rel g p S K E)) (w : wi p S) :
    ready p (top g p S K E) := by
  refine ⟨isRank p _ _,?_⟩
  intro P u
  have h := w (fun a => P (pos g p S K E a))
    (fun a i => u _ ((pre g p S K E l _).mpr ⟨a,i,rfl⟩))
  have d : legal p (rel g p S K E) →
      (∀ a, S a → P (pos g p S K E a)) →
      ∀ y, segment p (top g p S K E) y → P y := by
    intro t k y b
    obtain ⟨x,i,rfl⟩ := (pre g p S K E t y).mp b
    exact k x i
  exact mpG (mpG (carry (nec% d)) (carry (modal_four _ l))) h

def longer (α σ : Type) :=
  ∃ z : Tree (Pred σ), ready p z ∧ ∃ f : Tree α → Tree (Pred σ),
    (∀ y, prior p y z ↔ ∃ x, ready g x ∧ f x = y) ∧
    ∀ x y, ready g x → ready g y → prior g x y → prior p (f x) (f y)
theorem gain (s : later p g) (j : p) (k : hull p (ready g) S)
    (a0 : ∃ x : σ, x = x) (v : BranchEnd.active p K E) : longer g p α σ := by
  have l := good g p S K E s k a0 v
  have u := correct g p S s j k
  refine ⟨_,isReady g p S K E l (weak p _ _ k j),pos g p S K E,?_,?_⟩
  · intro y
    apply (pre g p S K E l y).trans
    exact ⟨fun h => h.elim fun x i => ⟨x,(u x).mp i.1,i.2⟩,
      fun h => h.elim fun x i => ⟨x,(u x).mpr i.1,i.2⟩⟩
  · intro x y a b t
    exact rankLt p _ _ _ l (toEdge (cut g p) S (rows g p S K E) x y
      ((u x).mpr a) ((u y).mpr b) ⟨j,t⟩)
theorem larger (s : later p g) (j : p)
    (k : JoinDomain.existsAt (ready (α := α) g) p)
    (a0 : ∃ x : σ, x = x) (v : BranchEnd.active p K E) : longer g p α σ :=
  k.elim fun U t => gain g p U K E s j t a0 v

#classicism_check accessibleCut cutLaws atCut pair correct presentation induction good pre isReady gain larger
#classicism_types accessibleCut cutLaws atCut pair correct presentation induction good pre isReady gain larger
end Classicism.Contract
