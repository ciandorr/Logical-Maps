import BranchCore
import AtomicJoin
namespace Classicism.CurrentHeight
open Forest FinHist Heights FutureRec AtomicJoin
set_option linter.unusedSectionVars false
variable {α σ : Type} [Ty α] [Ty σ] (g : Prop)
def segment (a : Tree α) := fun y => prior g y a
def ready (a : Tree α) := member g a ∧ wi g (segment g a)
def comp (a b : Tree α) := a = b ∨ prior g a b ∨ prior g b a
variable (a b : Tree α)
theorem stay : steady g (segment g a) := fun _ t => (priorPersistent g _ _ t).2
theorem support : PersistentChain.le (segment g a) (fun _ => g) :=
  nec% (show ∀ y, prior g y a → g from fun _ t => (priorPersistent g _ _ t).1)
theorem whole (u : ready g a) : hull g (segment g a) (segment g a) :=
  ofWeak g _ (stay g a) u.2 (support g a)
theorem inheritCut (i : ready g a) (l : prior g b a) : ready g b := by
  refine ⟨(priorMember g _ _ l).1,?_⟩
  intro P h
  have v : ∀ y, segment g a y → later g (prior g y b → P y) := by
    intro y k
    rcases (forestLaws g).2.1 y b a k l with e|e|e
    · rw [e]
      exact carry (nec% (show prior g b b → P b from fun d => False.elim (strict g _ d)))
    · exact mpG (carry (nec% (show P y → prior g y b → P y from fun w _ => w))) (h y e)
    · exact mpG (carry (nec% (show prior g b y → prior g y b → P y from
        fun w d => False.elim (strict g _ ((forestLaws g).1 _ _ _ w d)))))
        (priorPersistent g _ _ e).2
  exact mpG (mpG (carry (nec% (show prior g b a →
      (∀ y, segment g a y → prior g y b → P y) → ∀ y, segment g b y → P y from
    fun t f y w => f y ((forestLaws g).1 _ _ _ w t) w))) (priorPersistent g _ _ l).2)
    (i.2 _ v)
theorem same (i : ready g a) (j : ready g b)
    (l : ∀ y, prior g y a → prior g y b) (r : ∀ y, prior g y b → prior g y a) :
    a = b := by
  have z := AtomicJoin.unique g (segment g a) (segment g a) (segment g b) (whole g a i)
    ⟨fun y w => stay g b y (l y w),fun P h =>
      (whole g b j).2 P (fun y w => h y (r y w))⟩
  exact Forest.ext g a b i.1 j.1 (modal_K _ _
    (nec% (show segment g a = segment g b → ∀ y, prior g y a ↔ prior g y b from
      fun t y => Iff.of_eq (congrFun t y))) (necessity_of_identity _ _ z))
theorem half (n : ¬comp g a b) (f : ∀ x, prior g x a → comp g x b) :
    ∀ y, prior g y a → prior g y b := by
  intro y u
  rcases f y u with v|v|v
  · rw [v] at u
    exact False.elim (n (Or.inr (Or.inr u)))
  · exact v
  · exact False.elim (n (Or.inr (Or.inr ((forestLaws g).1 _ _ _ v u))))
theorem swap (v : comp g a b) : comp g b a :=
  v.elim (fun e => Or.inl e.symm) (fun e => Or.inr (Or.symm e))

theorem chain : Chain (prior (α := α) g) (ready g) := by
  have ord := BranchCore.wf (prior (α := α) g) (ready g) (inheritCut g)
    (fun a _ => wellFounded g a)
  suffices ∀ x : Tree α, ready g x → ∀ y, ready g y → comp g x y from
    fun x y i j d => Or.elim (this x i y j) (fun z => False.elim (d z)) id
  apply ord (fun x => ∀ y, ready g y → comp g x y)
  intro x i f
  apply ord (fun y => comp g x y)
  intro y j r
  em_cases t : comp g x y
  · exact t
  · have l := half g x y t (fun c k => f c k y j)
    have p := half g y x (fun u => t (swap g y x u)) (fun c k => swap g x c (r c k))
    exact Or.inl (same g x y i j l p)
theorem stem : BranchCore.stem (α := α) g (ready g) :=
  ⟨fun _ i => i.1,inheritCut g,chain g⟩
theorem order : Blocks.Minima (prior (α := α) g) (ready g) :=
  BranchCore.minimum _ _ (stem g)
theorem persistComp (d : comp g a b) : later g (comp g a b) := by
  rcases d with e|e|e
  · rw [e]
    exact carry (nec% (show comp g b b from Or.inl rfl))
  · exact mpG (carry (nec% (show prior g a b → comp g a b from
      fun l => Or.inr (Or.inl l)))) (priorPersistent _ _ _ e).2
  · exact mpG (carry (nec% (show prior g b a → comp g a b from
      fun l => Or.inr (Or.inr l)))) (priorPersistent _ _ _ e).2
theorem compare (i : ready g a) (j : ready g b) : comp g a b := by
  em_cases k : a = b
  · exact Or.inl k
  · exact Or.inr (chain g a b i j k)

variable (S : Pred (Tree α))
theorem closure (k : hull g (ready g) S) : □ (branch g S) := by
  have s := AtomicJoin.support g _ _ k
  have w := keep g _ _ k
  have m := k.2 (member g) (fun a u => carry (BranchCore.keepMember g a u.1))
  have d := k.2 (fun a => ∀ b, prior g b a → S b)
    (fun a u => u.2 S (fun b h => k.1 b (inheritCut g a b u h)))
  have l := two _ _ _ (comp g) k (fun x y p q => persistComp g x y (compare g x y p q))
  have i : PersistentChain.sub S (fun _ => g) →
      PersistentChain.sub S (fun a => later g (S a)) →
      PersistentChain.sub S (member g) →
      PersistentChain.sub S (fun a => ∀ b, prior g b a → S b) →
      (∀ x y, S x → S y → comp g x y) → branch g S :=
    fun p q r t u => ⟨fun a z => ⟨p a z,r a z,q a z⟩,fun a b h => t a h b,
      fun x y c f n => Or.elim (u x y c f) (fun z => False.elim (n z)) id⟩
  exact modal_K _ _ (modal_K _ _ (modal_K _ _ (modal_K _ _
    (modal_K _ _ (nec% i) s) w) m) d) l
theorem exactHere (k : hull g (ready g) S) (u : g) :
    ∀ x, S x ↔ ready g x := by
  intro x
  refine ⟨?_,fun c => now u (k.1 x c)⟩
  intro t
  em_cases i : ready g x
  · exact i
  · have j := (box_elim (closure g S k)).2.2
    have z : upperAt g (ready g) (segment g x) := by
      intro y q
      have p : y ≠ x := fun e => i (e ▸ q)
      rcases j y x (now u (k.1 y q)) t p with v|v
      · exact (priorPersistent g _ _ v).2
      · exact False.elim (i (inheritCut g _ _ q v))
    exact False.elim (strict g x (box_elim (k.2 _ z) x t))

variable (C : Pred (Tree (Pred σ))) (K : Pred σ → Pred σ) (E : σ → Pred σ)
theorem impossible (u : g) (a0 : ∃ x : σ, x = x) (v : BranchEnd.active g K E) :
    ¬hull g (ready g) C := by
  intro k
  have z := closure g C k
  let x := BranchEnd.endOf g K E C
  have w : wi g (segment g x) := by
    unfold segment x
    rw [BranchEnd.cutId g K E C a0 z v]
    exact weak g _ _ k u
  have m : ready g x := ⟨isRank g _ _,w⟩
  exact BranchEnd.notIn g K E C a0 z v (now u (k.1 x m))

#classicism_check stay support whole inheritCut same half swap chain stem order persistComp compare closure exactHere impossible
#classicism_types stay support whole inheritCut same half swap chain stem order persistComp compare closure exactHere impossible
end Classicism.CurrentHeight
