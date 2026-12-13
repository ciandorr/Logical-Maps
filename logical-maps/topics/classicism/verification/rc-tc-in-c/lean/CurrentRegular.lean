import CurrentHeight
import JoinDomain
import GuardCompare
namespace Classicism.CurrentRegular
open Forest Heights CurrentHeight JoinDomain FinHist PersistentChain
set_option linter.unusedSectionVars false
variable {α ι σ : Type} [Ty α] [Ty ι] [Ty σ] (g : Prop)
def far (D : Pred ι) (F : ι → Tree α) :=
  (∀ i, D i → ready g (F i)) ∧
  ∀ y, ready g y → ∃ i, D i ∧ prior g y (F i)
variable (D : Pred ι) (F : ι → Tree α)
theorem transfer (w : far g D F) (p : Prop) (s : □ (p → g)) (k : existsAt D p) :
    existsAt (ready (α := α) g) p := by
  refine combine _ _ _ (fun i => segment g (F i)) k w.2 ?_ ?_
  · intro i _ y j
    exact mpG (carry (stay g (F i) y j)) s
  · intro i t P z
    have a := w.1 i t
    have v : ∀ y, segment g (F i) y → later g (p → P y) :=
      fun y j => carry (z _ (inheritCut g _ _ a j))
    exact modal_K _ _ (modal_K _ _ (nec% (show (p → g) →
      (g → ∀ y, segment g (F i) y → p → P y) → p → sub (segment g (F i)) P
      from fun l m b y d => m (l b) y d b)) s) (a.2 _ v)
variable (K : Pred σ → Pred σ) (E : σ → Pred σ)
theorem obstruction (u : g) (a0 : ∃ x : σ, x = x) (v : BranchEnd.active g K E) :
    ¬ existsAt (ready (α := Pred σ) g) g := by
  rintro ⟨C,d⟩
  exact impossible _ _ K E u a0 v d
theorem bounded (u : g) (a0 : ∃ x : σ, x = x) (v : BranchEnd.active g K E)
    (J : ι → Tree (Pred σ)) (h : ∀ i, D i → ready g (J i)) (t : existsAt D g) :
    ∃ y, ready g y ∧ ∀ i, D i → J i = y ∨ prior g (J i) y := by
  em_cases k : ∃ y, ready g y ∧ ∀ i, D i → J i = y ∨ prior g (J i) y
  · exact k
  · apply False.elim
    apply obstruction g K E u a0 v
    apply transfer g D J _ g (nec% (show g → g from id)) t
    refine ⟨h,?_⟩
    intro y m
    em_cases d : ∃ i, D i ∧ prior g y (J i)
    · exact d
    · apply False.elim
      apply k
      refine ⟨y,m,?_⟩
      intro i j
      rcases CurrentHeight.compare g (J i) y (h i j) m with q|q|q
      · exact Or.inl q
      · exact Or.inr q
      · exact False.elim (d ⟨i,j,q⟩)


def actual (J : ι → Pred (Tree α)) :=
  (∀ i, D i → ∃ x, J i x ∧ ready g x) ∧
  ∀ x, ready g x → ∃ i y, D i ∧ J i y ∧ prior g x y
def works (J : ι → Pred (Tree α)) (p : Prop) :=
  ∀ i, D i → ∀ x, J i x → later p (∀ y, J i y ↔ y = x)
def sectionOf (J : ι → Pred (Tree α)) (i : ι) (x : Tree α) :=
  ∃ b, J i b ∧ prior g x b
theorem read (J : ι → Pred (Tree α)) (p : Prop) (u : works D J p)
    (i : ι) (d : D i) (y : Tree α) (l : J i y) :
    later p (∀ x, sectionOf g J i x ↔ segment g y x) := by
  have w : (∀ b, J i b ↔ b = y) → ∀ x, sectionOf g J i x ↔ segment g y x := by
    intro h x
    constructor
    · rintro ⟨b,j,t⟩
      rw [(h b).mp j] at t
      exact t
    · exact fun t => ⟨y,(h y).mpr rfl,t⟩
  exact mpG (carry (nec% w)) (u i d y l)
theorem chart (J : ι → Pred (Tree α)) (p : Prop) (e : later p g) (u : works D J p)
    (j : actual g D J) (t : existsAt D p) : existsAt (ready (α := α) g) p := by
  apply combine _ _ _ (sectionOf g J) t
  · intro x h
    obtain ⟨i,y,d,k,l⟩ := j.2 x h
    exact ⟨i,d,y,k,l⟩
  · rintro i d x ⟨y,k,l⟩
    exact mpG (mpG (carry (nec% (show (∀ z, sectionOf g J i z ↔ segment g y z) →
      segment g y x → sectionOf g J i x from fun c => (c x).mpr)))
      (read g D J p u i d y k)) (GuardCompare.narrow e (stay g y x l))
  · intro i d P w
    obtain ⟨y,k,l⟩ := j.1 i d
    have b := GuardCompare.relWI e _ l.2 P (fun x q => w x (inheritCut g y x l q))
    exact mpG (mpG (carry (nec% (show (∀ z, sectionOf g J i z ↔ segment g y z) →
      (∀ z, segment g y z → P z) → sub (sectionOf g J i) P from
        fun o f z m => f z ((o z).mp m)))) (read g D J p u i d y k)) b

#classicism_check transfer obstruction bounded read chart
#classicism_types transfer obstruction bounded read chart
end Classicism.CurrentRegular
