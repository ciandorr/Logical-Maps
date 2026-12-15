import ListLift
namespace Classicism.ClosedTrees
open FinHist FutureRec Fold ListLift TreeChoice
set_option linter.unusedSectionVars false
variable {ι σ : Type} [Ty ι] [Ty σ]
variable (I : Pred ι) (L : ι → ι → Pred ι) (z : ι) (g : Prop)
variable (B : Pred σ) (E : σ → Pred σ) (K : Pred σ → Pred σ)
variable (D : Pred (Pred ι))
def inTree := ∀ T, D T → good I L z g T
def closedUp :=
  ∀ F, CrossCodes.graph I D F →
    ∃ T, D T ∧ ∀ i, I i → ∀ Y, F i Y → edge I L z g Y T
def together :=
  ∀ F, CrossCodes.graph I D F →
    ∃ H : ι → Pred ι, D (root I L z g H) ∧
    ∀ i, I i → ∀ Y, F i Y → ∃ j, I j ∧ H j = Y
theorem toClosed (a : inTree I L z g D) (p : ∀ i, I i → label I L z g i)
    (u : together I L z g D) : closedUp I L z g D := by
  intro F q
  obtain ⟨H,b,k⟩ := u F q
  refine ⟨_,b,?_⟩
  intro i v Y f
  obtain ⟨x,d,_,h⟩ := q i v
  have t : D Y := (h _ f).symm ▸ d
  obtain ⟨j,e,rfl⟩ := k i v Y f
  exact includeChild I L z g H j e (p j e) (a _ t)
theorem graphOn (a : inTree I L z g D) (s : Selector K) (d : large I B E) :
    CrossCodes.graph D B (PredChoice.useTree I L z g B E K) :=
  fun T h => PredChoice.selections I L z g B E K s d T (a T h)
theorem conflict (T Y : Pred ι) (x y : σ) (v : edge I L z g Y T)
    (b : good I L z g Y) (f : PredChoice.useTree I L z g B E K T x)
    (k : PredChoice.useTree I L z g B E K Y y) : ¬ E x y :=
  (graphRule _ _ _ (nec% (trimInduction (edge I L z g))) _ x f).2 _ y b
    ⟨⟨v,b.2.2⟩,k⟩
variable (S : Pred (Pred ι) → Pred (Pred ι))
theorem bigImage (a : inTree I L z g D) (s : Selector K) (d : large I B E)
    (e : FutureRec.Equivalence E) (t : Selector S) (n : ∃ T, D T)
    (u : closedUp I L z g D) :
    large I (CrossCodes.values D (PredChoice.useTree I L z g B E K)) E := by
  let f := PredChoice.useTree I L z g B E K
  obtain ⟨U,h⟩ := n
  intro J k cover
  have p := pickGraph I E D f S t U h J
  obtain ⟨T,m,v⟩ := u _ p
  obtain ⟨x,_,l,_⟩ := graphOn I L z g B E K D a s d T m
  obtain ⟨i,w,y,j,b⟩ := cover x ⟨T,m,l⟩
  obtain ⟨Y,r,z',_⟩ := p i w
  have q : ∃ V, fits E D f J i V := ⟨T,m,x,y,l,j,b⟩
  obtain ⟨x',y',c,j',b'⟩ := (z'.1.2 q).2
  rw [k i w _ _ j' j] at b'
  exact conflict I L z g B E K T Y x x' (v i w Y z') (a Y r) l c
    (e.2.2 _ _ _ b (e.2.1 _ _ b'))
theorem unbounded (a : inTree I L z g D) (s : Selector K) (d : large I B E)
    (e : FutureRec.Equivalence E) (t : Selector S) (n : ∃ T, D T)
    (u : closedUp I L z g D) : ¬ CrossCodes.bounded I D B := by
  intro b
  obtain ⟨J,h,w⟩ := b _ (graphOn I L z g B E K D a s d)
  apply bigImage I L z g B E K D S a s d e t n u J h
  intro x k
  obtain ⟨i,l,v⟩ := w x k
  exact ⟨i,l,x,v,e.1 x⟩
#classicism_check toClosed graphOn conflict bigImage unbounded
#classicism_types toClosed graphOn conflict bigImage unbounded
end Classicism.ClosedTrees
