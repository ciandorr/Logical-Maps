import Fold
import TreeChoice
namespace Classicism.PredChoice
open FinHist FutureRec Fold TreeChoice
set_option linter.unusedSectionVars false
variable {ι σ : Type} [Ty ι] [Ty σ]
variable (I : Pred ι) (L : ι → ι → Pred ι) (z : ι) (g : Prop)
variable (B : Pred σ) (E : σ → Pred σ) (K : Pred σ → Pred σ)
def ask (_ : Pred ι) (H : Pred ι → Pred σ) (x : σ) :=
  B x ∧ ∀ T y, good I L z g T → H T y → ¬ E x y
def useTree :=
  graph (trim (edge I L z g)) K (ask I L z g B E)
def report (G : Pred ι → Pred σ) (T : Pred ι) (i : ι) (x : σ) :=
  let Y := sub I L z g T i
  Y z ∧ good I L z g Y ∧ G Y x
def singleValued (G : Pred ι → Pred σ) :=
  ∀ T x y, G T x → G T y → x = y
theorem one (s : Selector K) :
    singleValued (ι := ι) (useTree I L z g B E K) := by
  intro T x y h k
  unfold useTree at h k
  rw [graphEq _ _ _ (nec% (trimInduction (edge I L z g))) T] at h k
  obtain ⟨b,_,_,v⟩ := s _ ⟨x,h.1⟩
  exact (v x h.2).trans (v y k.2).symm
theorem askExists (d : large I B E) (G : Pred ι → Pred σ) (p : singleValued G)
    (T : Pred ι) :
    ∃ x, ask I L z g B E T (cut (trim (edge I L z g)) G T) x := by
  em_cases k : ∃ x, ask I L z g B E T (cut (trim (edge I L z g)) G T) x
  · exact k
  apply False.elim
  apply d (report I L z g G T) (fun _ _ x y a b => p _ x y a.2.2 b.2.2)
  intro x b
  em_cases h : ∃ i, I i ∧ ∃ y, report I L z g G T i y ∧ E x y
  · exact h
  apply False.elim
  apply k
  refine ⟨x,b,?_⟩
  rintro Y y a ⟨⟨⟨i,u,v,rfl⟩,_⟩,l⟩ q
  exact h ⟨i,u,y,⟨v,a,l⟩,q⟩
theorem selections (s : Selector K) (d : large I B E) :
    CrossCodes.graph (good I L z g) B (useTree I L z g B E K) := by
  intro T _
  have v := one I L z g B E K s
  obtain ⟨x,h,_⟩ := singleRow (trim (edge I L z g)) K (ask I L z g B E)
    (nec% (trimInduction (edge I L z g))) s T (askExists I L z g B E d _ v T)
  exact ⟨x,(graphRule _ _ _ (nec% (trimInduction (edge I L z g))) T x h).1,
    h,fun y e => v T y x e h⟩
theorem avoids (p : ∀ i, I i → label I L z g i) (H : ι → Pred ι) (i : ι) (d : I i)
    (a : good I L z g (H i)) (x y : σ)
    (h : useTree I L z g B E K (root I L z g H) x)
    (k : useTree I L z g B E K (H i) y) : ¬ E x y :=
  (graphRule _ _ _ (nec% (trimInduction (edge I L z g))) _ x h).2 _ y a
    ⟨⟨includeChild I L z g H i d (p i d) a,a.2.2⟩,k⟩
def escapes (G : Pred ι → Pred σ) :=
  ∀ H : ι → Pred ι, ∃ x, CrossCodes.values (good I L z g) G x ∧
    ∀ i, I i → good I L z g (H i) → ∀ y, G (H i) y → ¬ E x y
theorem escape (m : guard I L z g) (p : ∀ i, I i → label I L z g i) (s : Selector K) (d : large I B E) :
    escapes I L z g E (useTree I L z g B E K) := by
  intro H
  obtain ⟨x,_,h,_⟩ := selections I L z g B E K s d _ (rootGood I L z g H m)
  exact ⟨x,⟨_,rootGood I L z g H m,h⟩,fun i u v y k =>
    avoids I L z g B E K p H i u v x y h k⟩
#classicism_check one askExists selections avoids escape
#classicism_types one askExists selections avoids escape
end Classicism.PredChoice
