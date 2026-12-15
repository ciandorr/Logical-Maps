import Crowns
namespace Classicism.TreeChoice
open FinHist FutureRec SetChoices Crowns
set_option linter.unusedSectionVars false
variable {ι τ σ : Type} [Ty ι] [Ty τ] [Ty σ]
variable (W : Pred τ) (L : ι → τ → Pred τ) (z : τ) (I : Pred ι)
variable (B : Pred σ) (E : σ → Pred σ) (K : Pred σ → Pred σ)
def exhausted (F : ι → Pred σ) :=
  ∀ x, B x → ∃ i, I i ∧ ∃ y, F i y ∧ E x y
def large := ∀ F, (∀ i, I i → ∀ x y, F i x → F i y → x = y) →
  ¬ exhausted I B E F
def ask (_ : Tree ι τ) (H : Tree ι τ → Pred σ) (x : σ) :=
  B x ∧ ∀ T y, good W L z I T → H T y → ¬ E x y
def useTree :=
  graph (trim (edge W L z I)) K (ask W L z I B E)
def report (G : Tree ι τ → Pred σ) (T : Tree ι τ) (i : ι) (x : σ) :=
  let Y := child W L z T i
  T i z ∧ good W L z I Y ∧ G Y x
def singleValued (G : Tree ι τ → Pred σ) :=
  ∀ T x y, G T x → G T y → x = y
theorem one (s : Selector K) :
    singleValued (ι := ι) (τ := τ) (useTree W L z I B E K) := by
  intro T x y h k
  unfold useTree at h k
  rw [graphEq _ _ _ (nec% (trimInduction (edge W L z I))) T] at h k
  obtain ⟨b,_,_,v⟩ := s _ ⟨x,h.1⟩
  exact (v x h.2).trans (v y k.2).symm
theorem askExists (d : large I B E) (G : Tree ι τ → Pred σ) (p : singleValued G)
    (T : Tree ι τ) :
    ∃ x, ask W L z I B E T (cut (trim (edge W L z I)) G T) x := by
  em_cases k : ∃ x, ask W L z I B E T (cut (trim (edge W L z I)) G T) x
  · exact k
  apply False.elim
  apply d (report W L z I G T) (fun _ _ x y a b => p _ x y a.2.2 b.2.2)
  intro x b
  em_cases h : ∃ i, I i ∧ ∃ y, report W L z I G T i y ∧ E x y
  · exact h
  apply False.elim
  apply k
  refine ⟨x,b,?_⟩
  rintro Y y a ⟨⟨⟨i,u,v,rfl⟩,_⟩,l⟩ q
  exact h ⟨i,u,y,⟨v,a,l⟩,q⟩
theorem selections (s : Selector K) (d : large I B E) :
    CrossCodes.graph (good W L z I) B (useTree W L z I B E K) := by
  intro T _
  have v := one W L z I B E K s
  obtain ⟨x,h,_⟩ := singleRow (trim (edge W L z I)) K (ask W L z I B E)
    (nec% (trimInduction (edge W L z I))) s T (askExists W L z I B E d _ v T)
  exact ⟨x,(graphRule _ _ _ (nec% (trimInduction (edge W L z I))) T x h).1,
    h,fun y e => v T y x e h⟩
theorem avoids (m : proper W L z) (H : ι → Tree ι τ) (i : ι) (d : I i)
    (a : good W L z I (H i)) (x y : σ)
    (h : useTree W L z I B E K (root W L z I H) x)
    (k : useTree W L z I B E K (H i) y) : ¬ E x y :=
  (graphRule _ _ _ (nec% (trimInduction (edge W L z I))) _ x h).2 _ y a
    ⟨⟨includeChild W L z I H m i d a,a.2⟩,k⟩
def escapes (G : Tree ι τ → Pred σ) :=
  ∀ H : ι → Tree ι τ, ∃ x, CrossCodes.values (good W L z I) G x ∧
    ∀ i, I i → good W L z I (H i) → ∀ y, G (H i) y → ¬ E x y
theorem escape (m : proper W L z) (s : Selector K) (d : large I B E) :
    escapes W L z I E (useTree W L z I B E K) := by
  intro H
  obtain ⟨x,_,h,_⟩ := selections W L z I B E K s d _ (rootGood W L z I H)
  exact ⟨x,⟨_,rootGood W L z I H,h⟩,fun i u v y k =>
    avoids W L z I B E K m H i u v x y h k⟩
#classicism_check one askExists selections avoids escape
#classicism_types one askExists selections avoids escape
end Classicism.TreeChoice
