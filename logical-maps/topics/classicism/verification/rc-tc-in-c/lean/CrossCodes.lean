import FinHist
import FutureRec
namespace Classicism.CrossCodes
open FinHist FutureRec
set_option linter.unusedSectionVars false
variable {ι α β : Type} [Ty ι] [Ty α] [Ty β]
variable (I : Pred ι) (A : Pred α) (B : Pred β)
def agrees (P Q : Pred ι) := ∀ i, I i → (P i ↔ Q i)
def codes (R : α → Pred ι) := ∀ P, ∃ a, A a ∧ agrees I (R a) P
def graph (F : α → Pred β) := ∀ a, A a →
    ∃ b, B b ∧ F a b ∧ ∀ c, F a c → c = b
def values (F : α → Pred β) (y : β) := ∃ a, A a ∧ F a y
def enumerated (D : Pred β) := ∃ J : ι → Pred β,
  (∀ i, I i → ∀ x y, J i x → J i y → x = y) ∧
  (∀ b, D b → ∃ i, I i ∧ J i b)
def bounded := ∀ F, graph A B F → enumerated I (values A F)
variable (R : α → Pred ι) (S : β → Pred ι)
def listable (D : Pred β) := ∃ J : ι → Pred β,
  (∀ i, I i → ∀ x y, J i x → J i y → agrees I (S x) (S y)) ∧
  ∀ b, D b → ∃ i, I i ∧ ∃ c, J i c ∧ agrees I (S c) (S b)
theorem symm (P Q : Pred ι) (h : agrees I P Q) : agrees I Q P := fun i k => (h i k).symm
theorem transitive (P Q V : Pred ι) (h : agrees I P Q) (k : agrees I Q V) :
    agrees I P V := fun i e => (h i e).trans (k i e)
theorem trivialEq (P : Pred ι) : agrees I P P := fun _ _ => Iff.rfl
theorem weaken (D : Pred β) (h : enumerated I D) : listable I S D := by
  obtain ⟨J,k,l⟩ := h
  refine ⟨J,?_,?_⟩
  · intro i d x y v w
    rw [k i d x y v w]
    exact trivialEq _ _
  · intro b e
    obtain ⟨i,d,t⟩ := l b e
    exact ⟨i,d,b,t,trivialEq _ _⟩
theorem diagonal (h : codes I B S) : ¬listable I S B := by
  rintro ⟨J,w,u⟩
  let X := fun i => ¬ ∃ b, J i b ∧ S b i
  obtain ⟨b,d,k⟩ := h X
  obtain ⟨i,t,c,v,z⟩ := u b d
  have l : ¬ S b i := fun p => (k i t).mp p ⟨c,v,(z i t).mpr p⟩
  apply l
  apply (k i t).mpr
  rintro ⟨e,a,r⟩
  exact l ((z i t).mp ((w i t e c a v i t).mp r))
variable (K : Pred β → Pred β)
def request (a : α) (b : β) := B b ∧ agrees I (S b) (R a)
def copy (a : α) (b : β) :=
  request I B R S a b ∧ K (request I B R S a) b
theorem total (k : Selector K) (h : codes I B S) :
    graph A B (copy I B R S K) := by
  intro a _
  have d : ∃ b, request I B R S a b := h (R a)
  obtain ⟨b,z,t,v⟩ := k _ d
  exact ⟨b,z.1,⟨z,t⟩,fun c i => v c i.2⟩
theorem allRows (k : Selector K) (h : codes I B S) (j : codes I A R) :
    codes I (values A (copy I B R S K)) S := by
  intro P
  obtain ⟨a,d,t⟩ := j P
  obtain ⟨b,_,z,_⟩ := total I A B R S K k h a d
  exact ⟨b,⟨a,d,z⟩,transitive I _ _ _ z.1.2 t⟩
theorem notBounded (k : Selector K) (h : codes I B S) (j : codes I A R) :
    ¬bounded I A B :=
  fun z => diagonal I _ S (allRows I A B R S K k h j)
    (weaken I S _ (z _ (total I A B R S K k h)))

#classicism_check symm transitive trivialEq weaken diagonal total allRows notBounded
#classicism_types symm transitive trivialEq weaken diagonal total allRows notBounded
end Classicism.CrossCodes
