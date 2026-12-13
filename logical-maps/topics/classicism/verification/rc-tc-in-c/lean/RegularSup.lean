import DenseParts
import DecideFields
namespace Classicism.RegularSup
open Heights Uniform RegularNames FinHist DenseCut
set_option linter.unusedSectionVars false
variable {α : Type} [Ty α] (g : Prop)
variable (D P : Pred α)
def reaches (a b : Prop) := later g (core g a → core g b)
def occurs := ∃ i, D i ∧ core g (P i)
def least (b : Prop) :=
  (∀ i, D i → reaches g (P i) b) ∧
  (∀ w, (∀ i, D i → reaches g (P i) w) → reaches g b w)
theorem up (s : steady g D) (i : α) (h : D i) :
    reaches g (P i) (occurs g D P) := by
  have a : later g (D i) → core g (P i) → core g (occurs g D P) :=
    fun t e => intoCore g _ (mpG (mpG (carry (nec% (show D i → core g (P i) →
      occurs g D P from fun l r => ⟨i,l,r⟩))) t) (again e))
  exact mpG (carry (nec% a)) (again (s i h))
theorem attained (k : dwi g D) (w : Prop) (h : ∀ i, D i → reaches g (P i) w) :
    later g (occurs g D P → core g w) := by
  have t := k (fun i => core g (P i) → core g w) h
  have a : (∀ i, D i → core g (core g (P i) → core g w)) →
      occurs g D P → core g w := by
    rintro j ⟨i,l,b⟩
    exact coreIdem g w (inCore g _ _ (again b) (j i l))
  exact mpG (carry (nec% a)) t
theorem smooth (a b : Prop) (h : later g (a → core g b)) : reaches g a b :=
  mpG (carry (nec% (show later g (a → core g b) → core g a → core g b
    from fun k j => coreIdem g b (liftCore g _ _ k j)))) (again h)
theorem join (s : steady g D) (k : dwi g D) :
    least g D P (occurs g D P) :=
  ⟨up g D P s,fun w h => smooth g _ _ (attained g D P k w h)⟩
def reflected := ∀ Q : Pred α, poss g (occurs g D Q) →
  ∃ i, D i ∧ poss g (core g (Q i))
theorem obstruct (u : g) : ¬core g False :=
  fun v => now u v (carry (nec% (show ¬False from id)))
theorem sees (s : later g (steady g D)) (t : ∀ Q : Pred α, least g D Q (occurs g D Q)) : reflected g D := by
  intro Q z
  em_cases a : ∃ i, D i ∧ poss g (core g (Q i))
  · exact a
  · have b : ∀ i, D i → reaches g (Q i) False := by
      intro i e
      exact mpG (carry (nec% (show ¬core g (Q i) → core g (Q i) → core g False from
        fun h m => False.elim (h m)))) (byPoss (fun v => a ⟨i,e,v⟩))
    have n : later g (¬core g (occurs g D Q)) :=
      mpG (mpG (carry (nec% (show g → (core g (occurs g D Q) → core g False) →
        ¬core g (occurs g D Q) from fun u d h => obstruct g u (d h)))) (trueThere g))
        ((t Q).2 _ b)
    have m : steady g D → ¬core g (occurs g D Q) → ¬occurs g D Q := by
      rintro r l ⟨i,h,j⟩
      exact l (intoCore g _ (mpG (mpG (carry (nec% (show D i → core g (Q i) →
        occurs g D Q from fun b c => ⟨i,b,c⟩))) (r i h)) (again j)))
    exact False.elim (z (mpG (mpG (carry (nec% m)) s) n))
theorem reflection (s : later g (steady g D)) (m : reflected g D) : dwi g D := by
  intro Q h
  let T := fun i => later g (¬Q i)
  have a : ¬poss g (occurs g D T) := by
    intro e
    obtain ⟨i,f,t⟩ := m T e
    have b : later g (¬T i) :=
      mpG (mpG (carry (nec% (show g → Q i → ¬T i from
        fun b z j => now b j z))) (trueThere g)) (h _ f)
    exact t (refuse g _ b)
  have t : steady g D → later g (¬occurs g D T) → ∀ i, D i → core g (Q i) := by
    intro r b i f
    em_cases u : core g (Q i)
    · exact u
    · have d : poss g (T i) := by
        intro v
        exact u v
      have e : T i → core g (T i) := fun n => intoCore g _ (again n)
      have j : D i → ¬occurs g D T → ¬T i := fun x y z => y ⟨i,x,e z⟩
      exact False.elim (d (mpG (mpG (carry (nec% j)) (r i f)) b))
  exact mpG (mpG (carry (nec% t)) s) (again (byPoss a))
theorem iffRef (s : later g (steady g D)) (u : g) : dwi g D ↔ reflected g D :=
  ⟨fun k => sees g D s (fun Q => join g D Q (now u s) k),reflection g D s⟩

#classicism_check up attained smooth join obstruct sees reflection iffRef
#classicism_types up attained smooth join obstruct sees reflection iffRef
end Classicism.RegularSup
