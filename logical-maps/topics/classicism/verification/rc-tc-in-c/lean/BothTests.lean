import BranchLabel
import ExactProxy
namespace Classicism.BothTests
open FutureRec Forest Heights FinHist Uniform
set_option linter.unusedSectionVars false
variable {ι τ : Type} [Ty ι] [Ty τ]
variable (g : Prop) (D : Pred ι) (B : ι → Pred τ)
def tight := steady g D ∧ wi g D
def small := pack g D ∧ later g (tight g D)
def rows := ∀ i, D i → small g (B i)
def total (z : τ) := ∃ i, D i ∧ B i z
def line (P : Pred τ) (i : ι) := each (B i) P
theorem transport (k : small g D) : later g (small g D) :=
  both (pers _ _ k.1) (again k.2)
theorem unpack (u : g) (k : small g D) : tight g D := now u k.2
theorem below (P : Pred τ) (t : each D (line B P)) : each (total D B) P :=
  fun z h => h.elim fun i k => t i k.1 z k.2
theorem lift (P : Pred τ) (t : each (total D B) P) : each D (line B P) :=
  fun i h z k => t z ⟨i,h,k⟩
theorem point (u : g) (d : tight g D) (k : rows g D B) : tight g (total D B) := by
  constructor
  · rintro z ⟨i,e,h⟩
    exact mpG (mpG (carry (nec% (show D i → B i z → total D B z from
      fun b c => ⟨i,b,c⟩))) (d.1 i e)) ((unpack g _ u (k i e)).1 z h)
  · intro P t
    have m := d.2 (line B P) (fun i h =>
      (unpack g _ u (k i h)).2 P (fun z f => t _ ⟨i,h,f⟩))
    exact mpG (carry (nec% (below D B P))) m
theorem atRow (P : Pred τ) (u : g) (d : steady g D) (k : rows g D B)
    (t : pointwise g (total D B) P) : ∀ i, D i → firm g (line B P i) := by
  intro i h
  apply get g _ u (k i h).1
  have f : (∀ z, total D B z → firm g (P z)) → D i → ∀ z, B i z → firm g (P z) :=
    fun n y z a => n z ⟨i,y,a⟩
  exact mpG (mpG (carry (nec% f)) t) (d i h)
theorem atAll (d : small g D) (k : later g (rows g D B)) (u : g) :
    test g (total D B) := by
  intro P t
  apply liftFirm (carry (nec% (below D B P)))
  apply get _ _ u d.1
  have j := mpG (carry (nec% (show tight g D → steady g D from And.left))) d.2
  exact mpG (mpG (mpG (mpG (carry (nec% (atRow g D B P))) (trueThere g)) j) k) (again t)
theorem sum (d : small g D) (k : later g (rows g D B)) : small g (total D B) :=
  ⟨mpG (mpG (mpG (carry (nec% (atAll g D B))) (transport _ _ d)) (again k)) (trueThere g),
    mpG (mpG (mpG (carry (nec% (point g D B))) (trueThere g)) d.2) k⟩

open CurrentHeight BranchTower
variable (x : ι)
def plus (z : ι) := D z ∨ (g ∧ z = x)
theorem addTest (u : g) (d : test g D) : test g (plus g D x) := by
  intro P t
  have f : (∀ i, plus g D x i → firm g (P i)) → ∀ i, D i → firm g (P i) :=
    fun h i b => h _ (Or.inl b)
  have a := d P (mpG (carry (nec% f)) t)
  have b := now u t x (Or.inr ⟨u,rfl⟩)
  exact liftFirm (carry (nec% (show each D P ∧ P x → each (plus g D x) P from
    fun k i v => v.elim (k.1 i) (fun w => w.2.symm ▸ k.2)))) (together a b)
theorem addTight (u : g) (d : tight g D) : tight g (plus g D x) := by
  constructor
  · rintro i (m|⟨_,rfl⟩)
    · exact mpG (carry (nec% (show D i → plus g D x i from Or.inl))) (d.1 _ m)
    · exact nec% (show g → plus g D i i from fun t => Or.inr ⟨t,rfl⟩)
  · intro P h
    have t := d.2 P (fun i k => h _ (Or.inl k))
    exact mpG (mpG (carry (nec% (show each D P → P x → each (plus g D x) P from
      fun j y i v => v.elim (j i) (fun e => e.2.symm ▸ y)))) t) (h x (Or.inr ⟨u,rfl⟩))
theorem plusSmall (d : small g D) : small g (plus g D x) :=
  ⟨mpG (mpG (carry (nec% (addTest g D x))) (trueThere g)) d.1,
    mpG (mpG (carry (nec% (addTight g D x))) (trueThere g)) d.2⟩
theorem zero : small g (nilH (ι := ι)) := by
  have a : test g (nilH (ι := ι)) :=
    fun P _ => certain (carry (nec% (show each nilH P from fun _ h => False.elim h)))
  have b : tight g (nilH (ι := ι)) :=
    ⟨fun _ h => False.elim h,fun P _ => carry (nec% (show each nilH P from
      fun _ h => False.elim h))⟩
  exact ⟨carry (nec% a),carry (nec% b)⟩

#classicism_check transport unpack below lift point atRow atAll sum addTest addTight plusSmall zero
#classicism_types transport unpack below lift point atRow atAll sum addTest addTight plusSmall zero
end Classicism.BothTests
