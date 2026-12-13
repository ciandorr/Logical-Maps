import MissingOpen
namespace Classicism.LiveSteps
open Heights Switches OpenCone Visibility OrderReach Reaching FutureRec
open MissingOpen (lower inf unique transport layer)
open PartialSteps (field order uniform halt)
open TruthBasis (prior wo SetT RelT)
set_option linter.unusedSectionVars false
def ask (s r : Prop) := r ∧ later r s ∧ ◇ (s ∧ ¬◇ r)
variable (K : SetT → SetT)
def pick (s r : Prop) :=
  ask s r ∧ K (ask s) r ∧ ∀ z, K (ask s) z → z = r
def next (s y : Prop) := ∃ r, pick K s r ∧ y = pick K s r
theorem existsStep (n : ¬vicinity) (s : Prop) (t : s) : ∃ r, ask s r := by
  obtain ⟨q,a,b⟩ := anywhere s n t
  have k := monotone _ _ (nec% (show s ∧ q → q from And.right))
  have u := modal_K _ _ (nec% (show (◇ (s ∧ q) → ◇ q) → s ∧ ¬◇ q → s ∧ ¬◇ (s ∧ q)
    from fun f d => ⟨d.1,fun v => d.2 (f v)⟩)) k
  exact ⟨s ∧ q,⟨t,a⟩,nec% (show s ∧ q → s from And.left),dia_mono _ _ u b⟩
theorem live (k : Selector K) (n : ¬vicinity) (s : Prop) (t : s) :
    ∃ y, next K s y := by
  obtain ⟨r,b,m,u⟩ := k _ (existsStep n s t)
  exact ⟨pick K s r,r,⟨b,m,u⟩,rfl⟩
theorem single (s y z : Prop) (d : next K s y) (e : next K s z) : y = z := by
  obtain ⟨u,v,r⟩ := d
  obtain ⟨p,q,b⟩ := e
  rw [r,b,v.2.2 _ q.2.1]
theorem cert (s y : Prop) (d : next K s y) : later y (next K s y) := by
  obtain ⟨r,_,e⟩ := d
  subst y
  exact nec% (show pick K s r → next K s (pick K s r) from fun h => ⟨r,h,rfl⟩)
theorem present (s y : Prop) (d : next K s y) : y := by
  obtain ⟨_,b,e⟩ := d
  exact e.symm ▸ b
theorem strict (s y : Prop) (d : next K s y) : later y s ∧ ◇ (s ∧ ¬◇ y) := by
  obtain ⟨r,b,e⟩ := d
  subst y
  have f := nec% (show pick K s r → r from fun h => h.1.1)
  have u := modal_K _ _ (nec% (show (◇ (pick K s r) → ◇ r) → s ∧ ¬◇ r →
    s ∧ ¬◇ (pick K s r) from fun i v => ⟨v.1,fun t => v.2 (i t)⟩)) (monotone _ _ f)
  exact ⟨implications _ _ _ f b.1.2.1,dia_mono _ _ u b.1.2.2⟩
theorem returnAt (s y : Prop) (d : next K s y) : later y (◇ (s ∧ ¬◇ y)) :=
  mpG (carry (nec% (show next K s y → ◇ (s ∧ ¬◇ y) from
    fun h => (strict K s y h).2))) (cert K s y d)
theorem removed (s y : Prop) (d : next K s y) : ¬later s y := by
  intro m
  exact not_dia_of_box_not _ (modal_K _ _ (nec% (show (s → y) → ¬(s ∧ ¬◇ y) from
    fun h t => t.2 (dia_intro y (h t.1)))) m) (strict K s y d).2
variable (g : Prop)
def stage (D : SetT) (y : Prop) := ∃ s, inf g D s ∧ next K s y
theorem det : uniform (stage K g) := by
  refine ⟨?_,?_,?_⟩
  · rintro D E h x ⟨s,l,k⟩
    exact ⟨s,⟨transport g D E s h l.1,
      fun y c => l.2 y (transport g E D y (fun z => (h z).symm) c)⟩,k⟩
  · rintro D x y ⟨s,l,k⟩ ⟨t,a,c⟩
    have p := unique g D s t l a
    subst t
    exact single K s x y k c
  · rintro D x ⟨s,l,k⟩ h
    exact removed K s x k (l.1.2 x h)
theorem ladder (k : Selector K) (u : g) (n : ¬vicinity) (w : boundedWO) :
    ∃ A W, wo A W ∧ (∀ y, A y → ∃ s, inf g (prior A W y) s ∧ next K s y) ∧
      (∃ p, p ∧ lower g A p) ∧ ¬∃ s, inf g A s := by
  let A := field (stage K g)
  have d := PartialSteps.union _ (det K g)
  have a : ∃ p : Prop, p ∧ ∀ y, A y → later p y := by
    em_cases h : ∃ p : Prop, p ∧ ∀ y, A y → later p y
    · exact h
    · apply False.elim
      apply w A (PartialSteps.ordered _ (det K g))
      refine ⟨?_,h⟩
      intro y t
      obtain ⟨s,_,b⟩ := d.2 y t
      exact present K s y b
  obtain ⟨p,t,l⟩ := a
  have j := nec% (show g ∧ p → p from And.right)
  have h : lower g A (g ∧ p) :=
    ⟨nec% (show g ∧ p → g from And.left),fun y b => implications _ _ _ j (l y b)⟩
  refine ⟨A,order (stage K g),d.1,d.2,⟨_,⟨u,t⟩,h⟩,?_⟩
  rintro ⟨s,i⟩
  obtain ⟨y,b⟩ := live K k n s (now (And.intro u t) (i.2 _ h))
  exact halt _ (det K g) y ⟨s,i,b⟩
theorem core (s y : Prop) (d : next K s y) :
    EventOrder.ahead (s ∧ ¬◇ y) y :=
  ⟨returnAt K s y d,nec% (show s ∧ ¬◇ y → ¬◇ y from And.right)⟩
#classicism_check existsStep live single cert present strict returnAt removed det ladder core
#classicism_types existsStep live single cert present strict returnAt removed det ladder core
end Classicism.LiveSteps
