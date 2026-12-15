import Heights

namespace Classicism.RegularNames
open Heights
set_option linter.unusedSectionVars false
variable {ι : Type} [Ty ι] (g : Prop)
def core (p : Prop) := later g (¬ later g (¬ p))
def rd (X : ι → Prop) (x : ι) := g ∧ core g (X x)
def bad (p q : Prop) := core g p ∧ later g (¬ q)
def witness (X Y : ι → Prop) := ∃ x, bad g (X x) (Y x)
theorem intoCore (p : Prop) (t : later g p) : core g p :=
  mpG (mpG (carry (nec% (show g → p → ¬ later g (¬ p)
    from fun u w v => now u v w))) (trueThere g)) t
theorem corePersist (p : Prop) (h : core g p) : later g (core g p) := again h
theorem refuse (p : Prop) (k : later g (¬p)) : later g (¬core g p) :=
  mpG (mpG (carry (nec% (show g → later g (¬p) → ¬ core g p
    from fun u h f => now u f h))) (trueThere g)) (again k)
theorem coreIdem (p : Prop) (t : core g (core g p)) : core g p :=
  mpG (carry (nec% (show (¬later g (¬core g p)) → ¬later g (¬p)
    from fun h e => h (refuse g p e)))) t
theorem coreGuard (p : Prop) :
    core g (g ∧ core g p) ↔ core g p := by
  constructor
  · intro t
    apply coreIdem
    exact mpG (carry (nec% (show (¬later g (¬(g ∧ core g p))) → ¬later g (¬core g p)
      from fun h k => h (mpG (carry (nec% (show ¬core g p → ¬(g ∧ core g p)
        from fun u v => u v.2))) k)))) t
  · intro t
    exact intoCore g _ (both (trueThere g) (corePersist g p t))
theorem rdIdem (X : ι → Prop) : rd g (rd g X) = rd g X := by
  apply intensionality
  exact nec% (show ∀ x, rd g (rd g X) x ↔ rd g X x from fun x =>
    ⟨fun h => ⟨h.1,(coreGuard g (X x)).mp h.2⟩,fun h =>
      ⟨h.1,(coreGuard g (X x)).mpr h.2⟩⟩)
theorem badPersists (p q : Prop) (h : bad g p q) : later g (bad g p q) :=
  both (corePersist g p h.1) (again h.2)
theorem witPersists (X Y : ι → Prop) (h : witness g X Y) : later g (witness g X Y) := by
  obtain ⟨x,hx⟩ := h
  exact mpG (carry (nec% (show bad g (X x) (Y x) → witness g X Y
    from fun t => ⟨x,t⟩))) (badPersists g _ _ hx)

theorem fromNoBad (p q : Prop) (u : later g (¬bad g p q)) (h : core g p) :
    core g q :=
  mpG (mpG (carry (nec% (show ¬bad g p q → core g p → ¬later g (¬q)
    from fun v k b => v ⟨k,b⟩))) u) (corePersist g p h)
theorem fromNoWitness (X Y : ι → Prop) (u : later g (¬witness g X Y)) :
    ∀ x, rd g X x → rd g Y x := by
  intro x h
  exact ⟨h.1, fromNoBad g _ _
    (mpG (carry (nec% (show (¬witness g X Y) → ¬bad g (X x) (Y x)
      from fun k b => k ⟨x,b⟩))) u) h.2⟩
theorem comparison (X Y : ι → Prop) (u : later g (¬witness g X Y)) :
    PersistentChain.le (rd g X) (rd g Y) :=
  modal_K _ _ (nec% (fromNoWitness g X Y)) (bare u)
theorem equality (X Y : ι → Prop) (u : later g (¬witness g X Y))
    (w : later g (¬witness g Y X)) : rd g X = rd g Y :=
  PersistentChain.anti (comparison g X Y u) (comparison g Y X w)

def recurs (p : Prop) := p → core g p
theorem stable (p : Prop) (h : later g (p → later g p)) (k : recurs g (¬p)) :
    p ∨ later g (¬p) := by
  em_cases a : p
  · exact Or.inl a
  · exact Or.inr (mpG (mpG (carry (nec% (show (p → later g p) →
      (¬later g (¬¬p)) → ¬p from fun j b y =>
        b (mpG (carry (nec% (show p → ¬¬p from fun w v => v w))) (j y))))) h) (k a))
theorem recover (p : Prop) (u : g) (h : later g (p → later g p))
    (k : recurs g (¬p)) : core g p ↔ p := by
  constructor
  · intro t
    exact (stable g p h k).elim id (fun b => False.elim (now u t b))
  · exact fun t => intoCore g p (now u h t)
theorem witSettled (X Y : ι → Prop) (k : recurs g (¬witness g X Y))
    (n : ¬witness g X Y) : PersistentChain.le (rd g X) (rd g Y) :=
  comparison g X Y ((stable g _ (carry (nec% (witPersists g X Y))) k).elim
    (fun w => False.elim (n w)) id)

#classicism_check intoCore corePersist refuse coreIdem coreGuard rdIdem badPersists witPersists fromNoBad fromNoWitness comparison equality stable recover witSettled
#classicism_types intoCore corePersist refuse coreIdem coreGuard rdIdem badPersists witPersists fromNoBad fromNoWitness comparison equality stable recover witSettled
end Classicism.RegularNames
