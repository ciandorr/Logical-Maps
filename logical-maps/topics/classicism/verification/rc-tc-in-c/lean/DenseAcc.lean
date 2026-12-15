import RegularNames
import FutureRec

namespace Classicism.DenseAcc
open Heights RegularNames FutureRec
set_option linter.unusedSectionVars false
variable {ι : Type} [Ty ι] (g : Prop) (r : ι → ι → Prop)
def stays := later g (∀ b a, r b a → later g (r b a))
def need (P : ι → Prop) (a : ι) := later g (∀ b, r b a → ¬later g (¬ P b))
def closedD (P : ι → Prop) := later g (∀ a, need g r P a → P a)
def denseA (a : ι) := later g (∀ P, closedD g r P → P a)
def restriction (b a : ι) := g ∧ r b a

theorem maybeMap (p q : Prop) (e : later g (p → q)) (h : ¬later g (¬p)) :
    ¬later g (¬q) :=
  fun k => h (mpG (mpG (carry (nec% (show (p → q) → ¬q → ¬p
    from fun f n x => n (f x)))) e) k)
theorem moveTest (P Q : ι → Prop) (e : later g (∀ x, P x → Q x)) (b : ι) :
    ¬later g (¬P b) → ¬later g (¬Q b) :=
  maybeMap g _ _ (mpG (carry (nec% (show (∀ x, P x → Q x) → P b → Q b
    from fun j => j b))) e)
theorem needMono (P Q : ι → Prop) (a : ι) (e : later g (∀ x, P x → Q x))
    (k : need g r P a) : need g r Q a :=
  mpG (mpG (carry (nec% (show later g (∀ x, P x → Q x) →
    (∀ b, r b a → ¬later g (¬P b)) → ∀ b, r b a → ¬later g (¬Q b)
    from fun h f b t => moveTest g P Q h b (f b t)))) (again e)) k

theorem inst (P : ι → Prop) (u : g) (h : closedD g r P) :
    ∀ a, denseA g r a → P a := fun _ t => now u t P h

theorem applies (u : g) (a : ι) (h : need g r (denseA g r) a) :
    ∀ P, closedD g r P → P a := by
  intro P k
  have e := mpG (mpG (carry (nec% (inst g r P))) (trueThere g)) (again k)
  exact now u k a (needMono g r _ _ a e h)
theorem introDense (a : ι) (h : need g r (denseA g r) a) : denseA g r a :=
  mpG (mpG (carry (nec% (show g → need g r (denseA g r) a → ∀ P, closedD g r P → P a from fun u => applies g r u a))) (trueThere g))
    (again h)
theorem needClosed (P : ι → Prop) (h : closedD g r P) : closedD g r (need g r P) :=
  mpG (carry (nec% (show later g (∀ a, need g r P a → P a) →
    ∀ a, need g r (need g r P) a → need g r P a from
    fun t a => needMono g r _ _ a t))) (again h)
theorem elimDense (u : g) (a : ι) (k : denseA g r a) :
    need g r (denseA g r) a :=
  now u k _ (needClosed g r _ (carry (nec% (introDense g r))))

theorem fixed (u : g) (a : ι) : denseA g r a ↔ need g r (denseA g r) a :=
  ⟨elimDense g r u a,introDense g r a⟩


theorem refute (P : ι → Prop) (a b : ι) (k : later g (r b a))
    (e : later g (¬P b)) : later g (¬need g r P a) :=
  mpG (mpG (mpG (carry (nec% (show g → r b a → later g (¬P b) → ¬need g r P a
    from fun u t z f => now u f b t z))) (trueThere g)) k) (again e)
theorem needCore (P : ι → Prop) (a : ι) (s : stays g r)
    (k : core g (need g r P a)) : need g r P a :=
  mpG (mpG (carry (nec% (show (∀ b a, r b a → later g (r b a)) →
    ¬later g (¬need g r P a) → ∀ b, r b a → ¬later g (¬P b) from
    fun l f b h v => f (refute g r P a b (l b a h) v)))) s) k
theorem acceptCore (a : ι) (s : stays g r) (k : core g (denseA g r a)) :
    denseA g r a := by
  have e : later g (denseA g r a → need g r (denseA g r) a) :=
    mpG (carry (nec% (show g → denseA g r a → need g r (denseA g r) a
      from fun u => elimDense g r u a))) (trueThere g)
  exact introDense g r a (needCore g r _ a s
    (mpG (mpG (carry (nec% (maybeMap g (denseA g r a) (need g r (denseA g r) a))))
      (again e)) k))
theorem regularResult (s : stays g r) :
    rd g (denseA g r) = (fun a => g ∧ denseA g r a) := by
  apply intensionality
  exact modal_K _ _ (nec% (show stays g r → ∀ a, rd g (denseA g r) a ↔
    (g ∧ denseA g r a) from fun t a => ⟨fun k => ⟨k.1,acceptCore g r a t k.2⟩,
      fun k => ⟨k.1,intoCore g _ (again k.2)⟩⟩)) (bare s)

theorem raise (P : ι → Prop) (a : ι) (k : below (restriction g r) P a) :
    need g r P a :=
  mpG (mpG (carry (nec% (show g → (∀ b, restriction g r b a → P b) →
    ∀ b, r b a → ¬later g (¬P b) from fun u h b e n => now u n (h b ⟨u,e⟩))))
    (trueThere g)) (carry k)
def soften (P : ι → Prop) (x : ι) := g → P x
theorem under (P : ι → Prop) (a : ι) (k : below (restriction g r) (soften g P) a) :
    below (restriction g r) P a :=
  modal_K _ _ (nec% (show (∀ b, restriction g r b a → soften g P b) →
    ∀ b, restriction g r b a → P b from fun h b e => h b e e.1)) k
theorem strengthen (P : ι → Prop) (h : closedD g r P) :
    progressive (restriction g r) (soften g P) :=
  modal_K _ _ (nec% (show (g → ∀ a, need g r P a → P a) →
    ∀ a, below (restriction g r) (soften g P) a → soften g P a from
    fun e a t u => e u a (raise g r P a (under g r P a t)))) h
theorem toDense (a : ι) (h : accessible (restriction g r) a) : denseA g r a :=
  mpG (mpG (carry (nec% (show g → accessible (restriction g r) a →
    ∀ P, closedD g r P → P a from
    fun u k P t => accAt _ _ (strengthen g r P t) a k u))) (trueThere g)) (carry (modal_four _ h))


def stopAt (P : ι → Prop) (a : ι) := ∃ b, r b a ∧ later g (¬P b)
theorem stopStays (P : ι → Prop) (a : ι) (u : g) (s : stays g r) (w : stopAt g r P a) :
    later g (stopAt g r P a) := by
  obtain ⟨b,k,t⟩ := w
  exact mpG (mpG (carry (nec% (show r b a → later g (¬P b) → stopAt g r P a
    from fun e f => ⟨b,e,f⟩))) (now u s b a k)) (again t)
theorem noStop (P : ι → Prop) (a : ι) :
    need g r P a ↔ later g (¬stopAt g r P a) := by
  constructor
  · apply mpG
    apply carry
    apply nec% (show (∀ b, r b a → ¬later g (¬P b)) → ¬stopAt g r P a
      from fun o w => w.elim (fun b z => o b z.1 z.2))
  · apply mpG
    apply carry
    apply nec% (show ¬stopAt g r P a → ∀ b, r b a → ¬later g (¬P b)
      from fun f b t k => f ⟨b,t,k⟩)
theorem fromActual (P : ι → Prop) (a : ι) (s : stays g r)
    (w : recurs g (¬stopAt g r P a)) (h : ¬stopAt g r P a) : need g r P a := by
  have m := mpG (mpG (carry (nec% (stopStays g r P a))) (trueThere g)) (again s)
  exact (noStop g r P a).mpr ((stable g _ m w).elim (fun u => False.elim (h u)) id)

theorem testRegular (P : ι → Prop) (s : stays g r) :
    rd g (need g r P) = (fun a => g ∧ need g r P a) := by
  apply intensionality
  exact modal_K _ _ (nec% (show stays g r → ∀ a, rd g (need g r P) a ↔
    (g ∧ need g r P a) from fun t a => ⟨fun k => ⟨k.1,needCore g r P a t k.2⟩,
      fun k => ⟨k.1,intoCore g _ (again k.2)⟩⟩)) (bare s)
theorem currentStep (P : ι → Prop)
    (h : PersistentChain.le (fun a => g ∧ need g r P a) P) : closedD g r P :=
  mpG (mpG (carry (nec% (show g → (∀ a, g ∧ need g r P a → P a) →
    ∀ a, need g r P a → P a from fun u l a w => l a ⟨u,w⟩))) (trueThere g)) (carry h)

theorem liftTest (P : ι → Prop) (s : stays g r)
    (k : recurs g (¬witness g (need g r P) P))
    (h : ¬witness g (need g r P) P) (z : rd g P = P) : closedD g r P := by
  have v := witSettled g _ _ k h
  rw [testRegular g r P s] at v
  apply currentStep
  exact PersistentChain.trans v (show PersistentChain.le (rd g P) P by rw [z]; exact PersistentChain.refl _)

#classicism_check maybeMap moveTest needMono inst applies introDense needClosed elimDense fixed refute needCore acceptCore regularResult raise under strengthen toDense stopStays noStop fromActual testRegular currentStep liftTest
#classicism_types maybeMap moveTest needMono inst applies introDense needClosed elimDense fixed refute needCore acceptCore regularResult raise under strengthen toDense stopStays noStop fromActual testRegular currentStep liftTest
end Classicism.DenseAcc
