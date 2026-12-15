import RaiseCut
import NoLanding
import Uniform
import CurrentLevels
namespace Classicism.DenseCut
open FutureRec Heights Forest CurrentHeight RegularNames Uniform MaskTest
set_option linter.unusedSectionVars false
variable {α ι : Type} [Ty α] [Ty ι] (g c : Prop)
def dwi (A : D ι) := ∀ P : D ι, (∀ a, A a → later c (P a)) →
    later c (∀ a, A a → core c (P a))
def sound (a : Tree α) := dwi c (segment g a)
theorem weaken (A : D ι) (h : wi c A) : dwi c A := by
  intro P k
  have b := h (fun a => core c (P a))
  exact b (fun a v => corePersist c _ (intoCore c _ (k a v)))
theorem liftCore (p q : Prop) (w : later c (p → q)) (h : core c p) : core c q :=
  mpG (mpG (carry (nec% (DenseAcc.maybeMap c p q))) (again w)) h
theorem inCore (p q : Prop) (w : later c p) (h : core c (p → q)) : core c q :=
  liftCore c _ _ (mpG (carry (nec% (show p → (p → q) → q from fun t k => k t))) w) h
theorem guardEdge (s : later c g) (a b : Tree α) (h : prior g a b) :
    later c (prior g a b) :=
  GuardCompare.narrow s (priorPersistent g _ _ h).2
variable (x y z : Tree α)
theorem inherits (s : later c g) (k : sound g c x) (h : prior g y x) : sound g c y := by
  intro P l
  have v : ∀ a, segment g x a → later c (prior g a y → P a) := by
    intro a u
    rcases (forestLaws g).2.1 a y x u h with e|e|e
    · subst a
      exact carry (nec% (show prior g y y → P y from fun d => False.elim (strict g _ d)))
    · exact mpG (carry (nec% (show P a → prior g a y → P a from fun w _ => w))) (l a e)
    · exact mpG (carry (nec% (show prior g y a → prior g a y → P a from
        fun w d => False.elim (strict g _ ((forestLaws g).1 _ _ _ w d)))))
        (guardEdge g c s _ _ e)
  have m : later c g → prior g y x →
      (∀ a, segment g x a → core c (prior g a y → P a)) →
      ∀ a, segment g y a → core c (P a) :=
    fun j t f a w => inCore c _ _ (guardEdge g c j a y w) (f a ((forestLaws g).1 _ _ _ w t))
  exact mpG (mpG (mpG (carry (nec% m)) (again s)) (guardEdge g c s _ _ h)) (k _ v)
theorem hits (k : sound g c x) (m : poss c (prior g y x)) :
    ∃ a, prior g a x ∧ poss c (y = a) := by
  em_cases b : ∃ a, prior g a x ∧ poss c (y = a)
  · exact b
  · have j := k (fun a => y ≠ a) (fun a h => byPoss (fun v => b ⟨a,h,v⟩))
    have t : c → (∀ a, segment g x a → core c (y ≠ a)) → ¬prior g y x :=
      fun u e w => now u (e y w) (carry (nec% (show ¬ y ≠ y from fun n => n rfl)))
    exact False.elim (m (mpG (mpG (carry (nec% t)) (trueThere c)) j))
def represents (a b : Tree α) := sound g c b ∧ poss c (a = b)
def forced (a b : Tree α) := later c (prior g a b)
def sim (r t S : ι → D ι) := ∀ a b, S a b → ∀ i, r i a → ∃ j, t j b ∧ S i j
theorem compare (s : later c g) :
    sim (forced g c (α := α)) (prior g) (represents g c) := by
  rintro a b ⟨k,h⟩ i m
  have u := liftPoss (mpG (carry (nec% (show prior g i a → a = b → prior g i b from
    fun w e => e ▸ w))) m) h
  obtain ⟨j,t,z⟩ := hits g c b i k u
  exact ⟨j,t,inherits g c b j s k t,z⟩
theorem reverse (s : later c g) : sim (prior g (α := α)) (forced g c) (fun a b => a = b) := by
  rintro a _ rfl i h
  exact ⟨i,guardEdge g c s _ _ h,rfl⟩
theorem ordinary : CurrentLevels.inductionR (prior g (α := α)) :=
  fun P f a => BranchCore.ordinary _ (wellFounded g) P (fun b _ => f b) a True.intro
theorem simulated (s : later c g) :
    CurrentLevels.simulation (prior g (α := α)) (represents g c) :=
  fun a b d i h => compare g c s a b d i (guardEdge g c s _ _ h)
theorem upper (s : later c g) (k : sound g c x) (m : poss c (y = x)) :
    CurrentLevels.le (prior g) y x := ⟨_,simulated g c s,k,m⟩
theorem lower (s : later c g) (k : sound g c x) (m : poss c (prior g y x)) :
    CurrentLevels.lt (prior g) y x := by
  obtain ⟨a,h,v⟩ := hits g c x y k m
  exact ⟨a,h,upper g c a y s (inherits g c x a s k h) v⟩
def accNow (r : ι → D ι) (a : ι) :=
    ∀ P : D ι, (∀ b, (∀ i, r i b → P i) → P b) → P a
theorem accessibleNow (s : later c g) (k : sound g c x) (m : poss c (y = x)) :
    accNow (forced g c) y := by
  intro P f
  have w : ∀ a b : Tree α, represents g c b a → P b := by
    apply ordinary g (fun a => ∀ b, represents g c b a → P b)
    intro a ih b v
    apply f
    intro i t
    obtain ⟨j,p,u⟩ := compare g c s b a v i t
    exact ih j p i u
  exact w x y ⟨k,m⟩
theorem atRoot (s : later c g) (k : sound g c x) (m : ◇ c) : accNow (forced g c) x := by
  apply accessibleNow g c x x s k
  intro w
  exact not_dia_of_box_not _ (modal_K _ _ (nec% (show (c → x ≠ x) → ¬ c from
    fun u t => u t rfl)) w) m

#classicism_check weaken liftCore inCore guardEdge inherits hits compare reverse ordinary simulated upper lower accessibleNow atRoot
#classicism_types weaken liftCore inCore guardEdge inherits hits compare reverse ordinary simulated upper lower accessibleNow atRoot
end Classicism.DenseCut
