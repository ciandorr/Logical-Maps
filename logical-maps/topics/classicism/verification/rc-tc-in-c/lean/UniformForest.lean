import Uniform
namespace Classicism.UniformForest
open Forest Heights FutureRec FinHist CurrentHeight Uniform
set_option linter.unusedSectionVars false
variable {α : Type} [Ty α] (g : Prop)
def sound (x : Tree α) := g ∧ member g x ∧ pack g (segment g x)
variable (a b : Tree α)
theorem stays (h : sound g a) : later g (sound g a) :=
  both (trueThere g) (both (carry (BranchCore.keepMember g a h.2.1)) (pers g _ h.2.2))
theorem initial (h : sound g a) (l : prior g b a) : sound g b :=
  ⟨h.1,(priorMember _ _ _ l).1, Uniform.subset g (segment g a) (segment g b)
    (mpG (carry (nec% (show prior g b a → each (segment g b) (segment g a)
      from fun t _ r => (forestLaws _).1 _ _ _ r t))) (priorPersistent _ _ _ l).2) h.2.2⟩

def q (y : Tree α) (x : Tree α) := comp g x y
def bothWays := each (segment g a) (q g b) ∧ each (segment g b) (q g a)
theorem localCuts (h : g → bothWays g a b) (d : g → ¬comp g a b) :
    ∀ x, prior g x a ↔ prior g x b := by
  intro x
  constructor
  · intro t
    have u := (priorPersistent g x a t).1
    exact half g a b (d u) (h u).1 _ t
  · intro t
    have u := (priorPersistent g x b t).1
    exact half g b a (fun k => d u (CurrentHeight.swap g b a k)) (h u).2 _ t
theorem matchPossible (u : g) (i : member g a) (j : member g b)
    (h : later g (bothWays g a b)) : poss g (later g (comp g a b)) := by
  intro k
  have d : later g (¬comp g a b) :=
    mpG (carry (nec% (show ¬later g (comp g a b) → ¬comp g a b from
      fun w t => w (persistComp g a b t)))) k
  have r := modal_K _ _ (modal_K _ _ (nec% (localCuts g a b)) h) d
  exact now u d (Or.inl (Forest.ext g a b i j r))

theorem enhance (P Q : Prop) (m : later g (later g P → poss g (later g Q)))
    (k : firm g P) : firm g Q :=
  mpG (mpG (carry (nec% (show later g (later g P → poss g (later g Q)) →
    poss g (later g P) → poss g (later g Q) from fun l t => flatten (liftPoss l t))))
    (again m)) k
theorem joint (i : sound g a) (j : sound g b)
    (l : pointwise g (segment g a) (q g b))
    (r : pointwise g (segment g b) (q g a)) : firm g (comp g a b) := by
  have t : firm g (bothWays g a b) := together
    (get g _ i.1 i.2.2 _ l) (get g _ j.1 j.2.2 _ r)
  exact enhance g _ _ (mpG (mpG (mpG (carry (nec% (matchPossible g a b))) (trueThere g))
    (carry (BranchCore.keepMember g a i.2.1))) (carry (BranchCore.keepMember g b j.2.1))) t

def result (x y : Tree α) := sound g x → sound g y → firm g (comp g x y)
def allAt (x : Tree α) := ∀ y, result g x y
def inner (x y : Tree α) := below (prior g) (allAt g) x → result g x y
theorem leftAt (i : sound g a) (j : sound g b) (w : ∀ x, prior g x a → allAt g x) :
    ∀ x, segment g a x → firm g (q g b x) :=
  fun x t => w x t b (initial g a x i t) j
theorem rightAt (i : sound g a) (j : sound g b) (d : below (prior g) (allAt g) a)
    (w : ∀ y, prior g y b → inner g a y) :
    ∀ y, segment g b y → firm g (q g a y) :=
  fun y t => liftFirm (carry (nec% (CurrentHeight.swap g a y))) (w y t d i (initial g b y j t))
theorem secondStep (x : Tree α) (w : below (prior g) (inner g a) x) : inner g a x := by
  intro t i j
  apply joint g a x i j
  · exact mpG (mpG (mpG (carry (nec% (leftAt g a x))) (stays g _ i))
      (stays g _ j)) (carry t)
  · exact mpG (mpG (mpG (mpG (carry (nec% (rightAt g a x))) (stays g _ i))
      (stays g _ j)) (carry (modal_four _ t))) (carry w)
theorem firstStep (w : below (prior g) (allAt g) a) : allAt g a :=
  fun x => useInduction g (inner g a) (nec% (secondStep g a)) x w
theorem comparison : ∀ x y : Tree α, sound g x → sound g y → firm g (comp g x y) :=
  useInduction g (allAt g) (nec% (firstStep g))
theorem wholeFamily (u : g) (l : pack g (sound (α := α) g)) :
    firm g (∀ x y : Tree α, sound g x → sound g y → comp g x y) :=
  bothFields g _ _ _ u l l (carry (nec% (stays g))) (carry (nec% (comparison g)))

#classicism_check stays initial localCuts matchPossible enhance joint leftAt rightAt secondStep firstStep comparison wholeFamily
#classicism_types stays initial localCuts matchPossible enhance joint leftAt rightAt secondStep firstStep comparison wholeFamily
end Classicism.UniformForest
