import DenseLevels
namespace Classicism.DenseBranch
open Heights Uniform RegularNames FinHist DenseCut FutureRec Forest CurrentHeight CurrentLevels
set_option linter.unusedSectionVars false
variable {α : Type} [Ty α] (g : Prop) (x y : Tree α)
def fixed (u : Tree α) := g ∧ member g u ∧ later g (sound g g u)
theorem stays (h : fixed g x) : later g (fixed g x) :=
  both (trueThere g) (both (carry (BranchCore.keepMember g x h.2.1)) (again h.2.2))
theorem inside (h : fixed g x) (m : prior g y x) : fixed g y :=
  ⟨h.1,(priorMember g _ _ m).1,mpG (mpG (carry (nec% (show sound g g x →
    prior g y x → sound g g y from inherits g g x y (trueThere g)))) h.2.2)
    (priorPersistent g _ _ m).2⟩
theorem forbid (h : fixed g x) (t : ∀ i, prior g i x → prior g i y) :
    later g (¬prior g y x) := by
  have k : le (prior g) x y := build _ _ _ (fun a v => edge _ _ _ (t a v))
  exact byPoss (fun m => excludes _ (ordinary g) x y k
    (lower g g x y (trueThere g) (now h.1 h.2.2) m))
theorem equalOn (j : UniformForest.bothWays g x y)
    (n : ¬prior g x y) (m : ¬prior g y x) :
    ∀ i, prior g i x ↔ prior g i y := by
  em_cases e : x = y
  · rw [e]
    exact fun _ => Iff.rfl
  · have z : ¬comp g x y := fun w => w.elim e (fun b => b.elim n m)
    exact fun _ => ⟨half g x y z j.1 _,half g y x (fun a => z (swap g y x a)) j.2 _⟩
theorem compareHere (a : fixed g x) (b : fixed g y)
    (t : later g (UniformForest.bothWays g x y)) : comp g x y := by
  em_cases d : comp g x y
  · exact d
  · have r := forbid g x y a (half g x y d (now a.1 t).1)
    have s := forbid g y x b (half g y x (fun h => d (swap g y x h)) (now a.1 t).2)
    have z := mpG (mpG (mpG (carry (nec% (equalOn g x y))) t) s) r
    have f : (g → ∀ i, prior g i x ↔ prior g i y) → ∀ i, prior g i x ↔ prior g i y :=
      fun l _ => ⟨fun e => (l (priorPersistent g _ _ e).1 _).mp e,
        fun e => (l (priorPersistent g _ _ e).1 _).mpr e⟩
    exact Or.inl (Forest.ext g x y a.2.1 b.2.1 (modal_K _ _ (nec% f) z))
def result (a b : Tree α) := fixed g a → fixed g b → comp g a b
def allAt (a : Tree α) := ∀ b, result g a b
def inner (a b : Tree α) := below (prior g) (allAt g) a → result g a b
theorem comparePrev (a : fixed g x) (b : fixed g y)
    (w : below (prior g) (allAt g) x) (v : below (prior g) (inner g x) y) :
    UniformForest.bothWays g x y :=
  ⟨fun i h => box_elim w i h y (inside g x i a h) b,
   fun i h => swap g x i (box_elim v i h w a (inside g y i b h))⟩
theorem second (v : below (prior g) (inner g x) y) : inner g x y := by
  intro w a b
  exact compareHere g x y a b (mpG (mpG (mpG (mpG
    (carry (nec% (comparePrev g x y))) (stays g x a)) (stays g y b))
      (carry (modal_four _ w))) (carry (modal_four _ v)))
theorem first (w : below (prior g) (allAt g) x) : allAt g x :=
  fun a => useInduction g (inner g x) (nec% (second g x)) a w
theorem ordered : ∀ a b : Tree α, fixed g a → fixed g b → comp g a b :=
  useInduction g (allAt g) (nec% (first g))
theorem chain : branch (α := α) g (fixed g) :=
  ⟨fun _ h => ⟨h.1,h.2.1,stays g _ h⟩,inside g,fun i j a b m =>
    (ordered g i j a b).elim (fun h => False.elim (m h)) id⟩

#classicism_check stays inside forbid equalOn compareHere comparePrev second first ordered chain
#classicism_types stays inside forbid equalOn compareHere comparePrev second first ordered chain
end Classicism.DenseBranch
