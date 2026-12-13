import DenseRestriction
import UniformForest
namespace Classicism.DenseLevels
open Heights Uniform RegularNames FinHist DenseCut FutureRec Forest CurrentHeight CurrentLevels
set_option linter.unusedSectionVars false
variable {α : Type} [Ty α] (g : Prop) (x y : Tree α)
def readyNow := UniformForest.sound g x ∧ sound g g x
def stable := UniformForest.sound g x ∧ later g (sound g g x)
theorem ready (h : stable g x) : readyNow g x := ⟨h.1,now h.1.1 h.2⟩
theorem persists (h : stable g x) : later g (stable g x) :=
  both (UniformForest.stays g x h.1) (again h.2)
theorem earlier (h : stable g x) (m : prior g y x) : stable g y :=
  ⟨UniformForest.initial g x y h.1 m,
   mpG (mpG (carry (nec% (show sound g g x → prior g y x → sound g g y from
     inherits g g x y (trueThere g)))) h.2) (priorPersistent g y x m).2⟩
theorem possibleEq (a : readyNow g x) (b : readyNow g y)
    (e : poss g (x = y)) : core g (x = y) := by
  have h := upper g g y x (trueThere g) b.2 e
  have k := upper g g x y (trueThere g) a.2
    (liftPoss (carry (nec% (show x = y → y = x from Eq.symm))) e)
  have d : later g (¬prior g x y) := byPoss (fun j =>
    excludes _ (ordinary g) y x k (lower g g y x (trueThere g) b.2 j))
  have f : later g (¬prior g y x) := byPoss (fun j =>
    excludes _ (ordinary g) x y h (lower g g x y (trueThere g) a.2 j))
  have w : later g (comp g x y → x = y) :=
    mpG (mpG (carry (nec% (show ¬prior g x y → ¬prior g y x → comp g x y → x = y
      from fun n l z => z.elim id (fun j => j.elim (fun p => False.elim (n p))
       (fun p => False.elim (l p)))))) d) f
  exact liftCore g _ _ (mpG (mpG (carry (nec% (show g → (comp g x y → x = y) →
    later g (comp g x y) → x = y from fun u j v => j (now u v)))) (trueThere g)) w)
    (UniformForest.comparison g x y a.1 b.1)
theorem codeOfDense (h : core g (x = y)) : Decode.code g x = Decode.code g y := by
  have l : core g ((fun i => i = x) = (fun i => i = y)) :=
    liftCore g _ _ (carry (nec% (show x = y → (fun i => i = x) = (fun i => i = y)
      from fun e => e ▸ rfl))) h
  exact Decode.same g _ _ l
theorem collapse (a : readyNow g x) (b : readyNow g y)
    (e : poss g (x = y)) : Decode.code g x = Decode.code g y :=
  codeOfDense g x y (possibleEq g x y a b e)
theorem separation (a : readyNow g x) (b : readyNow g y)
    (n : Decode.code g x ≠ Decode.code g y) : later g (x ≠ y) :=
  byPoss (fun k => n (collapse g x y a b k))

#classicism_check ready persists earlier possibleEq codeOfDense collapse separation
#classicism_types ready persists earlier possibleEq codeOfDense collapse separation
end Classicism.DenseLevels
