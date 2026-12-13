import DenseAcc
import FinHist
namespace Classicism.NoDescent
open Heights FutureRec DenseAcc FinHist
set_option linter.unusedSectionVars false
variable {ι : Type} [Ty ι] (g : Prop) (r : ι → ι → Prop) (B : ι → Prop)
def maybe (p : Prop) := ¬later g (¬p)
def dropD (a : ι) := ∃ b, r b a ∧ later g (B b)
def falls := later g (∀ a, B a → maybe g (dropD g r B a))
def avoid (a : ι) := ¬B a
theorem noLater (p : Prop) (h : later g p) : later g (¬¬p) :=
  mpG (carry (nec% (show p → ¬¬p from fun k f => f k))) h
theorem block (a : ι) (h : ∀ b, r b a → maybe g (avoid B b)) : ¬dropD g r B a :=
  fun e => e.elim fun b k => h b k.1 (noLater g _ k.2)
theorem noNext (a : ι) (h : need g r (avoid B) a) : ¬maybe g (dropD g r B a) :=
  fun u => u (mpG (carry (nec% (block g r B a))) h)
theorem stops (h : falls g r B) : closedD g r (avoid B) :=
  mpG (carry (nec% (show (∀ a, B a → maybe g (dropD g r B a)) →
      ∀ a, need g r (avoid B) a → avoid B a from
    fun t a k u => noNext g r B a k (t a u)))) h
theorem denseImpossible (u : g) (h : falls g r B) (a : ι) (d : denseA g r a) : ¬B a :=
  inst g r _ u (stops g r B h) a d
def fallsA := □ (∀ a, B a → ¬□ (¬∃ b, r b a ∧ B b))
theorem blockA (a : ι) (h : below r (avoid B) a) : □ (¬∃ b, r b a ∧ B b) :=
  modal_K _ _ (nec% (show (∀ b, r b a → avoid B b) → ¬∃ b, r b a ∧ B b from
    fun t e => e.elim fun b v => t b v.1 v.2)) h
theorem stopsA (h : fallsA r B) : progressive r (avoid B) :=
  modal_K _ _ (nec% (show (∀ a, B a → ¬□ (¬∃ b, r b a ∧ B b)) →
    ∀ a, below r (avoid B) a → avoid B a from
    fun t a k u => t a u (blockA r B a k))) h
theorem impossible (h : fallsA r B) (a : ι) (d : accessible r a) : ¬B a :=
  accAt r _ (stopsA r B h) a d

def settled (p : Prop) := later g (¬p) ∨ RegularNames.core g p
def allSet (H : Pred Prop) := ∀ p, H p → settled g p
def attainable (H : Pred Prop) := small H ∧ (g → maybe g (allSet g H))
theorem stable (p : Prop) (h : settled g p) : later g (settled g p) := by
  rcases h with h|h
  · exact mpG (carry (nec% (show later g (¬p) → settled g p from Or.inl))) (again h)
  · exact mpG (carry (nec% (show RegularNames.core g p → settled g p from Or.inr))) (again h)
theorem stableAll (H : Pred Prop) (t : small H) (a : allSet g H) :
    later g (allSet g H) := by
  have h := liftOf t (fun p => g → settled g p) (fun p u => stable g p (a p u))
  exact modal_K _ _ (nec% (show (∀ p, H p → g → settled g p) →
    g → allSet g H from fun w x p j => w p j x)) h
theorem getOne (p : Prop) (u : g) : maybe g (settled g p) := by
  intro n
  have k : RegularNames.core g p :=
    mpG (carry (nec% (show ¬settled g p → ¬later g (¬p) from
      fun i j => i (Or.inl j)))) n
  exact now u n (Or.inr k)
theorem upgrade (H : Pred Prop) (p : Prop) (t : small H) (u : g) (k : allSet g H) :
    maybe g (allSet g (addH H p)) :=
  maybeMap g _ _ (mpG (carry (nec% (show allSet g H → settled g p →
    allSet g (addH H p) from
    fun w v q j => Or.elim j (w q) (fun e => e.symm ▸ v)))) (stableAll g H t k))
    (getOne g p u)
theorem start : attainable g nilH :=
  ⟨smallZero,fun u n => now u n (fun _ t => False.elim t)⟩
theorem step (H : Pred Prop) (p : Prop) (h : attainable g H) :
    attainable g (addH H p) := by
  refine ⟨smallAdd _ _ h.1,?_⟩
  intro u n
  have b := mpG (mpG (carry (nec% (upgrade g H p))) (carry (modal_four _ h.1))) (trueThere g)
  exact h.2 u (mpG (mpG (carry (nec% (show (allSet g H → maybe g (allSet g (addH H p))) →
    later g (¬allSet g (addH H p)) → ¬allSet g H from fun f t z => f z t))) b) (again n))
theorem decideFinite (H : Pred Prop) (h : small H) (u : g) : maybe g (allSet g H) :=
  (recH h (attainable g) ⟨nec% (start g),nec% (step g)⟩).2 u

#classicism_check noLater block noNext stops denseImpossible blockA stopsA impossible stable stableAll getOne upgrade start step decideFinite
#classicism_types noLater block noNext stops denseImpossible blockA stopsA impossible stable stableAll getOne upgrade start step decideFinite
end Classicism.NoDescent
