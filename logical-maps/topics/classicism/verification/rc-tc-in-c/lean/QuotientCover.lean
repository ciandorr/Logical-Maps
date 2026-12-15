import DenseSubset
import Switches
import NameTests
namespace Classicism.QuotientCover
open Heights Uniform RegularNames FinHist Switches
set_option linter.unusedSectionVars false
variable {α : Type} [Ty α] (g : Prop)
variable (E : α → α → Prop) (A P : Pred α)
def hits (x : α) := ∃ y, E x y ∧ P y
def covers := ∀ x, A x → hits E P x
def qtest := ∀ Q : Pred α, later g (∀ y, firm g (Q y)) → firm g (covers E A Q)
def qpack := later g (qtest g E A)
def qwi := ∀ Q : Pred α, (∀ y, later g (Q y)) → later g (covers E A Q)
def misses := later g (∀ y, firm g (P y)) ∧ core g (¬covers E A P)
theorem survives (h : misses g E A P) : later g (misses g E A P) :=
  both (again h.1) (again h.2)
theorem bad (u : g) (h : misses g E A P) : ¬qtest g E A := by
  intro k
  have t := now u (k _ h.1)
  exact t (mpG (mpG (carry (nec% (show g → poss g (¬covers E A P) →
    ¬later g (covers E A P) from fun _ j l => j (mpG
      (carry (nec% (show covers E A P → ¬¬covers E A P from fun a b => b a))) l))))
      (trueThere g)) h.2)
theorem escape (h : later g (∀ y, firm g (P y))) (n : ¬firm g (covers E A P)) :
    poss g (misses g E A P) := by
  have b : ¬poss g (later g (covers E A P)) → core g (¬covers E A P) := by
    intro j
    have m : ¬later g (covers E A P) → poss g (¬covers E A P) := by
      intro a c
      apply a
      have f : ¬¬covers E A P → covers E A P := by
        intro v
        em_cases l : covers E A P
        · exact l
        · exact False.elim (v l)
      exact mpG (carry (nec% f)) c
    exact mpG (carry (nec% m)) (byPoss j)
  exact liftPoss (mpG (carry (nec% (show later g (∀ y, firm g (P y)) →
    ¬poss g (later g (covers E A P)) → misses g E A P from
      fun i e => ⟨i,b e⟩))) (again h)) (ruled n)
theorem noEscape (h : qpack g E A) : later g (∀ Q, ¬misses g E A Q) :=
  mpG (mpG (carry (nec% (show g → qtest g E A → ∀ Q, ¬misses g E A Q from
    fun u k Q e => bad g E A Q u e k))) (trueThere g)) h
theorem fromNone (h : later g (∀ Q, ¬misses g E A Q)) : qpack g E A := by
  have l : later g (∀ Q, ¬misses g E A Q) → qtest g E A := by
    intro i Q k
    em_cases e : firm g (covers E A Q)
    · exact e
    · exact False.elim (escape g E A Q k e (mpG (carry (nec%
        (show (∀ Z, ¬misses g E A Z) → ¬misses g E A Q from fun f => f Q))) i))
  exact mpG (carry (nec% l)) (again h)

open DenseFilter GuardCompare
variable (c : Prop)
theorem narrower (s : later c g) (k : qwi g E A) : qwi c E A := by
  intro Q l
  have t := narrow s (k (ifThere c Q) (fun y => carry (l y)))
  have a : c → covers E A (ifThere c Q) → covers E A Q := by
    intro u h x z
    obtain ⟨y,b,r⟩ := h x z
    exact ⟨y,b,r u⟩
  exact mpG (mpG (carry (nec% a)) (trueThere c)) t
theorem testDown (d : dense g c) (k : qtest g E A) : qtest c E A := by
  intro Q l
  have j : pointwise c (fun _ => True) Q :=
    mpG (carry (nec% (show (∀ y, firm c (Q y)) → ∀ y, True → firm c (Q y)
      from fun h y _ => h y))) l
  have h : dense g c → pointwise c (fun _ => True) Q → ∀ y, firm g (ifThere c Q y) :=
    fun v w y => across g c (fun _ => True) Q v
      (fun _ _ => carry (nec% True.intro)) w y True.intro
  have m := k _ (mpG (mpG (carry (nec% h)) (carry (kept _ _ d))) (carry (bare j)))
  have a : c → covers E A (ifThere c Q) → covers E A Q := by
    intro u t x z
    obtain ⟨y,b,r⟩ := t x z
    exact ⟨y,b,r u⟩
  exact liftFirm (mpG (carry (nec% a)) (trueThere c)) (forward g c _ d m)
theorem restricted (d : dense g c) (k : qpack g E A) : qpack c E A :=
  mpG (mpG (carry (nec% (testDown g E A c))) (carry (kept _ _ d))) (narrow d.1 k)

#classicism_check survives bad escape noEscape fromNone narrower testDown restricted
#classicism_types survives bad escape noEscape fromNone narrower testDown restricted
end Classicism.QuotientCover
