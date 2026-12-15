import Palette
import FinSettle
import FiniteGuard
import Switches
namespace Classicism.SwitchGuard
open FinHist FinPower Switches FinSettle FiniteGuard
set_option linter.unusedSectionVars false
variable {σ τ δ : Type} [Ty σ] [Ty τ] [Ty δ]
def pairTest (Q : δ → δ → Prop) (z : Pair δ δ) :=
  ∀ x y, z = kv x y → Q x y
theorem atPair (Q : δ → δ → Prop) (x y : δ) (h : Q x y) :
    pairTest Q (kv x y) := by
  intro a b t
  obtain ⟨i,j⟩ := coords _ _ _ _ t
  rw [← i,← j]
  exact h
theorem freezePair (Q : δ → δ → Prop) (T : Pred δ) (t : small T) :
    ∃ r, r ∧ ∀ x y, T x → T y → Q x y → □ (r → Q x y) := by
  obtain ⟨r,p,_,w⟩ := freeze _ (testSmall (pairTest Q) (crossSmall t t)) True trivial
  refine ⟨r,p,?_⟩
  intro x y d e h
  have v := w _ ⟨kv x y,⟨x,y,d,e,rfl⟩,rfl⟩ (atPair Q x y h)
  exact modal_K _ _ (nec% (show (r → pairTest Q (kv x y)) → r → Q x y from
    fun k i => k i x y rfl)) v

abbrev Item (σ : Type) := Pred σ
abbrev Act (σ : Type) := Item σ → Item σ → Item σ
def near (X Y : Item σ) := ¬coex X Y
def colorPair (p : Prop) (L : τ → Pred (Item σ)) (c : τ) (X Y : Item σ) :=
  p ∧ near X Y ∧ L c X ∧ L c Y
def goal (p : Prop) (L : τ → Pred (Item σ)) (c : τ) (X Y : Item σ) :=
  ◇ (colorPair p L c X Y)
def laterColors (p : Prop) (L : τ → Pred (Item σ)) (S : Pred τ) (X Y : Item σ) :=
  ∀ c, S c → goal p L c X Y

variable (p : Prop) (L : τ → Pred (Item σ)) (S : Pred τ)
theorem possible (A : Act σ) (r : Prop) (X Y U V : Item σ) (c : τ)
    (s : r ∧ ∀ x y, A x y = y) (h : r → laterColors p L S Y V) (b : S c) :
    goal p L c (A X Y) (A U V) := by
  rw [s.2 X Y,s.2 U V]
  exact h s.1 c b
theorem keep (A : Act σ) (r : Prop) (X Y U V : Item σ)
    (s : small S) (a : ◇ (r ∧ ∀ x y, A x y = y))
    (h : □ (r → laterColors p L S Y V)) :
    laterColors p L S (A X Y) (A U V) := by
  intro c b
  apply dia_dia
  exact dia_mono _ _ (nec% (show ((r ∧ ∀ x y, A x y = y) ∧
      (r → laterColors p L S Y V)) ∧ S c → goal p L c (A X Y) (A U V) from
    fun k => possible p L S A r X Y U V c k.1.1 k.1.2 k.2))
    (dia_and_of_dia_box _ _ (dia_and_of_dia_box _ _ a h) (immOf s _ b))

theorem moving (n : ¬vicinity) (s : small S) {T : Pred (Item σ)} (t : small T) :
    ∃ A : Act σ, (∀ x y, coex (A x y) x) ∧
      ∀ x y u v, T y → T v → laterColors p L S y v →
        laterColors p L S (A x y) (A u v) := by
  obtain ⟨r,h,w⟩ := freezePair (laterColors p L S) T t
  obtain ⟨A,i,z⟩ := switchAll (σ := σ) r n h
  exact ⟨A,i,fun x y u v d e k => keep p L S A r x y u v s z (w y v d e k)⟩

#classicism_check atPair freezePair possible keep moving
#classicism_types atPair freezePair possible keep moving
end Classicism.SwitchGuard
