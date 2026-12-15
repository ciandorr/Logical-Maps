import WideCofinal
namespace Classicism.GapValues
open Heights Uniform FutureRec FinHist CriticalCut WideCofinal
set_option linter.unusedSectionVars false
variable {α β : Type} [Ty α] [Ty β] (g q : Prop) (B : Pred α) (H : Pred β)
variable (R : α → Pred α) (F : β → Pred α)
def assigned := ∀ i, B i → later g (q → ∃ j, H j ∧ F j i)
theorem someLabel (v : poss g q) (k : wi g H) (f : assigned g q B H F)
    (i : α) (m : B i) : ∃ j, H j ∧ hits g q F j i := by
  have u : (q → ∃ j, H j ∧ F j i) → q → ∃ j, H j ∧ q ∧ F j i :=
    fun e a => (e a).elim fun j t => ⟨j,t.1,a,t.2⟩
  exact occurs g H (fun j => q ∧ F j i) k (liftPoss (mpG (carry (nec% u)) (f i m)) v)
theorem oneRow (v : poss g q) (k : wi g H) (f : assigned g q B H F)
    (c : unbounded B R) (t : regular B H R) :
    ∃ j, H j ∧ big B R (hits g q F j) := by
  apply t (hits g q F)
  intro a h
  obtain ⟨i,d,e⟩ := c a h
  obtain ⟨j,u,y⟩ := someLabel g q B H F v k f i d
  exact ⟨j,u,i,d,y,e⟩
theorem antichain (v : poss g q) (k : wi g H) (f : assigned g q B H F)
    (c : unbounded B R) (t : regular B H R) (z : rigid g B) (j : later g (q → single F)) :
    ∃ a, H a ∧ big B R (hits g q F a) ∧
      ∀ i, B i → ∀ u, B u → i ≠ u → later g (¬((q ∧ F a i) ∧ (q ∧ F a u))) := by
  obtain ⟨a,m,e⟩ := oneRow g q B H R F v k f c t
  exact ⟨a,m,e,separated g q B F z j a⟩
theorem persistent (v : poss g q) (k : wi g H) (f : assigned g q B H F)
    (c : unbounded B R) (t : regular B H R) (z : rigid g B) (j : later g (q → single F))
    (o : ∀ a, H a → ∀ i, B i → openCell g (q ∧ F a i)) :
    ∃ a, H a ∧ big B R (hits g q F a) ∧ splits g B (hits g q F a) (fun i => q ∧ F a i) := by
  obtain ⟨a,m,e,l⟩ := antichain g q B H R F v k f c t z j
  exact ⟨a,m,e,fun i d b => ⟨b,o a m i d⟩,l⟩
def valBelow (a b : Prop) := later g (a → b)
def least (E : Pred β) :=
  (∀ i, H i → valBelow g (E i) q) ∧
  (∀ r, (∀ i, H i → valBelow g (E i) r) → valBelow g q r)
theorem leastValue (E : Pred β) (k : wi g H)
    (f : ∀ i, H i → valBelow g (E i) q)
    (d : later g (q → ∃ i, H i ∧ E i)) : least g q H E := by
  refine ⟨f,?_⟩
  intro r u
  have a : (q → ∃ i, H i ∧ E i) → (∀ i, H i → E i → r) → q → r :=
    fun b l s => (b s).elim fun i h => l _ h.1 h.2
  exact mpG (mpG (carry (nec% a)) d) (k (fun i => E i → r) u)
theorem oneFromMany (E : Pred β) (v : poss g q) (k : wi g H)
    (d : later g (q → ∃ i, H i ∧ E i)) : ∃ i, H i ∧ poss g (E i) :=
  occurs g H E k (liftPoss d v)
theorem chosenValue (a : Prop) (h : directed g)
    (s : openCell g a) (u : openCell g (q ∧ ¬a)) (e : poss g a) :
    valBelow g q a := by
  have l : ¬poss g (q ∧ ¬a) := by
    intro b
    have f : a ∧ q ∧ ¬a → False := fun t => t.2.2 t.1
    exact (CriticalCut.unique g h s u e b) (carry (nec% f))
  have m : ¬(q ∧ ¬a) → q → a := by
    intro n t
    em_cases x : a
    · exact x
    · exact False.elim (n ⟨t,x⟩)
  exact mpG (carry (nec% m)) (byPoss l)
#classicism_check someLabel oneRow antichain persistent leastValue oneFromMany chosenValue
#classicism_types someLabel oneRow antichain persistent leastValue oneFromMany chosenValue
end Classicism.GapValues
