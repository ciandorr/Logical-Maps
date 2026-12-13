import DensePress
import PresentLift
namespace Classicism.ManyValues
open Heights Uniform FinHist CriticalCut WideCofinal DenseCut PowerProxy
set_option linter.unusedSectionVars false
variable {α : Type} [Ty α] (g : Prop) (B : Pred α) (R : α → Pred α)
def failure (P : Pred α) (x : α) := B x ∧ ¬P x
def premise (P : Pred α) := ∀ i, B i → later g (P i)
def potential (x : α) (i : α) := poss g (x = i)
def between (a b : α) := B a → B b → b = a ∨ R b a ∨ R a b
def follows := later g (∀ a b, B a → B b → R a b → later g (R a b))
def cuts := ∀ a, B a → wi g (fun i => B i ∧ R i a)
theorem counter (k : ¬wi g B) (l : BF α g) :
    ∃ P, premise g B P ∧ ∃ x, poss g (failure B P x) := by
  em_cases n : ∃ P, premise g B P ∧ ∃ x, poss g (failure B P x)
  · exact n
  · apply False.elim
    apply k
    intro P t
    apply l
    intro x
    have u : ¬poss g (failure B P x) := fun b => n ⟨P,t,x,b⟩
    have y : ¬failure B P x → B x → P x := by
      intro m z
      em_cases h : P x
      · exact h
      · exact False.elim (m ⟨z,h⟩)
    exact mpG (carry (nec% y)) (byPoss u)
variable (P : Pred α) (x : α)
theorem movesAbove (s : steady g B) (t : later g (∀ i j, between B R i j))
    (k : cuts g B R) (h : premise g B P) (a : α) (w : B a) :
    later g (failure B P x → R a x) := by
  have n : later g (∀ i, B i ∧ R i a → P i) :=
    k a w P (fun i y => h i y.1)
  have z : (∀ i j, between B R i j) → B a → (∀ i, B i ∧ R i a → P i) →
      P a → failure B P x → R a x := by
    intro f b d e m
    rcases f a x b m.1 with c|c|c
    · exact False.elim (m.2 (c.symm ▸ e))
    · exact False.elim (m.2 (d x ⟨m.1,c⟩))
    · exact c
  exact mpG (mpG (mpG (mpG (carry (nec% z)) t) (s a w)) n) (h a w)
theorem many (v : g) (s : later g (steady g B))
    (t : later g (∀ i j, between B R i j)) (k : cuts g B R)
    (h : premise g B P) (m : poss g (failure B P x))
    (d : dwi g B) (f : follows g B R) (j : reflects g B R) :
    big B R (potential g x) := by
  intro a b
  have u := now v s a b
  have e : failure B P x → (failure B P x → R a x) →
      ∃ i, B i ∧ R a i ∧ x = i := fun y z => ⟨x,y.1,z y,rfl⟩
  have z := movesAbove g B R P x (now v s) t k h a b
  have y : poss g (∃ i, B i ∧ R a i ∧ x = i) :=
    liftPoss (mpG (carry (nec% (show (failure B P x → R a x) → failure B P x →
      ∃ i, B i ∧ R a i ∧ x = i from fun c w => e w c))) z) m
  -- Use the order of the transported label rather than the test itself.
  have keep' : DensePress.keeps g B (R a x) (fun i => x = i) := by
    have q : (∀ l i, B l → B i → R l i → later g (R l i)) →
        B a → ∀ i, B i → R a x → x = i → later g (R a x ∧ x = i) :=
      fun c l i w r b' => both (c a x l (b'.symm ▸ w) r)
        (carry (necessity_of_identity _ _ b'))
    exact mpG (mpG (carry (nec% q)) f) u
  have swap : (∃ i, B i ∧ R a i ∧ x = i) → ∃ i, B i ∧ R a x ∧ x = i := by
    rintro ⟨i,l,r,c⟩
    exact ⟨i,l,c.symm ▸ r,c⟩
  obtain ⟨i,w,r⟩ := DensePress.dense g B (R a x) (fun i => x = i) d v
    (liftPoss (carry (nec% swap)) y) keep' s
  exact ⟨i,⟨w,liftPoss (carry (nec% (show R a x ∧ x = i → x = i from And.right))) r⟩,
    j a b i w (liftPoss (carry (nec% (show R a x ∧ x = i → R a i
      from fun z' => z'.2 ▸ z'.1))) r)⟩
theorem split (r : rigid g B) :
    splits g B (potential g x) (fun i => x = i) := by
  constructor
  · intro i _ h
    exact ⟨h,carry (nec% (show x = i → later g (x = i) from fun e =>
      carry (necessity_of_identity _ _ e)))⟩
  · intro i a j b t
    have u : i ≠ j → ¬(x = i ∧ x = j) := fun v h => v (h.1.symm.trans h.2)
    exact mpG (carry (nec% u)) (r _ a _ b t)
theorem away (s : steady g B) (d : later g (rigid g B))
    (h : premise g B P) (i : α) (e : B i) :
    later g (failure B P x → ¬potential g x i) := by
  have f : rigid g B → B i → P i → failure B P x → ¬potential g x i := by
    intro r a b y m
    have n : x ≠ i := fun j => y.2 (j.symm ▸ b)
    exact m (r x y.1 i a n)
  exact mpG (mpG (mpG (carry (nec% f)) d) (s i e)) (h i e)
def bounds (w : Prop) := ∀ i, B i → later g (potential g x i → w)
def downward (w : Prop) := later g (poss g w → w)
theorem force (k : dwi g B)
    (w : Prop) (b : bounds g B x w) (o : downward g w) :
    later g (B x → w) := by
  have h := k (fun i => potential g x i → w) b
  have t : g → (poss g w → w) →
      (∀ i, B i → RegularNames.core g (potential g x i → w)) → B x → w := by
    intro v l e a
    apply l
    exact liftPoss (mpG (carry (nec% (show g → (potential g x x → w) → w
      from fun z f => f (here z rfl)))) (trueThere g)) (now v (e x a))
  exact mpG (mpG (mpG (carry (nec% t)) (trueThere g)) o) h
theorem leastDown (k : dwi g B)
    (w : Prop) (b : bounds g B x w) (o : downward g w) :
    later g (poss g (B x) → w) :=
  mpG (mpG (carry (nec% (show later g (B x → w) → (poss g w → w) →
    poss g (B x) → w from fun l j e => j (liftPoss l e))))
    (again (force g B x k w b o))) o
theorem raw (s : steady g B) (d : later g (rigid g B))
    (h : premise g B P) : bounds g B x (¬failure B P x) := by
  intro i e
  exact mpG (carry (nec% (show (failure B P x → ¬potential g x i) →
    potential g x i → ¬failure B P x from fun f b a => f a b))) (away g B P x s d h i e)
theorem noLeast (v : g) (s : later g (steady g B)) (d : later g (rigid g B))
    (h : premise g B P) (m : poss g (failure B P x)) (k : dwi g B)
    (w : Prop) (b : bounds g B x w) (o : downward g w) :
    ¬(∀ u, bounds g B x u → later g (w → u)) := by
  intro l
  have y := l _ (raw g B P x (now v s) d h)
  exact m (mpG (mpG (carry (nec% (show (B x → w) → (w → ¬failure B P x) →
    ¬failure B P x from fun i j z => j (i z.1) z))) (force g B x k w b o)) y)
#classicism_check counter movesAbove many split away force leastDown raw noLeast
#classicism_types counter movesAbove many split away force leastDown raw noLeast
end Classicism.ManyValues
