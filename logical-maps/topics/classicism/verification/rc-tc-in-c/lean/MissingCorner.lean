import PowerProxy
namespace Classicism.MissingCorner
open Heights PowerProxy Uniform
set_option linter.unusedSectionVars false
variable {α : Type} [Ty α] (g c : Prop)
theorem restrict (h : BF α g) (l : later c g) : BF α c := by
  intro P k
  have m := h (fun a => c → P a) (fun a => carry (k a))
  exact mpG (mpG (mpG (carry (nec% (show g → (g → ∀ a, c → P a) → (c → ∀ a, P a)
    from fun w f t a => f w a t))) l) (carry m)) (trueThere c)
theorem two (h : BF α g) (P : α → α → Prop)
    (k : ∀ x y, later g (P x y)) : later g (∀ x y, P x y) :=
  h _ (fun x => h _ (k x))
variable (r : α → α → Prop)
def gap (x z : α) := ∀ u, r x u → ¬r u z
def step (x z : α) := r x z ∧ gap r x z
def corner := ∀ x y z, x ≠ y → step r x z → step r y z → ∃ w, step r w x ∧ step r w y
def ordinaryGap (x z : α) := ∀ u, later c (r x u → ¬ r u z)
def lower (x y v w : α) := r w x → r w y → w = v ∨ r w v
theorem upper (h : BF α c) (x z : α) (d : later c (r x z)) (b : ordinaryGap c r x z) :
    later c (step r x z) := both d (h _ b)
theorem excluded (x y v w : α) (j : r v y) (n : ¬ r v x) (k : lower r x y v w) :
    ¬ (step r w x ∧ step r w y) := by
  intro e
  rcases k e.1.1 e.2.1 with a|a
  · exact n (a ▸ e.1.1)
  · exact e.2.2 _ a j
theorem noBarcan (l : later c g) (k : poss c True) (t : later c (corner r))
    (x y z v : α) (d : later c (x ≠ y)) (e : later c (r x z)) (f : later c (r y z))
    (u : ordinaryGap c r x z) (b : ordinaryGap c r y z)
    (j : later c (r v y)) (n : later c (¬ r v x)) (a : ∀ w, later c (lower r x y v w)) :
    ¬ BF α g := by
  intro h
  have m := restrict g c h l
  have i := upper c r m _ _ e u
  have o := upper c r m _ _ f b
  have s := m (fun w => ¬ (step r w x ∧ step r w y))
    (fun w => mpG (mpG (mpG (carry (nec% (excluded r x y v w))) j) n) (a w))
  apply k
  exact mpG (mpG (mpG (mpG (mpG (carry (nec% (show corner r → x ≠ y →
    step r x z → step r y z → (∀ w, ¬ (step r w x ∧ step r w y)) → ¬True from
    fun p q i' o' e' _ => (p _ _ _ q i' o').elim fun w y' => e' w y'))) t) d) i) o) s

#classicism_check restrict two upper excluded noBarcan
#classicism_types restrict two upper excluded noBarcan
end Classicism.MissingCorner
