import FinHist
namespace Classicism.DecideRows
open Heights FinHist
set_option linter.unusedSectionVars false
variable {ι τ : Type} [Ty ι] [Ty τ]
variable (g : Prop) (L : Pred τ → Prop) (G : Pred τ) (C : ι → Pred τ)
def decide (p : Prop) := (p → later g p) ∧ (¬p → later g (¬p))
def rich :=
  (∀ A B, L A → later g (∀ w, A w → B w) → L B) ∧
  (∀ A U : Pred τ, L A → L (fun w => A w ∧ U w) ∨ L (fun w => A w ∧ ¬ U w))
def screen (H B : Pred ι) (w : τ) :=
  G w ∧ ∀ a, H a → (C a w ↔ B a)
def patch (B : Pred ι) (x : ι) (p : Prop) (a : ι) := (a = x ∧ p) ∨ (a ≠ x ∧ B a)
def finish (H : Pred ι) :=
  ∃ B, (∀ a, H a → decide g (B a)) ∧ L (screen G C H B)
def goalH (H : Pred ι) :=
  small H ∧ (rich g L → L G → rigidKeys g H → finish g L G C H)

theorem own (B : Pred ι) (x : ι) (p : Prop) : patch B x p x ↔ p :=
  ⟨fun h => h.elim (fun k => k.2) (fun k => False.elim (k.1 rfl)),fun k => Or.inl ⟨rfl,k⟩⟩
theorem old (B : Pred ι) (x : ι) (p : Prop) (a : ι) (f : a ≠ x) :
    patch B x p a ↔ B a :=
  ⟨fun h => h.elim (fun k => False.elim (f k.1)) (fun k => k.2),fun k => Or.inr ⟨f,k⟩⟩
theorem decideCopy (p q : Prop) (e : p ↔ q) (f : later g (p ↔ q))
    (h : decide g p) : decide g q :=
  ⟨fun k => mpG (mpG (carry (nec% (show (p ↔ q) → p → q from Iff.mp))) f) (h.1 (e.mpr k)),
    fun k => mpG (mpG (carry (nec% (show (p ↔ q) → ¬p → ¬q from
      fun u b c => b (u.mpr c)))) f) (h.2 (fun t => k (e.mp t)))⟩

theorem still (H B : Pred ι) (x : ι) (p : Prop) (h : ∀ a, H a → decide g (B a))
    (r : rigidKeys g (addH H x)) (n : ¬ H x) (t : decide g p) :
    ∀ a, addH H x a → decide g (patch B x p a) := by
  rintro a (u|u)
  · have f : a ≠ x := fun j => n (j ▸ u)
    have z := r a x (Or.inl u) (Or.inr rfl) f
    exact decideCopy g _ _ (old B x p a f).symm
      (mpG (carry (nec% (show a ≠ x → (B a ↔ patch B x p a) from
        fun k => (old B x p a k).symm))) z) (h a u)
  · rw [u]
    exact decideCopy g _ _ (own B x p).symm (carry (nec% (own B x p).symm)) t

theorem refineScreen (H B : Pred ι) (x : ι) (p : Prop) (f : ∀ a, H a → a ≠ x) :
    ∀ w, screen G C H B w ∧ (C x w ↔ p) →
        screen G C (addH H x) (patch B x p) w := by
  rintro w ⟨⟨t,b⟩,c⟩
  refine ⟨t,?_⟩
  rintro a (v|v)
  · exact (b a v).trans (old B x p a (f a v)).symm
  · rw [v]
    exact c.trans (own B x p).symm

theorem split (r : rich g L) (A U : Pred τ) (h : L A) :
    ∃ p, decide g p ∧ L (fun w => A w ∧ (U w ↔ p)) := by
  rcases r.2 A U h with t|t
  · exact ⟨True,⟨fun _ => carry box_true,fun j => False.elim (j trivial)⟩,
      r.1 _ _ t (carry (nec% (show ∀ w, A w ∧ U w → A w ∧ (U w ↔ True) from
        fun _ q => ⟨q.1,fun _ => trivial,fun _ => q.2⟩)))⟩
  · exact ⟨False,⟨fun j => False.elim j,fun _ => carry (nec% (show ¬False from id))⟩,
      r.1 _ _ t (carry (nec% (show ∀ w, A w ∧ ¬U w → A w ∧ (U w ↔ False) from
        fun _ q => ⟨q.1,q.2,False.elim⟩)))⟩

theorem base : goalH g L G C nilH :=
  ⟨smallZero,fun r i _ =>
    ⟨nilH,fun _ h => False.elim h,r.1 _ _ i (carry (nec% (show
      ∀ w, G w → screen G C nilH nilH w from fun _ k => ⟨k,fun _ e => False.elim e⟩)))⟩⟩
theorem add (H : Pred ι) (x : ι) (k : goalH g L G C H) : goalH g L G C (addH H x) := by
  refine ⟨smallAdd _ _ k.1,?_⟩
  intro r i s
  have q := k.2 r i (rigidOld H x s)
  em_cases m : H x
  · rw [dup k.1 x m]
    exact q
  · obtain ⟨B,h,v⟩ := q
    obtain ⟨p,u,w⟩ := split g L r _ (C x) v
    exact ⟨patch B x p,still g H B x p h s m u,
      r.1 _ _ w (mpG (carry (nec% (refineScreen G C H B x p))) (fresh k.1 x m s))⟩

theorem simultaneous (H : Pred ι) (t : small H) (r : rich g L)
    (i : L G) (s : rigidKeys g H) : finish g L G C H :=
  (recH t (goalH g L G C) ⟨nec% (base g L G C),nec% (add g L G C)⟩).2 r i s

#classicism_check own old decideCopy still refineScreen split base add simultaneous
#classicism_types own old decideCopy still refineScreen split base add simultaneous
end Classicism.DecideRows
