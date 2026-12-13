import FinPower
import DenseAcc
namespace Classicism.FinOrder
open FinHist FinPower Heights FutureRec DenseAcc
set_option linter.unusedSectionVars false
variable {ι : Type} [Ty ι] (r : ι → ι → Prop)
def strictOn (H : Pred ι) :=
  (∀ x, H x → ¬r x x) ∧ (∀ x y z, H x → H y → H z → r x y → r y z → r x z)
def minimal (H : Pred ι) := ∃ x, H x ∧ ∀ y, H y → ¬r y x
def finds (H : Pred ι) := strictOn r H → (∃ x, H x) → minimal r H

theorem start : finds r nilH := fun _ h => h.elim fun _ u => False.elim u
theorem subStrict {H A : Pred ι} (t : strictOn r H) (s : inside H A) : strictOn r A :=
  ⟨fun x k => t.1 x (s x k),fun x y z p q w => t.2 x y z (s x p) (s y q) (s z w)⟩
theorem newMin (H : Pred ι) (a : ι) (h : finds r H) : finds r (addH H a) := by
  intro k _
  em_cases e : ∃ x, H x
  · obtain ⟨x,hx,m⟩ := h (subStrict r k (fun _ p => Or.inl p)) e
    em_cases l : r a x
    · refine ⟨a,Or.inr rfl,?_⟩
      rintro y (hy|hy) p
      · exact m y hy (k.2 y a x (Or.inl hy) (Or.inr rfl) (Or.inl hx) p l)
      · rw [hy] at p
        exact k.1 a (Or.inr rfl) p
    · refine ⟨x,Or.inl hx,?_⟩
      rintro y (hy|hy)
      · exact m y hy
      · rw [hy]
        exact l
  · refine ⟨a,Or.inr rfl,?_⟩
    rintro y (hy|hy)
    · exact False.elim (e ⟨y,hy⟩)
    · rw [hy]
      exact k.1 a (Or.inr rfl)
theorem getMin {H : Pred ι} (h : small H) : finds r H :=
  recH h (finds r) ⟨nec% (start r),nec% (newMin r)⟩
theorem minPart {H : Pred ι} (h : small H) (k : strictOn r H)
    (A : Pred ι) (s : inside H A) (w : ∃ x, A x) : minimal r A := by
  obtain ⟨Z,p,t⟩ := contains h A s
  obtain ⟨x,u⟩ := w
  obtain ⟨a,b,c⟩ := getMin r p.1 (subStrict r k (box_elim p.2)) ⟨x,(t x).mpr u⟩
  exact ⟨a,(t a).mp b,fun z v => c z ((t z).mpr v)⟩
theorem ordinary {H : Pred ι} (h : small H) (k : strictOn r H)
    (P : Pred ι) (u : ∀ x, H x → (∀ y, H y → r y x → P y) → P x) :
    ∀ x, H x → P x := by
  intro x v
  em_cases a : P x
  · exact a
  · obtain ⟨b,d,c⟩ := minPart r h k (fun z => H z ∧ ¬P z) (fun _ g => g.1) ⟨x,v,a⟩
    refine False.elim (d.2 (u b d.1 ?_))
    intro z t e
    em_cases m : P z
    · exact m
    · exact False.elim (c z ⟨t,m⟩ e)

variable (g : Prop) (H : Pred ι)
def edges (y x : ι) := g ∧ H x ∧ H y ∧ r y x
def fixedEdge :=
  ∀ y x, H x → H y → ¬r y x → later g (¬r y x)
theorem hold (x : ι) (h : small H) (k : fixedEdge r g H)
    (u : H x) (f : ∀ y, H y → r y x → accessible (edges r g H) y) :
    below (edges r g H) (accessible (edges r g H)) x := by
  let P := fun y => edges r g H y x → accessible (edges r g H) y
  have t : ∀ y, H y → □ (P y) := by
    intro y hy
    em_cases e : r y x
    · exact modal_K _ _ (nec% (show accessible (edges r g H) y → P y from
        fun p _ => p)) (modal_four _ (f y hy e))
    · exact modal_K _ _ (nec% (show (g → ¬r y x) → P y from
        fun p z => False.elim (p z.1 z.2.2.2))) (k y x u hy e)
  exact modal_K _ _ (nec% (show (∀ y, H y → P y) →
    ∀ y, edges r g H y x → accessible (edges r g H) y from
    fun w y z => w y z.2.2.1 z)) (liftOf h P t)
theorem finiteAcc (h : small H) (k : strictOn r H) (p : fixedEdge r g H) :
    ∀ x, H x → accessible (edges r g H) x :=
  ordinary r h k _ (fun x u f => accProgress _ _ (hold r g H x h p u f))
theorem finiteDense (h : small H) (k : strictOn r H) (p : fixedEdge r g H)
    (a : ι) (d : H a) : denseA g (edges r g H) a := by
  apply toDense
  have q := finiteAcc r g H h k p a d
  rw [show restriction g (edges r g H) = edges r g H from by
    apply intensionality
    exact nec% (show ∀ x y, restriction g (edges r g H) x y ↔ edges r g H x y from
      fun _ _ => ⟨fun m => m.2,fun m => ⟨m.1,m⟩⟩)]
  exact q

#classicism_check start subStrict newMin getMin minPart ordinary hold finiteAcc finiteDense
#classicism_types start subStrict newMin getMin minPart ordinary hold finiteAcc finiteDense
end Classicism.FinOrder
