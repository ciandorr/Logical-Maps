import AtomicJoin
namespace Classicism.JoinDomain
open AtomicJoin FinHist Heights PersistentChain
set_option linter.unusedSectionVars false
variable {ι τ : Type} [Ty ι] [Ty τ]
variable (A : Pred ι) (p q : Prop)
def existsAt := ∃ S, hull p A S
theorem bottom : existsAt A False := by
  refine ⟨nilH,fun i _ => nec% (show False → nilH i from False.elim),?_⟩
  exact fun P _ => nec% (show sub nilH P from fun _ k => False.elim k)
theorem trim (c : □ (q → p)) (S : Pred ι) (h : hull p A S) :
    hull q A (fun i => q ∧ S i) := by
  refine ⟨fun i k => both (trueThere q) (mpG (carry (h.1 i k)) c),?_⟩
  intro P u
  have l := h.2 (fun i => q → P i) (fun i k => carry (u i k))
  exact modal_K _ _ (nec% (show sub S (fun i => q → P i) → sub (fun i => q ∧ S i) P from
    fun t i w => t i w.2 w.1)) l
theorem smaller (c : □ (q → p)) (i : existsAt A p) : existsAt A q :=
  i.elim fun S h => ⟨_,trim A p q c S h⟩
theorem paste (S T : Pred ι) (h : hull p A S) (k : hull q A T) :
    hull (p ∨ q) A (joinH S T) := by
  refine ⟨?_,?_⟩
  · intro i w
    exact modal_K _ _ (modal_K _ _ (nec% (show (p → S i) → (q → T i) →
      p ∨ q → joinH S T i from fun a b z => z.imp a b)) (h.1 i w)) (k.1 i w)
  · intro P u
    have s := h.2 P (fun i w => modal_K _ _ (nec% (show (p ∨ q → P i) → p → P i
      from fun c d => c (Or.inl d))) (u i w))
    have t := k.2 P (fun i w => modal_K _ _ (nec% (show (p ∨ q → P i) → q → P i
      from fun c d => c (Or.inr d))) (u i w))
    exact modal_K _ _ (modal_K _ _ (nec% (show sub S P → sub T P → sub (joinH S T) P from
      fun a b i w => w.elim (a i) (b i))) s) t
theorem either : existsAt A (p ∨ q) ↔ existsAt A p ∧ existsAt A q := by
  constructor
  · intro w
    exact ⟨smaller A _ _ (nec% (show p → p ∨ q from Or.inl)) w,
      smaller A _ _ (nec% (show q → p ∨ q from Or.inr)) w⟩
  · rintro ⟨⟨S,h⟩,T,k⟩
    exact ⟨_,paste A p q S T h k⟩


variable (D : Pred τ) (F : τ → Pred ι)
def allBelow := ∀ x, D x → ∀ y, F x y → A y
def surj := ∀ y, A y → ∃ x, D x ∧ F x y
theorem combine (h : existsAt D p) (u : surj A D F)
    (m : ∀ x, D x → upperAt p (F x) (F x))
    (v : ∀ x, D x → ∀ P, upperAt p A P → later p (sub (F x) P)) :
    existsAt A p := by
  obtain ⟨S,t⟩ := h
  refine ⟨read S F,?_,?_⟩
  · intro y z
    obtain ⟨x,i,w⟩ := u y z
    exact mpG (mpG (carry (nec% (show S x → F x y → read S F y from
      fun a b => ⟨x,a,b⟩))) (t.1 x i)) (m x i y w)
  · intro P k
    have z := t.2 (fun x => sub (F x) P) (fun x i => v x i P k)
    exact modal_K _ _ (nec% (show sub S (fun x => sub (F x) P) → sub (read S F) P from
      fun r y w => w.elim fun x j => r x j.1 y j.2)) z
theorem sections (h : existsAt D p) (u : surj A D F) (m : allBelow A D F)
    (k : ∀ x, D x → hull p (F x) (F x)) : existsAt A p :=
  combine A p D F h u (fun x t => (k x t).1) (fun x t P s =>
    carry ((k x t).2 P (fun y w => s y (m x t y w))))
theorem image (f : τ → ι) (h : existsAt D p)
    (u : ∀ y, A y ↔ ∃ x, D x ∧ f x = y) : existsAt A p := by
  apply combine A p D (fun i y => f i = y) h (fun y => (u y).mp)
    (fun x _ y w => carry (necessity_of_identity _ _ w))
  intro x t P k
  exact mpG (carry (nec% (show P (f x) → sub (fun y => f x = y) P from
    fun i _ w => w ▸ i))) (k (f x) ((u _).mpr ⟨x,t,rfl⟩))

#classicism_check bottom trim smaller paste either combine sections image
#classicism_types bottom trim smaller paste either combine sections image
end Classicism.JoinDomain
