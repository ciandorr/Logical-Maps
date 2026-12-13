import FutureRec

namespace Classicism.Compression
open FutureRec
set_option linter.unusedSectionVars false
variable {ι τ σ : Type} [Ty ι] [Ty τ] [Ty σ]

variable (r : ι → ι → Prop) (s : τ → τ → Prop) (f : ι → τ)
def back := ∀ a y, s y (f a) → ∃ b, r b a ∧ f b = y
theorem pull (P : τ → Prop) (a : ι)
    (h : back r s f) (u : ∀ b, r b a → P (f b)) : ∀ y, s y (f a) → P y := by
  intro y e
  obtain ⟨b,t,w⟩ := h a y e
  exact w ▸ u b t
theorem progressPull (P : τ → Prop) (h : □ (back r s f)) (k : progressive s P) :
    ∀ a, below r (fun b => P (f b)) a → P (f a) :=
  fun a u => box_elim k _ (modal_K _ _ (modal_K _ _ (nec% (pull r s f P a)) h) u)
theorem transport (h : □ (back r s f)) (a : ι) (w : accessible r a) :
    accessible s (f a) := by
  exact modal_K _ _ (modal_K _ _ (nec% (show □ (back r s f) → accessible r a →
    ∀ P : τ → Prop, progressive s P → P (f a) from fun i j P t =>
      accAt r (fun b => P (f b))
        (modal_K _ _ (modal_K _ _ (nec% (progressPull r s f P)) (modal_four _ i))
          (modal_four _ t)) a j)) (modal_four _ h)) (modal_four _ w)

variable (D : ι → Prop) (G : ι → σ → Prop)
def mask (a : ι) (x : σ) := D a ∧ G a x
def good := (∀ a, D a → ∃ x, G a x) ∧
  ∀ a b, D a → D b → (∀ x, G a x ↔ G b x) → a = b
def image (z : σ → Prop) := ∃ a, D a ∧ mask D G a = z
def order (y z : σ → Prop) :=
  good D G ∧ ∃ b a, D b ∧ D a ∧ r b a ∧ mask D G b = y ∧ mask D G a = z

theorem maskEq (k : good D G) (a b : ι) (h : D a)
    (t : mask D G a = mask D G b) : a = b := by
  have b' : D b := by
    obtain ⟨x,p⟩ := k.1 a h
    have v : mask D G a x := ⟨h,p⟩
    rw [t] at v
    exact v.1
  apply k.2 a b h b'
  intro x
  constructor
  · intro p
    have w : mask D G a x := ⟨h,p⟩
    rw [t] at w
    exact w.2
  · intro p
    have w : mask D G b x := ⟨b',p⟩
    rw [←t] at w
    exact w.2
theorem liftOrder : back r (order r D G) (mask D G) := by
  rintro a y ⟨k,b,c,h,i,j,t,w⟩
  have u := maskEq D G k c a i w
  exact ⟨b,u ▸ j,t⟩
theorem accImage (w : ∀ a, D a → accessible r a) :
    ∀ y, image D G y → accessible (order r D G) y := by
  rintro _ ⟨a,d,rfl⟩
  exact transport r _ _ (nec% (liftOrder r D G)) a (w a d)
theorem exactAt (k : good D G) (a b : ι) (h : D a) (i : D b) :
    r a b ↔ order r D G (mask D G a) (mask D G b) := by
  constructor
  · exact fun t => ⟨k,a,b,h,i,t,rfl,rfl⟩
  · rintro ⟨_,x,y,z,t,p,u,v⟩
    rw [←maskEq D G k x a z u,←maskEq D G k y b t v]
    exact p
variable (E : σ → σ → Prop)
theorem compress (c : Chain r D) (w : ∀ a, D a → accessible r a)
    (rc : RC σ) (e : FutureRec.Equivalence E) (n : NoTransversal E) :
    ∃ H : ι → σ → Prop, (∀ a b, D a → D b → H a = H b → a = b) ∧
      ∃ s : (σ → Prop) → (σ → Prop) → Prop,
        (∀ a b, D a → D b → (r a b ↔ s (H a) (H b))) ∧
        ∀ a, D a → accessible s (H a) := by
  obtain ⟨F,u,t,_⟩ := classesForAccessible r E (fun _ => False) D (fun _ _ => True)
    c w rc e n (fun _ _ z => False.elim z) (fun _ _ x => ⟨x,True.intro,e.1 _⟩)
  have k : good D F := by
    constructor
    · intro a d
      obtain ⟨x,l,_⟩ := u a d
      exact ⟨x,l⟩
    · intro a b ha hb j
      obtain ⟨x,l,_⟩ := u a ha
      exact (t.2 a b x x ha hb l ((j x).mp l) (e.1 x)).1
  exact ⟨mask D F,fun a b h _ => maskEq D F k a b h,order r D F,exactAt r D F k,
    fun a h => accImage r D F w _ ⟨a,h,rfl⟩⟩

#classicism_check pull progressPull transport maskEq liftOrder accImage exactAt compress
#classicism_types pull progressPull transport maskEq liftOrder accImage exactAt compress
end Classicism.Compression
