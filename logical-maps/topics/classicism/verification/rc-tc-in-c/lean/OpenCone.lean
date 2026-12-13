import Reaching
namespace Classicism.OpenCone
open FutureRec Blocks Switches LexOrder MaskTest LongWords MaskBasis Support OutputBlocks
open PersistentChain OrderedCovers Reaching NoBound
set_option linter.unusedSectionVars false
variable {σ : Type} [Ty σ]
variable (g : Prop)
def O (x : Prop) := x ∧ □ (x → g) ∧ □ (g ∧ ◇ x → x)
def localAlgebra := ∀ p : Prop, p → ordered (fun y => □ (y → g ∧ ¬p))
def outside (p x : Prop) := O g x ∧ ¬□ (x → p)
def cone (y x : Prop) := □ (x → g) ∧ □ (g ∧ ◇ y → x)
def pieces (p y : Prop) := □ (y → g ∧ ¬p) ∧ ◇ y
def allAt (σ : Type) : D σ := fun _ => True
theorem localFromSpace (a : everyFalse (allAt σ) g) (b : σ) : localAlgebra g := by
  intro p t
  let S := small (allAt σ) (g ∧ ¬p)
  apply orderRange S S _ (fun u _ y => (fun _ : σ => y) = u) (a p t) (a p t)
  constructor
  · intro y h
    have k : S (fun _ => y) := modal_K _ _ (nec% (show (y → g ∧ ¬p) →
      ∀ i : σ, y → allAt σ i ∧ g ∧ ¬p from fun l _ d => ⟨trivial,l d⟩)) h
    exact ⟨_,_,k,k,rfl⟩
  · exact fun _ _ _ _ _ _ k l => congrFun (k.trans l.symm) b
theorem distinguish (x y : Prop) (h : □ (x → g)) (k : □ (y → g))
    (l : (g ∧ ¬x) = (g ∧ ¬y)) : x = y := by
  have f : (x → g) → (y → g) → (g ∧ ¬x) = (g ∧ ¬y) → (x ↔ y) := by
    intro a b m
    constructor
    · intro u
      em_cases v : y
      · exact v
      · exact False.elim (((Iff.of_eq m).mpr ⟨a u,v⟩).2 u)
    · intro v
      em_cases u : x
      · exact u
      · exact False.elim (((Iff.of_eq m).mp ⟨b v,u⟩).2 v)
  exact modalized_fregean _ _ (modal_K _ _ (modal_K _ _ (modal_K _ _ (nec% f) h) k)
    (necessity_of_identity _ _ l))
theorem upper (a : localAlgebra g) (p : Prop) (t : p) (R : V)
    (v : ∀ x, R x → □ (x → g) ∧ □ (p → x)) : ordered R := by
  let S := fun y => □ (y → g ∧ ¬p)
  apply orderRange S S R (fun y _ x => □ (x → g) ∧ (g ∧ ¬x) = y) (a p t) (a p t)
  constructor
  · intro x h
    have k : S (g ∧ ¬x) := modal_K _ _ (nec% (show (p → x) → g ∧ ¬x → g ∧ ¬p
      from fun l f => ⟨f.1,fun r => f.2 (l r)⟩)) (v x h).2
    exact ⟨_,_,k,k,(v x h).1,rfl⟩
  · exact fun _ _ x y _ _ k l => distinguish g x y k.1 l.1 (k.2.trans l.2.symm)
theorem meet (x p : Prop) (h : outside g p x) :
    pieces g p (x ∧ ¬p) ∧ cone g (x ∧ ¬p) x := by
  have d : ◇ (x ∧ ¬p) := by
    em_cases k : ◇ (x ∧ ¬p)
    · exact k
    · apply False.elim
      apply h.2
      have f : ¬ (x ∧ ¬p) → x → p := by
        intro n t
        em_cases w : p
        · exact w
        · exact False.elim (n ⟨t,w⟩)
      exact modal_K _ _ (nec% f) (box_not_of_not_dia _ k)
  have k : (g ∧ ◇ x → x) → g ∧ ◇ (x ∧ ¬p) → x := fun l u =>
    l ⟨u.1,dia_mono _ _ (nec% (show x ∧ ¬p → x from And.left)) u.2⟩
  have l : (x → g) → x ∧ ¬p → g ∧ ¬p := fun f z => ⟨f z.1,z.2⟩
  exact ⟨⟨modal_K _ _ (nec% l) h.1.2.1,d⟩,h.1.2.1,modal_K _ _ (nec% k) h.1.2.2⟩
theorem narrow (u : g) (a : localAlgebra g) (z : RC (OrderedCovers.Rel Prop)) (p : Prop) (w : p) :
    ordered (outside g p) :=
  union (pieces g p) (outside g p) (cone g) z
    (suborder _ (a p w) _ (fun _ h => h.1))
    (fun y t => upper g a (g ∧ ◇ y) ⟨u,t.2⟩ _ (fun _ h => h))
    (fun x k => ⟨_,meet g x p k⟩)
theorem byWide (u : g) (a : localAlgebra g) (z : RC (OrderedCovers.Rel Prop)) (B : V)
    (h : ordered B) (v : wide B) : ordered (O g) := by
  apply union B (O g) (outside g) z h (fun p t => narrow g u a z p (v.1 p t))
  intro x k
  em_cases l : ∃ i, B i ∧ outside g i x
  · exact l
  · apply False.elim
    apply v.2
    refine ⟨x,k.1,?_⟩
    intro p t
    em_cases m : □ (x → p)
    · exact m
    · exact False.elim (l ⟨p,t,k,m⟩)

variable (p : Prop)
def tag (x : σ) : D σ := fun z => g ∧ ¬p ∧ x = z
theorem landing (x : σ) : small (allAt σ) (g ∧ ¬p) (tag g p x) :=
  nec% (show ∀ z, tag g p x z → allAt σ z ∧ g ∧ ¬p from
    fun _ t => ⟨trivial,t.1,t.2.1⟩)
theorem agree (x y : σ) (d : tag g p x = tag g p y) : □ (g ∧ x ≠ y → p) := by
  have k : tag g p x = tag g p y → g ∧ x ≠ y → p := by
    intro t h
    em_cases v : p
    · exact v
    · have s : tag g p x x := ⟨h.1,v,rfl⟩
      rw [t] at s
      exact False.elim (h.2 s.2.2.symm)
  exact modal_K _ _ (nec% k) (necessity_of_identity _ _ d)
theorem neqOpen (u : g) (x y : σ) (n : x ≠ y) : O g (g ∧ x ≠ y) :=
  ⟨⟨u,n⟩,nec% (show g ∧ x ≠ y → g from And.left),
    nec% (show g ∧ ◇ (g ∧ x ≠ y) → g ∧ x ≠ y from fun h =>
      ⟨h.1,ne_of_dia_ne x y (dia_mono _ _ (nec% (show g ∧ x ≠ y → x ≠ y from And.right)) h.2)⟩)⟩
theorem basis (u : g) (a : everyFalse (allAt σ) g) (n : ¬ordered (allAt σ)) :
    MaskBasis.base (O g) := by
  intro q t
  em_cases h : ∃ b : Prop, O g b ∧ b ∧ □ (b → q)
  · exact h
  · apply False.elim
    apply n
    let S := small (allAt σ) (g ∧ ¬q)
    apply orderRange S S _ (fun y _ x => tag g q x = y) (a q t) (a q t)
    constructor
    · exact fun x _ => ⟨_,_,landing g q x,landing g q x,rfl⟩
    · intro _ _ x y _ _ k l
      em_cases e : x = y
      · exact e
      · exact False.elim (h ⟨_,neqOpen g u x y e,⟨u,e⟩,agree g q x y (k.trans l.symm)⟩)
theorem inhabited (n : ¬ordered (allAt σ)) : ∃ x : σ, x = x := by
  em_cases h : ∃ x : σ, x = x
  · exact h
  · exact False.elim (n ⟨fun _ _ => False,⟨fun _ _ => id,fun _ _ _ _ _ _ k => False.elim k⟩,
      fun x _ _ _ _ => False.elim (h ⟨x,rfl⟩),fun _ _ x _ => False.elim (h ⟨x,rfl⟩)⟩)
theorem throughWide (u : g) (v : ¬vicinity) (a : everyFalse (allAt σ) g)
    (z : RC (OrderedCovers.Rel Prop)) (s : RC σ) (l : RC (OrderedCovers.Rel (D σ)))
    (B : V) (h : ordered B) (w : wide B) : ordered (allAt σ) := by
  em_cases k : ordered (allAt σ)
  · exact k
  · obtain ⟨x,_⟩ := inhabited k
    exact up _ g (O g) v u s l (basis g u a k) (byWide g u (localFromSpace g a x) z B h w)
      (fun b _ t => a b t)

#classicism_check localFromSpace distinguish upper meet narrow byWide landing agree neqOpen basis inhabited throughWide
#classicism_types localFromSpace distinguish upper meet narrow byWide landing agree neqOpen basis inhabited throughWide
end Classicism.OpenCone
