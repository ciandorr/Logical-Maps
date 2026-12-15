import MaskTest
namespace Classicism.LocalMask
open Switches MaskTest
set_option linter.unusedSectionVars false
variable {σ : Type} [Ty σ]
variable (g : Prop) (A : D σ) (a : σ) (X : D σ) (p q : Prop)
def localTo (Z : D σ) := □ (¬g → coex Z A)
def cell (Z : D σ) := coex Z A ∧ localTo g A Z
def showAt (Z : D σ) := fixAt A a (mix g Z A)
def readAt (W : D σ → Prop) (Z : D σ) := ∃ r : Prop, r ∧ □ (r → g) ∧
  ∀ s : Prop, s → ◇ (testAt r s) → W (encode A a (mix g Z A) r s)
theorem marked (h : □ (p → g)) :
    localTo g A (encode A a (mix g X A) p q) := by
  have f : (p → g) → ¬g → coex (encode A a (mix g X A) p q) A := by
    intro l u z
    em_cases k : z = a
    · subst z
      em_cases i : encode A a (mix g X A) p q a ↔ A a
      · exact i
      · exact False.elim (u (l ((markSpec A a (mix g X A) p q).mp i).1))
    · constructor
      · rintro (e|⟨_,m⟩)
        · exact False.elim (k e.1)
        · rcases m with d|⟨_,v⟩
          · exact d.2
          · exact v.elim (fun d => False.elim (u d.1)) And.right
      · intro v
        em_cases d : q
        · exact Or.inr ⟨k,Or.inl ⟨d,v⟩⟩
        · exact Or.inr ⟨k,Or.inr ⟨d,Or.inr ⟨u,v⟩⟩⟩
  exact modal_K _ _ (nec% f) h
theorem decode (n : ¬vicinity) (u : g) (P : D σ → Prop) :
    readAt g A a (sample A a P) X ↔ P (showAt g A a X) := by
  constructor
  · rintro ⟨r,d,_,k⟩
    exact (recover A a (mix g X A) P n).mp ⟨r,d,k⟩
  · intro w
    refine ⟨g ∧ P (showAt g A a X),⟨u,w⟩,nec% (show g ∧ P (showAt g A a X) → g from
      And.left),?_⟩
    intro s v h
    exact yes A a _ _ s P v h (nec% (show g ∧ P (showAt g A a X) →
      P (showAt g A a X) from And.right))
theorem valid (V W : D σ → Prop)
    (h : ∀ Z, cell g A Z → Z ≠ A → (V Z ↔ W Z)) :
    readAt g A a V X → readAt g A a W X := by
  rintro ⟨r,u,d,k⟩
  exact ⟨r,u,d,fun s v l => (h _ ⟨today A a (mix g X A) r s v,
    marked g A a X r s d⟩ (away A a (mix g X A) r s l)).mp (k s v l)⟩
theorem project : showAt g A a (showAt g A a X) = showAt g A a X := by
  have d : ∀ z, showAt g A a (showAt g A a X) z ↔ showAt g A a X z := by
    intro z
    em_cases h : z = a
    · subst z
      exact ⟨fun u => u.elim Or.inl (fun k => False.elim (k.1 rfl)),
        fun u => u.elim Or.inl (fun k => False.elim (k.1 rfl))⟩
    · apply (offMark A a (mix g (showAt g A a X) A) z h).trans
      em_cases v : g
      · exact same g (showAt g A a X) A v z
      · apply Iff.trans _ (offMark A a (mix g X A) z h).symm
        exact ⟨fun t => t.elim (fun f => False.elim (v f.1)) Or.inr,
          fun t => t.elim (fun f => False.elim (v f.1)) Or.inr⟩
  exact intensionality _ _ (nec% d)

variable (F : σ → D σ → Prop)
def lists (B : D σ → Prop) := ∀ V, B V → ∃ x, F x V ∧ ∀ W, F x W → V = W
theorem enough (u : g) (k : lists F (cell g A))
    (l : ∀ W, F a W → W = A) (W : D σ → Prop) :
    ∃ Z, showAt g A a Z = Z ∧ ∀ V, cell g A V → V ≠ A → (hit F Z V ↔ W V) := by
  refine ⟨showAt g A a (pre F W),project g A a _,?_⟩
  intro V m d
  have b : ∀ x, F x V → x ≠ a := fun x h i => d (l V (i ▸ h))
  have t : ∀ x, F x V → (showAt g A a (pre F W) x ↔ pre F W x) :=
    fun x h => (offMark A a _ x (b x h)).trans (same g (pre F W) A u x)
  constructor
  · rintro ⟨x,v,j⟩
    exact (t x j).mp v V j
  · intro h
    obtain ⟨x,v,j⟩ := k V m
    exact ⟨x,(t x v).mpr (fun P i => j P i ▸ h),v⟩
theorem atIndex (n : ¬vicinity) (u : g) (k : lists F (cell g A))
    (l : ∀ W, F a W → W = A) : False := by
  let J := fun Z => ¬readAt g A a (hit F Z) Z
  obtain ⟨Z,b,d⟩ := enough g A a F u k l (sample A a J)
  have f := decode g A a Z n u J
  rw [b] at f
  have s : readAt g A a (hit F Z) Z → readAt g A a (sample A a J) Z :=
    valid g A a Z _ _ d
  have t : readAt g A a (sample A a J) Z → readAt g A a (hit F Z) Z :=
    valid g A a Z _ _ (fun V m h => (d V m h).symm)
  have v : J Z := fun i => f.mp (s i) i
  exact v (t (f.mpr v))
theorem impossible (n : ¬vicinity) (u : g) : ¬lists F (cell g A) := by
  intro k
  obtain ⟨b,_,l⟩ := k A ⟨fun _ => Iff.rfl,nec% (show ¬g → coex A A from
    fun _ _ => Iff.rfl)⟩
  exact atIndex g A b F n u k (fun W t => (l W t).symm)

#classicism_check marked decode valid project enough atIndex impossible
#classicism_types marked decode valid project enough atIndex impossible
end Classicism.LocalMask
