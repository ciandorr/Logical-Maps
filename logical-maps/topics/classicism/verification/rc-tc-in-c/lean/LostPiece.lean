import EmptyFailure
namespace Classicism.LostPiece
open FutureRec Blocks Switches LexOrder MaskTest LongWords MaskBasis Support OutputBlocks
open PersistentChain OrderedCovers Reaching OpenCone CoverLift SliceLift Unavoidable EmptyFailure
set_option linter.unusedSectionVars false
variable {σ ι : Type} [Ty σ] [Ty ι]
variable (E : σ → D σ) (g : Prop) (A : D ι)
def allLocal (σ : Type) :=
  ∀ p : Prop, p → restricted (small (allAt σ) (g ∧ ¬p))
theorem basis (u : g) (a : allLocal g σ) (e : equivR E) (n : ¬TCFor E) :
    MaskBasis.base (O g) := by
  intro q t
  em_cases h : ∃ b : Prop, O g b ∧ b ∧ □ (b → q)
  · exact h
  · let P := fun (Z : D σ) x => OpenCone.tag g q x = Z
    have f : ∀ x, allAt σ x → see P x := by
      intro x _
      refine ⟨_,rfl,?_⟩
      intro y k
      em_cases b : x = y
      · exact b
      · exact False.elim (h ⟨_,neqOpen g u x y b,⟨u,b⟩,agree g q x y (Eq.symm k)⟩)
    have j : ∀ Z x, P Z x → small (allAt σ) (g ∧ ¬q) Z :=
      fun _ x m => Eq.mp (congrArg (small (allAt σ) (g ∧ ¬q)) m) (landing g q x)
    obtain ⟨k,m,d⟩ := hardField E (allAt σ) e (fun z => n (allDone E e z)) _ P j f
    exact False.elim (d (a q t _ k m))
def lost (p : Prop) (Z : D σ) :=
  ∃ y, pieces g p y ∧ small (allAt σ) (g ∧ ¬◇y) Z
abbrev emptyAt (σ : Type) := missed (allAt σ) g
theorem off (Z : D σ) (k : emptyAt g σ Z) (b : MaskBasis.base (O g)) :
    ∃ x, O g x ∧ small (allAt σ) (g ∧ ¬x) Z := by
  obtain ⟨x,h,v⟩ := viaTruth (allAt σ) g (O g) b Z k
  exact ⟨x,h.1,v⟩
theorem cover (B : D Prop) (w : wide B) (b : MaskBasis.base (O g)) :
    OrderedCovers.covers B (emptyAt g σ) (lost g) := by
  intro Z k
  obtain ⟨x,t,z⟩ := off g Z k b
  have m : ∃ p, B p ∧ outside g p x := by
    em_cases d : ∃ p, B p ∧ outside g p x
    · exact d
    · apply False.elim
      apply w.2
      refine ⟨x,t.1,?_⟩
      intro p a
      em_cases l : □ (x → p)
      · exact l
      · exact False.elim (d ⟨p,a,t,l⟩)
  obtain ⟨p,a,r⟩ := m
  obtain ⟨h,l⟩ := meet g x p r
  let y := x ∧ ¬p
  have f : (∀ i, Z i → allAt σ i ∧ g ∧ ¬x) → (g ∧ ◇y → x) →
      ∀ i, Z i → allAt σ i ∧ g ∧ ¬◇y :=
    fun j u i v => ⟨trivial,(j i v).2.1,fun d => (j i v).2.2 (u ⟨(j i v).2.1,d⟩)⟩
  exact ⟨p,a,y,h,modal_K _ _ (modal_K _ _ (nec% f) z) l.2⟩

variable (p : Prop) (R : D σ → D (D σ))
def apart (B : D Prop) := ∃ y, pieces g p y ∧
    ∀ r, B r → ◇ (g ∧ r ∧ ¬◇y)
theorem spread (a : allLocal g σ) (e : equivR R) (m : ¬doable R (lost g p))
    (rc : RC (D (D σ))) (B : D Prop) (o : ordered B) (t : ∀ r, B r → r) :
    apart g p B := by
  em_cases l : apart g p B
  · exact l
  · apply False.elim
    apply m
    apply CoverLift.combine R B _ (fun r => small (allAt σ) (g ∧ ¬r)) e rc o
    · rintro Z ⟨y,d,z⟩
      em_cases b : ∃ r, B r ∧ small (allAt σ) (g ∧ ¬r) Z
      · exact b
      · apply False.elim
        apply l
        refine ⟨y,d,?_⟩
        intro r h
        em_cases k : ◇ (g ∧ r ∧ ¬◇y)
        · exact k
        · apply False.elim
          apply b
          have f : (∀ i, Z i → allAt σ i ∧ g ∧ ¬◇y) → ¬(g ∧ r ∧ ¬◇y) →
              ∀ i, Z i → allAt σ i ∧ g ∧ ¬r :=
            fun j u i v => ⟨trivial,(j i v).2.1,
              fun q => u ⟨(j i v).2.1,q,(j i v).2.2⟩⟩
          exact ⟨r,h,modal_K _ _ (modal_K _ _ (nec% f) z) (box_not_of_not_dia _ k)⟩
    · intro r h
      em_cases j : doable R (small (allAt σ) (g ∧ ¬r))
      · exact j
      · exact False.elim (EmptyFailure.restrict R _ e j _ (fun _ v => v) (a r (t r h)))
def disperses := ∀ B : D Prop, ordered B → (∀ r, B r → r) → apart g p B
theorem fromWide (e : equivR E) (n : ¬TCFor E) (u : g) (s : RC (D σ))
    (o : ordered A) (d : tooLong (allAt σ) A) (rc : RC σ) (l : RC (D (D σ)))
    (a : allLocal g σ) (B : D Prop) (w : ordered B) (b : wide B) :
    ∃ q, B q ∧ disperses g q ∧ ¬restricted (lost (σ := σ) g q) := by
  obtain ⟨L,h⟩ := EmptyFailure.transfer E (allAt σ) g A e
    (fun z => n (allDone E e z)) u s o d rc
  obtain ⟨q,i,f⟩ := findBad L _ _ _ h.1 (hard _ _ h) l w
    (cover g B b (basis E g u a e n))
  exact ⟨q,i,spread g q L a h.1 f l,EmptyFailure.restrict L _ h.1 f _ (fun _ k => k)⟩
theorem forced (e : equivR E) (n : ¬TCFor E) (u : g) (s : RC (D σ))
    (o : ordered A) (d : tooLong (allAt σ) A) (rc : RC σ) (l : RC (D (D σ)))
    (a : allLocal g σ) (z : RC Prop) :
    ∃ q : Prop, q ∧ disperses g q ∧ ¬restricted (lost (σ := σ) g q) := by
  obtain ⟨B,w,b⟩ := wideOfLong A E e n rc z o d
  obtain ⟨q,i,f⟩ := fromWide E g A e n u s o d rc l a B w b
  exact ⟨q,b.1 q i,f⟩

#classicism_check basis off cover spread fromWide forced
#classicism_types basis off cover spread fromWide forced
end Classicism.LostPiece
