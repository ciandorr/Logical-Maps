import LostPiece
namespace Classicism.RegionDensity
open FutureRec Blocks Switches LexOrder MaskTest LongWords MaskBasis Support OutputBlocks
open PersistentChain OrderedCovers Reaching OpenCone CoverLift SliceLift Unavoidable EmptyFailure LostPiece
set_option linter.unusedSectionVars false
variable {σ ι : Type} [Ty σ] [Ty ι]
variable (g p : Prop)
def dense (Y : D Prop) :=
   (∀ x, Y x → pieces g p x) ∧ ∀ y, pieces g p y → ∃ x, Y x ∧ □ (x → ◇ y)
def diaImage (Y : D Prop) (r : Prop) := ∃ x, Y x ∧ ◇ x = r
theorem compare (x y : Prop) :
    □ (x → ◇ y) ↔ □ (◇ x → ◇ y) := by
  have k : □ (x → ◇ y) → ◇ x → ◇ y :=
    fun u t => dia_dia y (dia_mono _ _ u t)
  exact ⟨fun u => modal_K _ _ (nec% k) (modal_four _ u),
    fun u => modal_K _ _ (nec% (show (◇ x → ◇ y) → x → ◇ y from
      fun t v => t (dia_intro _ v))) u⟩
theorem orderedImage (Y : D Prop) (o : ordered Y) : ordered (diaImage Y) := by
  apply orderRange Y Y _ (fun x _ y => ◇ x = y) o o
  constructor
  · rintro _ ⟨x,h,k⟩
    exact ⟨x,x,h,h,k⟩
  · exact fun _ _ _ _ _ _ h k => h.symm.trans k
theorem escape (d : disperses g p) (Y : D Prop) (o : ordered Y)
    (m : ∀ x, Y x → ◇ x) :
    ∃ y, pieces g p y ∧ ∀ x, Y x → ◇ (x ∧ ¬◇y) := by
  obtain ⟨y,k,l⟩ := d (diaImage Y) (orderedImage Y o)
    (fun _ t => t.elim fun x u => u.2 ▸ m x u.1)
  refine ⟨y,k,?_⟩
  intro x b
  em_cases z : ◇ (x ∧ ¬◇y)
  · exact z
  · have f : ¬(x ∧ ¬◇y) → x → ◇y := by
      intro h a
      em_cases j : ◇y
      · exact j
      · exact False.elim (h ⟨a,j⟩)
    have t := (compare x y).mp (modal_K _ _ (nec% f) (box_not_of_not_dia _ z))
    have u : (◇ x → ◇ y) → ¬ (g ∧ ◇ x ∧ ¬◇y) := fun r v => v.2.2 (r v.2.1)
    exact False.elim (not_dia_of_box_not _ (modal_K _ _ (nec% u) t) (l _ ⟨x,b,rfl⟩))
theorem noDense (d : disperses g p) (Y : D Prop) (o : ordered Y) : ¬dense g p Y := by
  intro h
  obtain ⟨y,k,l⟩ := escape g p d Y o (fun x u => (h.1 x u).2)
  obtain ⟨x,b,c⟩ := h.2 y k
  exact not_dia_of_box_not _ (modal_K _ _ (nec% (show (x → ◇y) → ¬(x ∧ ¬◇y)
    from fun r v => v.2 (r v.1))) c) (l x b)
theorem failure (E : σ → D σ) (A : D ι) (e : equivR E) (n : ¬TCFor E)
    (u : g) (s : RC (D σ)) (o : ordered A) (d : tooLong (allAt σ) A)
    (rc : RC σ) (l : RC (D (D σ))) (z : RC Prop)
    (h : ∀ q : Prop, q → ∃ Y, ordered Y ∧ dense g q Y) :
    ∃ q : Prop, q ∧ ¬restricted (small (allAt σ) (g ∧ ¬q)) := by
  em_cases k : ∃ q : Prop, q ∧ ¬restricted (small (allAt σ) (g ∧ ¬q))
  · exact k
  · have a : allLocal g σ := by
      intro q t
      em_cases j : restricted (small (allAt σ) (g ∧ ¬q))
      · exact j
      · exact False.elim (k ⟨q,t,j⟩)
    obtain ⟨q,t,f,_⟩ := forced E g A e n u s o d rc l a z
    obtain ⟨Y,w,b⟩ := h q t
    exact False.elim (noDense g q f Y w b)

#classicism_check compare orderedImage escape noDense failure
#classicism_types compare orderedImage escape noDense failure
end Classicism.RegionDensity
