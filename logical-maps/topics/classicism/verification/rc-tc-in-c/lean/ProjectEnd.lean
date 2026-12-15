import ProjectGap
namespace Classicism.ProjectEnd
open Forest Heights FinHist Uniform FutureRec GuardCompare CurrentHeight MaskTest
open Overlap CutSwitch BranchEnd DenseFilter ProjectCut SharedCut ProjectGap BothTests
open UniformForest RegularNames
set_option linter.unusedSectionVars false
variable {σ : Type} [Ty σ] (g c : Prop) (K : D σ → D σ) (E : σ → D σ)
abbrev W (g : Prop) := permanent (α := D σ) g
def top := endOf g K E (W (σ := σ) g)
def last := f g c K E (top g K E)
def fit (σ : Type) [Ty σ] := small c (W (σ := σ) g)
def data := (∃ a : σ, a = a) ∧ active g K E ∧ dense g c
theorem keeps (t : data g c K E) : later c (data g c K E) :=
  both (carry (SmallRank.nonempty t.1)) (both (carry (bare t.2.1)) (carry (kept _ _ t.2.2)))
theorem act (t : data g c K E) : active c K E := narrow t.2.2.1 t.2.1
theorem entry (t : data g c K E) : segment g (top g K E) = W (σ := σ) g :=
  cutId g K E _ t.1 (nec% (stablePart g).1) t.2.1
theorem onto (t : data g c K E) (u : c) :
    CutBound.onto (W (σ := σ) g) (segment c (last g c K E)) (f g c K E) := by
  have a := cutAt g c K E (top g K E) t.2.2.1 t.1 (act _ _ _ _ t) u
  unfold ProjectCut.matchCut at a
  rw [entry g c K E t] at a
  exact a
theorem above (t : data g c K E) (u : c) (x : N σ) (w : permanent g x) :
    prior c (f g c K E x) (last g c K E) :=
  (onto g c K E t u _).mpr ⟨x,w,rfl⟩
theorem pass (t : data g c K E) :
    pack c (segment c (last g c K E)) ↔ pack c (W (σ := σ) g) := by
  have a := equivalentPack g c K E (top g K E) t.2.2.1 t.1 (act _ _ _ _ t)
  rw [entry g c K E t] at a
  exact a
theorem survives (t : data g c K E) (u : c) :
    permanent c (last g c K E) ↔ later c (wi c (W (σ := σ) g)) := by
  have a := permanentIff g c K E (top g K E) t.2.2.1 t.1 (act _ _ _ _ t) u
  rw [entry g c K E t] at a
  exact a
theorem qualifies (t : data g c K E) (u : c) :
    shared c (last g c K E) ↔ fit g c σ := by
  have y : later c (steady c (W (σ := σ) g)) := by
    have a := steadyThere g c (top g K E) t.2.2.1
    rw [entry g c K E t] at a
    exact a
  exact ⟨fun h => ⟨(pass g c K E t).mp h.2.2.2,both y ((survives g c K E t u).mp h.1)⟩,
    fun h => ⟨(survives g c K E t u).mpr (mpG (carry (nec% (show
      tight c (W (σ := σ) g) → wi c (W (σ := σ) g) from And.right))) h.2),
      u,isRank _ _ _,(pass g c K E t).mpr h.1⟩⟩

variable (z : N σ)
theorem beyond (t : data g c K E) (u : c) (h : fit g c σ) :
    extra g c K E (last g c K E) (D σ) := by
  refine ⟨(qualifies g c K E t u).mpr h,?_⟩
  rintro ⟨x,k,e⟩
  have l := above g c K E t u _ k.1
  rw [e] at l
  exact strict c _ l
theorem stands (t : data g c K E) (h : fit g c σ) :
    later c (extra g c K E (last g c K E) (D σ)) :=
  mpG (mpG (mpG (carry (nec% (beyond g c K E))) (keeps _ _ _ _ t)) (trueThere c))
    (BothTests.transport c _ h)
theorem subAt (t : data g c K E) (u : c) (h : extra g c K E z (D σ)) :
    each (segment c (last g c K E)) (segment c z) := by
  intro y a
  obtain ⟨x,k,rfl⟩ := (onto g c K E t u y).mp a
  exact allBelow g c K E z t.2.2 t.1 (act _ _ _ _ t) u h _ k
theorem holds (t : data g c K E) (h : later c (extra g c K E z (D σ))) :
    later c (each (segment c (last g c K E)) (segment c z)) :=
  mpG (mpG (mpG (carry (nec% (subAt g c K E z))) (keeps _ _ _ _ t)) (trueThere c)) h
theorem atComp (t : data g c K E) (u : c) (h : extra g c K E z (D σ))
    (l : comp c (last g c K E) z) : fit g c σ := by
  apply (qualifies g c K E t u).mp
  rcases l with e|e|e
  · rw [e]
    exact h.1
  · exact (branched c).2.1 _ _ h.1 e
  · exact False.elim (strict c _ (subAt g c K E z t u h _ e))
theorem recurring (t : data g c K E) (u : c) (h : later c (extra g c K E z (D σ))) :
    firm c (fit g c σ) := by
  have k : sound c (last g c K E) :=
    ⟨u,isRank _ _ _,Uniform.subset c _ _ (holds g c K E z t h) (now u h).1.2.2.2⟩
  exact liftFirm (mpG (mpG (mpG (carry (nec% (atComp g c K E z))) (keeps _ _ _ _ t))
    (trueThere c)) h) (comparison c _ z k (now u h).1.2)

#classicism_check keeps act entry onto above pass survives qualifies beyond stands subAt holds atComp recurring
#classicism_types keeps act entry onto above pass survives qualifies beyond stands subAt holds atComp recurring
end Classicism.ProjectEnd
