import PredChoice
namespace Classicism.ListLift
open FinHist FutureRec Fold PredChoice TreeChoice CrossCodes
set_option linter.unusedSectionVars false
variable {ι σ : Type} [Ty ι] [Ty σ]
variable (I : Pred ι) (L : ι → ι → Pred ι) (z : ι) (g : Prop)
variable (B : Pred σ) (E : σ → Pred σ) (K : Pred σ → Pred σ)
variable (D : Pred (Pred ι)) (G : Pred ι → Pred σ)
def catches (F : ι → Pred (Pred ι)) := ∃ H : ι → Pred ι,
  ∀ i, I i → ∀ T, F i T → ∃ j, I j ∧ H j = T
def misses := ∃ F : ι → Pred (Pred ι), CrossCodes.graph I D F ∧ ¬catches I F
def fits (J : ι → Pred σ) (i : ι) (T : Pred ι) :=
  D T ∧ ∃ x y, G T x ∧ J i y ∧ E x y
variable (S : Pred (Pred ι) → Pred (Pred ι))
def pre (J : ι → Pred σ) (i : ι) (T : Pred ι) :=
  D T ∧ ((∃ U, fits E D G J i U) → fits E D G J i T)
def pick (J : ι → Pred σ) (i : ι) (T : Pred ι) :=
  pre E D G J i T ∧ S (pre E D G J i) T
theorem preTotal (U : Pred ι) (a : D U) (J : ι → Pred σ) (i : ι) :
    ∃ T, pre E D G J i T := by
  em_cases h : ∃ T, fits E D G J i T
  · obtain ⟨T,k⟩ := h
    exact ⟨T,k.1,fun _ => k⟩
  · exact ⟨U,a,fun k => False.elim (h k)⟩
theorem pickGraph (s : Selector S) (U : Pred ι) (a : D U) (J : ι → Pred σ) :
    CrossCodes.graph I D (pick E D G S J) := by
  intro i _
  obtain ⟨T,b,h,v⟩ := s _ (preTotal E D G U a J i)
  exact ⟨T,b.1,⟨b,h⟩,fun Y k => v Y k.2⟩
theorem uncaught (m : guard I L z g) (p : ∀ i, I i → label I L z g i)
    (s : Selector K) (d : large I B E) (e : FutureRec.Equivalence E) (t : Selector S)
    (l : ¬ large I (CrossCodes.values (good I L z g) (PredChoice.useTree I L z g B E K)) E) :
    misses I (good I L z g) := by
  let A := good I L z g
  let f := PredChoice.useTree I L z g B E K
  have a : ∃ T, A T := ⟨_,rootGood I L z g (fun _ _ => False) m⟩
  obtain ⟨U,u⟩ := a
  em_cases n : misses I A
  · exact n
  apply False.elim
  apply l
  intro J h q
  have r := pickGraph I E A f S t U u J
  have v : catches I (pick E A f S J) := by
    em_cases k : catches I (pick E A f S J)
    · exact k
    · exact False.elim (n ⟨_,r,k⟩)
  obtain ⟨H,b⟩ := v
  obtain ⟨x,w,c⟩ := PredChoice.escape I L z g B E K m p s d H
  obtain ⟨i,k,y,o,j⟩ := q x w
  obtain ⟨T,atT,rT,_⟩ := r i k
  obtain ⟨a,da,eT⟩ := b i k T rT
  have fit : ∃ V, fits E A f J i V :=
    w.elim fun V gV => ⟨V,gV.1,x,y,gV.2,o,j⟩
  obtain ⟨y',b',gy,hb,ey⟩ := (rT.1.2 fit).2
  have l' := c a da
  rw [eT] at l'
  rw [h i k _ _ hb o] at ey
  exact l' atT y' gy (e.2.2 _ _ _ j (e.2.1 _ _ ey))
#classicism_check preTotal pickGraph uncaught
#classicism_types preTotal pickGraph uncaught
end Classicism.ListLift
