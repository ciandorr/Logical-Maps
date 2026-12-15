import FalseRegion
namespace Classicism.EmptyFailure
open FutureRec Blocks Switches LexOrder MaskTest LongWords MaskBasis Support OutputBlocks
open PersistentChain OrderedCovers Reaching OpenCone CoverLift SliceLift Unavoidable
set_option linter.unusedSectionVars false
variable {σ ι β : Type} [Ty σ] [Ty ι] [Ty β]
variable (E : σ → D σ) (T : D σ) (g : Prop) (A : D ι)
def bad (B : D β) (R : β → D β) :=
  equivR R ∧ (∀ x y, R x y → B x ∨ x = y) ∧ ¬TCFor R
theorem hard (B : D β) (R : β → D β) (k : bad B R) : ¬doable R B := by
  obtain ⟨e,h,d⟩ := k
  rintro ⟨Y,m,v⟩
  apply d
  apply allDone R e
  refine ⟨fun x => Y x ∨ ¬B x,?_,?_⟩
  · rintro x y (l|l) (j|j) t
    · exact m x y l j t
    · exact (h y x (e.2.1 _ _ t)).elim (fun z => False.elim (j z)) Eq.symm
    · exact (h x y t).elim (fun z => False.elim (l z)) id
    · exact (h x y t).elim (fun z => False.elim (l z)) id
  · intro x _
    em_cases j : B x
    · obtain ⟨y,p,z⟩ := v x j
      exact ⟨y,Or.inl p,z⟩
    · exact ⟨x,Or.inr j,e.1 x⟩
theorem hardField (e : equivR E) (n : ¬doable E T) (B : D β)
    (P : β → D σ) (l : ∀ b x, P b x → B b) (k : ∀ x, T x → see P x) :
    bad B (lift E P) := by
  refine ⟨lifting E P e,?_,fun h => n (smaller E _ _ (seen E P e h) k)⟩
  rintro x y (m|⟨a,b,f,_,_⟩)
  · exact Or.inr m
  · exact Or.inl (l x a f.1)
theorem restrict (e : equivR E) (n : ¬doable E T) (B : D σ)
    (l : ∀ x, T x → B x) : ¬restricted B := by
  intro t
  let P := fun x y => B x ∧ x = y
  obtain ⟨m,k,d⟩ := hardField E T e n B P (fun _ _ h => h.1)
    (fun x h => ⟨x,⟨l x h,rfl⟩,fun _ v => v.2⟩)
  exact d (t _ m k)
theorem findBad (U : ι → D σ) (e : equivR E) (n : ¬doable E T)
    (s : RC (D σ)) (o : ordered A) (h : OrderedCovers.covers A T U) :
    ∃ i, A i ∧ ¬doable E (U i) := by
  em_cases r : ∃ i, A i ∧ ¬doable E (U i)
  · exact r
  · apply False.elim
    apply n
    apply CoverLift.combine E A T U e s o h
    intro i a
    em_cases z : doable E (U i)
    · exact z
    · exact False.elim (r ⟨i,a,z⟩)
def fromLayer (F : ι → D σ → D σ) (i : ι) (Z : D σ) (x : σ) :=
  missed T g Z ∧ F i Z x
theorem transfer (e : equivR E) (n : ¬doable E T) (u : g) (s : RC (D σ))
    (o : ordered A) (d : tooLong T A) (rc : RC σ) :
    ∃ R, bad (missed T g) R := by
  obtain ⟨K,k⟩ := hasSelector rc
  obtain ⟨r,l,b,t⟩ := o
  let F := entries T g K r A
  have f : displays T A (missed T g) F :=
    present T g K r A u (OutputBlocks.works T g K r A l t) k b d
  have c : OrderedCovers.covers A T (fun i => see (fromLayer T g F i)) := by
    intro x h
    obtain ⟨i,Z,a,v,y⟩ := f.1 x h
    exact ⟨i,a,Z,⟨v,y⟩,fun z m => f.2 i Z x z a v y m.2⟩
  obtain ⟨i,_,h⟩ := findBad E T A _ e n s ⟨r,l,b,t⟩ c
  exact ⟨_,hardField E _ e h (missed T g) (fromLayer T g F i)
    (fun _ _ m => m.1) (fun _ y => y)⟩

theorem fromBasis (e : equivR E) (n : ¬doable E T) (u : g) (s : RC (D σ))
    (o : ordered A) (d : tooLong T A) (rc : RC σ) (l : RC (D (D σ)))
    (B : D Prop) (w : ordered B) (b : MaskBasis.base B) :
    ∃ p : Prop, B p ∧ p ∧ ¬restricted (small T (g ∧ ¬p)) := by
  obtain ⟨R,h⟩ := transfer E T g A e n u s o d rc
  have j := suborder _ w (fun p => B p ∧ p) (fun _ m => m.1)
  obtain ⟨p,⟨m,t⟩,z⟩ := findBad R _ _ _ h.1 (hard _ _ h) l j (viaTruth T g B b)
  exact ⟨p,m,t,restrict R _ h.1 z _ (fun _ a => a)⟩
theorem fromFull (e : equivR E) (n : ¬TCFor E) (u : g) (s : RC (D σ))
    (o : ordered A) (d : tooLong (allAt σ) A) (rc : RC σ) (l : RC (D (D σ)))
    (B : D Prop) (w : ordered B) (b : MaskBasis.base B) :
    ∃ p : Prop, B p ∧ p ∧ ¬restricted (small (allAt σ) (g ∧ ¬p)) :=
  fromBasis E (allAt σ) g A e (fun t => n (allDone E e t)) u s o d rc l B w b

#classicism_check hard hardField restrict findBad transfer fromBasis fromFull
#classicism_types hard hardField restrict findBad transfer fromBasis fromFull
end Classicism.EmptyFailure
