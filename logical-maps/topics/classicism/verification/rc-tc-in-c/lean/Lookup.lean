import LongWords
namespace Classicism.Lookup
open FutureRec Blocks LexOrder CurrentRec MaskTest OutputBlocks RegularCut
set_option linter.unusedSectionVars false
variable {σ ι β : Type} [Ty σ] [Ty ι] [Ty β]
variable (A : D ι) (q : ι → D ι) (T : D σ) (r : σ → D σ)
def free (i : ι) (H : History ι σ) (x : σ) :=
   T x ∧ ¬ ∃ j, A j ∧ q j i ∧ H j x
def first (i : ι) (H : History ι σ) (x : σ) :=
   free A q T i H x ∧ ∀ y, free A q T i H y → x = y ∨ r x y
def table (F : History ι σ) :=
   (∀ x, T x → ∃ i, A i ∧ F i x) ∧
   ∀ i x y, A i → F i x → F i y → x = y
theorem localStep : Local q A (first A q T r) := by
  rintro i _ H J d x ⟨v,l⟩
  have u : ∀ z, free A q T i H z ↔ free A q T i J z := by
    intro z
    exact ⟨fun h => ⟨h.1,fun b => b.elim fun j m =>
        h.2 ⟨j,m.1,m.2.1,(d j m.1 m.2.1 z).mpr m.2.2⟩⟩,
      fun h => ⟨h.1,fun b => b.elim fun j m =>
        h.2 ⟨j,m.1,m.2.1,(d j m.1 m.2.1 z).mp m.2.2⟩⟩⟩
  exact ⟨(u x).mp v,fun y h => l y ((u y).mpr h)⟩
theorem once (c : Chain q A) (H : History ι σ)
    (k : ∀ i, A i → CurrentRec.good (first A q T r) H i)
    (i j : ι) (u : A i) (v : A j) (x : σ) (e : H i x) (f : H j x) : i = j := by
  em_cases b : i = j
  · exact b
  · rcases c i j u v b with d|d
    · exact False.elim (((k j v x).mp f).1.2 ⟨i,u,d,e⟩)
    · exact False.elim (((k i u x).mp e).1.2 ⟨j,v,d,f⟩)
theorem shorter (d : tooLong (fun _ : σ => True) A) (o : wo A q) (l : wo T r) :
    ∃ F, table A T F := by
  let H := series q A (first A q T r)
  have h : ∀ i, A i → CurrentRec.good (first A q T r) H i :=
    solve q A _ o.1 o.2.2 (localStep A q T r)
  refine ⟨H,?_,?_⟩
  · intro x b
    em_cases t : ∃ i, A i ∧ H i x
    · exact t
    · apply False.elim
      apply d (fun y i => A i ∧ H i y)
      intro i a
      have k : free A q T i H x := ⟨b,fun w => w.elim fun j m => t ⟨j,m.1,m.2.2⟩⟩
      obtain ⟨y,_,f,u⟩ := minOfWF _ _ l.2.1 l.2.2 (free A q T i H) ⟨x,b,k⟩
      have v : H i y := (h i a y).mpr ⟨f,fun z e => u z e.1 e⟩
      exact ⟨y,trivial,⟨a,v⟩,fun j e => once A q T r o.2.1 H h i j a e.1 y v e.2⟩
  · intro i x y a b k
    have e := (h i a x).mp b
    have f := (h i a y).mp k
    rcases e.2 y f.1 with v|v
    · exact v
    · rcases f.2 x e.1 with u|u
      · exact u.symm
      · exact False.elim (asymOfLaw r T l.1 x y e.1.1 f.1.1 v u)

theorem overBase (d : tooLong (fun _ : D σ => True) A) : tooLong T A := by
  intro F k
  apply d (fun B i => ∃ x, B x ∧ F x i)
  intro i a
  obtain ⟨x,_,v,f⟩ := k i a
  refine ⟨fun z => z = x,trivial,⟨x,rfl,v⟩,?_⟩
  rintro j ⟨y,m,h⟩
  change y = x at m
  subst y
  exact f j h
open Support LongWords Switches MaskBasis
def coded (A : D ι) (T : D σ) (P : ι → ι → Prop → D σ) :=
  ∀ x, T x → ∃ i j b, A i ∧ A j ∧ b ∧ P i j b x ∧ ∀ y, P i j b y → x = y
def joined (T : D σ) (g : Prop) (F : ι → D σ → D σ)
    (K : D (History ι (D σ)) → D (History ι (D σ))) (i j : ι) (p : Prop) (x : σ) :=
  ∃ H Z, K (table A (small T (g ∧ ¬p))) H ∧ H j Z ∧ F i Z x
variable (g : Prop)
theorem shrink (a : wo A q) (d : tooLong (fun _ : D σ => True) A)
    (l : everyFalse T g) (rc : RC (History ι (D σ))) (F : ι → D σ → D σ)
    (f : displays T A (missed T g) F) : ∃ P, coded A T P := by
  obtain ⟨K,h⟩ := hasSelector rc
  refine ⟨joined A T g F K,?_⟩
  intro x v
  obtain ⟨i,Z,e,m,t⟩ := f.1 x v
  obtain ⟨p,w,o⟩ := compress T g Z m
  obtain ⟨r,k⟩ := l p w
  obtain ⟨H,c,n,b⟩ := h _ (shorter A q _ r d a k)
  obtain ⟨j,u,y⟩ := c.1 Z o
  refine ⟨i,j,p,e,u,w,⟨H,Z,n,y,t⟩,?_⟩
  rintro z ⟨J,B,j',b',t'⟩
  rw [b J j'] at b'
  rw [← c.2 j Z B u y b'] at t'
  exact f.2 i Z x z e m t t'
theorem byTruth (a : wo A q) (d : tooLong (fun _ : D σ => True) A)
    (l : everyFalse T g) (u : g) (rc : RC (History ι (D σ))) (z : RC σ) :
    ∃ P, coded A T P := by
  obtain ⟨K,k⟩ := hasSelector z
  exact shrink A q T g a d l rc _ (present T g K q A u
    (OutputBlocks.works T g K q A a.1 a.2.2) k a.2.1 (overBase A T d))
theorem alternative (n : ¬vicinity) (u : g) (r : RC (Table (Seq σ))) (z : RC σ)
    (rc : RC (History (D (Seq σ)) (D σ)))
    (f : everyFalse (tape (σ := σ)) g) (l : everyFalse T g) :
    ∃ A : D (D (Seq σ)), above A ∧ ∃ P, coded A T P := by
  obtain ⟨J,h⟩ := largeOrder n r g u f
  obtain ⟨q',a⟩ := h.1
  exact ⟨J,h,byTruth J q' T g a h.2 l u rc z⟩

#classicism_check localStep once shorter overBase shrink byTruth alternative
#classicism_types localStep once shorter overBase shrink byTruth alternative
end Classicism.Lookup
