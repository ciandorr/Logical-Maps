import CoverLift
namespace Classicism.SliceLift
open FutureRec MaskTest Switches PersistentChain LexOrder OutputBlocks Blocks Support
open Lookup LongWords CurrentRec CoverLift OrderedCovers MaskBasis
set_option linter.unusedSectionVars false
variable {σ ι β : Type} [Ty σ] [Ty ι] [Ty β]
variable (A : D ι) (q : ι → D ι) (T : D σ) (g : Prop) (B : D β)
def labels (P : ι → ι → β → D σ) :=
  ∀ x, T x → ∃ i j b, A i ∧ A j ∧ B b ∧ P i j b x ∧ ∀ y, P i j b y → x = y
def layer (U : β → D (D σ)) (F : ι → D σ → D σ)
    (K : D (History ι (D σ)) → D (History ι (D σ))) (i j : ι) (b : β) (x : σ) :=
  B b ∧ ∃ H Z, K (table A (U b)) H ∧ H j Z ∧ F i Z x
variable (U : β → D (D σ))
theorem classify (a : wo A q) (d : tooLong (fun _ : D σ => True) A)
    (w : ∀ b, B b → ordered (U b)) (m : OrderedCovers.covers B (missed T g) U)
    (rc : RC (History ι (D σ))) (F : ι → D σ → D σ)
    (f : displays T A (missed T g) F) :
    ∃ P, labels A T B P ∧ ∀ i j b x, P i j b x → B b := by
  obtain ⟨K,h⟩ := hasSelector rc
  refine ⟨layer A B U F K,?_,fun _ _ _ _ t => t.1⟩
  intro x v
  obtain ⟨i,Z,e,p,t⟩ := f.1 x v
  obtain ⟨b,u,o⟩ := m Z p
  obtain ⟨r,k⟩ := w b u
  obtain ⟨H,c,n,l⟩ := h _ (shorter A q _ r d a k)
  obtain ⟨j,s,y⟩ := c.1 Z o
  refine ⟨i,j,b,e,s,u,⟨u,H,Z,n,y,t⟩,?_⟩
  rintro z ⟨_,J,Y,j',b',t'⟩
  rw [l J j'] at b'
  rw [← c.2 j Z Y s y b'] at t'
  exact f.2 i Z x z e p t t'
def restricted := ∀ R : β → D β, equivR R → (∀ x y, R x y → (B x ∨ x = y)) → TCFor R
def part (P : ι → ι → β → D σ) (i : ι) (x : σ) :=
    ∃ j, A j ∧ see (P i j) x
variable (E : σ → D σ)
theorem transfer (e : equivR E) (rc : RC (D σ)) (w : ordered A) (d : restricted B)
    (P : ι → ι → β → D σ) (k : labels A T B P)
    (f : ∀ i j b x, P i j b x → B b) : doable E T := by
  apply CoverLift.combine E A T (part A P) e rc w
  · intro x h
    obtain ⟨i,j,b,a,l,_,m,n⟩ := k x h
    exact ⟨i,a,j,l,b,m,n⟩
  · intro i _
    apply CoverLift.combine E A _ (fun j => see (P i j)) e rc w
    · exact fun _ h => h
    · intro j _
      apply seen E (P i j) e
      apply d _ (lifting E _ e)
      rintro x y (l|⟨a,b,l,_,_⟩)
      · exact Or.inr l
      · exact Or.inl (f i j x a l.1)
theorem lower (a : wo A q) (d : tooLong (fun _ : D σ => True) A)
    (w : ∀ b, B b → ordered (U b)) (m : OrderedCovers.covers B (missed T g) U)
    (rc : RC (History ι (D σ))) (z : RC σ) (p : RC (D σ)) (u : g)
    (e : equivR E) (b : restricted B) : doable E T := by
  obtain ⟨K,k⟩ := hasSelector z
  obtain ⟨P,v,h⟩ := classify A q T g B U a d w m rc _
    (present T g K q A u (OutputBlocks.works T g K q A a.1 a.2.2) k a.2.1 (overBase A T d))
  exact transfer A T B E e p ⟨q,a⟩ b P v h

def basisGraph (V : β → Prop → Prop) :=
   ∀ p : Prop, p → ∃ b r, B b ∧ V b r ∧ r ∧ □ (r → p) ∧ ∀ s, V b s → r = s
def pack (V : β → Prop → Prop) (b : β) (Y : D σ) :=
  ∃ r : Prop, V b r ∧ r ∧ (∀ s, V b s → r = s) ∧ small T (g ∧ ¬r) Y
variable (V : β → Prop → Prop)
theorem packed (l : everyFalse T g) (b : β) : ordered (pack T g V b) := by
  em_cases h : ∃ r : Prop, V b r ∧ r ∧ ∀ s, V b s → r = s
  · obtain ⟨r,p,k,m⟩ := h
    apply suborder _ (l r k)
    rintro Y ⟨s,u,_,_,t⟩
    rw [← m s u] at t
    exact t
  · apply suborder _ (l True trivial)
    rintro Y ⟨s,u,d,f,_⟩
    exact False.elim (h ⟨s,u,d,f⟩)
theorem cover (l : basisGraph B V) : OrderedCovers.covers B (missed T g) (pack T g V) := by
  intro Y v
  obtain ⟨p,u,d⟩ := compress T g Y v
  obtain ⟨b,r,e,h,k,t,w⟩ := l p u
  have f : (r → p) → (∀ x, Y x → T x ∧ g ∧ ¬p) → ∀ x, Y x → T x ∧ g ∧ ¬r :=
    fun a m x j => ⟨(m x j).1,(m x j).2.1,fun z => (m x j).2.2 (a z)⟩
  exact ⟨b,e,r,h,k,w,modal_K _ _ (modal_K _ _ (nec% f) t) d⟩
theorem descent (n : ¬vicinity) (u : g) (rc : RC (Table (Seq σ))) (z : RC σ)
    (r : RC (History (D (Seq σ)) (D σ))) (p : RC (D σ))
    (f : everyFalse (tape (σ := σ)) g) (l : everyFalse T g)
    (d : basisGraph B V) (b : restricted B) (e : equivR E) : doable E T := by
  obtain ⟨A,⟨q,a⟩,h⟩ := largeOrder n rc g u f
  exact lower A q T g B (pack T g V) E a h (fun i _ => packed T g V l i)
    (cover T g B V d) r z p u e b
theorem failed (n : ¬vicinity) (u : g) (rc : RC (Table (Seq σ))) (z : RC σ)
    (r : RC (History (D (Seq σ)) (D σ))) (p : RC (D σ))
    (f : everyFalse (tape (σ := σ)) g) (l : everyFalse (fun _ : σ => True) g)
    (d : basisGraph B V) (e : equivR E) (k : ¬ TCFor E) : ¬ restricted B :=
  fun b => k (allDone E e (descent _ g B E V n u rc z r p f l d b e))

#classicism_check classify transfer lower packed cover descent failed
#classicism_types classify transfer lower packed cover descent failed
end Classicism.SliceLift
