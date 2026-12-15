import Plateau
import HeightBasis
namespace Classicism.SharedMasks
open FutureRec Blocks Switches LexOrder MaskTest Support OutputBlocks CurrentRec
open PersistentChain OrderedCovers CoverLift SliceLift Unavoidable EmptyFailure
open QuotientBlocks Latent OpenCone Heights Sweep Plateau GateWords
set_option linter.unusedSectionVars false
variable {σ ι : Type} [Ty σ] [Ty ι]
variable (A : D ι) (q : ι → D ι) (E : σ → D σ) (T : D σ) (g : Prop)
variable (G : σ → D Prop) (x y : σ) (p c : Prop)
def two (σ : Type) := ∃ a b : σ, a ≠ b
def mark (z : σ) := (g ∧ ¬p) ∨ (c ∧ x = z)
def uniformAt (M : D σ) (r : Prop) := later g (r ↔ ¬∀ z, M z)
def test (M : D σ) (z : σ) := ∃ r, G z r ∧ r ∧ uniformAt g M r ∧ later r (∀ y, M y → z = y)
theorem label (t : p) (f : ¬c) (l : later c g) : key σ g (mark g x p c) := by
  have k : (c → g) → ∀ z, mark g x p c z → allAt σ z ∧ g :=
    fun d _ v => ⟨trivial,v.elim And.left (fun a => d a.1)⟩
  exact ⟨modal_K _ _ (nec% k) l,fun _ =>
    ⟨fun a => a.elim (fun h => h.2 t) (fun h => f h.1),fun b => False.elim b⟩⟩
theorem value (d : later c (two σ)) : uniformAt g (mark g x p c) p := by
  have k : (c → two σ) → g → (p ↔ ¬∀ z, mark g x p c z) := by
    intro a u
    constructor
    · intro t b
      have m : ∀ z, c ∧ x = z := fun z =>
        (b z).elim (fun h => False.elim (h.2 t)) id
      obtain ⟨v,w,n⟩ := a (m x).1
      exact n ((m v).2.symm.trans (m w).2)
    · intro h
      em_cases t : p
      · exact t
      · exact False.elim (h (fun z => Or.inl ⟨u,t⟩))
  exact modal_K _ _ (nec% k) d
theorem pass (b : G x p) (t : p) (d : later c (two σ)) :
    test g G (mark g x p c) x :=
  ⟨p,b,t,value g x p c d,nec% (show p → ∀ z, mark g x p c z → x = z from
    fun v _ h => h.elim (fun w => False.elim (w.2 v)) And.right)⟩
theorem recover (l : later c g) (a : later c p) (d : later c (two σ))
    (k : test g G (mark g x p c) y) :
    later c (y = x) ∧ ∃ r, G y r ∧ r ∧ later g (p ↔ r) := by
  obtain ⟨r,b,u,v,h⟩ := k
  let M := mark g x p c
  have z : (p ↔ ¬∀ w, M w) ∧ (r ↔ ¬∀ w, M w) → (p ↔ r) :=
    fun j => j.1.trans j.2.symm
  have e := mpG (carry (nec% z)) (both (value g x p c d) v)
  have w := mpG (mpG (carry (nec% (show (p ↔ r) → p → r from Iff.mp)))
    (link _ _ _ l e)) a
  have m : c → (∀ z, M z → y = z) → y = x :=
    fun i h => h x (Or.inr ⟨i,rfl⟩)
  exact ⟨mpG (nec% m) (link _ _ _ w h),r,b,u,e⟩
def group (U : D σ) (z : σ) :=
  U z ∧ ∃ r, G z r ∧ r ∧ later g (p ↔ r)
def region := g ∧ p ∧ two σ
theorem sample (D' : D σ) (V : ι → D σ) (s : shares A g (test g G) D' V)
    (h : D' x) (b : G x p) (t : p) (i : ι) (a : A i) (f : ¬c)
    (l : later c (region (σ := σ) g p)) :
    ∃ y, group g G p (V i) y ∧ later c (y = x) := by
  have u := link _ _ _ l (nec% (show region (σ := σ) g p → g from And.left))
  have j := link _ _ _ l (nec% (show region (σ := σ) g p → p from fun e => e.2.1))
  have d := link _ _ _ l (nec% (show region (σ := σ) g p → two σ from fun e => e.2.2))
  obtain ⟨z,v,m⟩ := s x h _ (label g x p c t f u) (pass g G x p c b t d) i a
  have w := recover g G x z p c u j d m
  exact ⟨z,⟨v,w.2⟩,w.1⟩

variable (D' : D σ) (V : ι → D σ)
theorem offPoint (s : shares A g (test g G) D' V) (h : D' x) (b : G x p)
    (t : p) (i : ι) (a : A i) : HeightBasis.tailStep (fun z w : σ => z = w)
      (region (σ := σ) g p) x (group g G p (V i)) :=
  fun u => sample A g G x p u D' V s h b t i a
theorem basis (s : shares A g (test g G) D' V) (h : D' x) (b : G x p)
    (t : p) (i : ι) (a : A i) (d : two σ) (u : g) (n : ¬ V i x) :
    HeightBasis.baseBy (group g G p (V i)) (fun y => region (σ := σ) g p ∧ y ≠ x) := by
  have k := offPoint A g G x p D' V s h b t i a
  exact HeightBasis.byExclusion _ _ _ _ _ k
    (fun _ v => ⟨⟨u,t,d⟩,fun j => n (j ▸ v.1)⟩) (fun _ _ => trueThere _)
def escaped (i : ι) := ∀ z, V i z → ¬ E z x
theorem oneLevel (e : equivR E) (s : spread A q E T g (test g G) D' V)
    (i j : ι) (a : A i) (b : A j) (l : q i j) (d : ¬escaped E x V i) :
    escaped E x V j := by
  intro y v r
  apply d
  intro z m w
  exact s.2.2.2.1 i j a b l z y m v (e.2.2 z x y w (e.2.1 _ _ r))
theorem many (e : equivR E) (s : spread A q E T g (test g G) D' V)
    (a : ∃ i, A i) : ∃ i, A i ∧ ∀ j, A j → q i j → escaped E x V j := by
  em_cases k : ∃ i, A i ∧ ¬escaped E x V i
  · obtain ⟨i,b,d⟩ := k
    exact ⟨i,b,fun j c r => oneLevel A q E T g G x D' V e s i j b c r d⟩
  · obtain ⟨i,b⟩ := a
    refine ⟨i,b,?_⟩
    intro j c _
    em_cases v : escaped E x V j
    · exact v
    · exact False.elim (k ⟨j,c,v⟩)
theorem allTail (e : equivR E) (s : spread A q E T g (test g G) D' V)
    (a : ∃ i, A i) (d : two σ) (u : g) (h : D' x) :
    ∃ i, A i ∧ ∀ j, A j → q i j → escaped E x V j ∧
      ∀ r : Prop, G x r → r → HeightBasis.baseBy (group g G r (V j))
        (fun y => region (σ := σ) g r ∧ y ≠ x) := by
  obtain ⟨i,v,k⟩ := many A q E T g G x D' V e s a
  refine ⟨i,v,?_⟩
  intro j w l
  exact ⟨k j w l,fun r b t => basis A g G x r D' V s.2.2.2.2.2 h b t j w d u
    (fun z => k j w l x z (e.1 x))⟩
theorem forLayer (e : equivR E) (s : spread A q E T g (test g G) D' V)
    (i : ι) (a : A i) : ¬doable E (fun x => D' x ∧ escaped E x V i) := by
  obtain ⟨Y,z,h⟩ := (s.2.2.1 i a).2
  have f : doable E (fun x => ¬escaped E x V i) := by
    refine ⟨Y,z,?_⟩
    intro x m
    em_cases w : FailedCell.meets E Y x
    · exact w
    · apply False.elim
      apply m
      intro y t k
      obtain ⟨l,p,v⟩ := h y t
      exact w ⟨l,p,e.2.2 _ _ _ v k⟩
  apply fun b => PositiveType.avoid E D' e s.2.1 _ f (smaller E _ _ b ?_)
  intro x r
  em_cases w : escaped E x V i
  · exact ⟨r.1,w⟩
  · exact False.elim (r.2 w)

#classicism_check label value pass recover sample offPoint basis oneLevel many allTail forLayer
#classicism_types label value pass recover sample offPoint basis oneLevel many allTail forLayer
end Classicism.SharedMasks
