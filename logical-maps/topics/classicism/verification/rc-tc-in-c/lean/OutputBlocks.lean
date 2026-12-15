import CurrentRec
import Support
namespace Classicism.OutputBlocks
open FutureRec Blocks Switches MaskTest Support CurrentRec
set_option linter.unusedSectionVars false
variable {σ ι : Type} [Ty σ] [Ty ι]
variable (T : D σ) (g : Prop) (K : D σ → D σ) (q : ι → ι → Prop) (A : D ι)
def remainAt (i : ι) (H : History ι σ) (z : σ) :=
    T z ∧ g ∧ ¬ ∃ j, A j ∧ q j i ∧ H j z
def takeAll (i : ι) (H : History ι σ) (z : σ) :=
    remainAt T g q A i H z ∧
      ∃ X, small T g X ∧ coex X (remainAt T g q A i H) ∧ K X z
abbrev run := series q A (takeAll T g K q A)
def row (i : ι) := remainAt T g q A i (run T g K q A)
abbrev solved := ∀ i, A i → good (takeAll T g K q A) (run T g K q A) i
theorem locality : Local q A (takeAll T g K q A) := by
  intro i _ H J v x
  have l : coex (remainAt T g q A i H) (remainAt T g q A i J) := by
    intro z
    constructor
    · exact fun t => ⟨t.1,t.2.1,fun b => b.elim fun j d =>
        t.2.2 ⟨j,d.1,d.2.1,(v j d.1 d.2.1 z).mpr d.2.2⟩⟩
    · exact fun t => ⟨t.1,t.2.1,fun b => b.elim fun j d =>
        t.2.2 ⟨j,d.1,d.2.1,(v j d.1 d.2.1 z).mp d.2.2⟩⟩
  rintro ⟨m,X,u,h,p⟩
  exact ⟨(l x).mp m,X,u,fun z => (h z).trans (l z),p⟩
theorem works (o : OrderLaws q A) (w : internalWF q A) : solved T g K q A :=
  solve q A _ o w (locality T g K q A)
theorem within (i : ι) : small T g (row T g K q A i) :=
  nec% (show ∀ z, row T g K q A i z → T z ∧ g from fun _ t => ⟨t.1,t.2.1⟩)
theorem progress (h : solved T g K q A) (s : Selector K) (i : ι) (d : A i)
    (v : ∃ x, row T g K q A i x) : ∃ y, run T g K q A i y := by
  obtain ⟨y,r,k,_⟩ := s _ v
  exact ⟨y,(h i d y).mpr ⟨r,_,within T g K q A i,fun _ => Iff.rfl,k⟩⟩
theorem unique (h : solved T g K q A) (c : Chain q A) (i j : ι) (d : A i) (e : A j)
    (x : σ) (v : run T g K q A i x) (w : run T g K q A j x) : i = j := by
  em_cases b : i = j
  · exact b
  · rcases c i j d e b with a|a
    · exact False.elim (((h j e x).mp w).1.2.2 ⟨i,d,a,v⟩)
    · exact False.elim (((h i d x).mp v).1.2.2 ⟨j,e,a,w⟩)
def reverseRows (x : σ) (i : ι) := A i ∧ run T g K q A i x
def tooLong (T : D σ) (A : D ι) :=
  ∀ F : σ → ι → Prop, ¬∀ i, A i → ∃ x, T x ∧ F x i ∧ ∀ j, F x j → i = j
theorem full (u : g) (h : solved T g K q A) (s : Selector K) (c : Chain q A)
    (d : tooLong T A) : ∀ x, T x → ∃ i, A i ∧ run T g K q A i x := by
  intro x z
  em_cases k : ∃ i, A i ∧ run T g K q A i x
  · exact k
  · apply False.elim
    apply d (reverseRows T g K q A)
    intro i e
    have r : row T g K q A i x := ⟨z,u,fun b => b.elim fun j a => k ⟨j,a.1,a.2.2⟩⟩
    obtain ⟨y,v⟩ := progress T g K q A h s i e ⟨x,r⟩
    exact ⟨y,((h i e y).mp v).1.1,⟨e,v⟩,fun j l => unique T g K q A h c i j e l.1 y v l.2⟩

def subtr (B X : D σ) := fun x => ¬(B x ↔ X x)
variable (B X : D σ)
theorem invol : subtr B (subtr B X) = X := by
  have w : ∀ x, subtr B (subtr B X) x ↔ X x := by
    intro x
    constructor
    · intro k
      em_cases h : X x
      · exact h
      · apply False.elim
        apply k
        constructor
        · exact fun v l => h (l.mp v)
        · intro v
          em_cases d : B x
          · exact d
          · exact False.elim (v ⟨fun a => False.elim (d a),fun a => False.elim (h a)⟩)
    · intro h k
      em_cases d : B x
      · exact (k.mp d) ⟨fun _ => h,fun _ => d⟩
      · exact d (k.mpr (fun l => d (l.mpr h)))
  exact intensionality _ _ (nec% w)
theorem sameLayer (l : small T g B) (k : small T g X) (m : coex X B) :
    missed T g (subtr B X) := by
  have f : (∀ z, B z → T z ∧ g) → (∀ z, X z → T z ∧ g) →
      ∀ z, subtr B X z → T z ∧ g := by
    intro i j z d
    em_cases a : B z
    · exact i z a
    · em_cases b : X z
      · exact j z b
      · exact False.elim (d ⟨fun h => False.elim (a h),fun h => False.elim (b h)⟩)
  exact ⟨modal_K _ _ (modal_K _ _ (nec% f) l) k,fun z =>
    ⟨fun d => False.elim (d (m z).symm),fun e => False.elim e⟩⟩
def entries (i : ι) (Z : D σ) (x : σ) :=
  let Y := subtr (row T g K q A i) Z
  Y x ∧ K Y x
def displays {β : Type} [Ty β] (T : D σ) (A : D ι) (C : D β)
    (F : ι → β → D σ) :=
    (∀ x, T x → ∃ i z, A i ∧ C z ∧ F i z x) ∧
    ∀ i z x y, A i → C z → F i z x → F i z y → x = y
theorem present (u : g) (h : solved T g K q A) (s : Selector K) (c : Chain q A)
    (d : tooLong T A) :
    displays T A (missed T g) (entries T g K q A) := by
  constructor
  · intro x v
    obtain ⟨i,e,b⟩ := full T g K q A u h s c d x v
    obtain ⟨t,Y,f,w,k⟩ := (h i e x).mp b
    let M := row T g K q A i
    refine ⟨i,subtr M Y,e,sameLayer T g M Y (within T g K q A i) f w,?_⟩
    change subtr M (subtr M Y) x ∧ K (subtr M (subtr M Y)) x
    rw [invol M Y]
    exact ⟨(w x).mpr t,k⟩
  · intro i z x y _ _ a b
    obtain ⟨_,_,_,l⟩ := s (subtr (row T g K q A i) z) ⟨x,a.1⟩
    exact (l x a.2).trans (l y b.2).symm
theorem byClass (n : ¬vicinity) (u : g) (rc : RC σ) (r : D σ → D σ → Prop)
    (o : OrderLaws r (missed T g)) (w : internalWF r (missed T g)) (c : Chain r (missed T g)) :
    ∃ F, displays T (missed T g) (missed T g) F := by
  obtain ⟨S,s⟩ := hasSelector rc
  exact ⟨_,present T g S r (missed T g) u (works T g S r _ o w) s c
    (fun F => noLabels T g F n u)⟩

#classicism_check locality works within progress unique full invol sameLayer present byClass
#classicism_types locality works within progress unique full invol sameLayer present byClass
end Classicism.OutputBlocks
