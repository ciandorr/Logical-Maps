import ProfileCell
namespace Classicism.Thinning
open FutureRec Blocks MaskTest LexOrder OrderedCovers PersistentChain CurrentRec CoverLift
open ProfileCell QuotientBlocks
set_option linter.unusedSectionVars false
variable {σ ι : Type} [Ty σ] [Ty ι]
variable (E : σ → D σ) (T : D σ) (A : D ι) (q : ι → D ι)
    (P : D σ → D σ)
def inside (X : D σ) := ∀ x, X x → T x
def respects := ∀ X Y : D σ, (∀ x, X x ↔ Y x) → ∀ x, P X x → P Y x
def hits := ∀ X, inside T X → ¬doable E X → ∃ x, X x ∧ P X x
def remain (i : ι) (H : History ι σ) := remains E T True A q i H
def takeRow (i : ι) (H : History ι σ) (x : σ) :=
    remain E T A q i H x ∧ P (remain E T A q i H) x
theorem respectsRow (r : respects P) : Local q A (takeRow E T A q P) := by
  intro i _ H J a x f
  have d := sameRequest E T True A q i i H J (fun _ _ => Iff.rfl) a
  exact ⟨(d x).mp f.1,r _ _ d x f.2⟩
theorem exhaust (k : RC σ) (w : tooLong E T A q)
    (H : History ι σ) (d : ∀ i, A i → ∀ x, H i x → remain E T A q i H x) :
    ∃ i, A i ∧ ¬∃ x, H i x := by
  em_cases a : ∃ i, A i ∧ ¬∃ x, H i x
  · exact a
  · obtain ⟨K,s⟩ := hasSelector k
    have h : ∀ i, A i → ∃ x, H i x := by
      intro i u
      em_cases b : ∃ x, H i x
      · exact b
      · exact False.elim (a ⟨i,u,b⟩)
    apply False.elim
    apply w
    refine ⟨fun i x => H i x ∧ K (H i) x,?_,?_⟩
    · intro i b
      obtain ⟨x,m,n,l⟩ := s _ (h i b)
      exact ⟨x,⟨m,n⟩,(d i b x m).1,fun y p => l y p.2⟩
    · intro j i b u r y x f m z
      exact (d i u x m.1).2.2 ⟨j,y,b,r,f.1,z⟩
theorem coveredUnion (o : wo A q) (e : equivR E) (rc : RC (D σ))
    (H : History ι σ) (h : ∀ i, A i → doable E (H i))
    (i : ι) (p : doable E (remain E T A q i H)) : doable E T := by
  obtain ⟨Y,a,b⟩ := combine E A (fun x => ∃ j, A j ∧ H j x) H e rc
    ⟨q,o⟩ (fun _ u => u) h
  obtain ⟨Z,c,m⟩ := p
  refine ⟨fun x => Y x ∨ (Z x ∧ ¬FailedCell.meets E Y x),?_,?_⟩
  · rintro x y (f|⟨f,d⟩) (l|⟨l,v⟩) u
    · exact a x y f l u
    · exact False.elim (v ⟨x,f,u⟩)
    · exact False.elim (d ⟨y,l,e.2.1 _ _ u⟩)
    · exact c x y f l u
  · intro x t
    em_cases d : FailedCell.meets E Y x
    · obtain ⟨y,l,v⟩ := d
      exact ⟨y,Or.inl l,v⟩
    · have g : remain E T A q i H x := by
        refine ⟨t,trivial,?_⟩
        rintro ⟨j,y,u,_,f,v⟩
        obtain ⟨z,l,w⟩ := b y ⟨j,u,f⟩
        exact d ⟨z,l,e.2.2 _ _ _ w v⟩
      obtain ⟨y,f,v⟩ := m x g
      refine ⟨y,Or.inr ⟨f,?_⟩,v⟩
      rintro ⟨z,l,w⟩
      exact d ⟨z,l,e.2.2 _ _ _ w v⟩

theorem positive (o : wo A q) (e : equivR E) (rc : RC (D σ))
    (k : RC σ) (n : ¬doable E T) (w : tooLong E T A q)
    (r : respects P) (b : hits E T P) :
    ∃ X, inside T X ∧ ¬doable E (fun x => X x ∧ P X x) := by
  let H := series q A (takeRow E T A q P)
  have d := solve q A (takeRow E T A q P) o.1 o.2.2 (respectsRow E T A q P r)
  obtain ⟨i,a,m⟩ := exhaust E T A q k w H (fun j v x h => ((d j v x).mp h).1)
  em_cases h : ∃ X, inside T X ∧ ¬doable E (fun x => X x ∧ P X x)
  · exact h
  · have u : ∀ j, A j → doable E (H j) := by
      intro j f
      em_cases l : doable E (H j)
      · exact l
      · apply False.elim
        apply h
        refine ⟨remain E T A q j H,fun _ g => g.1,?_⟩
        rintro ⟨Z,t,p⟩
        exact l ⟨Z,t,fun x g => p x ((d j f x).mp g)⟩
    obtain ⟨x,f,t⟩ := b (remain E T A q i H) (fun _ g => g.1)
      (fun g => n (coveredUnion E T A q o e rc H u i g))
    exact False.elim (m ⟨x,(d i a x).mpr ⟨f,t⟩⟩)
variable (R : σ → D σ)
def minima (X : D σ) (x : σ) := ∀ y, X y → R x y
def hasLeast := ∀ X, inside T X → (∃ x, X x) → ∃ x, X x ∧ minima R X x
theorem minimumLevel (o : wo A q) (e : equivR E) (rc : RC (D σ))
    (k : RC σ) (n : ¬doable E T) (w : tooLong E T A q)
    (d : hasLeast T R) :
    ∃ X, inside T X ∧ ¬doable E X ∧ ∀ x y, X x → X y → R x y := by
  have r : respects (minima R) :=
    fun _ _ h _ f y g => f y ((h y).mpr g)
  have b : hits E T (minima R) := by
    intro X l u
    apply d X l
    em_cases v : ∃ x, X x
    · exact v
    · exact False.elim (u ⟨fun _ => False,fun _ _ h => False.elim h,
        fun x t => False.elim (v ⟨x,t⟩)⟩)
  obtain ⟨X,f,h⟩ := positive E T A q (minima R) o e rc k n w r b
  exact ⟨_,fun x l => f x l.1,h,fun _ y l t => l.2 y t.1⟩

#classicism_check respectsRow exhaust coveredUnion positive minimumLevel
#classicism_types respectsRow exhaust coveredUnion positive minimumLevel
end Classicism.Thinning
