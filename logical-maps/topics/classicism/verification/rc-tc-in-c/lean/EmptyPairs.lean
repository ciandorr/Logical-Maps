import QuotientBlocks
namespace Classicism.EmptyPairs
open FutureRec Blocks Switches LexOrder MaskTest Support OutputBlocks
open PersistentChain OrderedCovers CoverLift SliceLift Unavoidable EmptyFailure Reaching OpenCone
set_option linter.unusedSectionVars false
variable {σ : Type} [Ty σ]
variable (T : D σ) (g : Prop) (X Y Z : D σ)
def freeze (p : Prop) := ∀ i, T i →
  (X i → □ (p → X i)) ∧ (¬X i → □ (p → ¬X i))
def stable := ∃ p : Prop, p ∧ freeze T X p
def part := small T g X ∧ stable T X
def signed (i : σ) (q : Prop) := (X i ∧ q = X i) ∨ (¬X i ∧ q = (¬X i))
theorem signUnique (i : σ) (p q : Prop) (u : signed X i p) (v : signed X i q) :
    p = q := by
  rcases u with u|u <;> rcases v with v|v
  · exact u.2.trans v.2.symm
  · exact False.elim (v.1 u.1)
  · exact False.elim (u.1 v.1)
  · exact u.2.trans v.2.symm
theorem settled (w : boundedWO) (o : ordered T) : stable T X := by
  have k : ∀ i p, T i → signed X i p → p := by
    rintro i p _ (j|j)
    · exact (Iff.of_eq j.2).mpr j.1
    · exact (Iff.of_eq j.2).mpr j.1
  obtain ⟨p,u,v⟩ := boundGraph T w o (signed X)
    (fun i q r _ => signUnique X i q r) k
  exact ⟨p,u,fun i h => ⟨fun t => v i _ h (Or.inl ⟨t,rfl⟩),
    fun t => v i _ h (Or.inr ⟨t,rfl⟩)⟩⟩
def trace (i : σ) := T i ∧ g ∧ ◇ (Y i)
def readBack := subtr (trace T g Y) Z
def copyAt (c : Prop) : D σ := fun i => c ∧ X i
theorem traceSmall : small T g (trace T g Y) :=
  nec% (show ∀ i, trace T g Y i → T i ∧ g from fun _ k => ⟨k.1,k.2.1⟩)
theorem copyEmpty (h : small T g X) (c : Prop) (k : ¬c) : missed T g (copyAt X c) :=
  ⟨modal_K _ _ (nec% (show (∀ i, X i → T i ∧ g) → ∀ i, copyAt X c i → T i ∧ g
    from fun j i v => j i v.2)) h,fun _ => ⟨fun v => k v.1,fun l => False.elim l⟩⟩
theorem readTrace (p c : Prop) (h : small T g X) (f : freeze T X p)
    (d : ◇ c) (l : □ (c → p)) : coex X (trace T g (copyAt X c)) := by
  intro i
  constructor
  · intro x
    have v := box_elim h i x
    have m : ◇ (copyAt X c i) := dia_mono _ _ (modal_K _ _
      (nec% (show (c → X i) → c → copyAt X c i from fun j t => ⟨t,j t⟩))
      (GateWords.link _ _ _ l ((f i v.1).1 x))) d
    exact ⟨v.1,v.2,m⟩
  · rintro ⟨a,_,b⟩
    em_cases k : X i
    · exact k
    · have j : (c → ¬ X i) → ¬copyAt X c i := fun r w => r w.1 w.2
      exact False.elim (not_dia_of_box_not _ (modal_K _ _ (nec% j)
        (GateWords.link _ _ _ l ((f i a).2 k))) b)
theorem available (n : ¬vicinity) (h : part T g X) :
    ∃ Y, missed T g Y ∧ coex X (trace T g Y) := by
  obtain ⟨p,u,v⟩ := h.2
  obtain ⟨q,t,d⟩ := anywhere p n u
  exact ⟨_,copyEmpty T g X h.1 (p ∧ ¬◇q) (fun k => k.2 (dia_intro q t)),
    readTrace T g X p _ h.1 v d (nec% (show p ∧ ¬◇q → p from And.left))⟩
theorem fullCode (n : ¬vicinity) (h : part T g X) :
    ∃ Y Z, missed T g Y ∧ missed T g Z ∧ readBack T g Y Z = X := by
  obtain ⟨V,k,d⟩ := available T g X n h
  exact ⟨V,_,k,sameLayer T g _ _ (traceSmall T g V) h.1 d,invol _ X⟩

abbrev Label (σ : Type) := Prop → D σ
def mark (p : Prop) (x : σ) : Label σ := fun b z => b = p ∧ z = x
def join (L : Label σ) :=
  (∃ x, Y x ∧ L = mark True x) ∨ (∃ x, Z x ∧ L = mark False x)
def slot (W : D (Label σ)) (p : Prop) : D σ := fun x => W (mark p x)
theorem markEq (p q : Prop) (x y : σ) (m : mark p x = mark q y) :
    p = q ∧ x = y := by
  have k : mark p x p x := ⟨rfl,rfl⟩
  rw [m] at k
  exact k
theorem leftBit (x : σ) : slot (join Y Z) True x ↔ Y x := by
  constructor
  · rintro (⟨y,h,m⟩|⟨y,h,m⟩)
    · exact (markEq _ _ _ _ m).2.symm ▸ h
    · exact False.elim ((Iff.of_eq (markEq _ _ _ _ m).1).mp trivial)
  · exact fun h => Or.inl ⟨x,h,rfl⟩
theorem rightBit (x : σ) : slot (join Y Z) False x ↔ Z x := by
  constructor
  · rintro (⟨y,h,m⟩|⟨y,h,m⟩)
    · exact False.elim ((Iff.of_eq (markEq _ _ _ _ m).1).mpr trivial)
    · exact (markEq _ _ _ _ m).2.symm ▸ h
  · exact fun h => Or.inr ⟨x,h,rfl⟩
theorem leftSlot : slot (join Y Z) True = Y :=
  intensionality _ _ (nec% (show ∀ x, slot (join Y Z) True x ↔ Y x from leftBit Y Z))
theorem rightSlot : slot (join Y Z) False = Z :=
  intensionality _ _ (nec% (show ∀ x, slot (join Y Z) False x ↔ Z x from rightBit Y Z))
theorem emptyCode (v : missed T g Y) (w : missed T g Z) :
    missed (allAt (Label σ)) g (join Y Z) := by
  have f : (∀ x, Y x → T x ∧ g) → (∀ x, Z x → T x ∧ g) →
      ∀ L, join Y Z L → allAt (Label σ) L ∧ g := by
    rintro h k L (⟨x,t,_⟩|⟨x,t,_⟩)
    · exact ⟨trivial,(h x t).2⟩
    · exact ⟨trivial,(k x t).2⟩
  refine ⟨modal_K _ _ (modal_K _ _ (nec% f) v.1) w.1,?_⟩
  intro L
  constructor
  · rintro (⟨x,t,_⟩|⟨x,t,_⟩)
    · exact (v.2 x).mp t
    · exact (w.2 x).mp t
  · exact fun h => False.elim h
def decode (W : D (Label σ)) := readBack T g (slot W True) (slot W False)
theorem reaches (n : ¬vicinity) (h : part T g X) :
    ∃ W, missed (allAt (Label σ)) g W ∧ decode T g W = X := by
  obtain ⟨U,V,a,b,d⟩ := fullCode T g X n h
  refine ⟨_,emptyCode T g U V a b,?_⟩
  unfold decode
  rw [leftSlot,rightSlot]
  exact d
theorem transfer (E : D σ → D (D σ)) (e : equivR E)
    (h : ¬doable E (part T g)) (n : ¬vicinity) :
    ¬restricted (missed (allAt (Label σ)) g) := by
  let B := missed (allAt (Label σ)) g
  let P := fun W U => B W ∧ decode T g W = U
  have k : ∀ U, part T g U → see P U := by
    intro U d
    obtain ⟨W,a,b⟩ := reaches T g U n d
    exact ⟨W,⟨a,b⟩,fun _ t => b.symm.trans t.2⟩
  obtain ⟨v,a,l⟩ := hardField E _ e h B P (fun _ _ d => d.1) k
  exact fun j => l (j _ v a)

#classicism_check signUnique settled traceSmall copyEmpty readTrace available fullCode markEq leftBit rightBit leftSlot rightSlot emptyCode reaches transfer
#classicism_types signUnique settled traceSmall copyEmpty readTrace available fullCode markEq leftBit rightBit leftSlot rightSlot emptyCode reaches transfer
end Classicism.EmptyPairs
