import SliceLift
namespace Classicism.Unavoidable
open FutureRec Blocks Switches MaskTest Support OutputBlocks CoverLift CurrentRec PersistentChain
open LexOrder RegularCut
set_option linter.unusedSectionVars false
variable {σ ι β : Type} [Ty σ] [Ty ι] [Ty β]
variable (E : σ → D σ) (T : D σ) (g : Prop) (K : D σ → D σ)
def natural := ∀ X Y, small T g X → small T g Y → coex X Y →
     ∀ x, X x → K X x → K Y x
def advances := ∀ X, small T g X → (∃ x, X x) → ∃ x, X x ∧ K X x
def hits (X : D σ) (x : σ) := X x ∧ K X x
variable (A : D ι) (r : ι → D ι)
theorem complete (u : g) (h : solved T g K r A) (s : advances T g K) (c : Chain r A)
    (d : tooLong T A) : OrderedCovers.covers A T (run T g K r A) := by
  intro x z
  em_cases k : ∃ i, A i ∧ run T g K r A i x
  · exact k
  · apply False.elim
    apply d (reverseRows T g K r A)
    intro i e
    have m : row T g K r A i x := ⟨z,u,fun b => b.elim fun j a => k ⟨j,a.1,a.2.2⟩⟩
    obtain ⟨y,f,l⟩ := s _ (within T g K r A i) ⟨x,m⟩
    have v := (h i e y).mpr ⟨f,_,within T g K r A i,fun _ => Iff.rfl,l⟩
    exact ⟨y,f.1,⟨e,v⟩,fun j j' => OutputBlocks.unique T g K r A h c i j e j'.1 y v j'.2⟩
theorem smaller (Y Z : D σ) (k : doable E Y) (l : ∀ x, Z x → Y x) : doable E Z :=
  k.elim fun V d => ⟨V,d.1,fun x h => d.2 x (l x h)⟩
theorem obstruction (e : equivR E) (u : g) (o : wo A r)
    (d : tooLong T A) (rc : RC (D σ)) (b : ¬doable E T)
    (m : natural T g K) (s : advances T g K) :
    ∃ X, small T g X ∧ (∃ x, X x) ∧ ¬doable E (hits K X) := by
  em_cases k : ∃ X, small T g X ∧ (∃ x, X x) ∧ ¬doable E (hits K X)
  · exact k
  · apply False.elim
    apply b
    have h := OutputBlocks.works T g K r A o.1 o.2.2
    have v := complete T g K A r u h s o.2.1 d
    apply CoverLift.combine E A T _ e rc ⟨r,o⟩ v
    intro i a
    have f := within T g K r A i
    have p : ∀ y, run T g K r A i y → hits K (row T g K r A i) y := by
      intro y l
      obtain ⟨t,V,w,n,z⟩ := (h i a y).mp l
      exact ⟨t,m V _ w f n y ((n y).mpr t) z⟩
    em_cases j : doable E (hits K (row T g K r A i))
    · exact smaller E _ _ j p
    · apply False.elim
      apply k
      refine ⟨_,f,?_,j⟩
      em_cases l : ∃ y, row T g K r A i y
      · exact l
      · exact False.elim (j ⟨fun _ => False,fun _ _ t => False.elim t,
          fun x z => False.elim (l ⟨x,z.1⟩)⟩)

variable (B : D β) (q : β → D β) (F : β → D σ → D σ)
def outputs (X : D σ) (i : β) (x : σ) :=
    X x ∧ ∃ Z, small T g Z ∧ coex Z X ∧ F i Z x
def eligible (X : D σ) (i : β) :=
    (∃ x, outputs T g F X i x) ∧ doable E (outputs T g F X i)
def available (X : D σ) := ∃ i, B i ∧ eligible E T g F X i
def earliest (X : D σ) (i : β) :=
    B i ∧ eligible E T g F X i ∧
    ∀ j, B j → eligible E T g F X j → i = j ∨ q i j
def scheme (X : D σ) (x : σ) :=
   ¬available E T g B F X ∨ ∃ i, earliest E T g B q F X i ∧ outputs T g F X i x
theorem transport (X Y : D σ) (k : coex X Y) (i : β) (x : σ)
    (v : outputs T g F X i x) : outputs T g F Y i x := by
  obtain ⟨d,Z,t,l,h⟩ := v
  exact ⟨(k x).mp d,Z,t,fun z => (l z).trans (k z),h⟩
theorem change (X Y : D σ) (k : coex X Y) (i : β) (v : eligible E T g F X i) :
    eligible E T g F Y i := by
  obtain ⟨⟨x,d⟩,f⟩ := v
  exact ⟨⟨x,transport T g F X Y k i x d⟩,smaller E _ _ f
    (transport T g F Y X (fun z => (k z).symm) i)⟩
theorem extensional : natural T g (scheme E T g B q F) := by
  rintro X Y _ _ k x _ (h|⟨i,⟨m,v,p⟩,l⟩)
  · exact Or.inl (fun f => f.elim fun j a =>
      h ⟨j,a.1,change E T g F Y X (fun z => (k z).symm) j a.2⟩)
  · exact Or.inr ⟨i,⟨m,change E T g F X Y k i v,fun j d b =>
      p j d (change E T g F Y X (fun z => (k z).symm) j b)⟩,transport T g F X Y k i x l⟩
theorem serial (w : wo B q) : advances T g (scheme E T g B q F) := by
  rintro X _ ⟨x,l⟩
  em_cases h : available E T g B F X
  · obtain ⟨i,b,m,d⟩ := minOfWF _ _ w.2.1 w.2.2 _ h
    obtain ⟨y,v⟩ := m.1
    exact ⟨y,v.1,Or.inr ⟨i,⟨b,m,d⟩,v⟩⟩
  · exact ⟨x,l,Or.inl h⟩
theorem bounded (w : wo B q) (X : D σ) (h : available E T g B F X) :
    doable E (hits (scheme E T g B q F) X) := by
  obtain ⟨i,b,m,d⟩ := minOfWF _ _ w.2.1 w.2.2 _ h
  apply smaller E _ _ m.2
  rintro x ⟨_,z|⟨j,l,t⟩⟩
  · exact False.elim (z h)
  · rcases d j l.1 l.2.1 with a|a
    · exact a.symm ▸ t
    · rcases l.2.2 i b m with p|p
      · exact p ▸ t
      · exact False.elim (asymOfLaw _ _ w.1 _ _ b l.1 a p)
theorem simultaneous (e : equivR E) (u : g) (o : wo A r)
    (d : tooLong T A) (rc : RC (D σ)) (b : ¬doable E T) (w : wo B q) :
    ∃ X, small T g X ∧ (∃ x, X x) ∧ ¬available E T g B F X := by
  obtain ⟨X,f,l,h⟩ := obstruction E T g _ A r e u o d rc b
    (extensional E T g B q F) (serial E T g B q F w)
  exact ⟨X,f,l,fun k => h (bounded E T g B q F w X k)⟩

theorem fromOrder (e : equivR E) (V : D σ) (a : ordered V) : doable E V := by
  obtain ⟨p,o,c,w⟩ := a
  refine ⟨transPick V p E,?_,?_⟩
  · rintro x y ⟨m,h⟩ ⟨l,k⟩ d
    rcases h y l d with j|j
    · exact j
    rcases k x m (e.2.1 _ _ d) with i|i
    · exact i.symm
    · exact False.elim (asymOfLaw p V o x y m l j i)
  · intro x m
    obtain ⟨y,f,l,h⟩ := minOfWF p V c w (E x) ⟨x,m,e.1 x⟩
    exact ⟨y,⟨f,fun z t k => h z t (e.2.2 x y z l k)⟩,e.2.1 _ _ l⟩
theorem allBad (e : equivR E) (u : g) (o : wo A r)
    (d : tooLong T A) (rc : RC (D σ)) (b : ¬doable E T) (w : wo B q)
    (t : ∀ i, B i → Selector (F i)) :
    ∃ X, small T g X ∧ (∃ x, X x) ∧
      ∀ i, B i → ¬doable E (outputs T g F X i) := by
  obtain ⟨X,f,l,h⟩ := simultaneous E T g A r B q F e u o d rc b w
  refine ⟨X,f,l,?_⟩
  intro i z k
  obtain ⟨x,v,j,_⟩ := t i z X l
  exact h ⟨i,z,⟨x,v,X,f,fun _ => Iff.rfl,j⟩,k⟩

#classicism_check complete smaller obstruction transport change extensional serial bounded simultaneous fromOrder allBad
#classicism_types complete smaller obstruction transport change extensional serial bounded simultaneous fromOrder allBad
end Classicism.Unavoidable
