import FinPower
namespace Classicism.FailedCell
open FinHist FinPower PersistentChain
set_option linter.unusedSectionVars false
variable {σ τ : Type} [Ty σ] [Ty τ]
variable (R : σ → σ → Prop)
def single (T : Pred σ) := ∀ x y, T x → T y → R x y → x = y
def meets (T : Pred σ) (x : σ) := ∃ y, T y ∧ R y x
def good (A : Pred σ) := ∃ T, single R T ∧ inside A T ∧ ∀ x, A x → meets R T x
def priority (T U : Pred σ) (x : σ) := T x ∨ (U x ∧ ¬meets R T x)
def rem (A T : Pred σ) (x : σ) := A x ∧ ¬meets R T x
theorem global (e : equivR R) (h : good R (fun _ => True)) : TCFor R := by
  obtain ⟨T,s,_,k⟩ := h
  refine ⟨T,?_⟩
  intro x
  obtain ⟨y,d,r⟩ := k x trivial
  exact ⟨y,e.2.1 y x r,d,fun z t => s y z d t.2 (e.2.2 y x z r t.1)⟩
theorem mergeSingle (e : equivR R) (T U : Pred σ) (t : single R T) (u : single R U) :
    single R (priority R T U) := by
  rintro x y (i|⟨i,k⟩) (j|⟨j,l⟩) r
  · exact t x y i j r
  · exact False.elim (l ⟨x,i,r⟩)
  · exact False.elim (k ⟨y,j,e.2.1 _ _ r⟩)
  · exact u x y i j r
theorem insideBoth (A T U : Pred σ) (t : inside A T) (u : inside A U) :
    inside A (priority R T U) := fun x k => k.elim (t x) (fun j => u x j.1)
theorem meetsBoth (e : equivR R) (T U : Pred σ) (x : σ)
    (h : meets R T x ∨ meets R U x) : meets R (priority R T U) x := by
  rcases h with ⟨y,v,w⟩|⟨y,v,w⟩
  · exact ⟨y,Or.inl v,w⟩
  · em_cases k : meets R T y
    · obtain ⟨z,p,q⟩ := k
      exact ⟨z,Or.inl p,e.2.2 _ _ _ q w⟩
    · exact ⟨y,Or.inr ⟨v,k⟩,w⟩

theorem outside (e : equivR R) (A T : Pred σ) (t : single R T) (i : inside A T)
    (k : ¬ good R A) : ¬ good R (rem R A T) := by
  rintro ⟨U,u,j,c⟩
  apply k
  refine ⟨priority R T U,mergeSingle R e T U t u,
    insideBoth R A T U i (fun y v => (j y v).1),?_⟩
  intro x ax
  apply meetsBoth R e
  em_cases h : meets R T x
  · exact Or.inl h
  · exact Or.inr (c x ⟨ax,h⟩)

def together (A : Pred σ) (F : τ → Pred σ) (H : Pred τ) :=
  ∃ T, single R T ∧ inside A T ∧ ∀ i, H i → ∀ x, F i x → meets R T x
def part (A : Pred σ) (F : τ → Pred σ) (H : Pred τ) :=
  equivR R → (∀ i, H i → inside A (F i) ∧ good R (F i)) → together R A F H
theorem emptyTogether (A : Pred σ) (F : τ → Pred σ) : part R A F nilH :=
  fun _ _ => ⟨nilH,fun _ _ h => False.elim h,fun _ h => False.elim h,fun _ h => False.elim h⟩
theorem nextTogether (A : Pred σ) (F : τ → Pred σ) (H : Pred τ) (i : τ)
    (h : part R A F H) : part R A F (addH H i) := by
  intro e b
  obtain ⟨T,t,d,p⟩ := h e (fun j z => b j (Or.inl z))
  obtain ⟨s,U,u,l,q⟩ := b i (Or.inr rfl)
  refine ⟨priority R T U,mergeSingle R e T U t u,
    insideBoth R A T U d (fun y v => s y (l y v)),?_⟩
  rintro j (z|z) x v
  · exact meetsBoth R e T U x (Or.inl (p j z x v))
  · rw [z] at v
    exact meetsBoth R e T U x (Or.inr (q x v))
theorem finiteTogether (A : Pred σ) (F : τ → Pred σ) {H : Pred τ} (t : small H) :
    part R A F H :=
  recH t (part R A F) ⟨nec% (emptyTogether R A F),nec% (nextTogether R A F)⟩

def used (A : Pred σ) (U : Pred σ) (x : σ) := single R U ∧ inside A U ∧ U x
theorem usedGood (A : Pred σ) (e : equivR R) (U : Pred σ) :
    inside A (used R A U) ∧ good R (used R A U) :=
  ⟨fun x k => k.2.1 x k.2.2,
   used R A U,fun x y i j => i.1 x y i.2.2 j.2.2,fun _ h => h,fun x k => ⟨x,k,e.1 x⟩⟩
theorem avoid (A : Pred σ) (e : equivR R) (H : Pred (Pred σ)) (h : small H) :
    ∃ T, single R T ∧ inside A T ∧ ∀ U, H U → single R U → inside A U →
      ∀ z, U z → meets R T z := by
  obtain ⟨T,k,l,q⟩ := finiteTogether R A (used R A) h e (fun i _ => usedGood R A e i)
  exact ⟨T,k,l,fun U u a b z c => q U u z ⟨a,b,c⟩⟩

def chart (A : Pred σ) (H : Pred (Pred σ)) (U : Pred (Pred σ)) (x : σ) :=
  A x ∧ ∀ Y, H Y → (Y x ↔ U Y)
def free (A : Pred σ) (H : Pred (Pred σ)) (x : σ) :=
  ∀ Y, H Y → single R Y → inside A Y → ¬meets R Y x
def region (A T : Pred σ) (H U V : Pred (Pred σ)) (x : σ) :=
  rem R A T x ∧ free R A H x ∧ (∀ Y, U Y → Y x) ∧ ∀ Y, V Y → ¬Y x

theorem chartCover (A : Pred σ) (H : Pred (Pred σ)) (h : small H) (x : σ) (a : A x) :
    ∃ U, power H U ∧ chart A H U x := by
  obtain ⟨U,p,k⟩ := allParts (fun Y => Y x) h
  exact ⟨U,p,a,fun Y t => ⟨fun v => (k Y).mpr ⟨t,v⟩,fun v => ((k Y).mp v).2⟩⟩
theorem badChart (A : Pred σ) (e : equivR R) (n : ¬good R A)
    (H : Pred (Pred σ)) (h : small H) :
    ∃ U, power H U ∧ ¬good R (chart A H U) := by
  em_cases k : ∃ U, power H U ∧ ¬good R (chart A H U)
  · exact k
  · have t : ∀ U, power H U → inside A (chart A H U) ∧ good R (chart A H U) := by
      intro U p
      refine ⟨fun _ w => w.1,?_⟩
      em_cases g : good R (chart A H U)
      · exact g
      · exact False.elim (k ⟨U,p,g⟩)
    obtain ⟨T,s,j,b⟩ := finiteTogether R A (chart A H) (powerFin h) e t
    apply False.elim
    apply n
    refine ⟨T,s,j,?_⟩
    intro x q
    obtain ⟨U,p,v⟩ := chartCover A H h x q
    exact b U p x v
theorem transportGood (A D : Pred σ) (e : ∀ x, A x ↔ D x) (h : good R D) : good R A := by
  obtain ⟨T,t,j,v⟩ := h
  exact ⟨T,t,fun x k => (e x).mpr (j x k),fun x u => v x ((e x).mp u)⟩

def colors (H U V : Pred (Pred σ)) :=
  power H U ∧ power H V ∧ shared H (fun Y => ¬U Y) V
theorem change (A T : Pred σ) (H U V : Pred (Pred σ)) (e : equivR R)
    (k : ∀ Y, H Y → single R Y → inside A Y → ∀ z, Y z → meets R T z)
    (s : colors H U V) :
    ∀ x, chart (rem R A T) H U x ↔ region R A T H U V x := by
  intro x
  constructor
  · rintro ⟨b,c⟩
    refine ⟨b,?_,fun Y v => (c Y (box_elim s.1.2 Y v)).mpr v,?_⟩
    · rintro Y hy y l ⟨z,w,r⟩
      obtain ⟨a,p,q⟩ := k Y hy y l z w
      exact b.2 ⟨a,p,e.2.2 _ _ _ q r⟩
    · intro Y v w
      have a := (s.2.2 Y).mp v
      exact a.2 ((c Y a.1).mp w)
  · rintro ⟨m,_,p,q⟩
    refine ⟨m,?_⟩
    intro Y a
    refine ⟨?_,p Y⟩
    intro v
    em_cases b : U Y
    · exact b
    · exact False.elim (q Y ((s.2.2 Y).mpr ⟨a,b⟩) v)

theorem extract (A : Pred σ) (H : Pred (Pred σ)) (t : small H) (e : equivR R)
    (n : ¬good R A) :
    ∃ T U V, colors H U V ∧ ¬good R (region R A T H U V) := by
  obtain ⟨T,a,b,c⟩ := avoid R A e H t
  obtain ⟨U,p,k⟩ := badChart R _ e (outside R e A T a b n) H t
  obtain ⟨V,q,z⟩ := allParts (fun Y => ¬U Y) t
  have s : colors H U V := ⟨p,q,z⟩
  exact ⟨T,U,V,s,fun h => k (transportGood R _ _ (change R A T H U V e c s) h)⟩

theorem decides (A T : Pred σ) (H U V : Pred (Pred σ)) (s : colors H U V)
    (Y : Pred σ) (k : H Y) :
    □ (∀ x, region R A T H U V x → Y x) ∨ □ (∀ x, region R A T H U V x → ¬Y x) := by
  em_cases u : U Y
  · exact Or.inl (modal_K _ _ (nec% (show U Y → ∀ x, region R A T H U V x → Y x
      from fun v _ h => h.2.2.1 Y v)) (immOf s.1.1 Y u))
  · exact Or.inr (modal_K _ _ (nec% (show V Y → ∀ x, region R A T H U V x → ¬Y x
      from fun v _ h => h.2.2.2 Y v)) (immOf s.2.1.1 Y ((s.2.2 Y).mpr ⟨k,u⟩)))

theorem uniform (e : equivR R) (n : ¬TCFor R) (H : Pred (Pred σ)) (t : small H) :
    ∃ D, ¬good R D ∧ (□ (∀ x, D x → free R (fun _ => True) H x)) ∧
       ∀ Y, H Y → □ (∀ x, D x → Y x) ∨ □ (∀ x, D x → ¬Y x) := by
  obtain ⟨T,U,V,k,u⟩ := extract R (fun _ => True) H t e (fun h => n (global R e h))
  exact ⟨_,u,nec% (show ∀ x, region R (fun _ => True) T H U V x →
    free R (fun _ => True) H x from fun _ x => x.2.1),decides R _ T H U V k⟩

#classicism_check global mergeSingle insideBoth meetsBoth outside emptyTogether nextTogether finiteTogether usedGood avoid chartCover badChart transportGood change extract decides uniform
#classicism_types global mergeSingle insideBoth meetsBoth outside emptyTogether nextTogether finiteTogether usedGood avoid chartCover badChart transportGood change extract decides uniform
end Classicism.FailedCell
