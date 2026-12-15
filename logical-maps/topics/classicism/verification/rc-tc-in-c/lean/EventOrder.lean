import CofinalPart
namespace Classicism.EventOrder
open FutureRec Blocks Switches LexOrder MaskTest Support OutputBlocks
open Reaching OpenCone Heights Forest Bisim Latent ExtendGuard
set_option linter.unusedSectionVars false
variable {ι : Type} [Ty ι]
abbrev Trace (ι : Type) := ι → D Prop
def ahead (x y : Prop) := later y (◇ x) ∧ later x (¬◇ y)
def event (g x : Prop) := later x g ∧ ◇ x ∧ ∃ u : Prop, u ∧ later x (¬◇ u)
variable (g x y z : Prop)
theorem stepAlong (h : later z y) (k : ahead x y) : ahead x z := by
  have t : (◇ z → ◇ y) → ¬◇ y → ¬◇ z := fun a b c => b (a c)
  have l : □ (◇ z → ◇ y) := modal_K _ _
    (nec% (show □ (z → y) → ◇ z → ◇ y from dia_mono z y)) (bare h)
  exact ⟨GateWords.link _ _ _ h k.1,mpG (mpG (carry (nec% t)) (carry l)) k.2⟩
theorem forward (i : event g x) : ∃ y : Prop, y ∧ ahead x y := by
  obtain ⟨_,e,p,t,v⟩ := i
  have k : later x (¬◇(◇ x ∧ p)) := by
    have t : (◇ (◇ x ∧ p) → ◇ p) → ¬◇ p → ¬◇ (◇ x ∧ p) :=
      fun a b c => b (a c)
    exact mpG (mpG (carry (nec% t))
      (carry (nec% (show ◇ (◇ x ∧ p) → ◇ p from dia_mono _ _
         (nec% (show ◇ x ∧ p → p from And.right)))))) v
  exact ⟨_,And.intro e t,nec% (show ◇ x ∧ p → ◇ x from And.left),k⟩
theorem disjoint (h : ahead x y) : later x (¬y) :=
  mpG (carry (nec% (show ¬◇ y → ¬y from fun t a => t (dia_intro y a)))) h.2
theorem eventFalse (i : event g x) : ¬ x := by
  obtain ⟨_,_,u,t,k⟩ := i
  exact fun m => now m k (dia_intro u t)
theorem gap (h : ahead x y) (i : ◇ x) : x ≠ y := by
  rintro rfl
  exact not_dia_of_box_not x (modal_K _ _ (nec% (show (x → ¬x) → ¬x
    from fun v a => v a a)) (disjoint x x h)) i
theorem atAny (n : ¬vicinity) (u : x) (s : later x g) : ∃ d, event g d ∧ later d x := by
  obtain ⟨r,l,m⟩ := anywhere x n u
  have j : later (x ∧ ¬◇r) x := nec% (show x ∧ ¬◇r → x from And.left)
  exact ⟨_,⟨GateWords.link _ _ _ j s,m,r,l,nec% (show x ∧ ¬◇r → ¬◇r from And.right)⟩,j⟩
theorem pick (A : D ι) (B : ι → D Prop) (k : RC Prop) (w : boundedWO) (o : ordered A) :
    ∃ b : Prop, b ∧ ∀ i, A i → (∃ u : Prop, u ∧ B i u) →
      ∃ u : Prop, u ∧ B i u ∧ later b u := by
  obtain ⟨K,m⟩ := hasSelector k
  let X := fun i u => u ∧ B i u
  let F := fun i u => X i u ∧ K (X i) u
  have d : ∀ i u t, A i → F i u → F i t → u = t := by
    intro i u t _ a b
    obtain ⟨_,_,_,n⟩ := m _ ⟨u,a.1⟩
    exact (n _ a.2).trans (n _ b.2).symm
  obtain ⟨b,h,l⟩ := boundGraph A w o F d (fun _ _ _ a => a.1.1)
  refine ⟨b,h,?_⟩
  intro i v t
  obtain ⟨u,a,e,_⟩ := m (X i) t
  exact ⟨u,a.1,a.2,l i _ v ⟨a,e⟩⟩

variable (A : D ι) (r : ι → D ι)
def uniqueVal (H : Trace ι) (i : ι) (x : Prop) := H i x ∧ ∀ y, H i y → y = x
def extendsAt (H : Trace ι) (i : ι) (v : Prop) :=
    ∀ x, uniqueVal H i x → event g x → ahead x v
def req (j : ι) (H : Trace ι) (v : Prop) :=
    event g v ∧ ∀ i, A i → r i j → extendsAt g H i v
theorem consistent (H : Trace ι) (i : ι) : ∃ v : Prop, v ∧ extendsAt g H i v := by
  em_cases t : ∃ x, uniqueVal H i x ∧ event g x
  · obtain ⟨a,u,e⟩ := t
    obtain ⟨b,v,h⟩ := forward g a e
    refine ⟨b,v,?_⟩
    intro y s _
    rw [u.2 y s.1]
    exact h
  · exact ⟨True,trivial,fun x m d => False.elim (t ⟨x,m,d⟩)⟩
theorem total (n : ¬vicinity) (k : RC Prop) (w : boundedWO) (o : ordered A) (u : g) :
    Serial A (req g A r) := by
  intro j _ H
  obtain ⟨b,t,l⟩ := pick A (extendsAt g H) k w o
  obtain ⟨d,h,m⟩ := atAny g (g ∧ b) n ⟨u,t⟩ (nec% (show g ∧ b → g from And.left))
  have f := GateWords.link _ _ _ m (nec% (show g ∧ b → b from And.right))
  refine ⟨d,h,?_⟩
  intro i a _ x v e
  obtain ⟨s,_,c,p⟩ := l i a (consistent g H i)
  exact stepAlong x s d (GateWords.link _ _ _ f p) (c x v e)
theorem agrees : Local r A (req g A r) := by
  intro j _ H J f v t
  refine ⟨t.1,?_⟩
  intro i a l b h e
  have d := f i a l
  exact t.2 i a l b ⟨(d b).mpr h.1,fun z p => h.2 z ((d z).mp p)⟩ e
theorem dc (w : boundedWO) (o : wo A r) (k : RC Prop) : DC r A Prop := by
  obtain ⟨p,t,l⟩ := realize A r w o k
  intro U d s
  have m : Local (dep r p) A U :=
    fun x a H J b => d x a H J (fun y i v => b y i ⟨t,v⟩)
  exact fromAccessible (dep r p) A l k ⟨True,rfl⟩ U m s
def arrangement (H : Trace ι) :=
   (∀ i, A i → Row (H i)) ∧
   (∀ i x, A i → H i x → event g x) ∧
   (∀ i j x y, A i → A j → r i j → H i x → H j y → ahead x y)
theorem singleton (H : Trace ι) (i : ι) (h : Row (H i)) (x : Prop) (m : H i x) :
    uniqueVal H i x := by
  obtain ⟨y,_,t⟩ := h
  exact ⟨m,fun z l => (t z l).trans (t x m).symm⟩
theorem arrange (n : ¬vicinity) (k : RC Prop) (w : boundedWO) (o : wo A r)
    (u : g) : ∃ H, arrangement g A r H := by
  obtain ⟨H,h⟩ := dc A r w o k _ (agrees g A r) (total g A r n k w ⟨r,o⟩ u)
  refine ⟨H,fun i a => (h i a).1,fun i x a b => ((h i a).2 x b).1,?_⟩
  intro i j x y a b l m d
  exact ((h j b).2 y d).2 i a l x (singleton H i (h i a).1 x m) ((h i a).2 x m).1
theorem consolidate (H : Trace ι) (l : arrangement g A r H)
    (k : RC Prop) (w : boundedWO) (o : ordered A) :
    ∃ b : Prop, b ∧ ∀ i x, A i → H i x → ahead x b := by
  obtain ⟨b,t,h⟩ := pick A (extendsAt g H) k w o
  refine ⟨b,t,?_⟩
  intro i x a m
  obtain ⟨s,_,v,d⟩ := h i a (consistent g H i)
  exact stepAlong x s b d (v x (singleton H i (l.1 i a) x m) (l.2.1 i x a m))
theorem fixed (n : ¬vicinity) (k : RC Prop) (w : boundedWO) (o : wo A r) (u : g) :
    ∃ b : Prop, b ∧ ∃ H, arrangement (g ∧ ¬◇ b) A r H ∧ ∀ i x, A i → H i x → ahead x b := by
  obtain ⟨H,l⟩ := arrange g A r n k w o u
  obtain ⟨b,t,h⟩ := consolidate g A r H l k w ⟨r,o⟩
  refine ⟨b,t,H,⟨l.1,?_,l.2.2⟩,h⟩
  intro i x a m
  have j := l.2.1 i x a m
  exact ⟨both j.1 (h i x a m).2,j.2⟩

variable (b : Prop) (H : Trace ι)
def visible (x : Prop) := later x g ∧ ahead x b
def chainHere := (∀ i, A i → Row (H i)) ∧ (∀ i x, A i → H i x → visible g b x) ∧
   (∀ i j x y, A i → A j → r i j → H i x → H j y → ahead x y)
theorem contains (n : ¬vicinity) (k : RC Prop) (w : boundedWO) (o : wo A r) (u : g) :
    ∃ p : Prop, CofinalPart.guards g p ∧ ∃ F, chainHere g A r p F := by
  obtain ⟨F,l⟩ := arrange g A r n k w o u
  obtain ⟨v,t,h⟩ := consolidate g A r F l k w ⟨r,o⟩
  exact ⟨_,⟨And.intro u t,nec% (show g ∧ v → g from And.left)⟩, F,
    l.1,fun i x a d => ⟨(l.2.1 i x a d).1,stepAlong _ _ _ (nec% (show g ∧ v → v
      from And.right)) (h i x a d)⟩,l.2.2⟩
theorem seeAt (h : visible g b x) : later b (◇ x) := h.2.1
theorem sameTest (h : visible g b x) : □ (visible g b x) :=
  modal_K _ _ (modal_K _ _ (modal_K _ _
    (nec% (show later x g → later b (◇ x) → later x (¬◇ b) → visible g b x
      from fun i j m => ⟨i,j,m⟩)) (bare h.1)) (bare h.2.1)) (bare h.2.2)
theorem holdsOrder (h : ahead x y) : □ (ahead x y) :=
  modal_K _ _ (modal_K _ _ (nec% (show later y (◇ x) → later x (¬◇ y) → ahead x y
    from fun i j => ⟨i,j⟩)) (bare h.1)) (bare h.2)
theorem apartAt (h : visible g b x) (u : ahead x y) : later b (x ≠ y) :=
  mpG (mpG (carry (nec% (gap x y))) (carry (holdsOrder x y u))) (seeAt g x b h)
theorem into (h : chainHere g A r b H) (o : wo A r) (i j : ι) (m : A i) (l : A j)
    (s : H i x) (t : H j y) (a : i ≠ j) : later b (x ≠ y) := by
  rcases o.2.1 i j m l a with k|k
  · exact apartAt g x y b (h.2.1 _ _ m s) (h.2.2 _ _ _ _ m l k s t)
  · exact mpG (carry (nec% (show y ≠ x → x ≠ y from fun f e => f e.symm)))
      (apartAt g y x b (h.2.1 _ _ l t) (h.2.2 _ _ _ _ l m k t s))
theorem distinctAt (h : chainHere g A r b H) (o : wo A r) (u : b) (i j : ι)
    (m : A i) (l : A j) (s : H i x) (t : H j x) : i = j := by
  em_cases e : i = j
  · exact e
  · exact False.elim (now u (into g x x A r b H h o i j m l s t e) rfl)
theorem oneOrder (h : chainHere g A r b H) (o : wo A r) (u : b) (i j : ι)
    (m : A i) (l : A j) (s : H i x) (t : H j y) : r i j ↔ ahead x y := by
  refine ⟨fun a => h.2.2 i j x y m l a s t,?_⟩
  intro a
  have v := now u (seeAt g x b (h.2.1 i x m s))
  have d : i ≠ j := by
    rintro rfl
    exact gap x y a v ((singleton H i (h.1 i m) x s).2 y t).symm
  rcases o.2.1 i j m l d with k|k
  · exact k
  · have f := h.2.2 j i y x l m k t s
    have p := mpG (mpG (carry (nec% (show ◇ y → ¬◇ y → False from fun j k => k j))) f.1) a.2
    exact False.elim (not_dia_of_box_not _ (modal_K _ _
      (nec% (show (x → False) → ¬x from fun k => k)) p) v)

#classicism_check stepAlong forward disjoint eventFalse gap atAny pick consistent total agrees dc singleton arrange consolidate fixed contains seeAt sameTest holdsOrder apartAt into distinctAt oneOrder
#classicism_types stepAlong forward disjoint eventFalse gap atAny pick consistent total agrees dc singleton arrange consolidate fixed contains seeAt sameTest holdsOrder apartAt into distinctAt oneOrder
end Classicism.EventOrder
