import PartialSteps
import OldGuard
namespace Classicism.MissingOpen
open Heights Switches OpenCone Visibility OrderReach Reaching FutureRec
open PartialSteps (field order uniform halt)
open TruthBasis (prior wo SetT RelT)
set_option linter.unusedSectionVars false
variable (g : Prop)
def lower (D : SetT) (x : Prop) := later x g ∧ ∀ y, D y → later x y
def inf (D : SetT) (x : Prop) := lower g D x ∧ ∀ y, lower g D y → later y x
def below (s p : Prop) := (O g p ∧ later p (◇ (s ∧ ¬p))) ∧ later p s ∧ ¬later s p
def step (K : SetT → SetT) (D : SetT) (p : Prop) :=
  ∃ s, inf g D s ∧ below g s p ∧ K (below g s) p
theorem transport (D E : SetT) (x : Prop) (h : ∀ p, D p ↔ E p)
    (l : lower g D x) : lower g E x := ⟨l.1,fun y a => l.2 y ((h y).mpr a)⟩
theorem unique (D : SetT) (x y : Prop) (j : inf g D x) (k : inf g D y) : x = y := by
  have a := k.2 x j.1
  have b := j.2 y k.1
  exact modalized_fregean _ _ (modal_K _ _ (modal_K _ _
    (nec% (show (x → y) → (y → x) → (x ↔ y) from Iff.intro)) a) b)
theorem det (K : SetT → SetT) (m : Selector K) : uniform (step g K) := by
  refine ⟨?_,?_,?_⟩
  · rintro D E h x ⟨s,l,k,j⟩
    exact ⟨s,⟨transport g D E s h l.1,
      fun y c => l.2 y (transport g E D y (fun z => (h z).symm) c)⟩,k,j⟩
  · rintro D x y ⟨s,l,k,j⟩ ⟨t,a,_,c⟩
    have p := unique g D s t l a
    subst t
    obtain ⟨_,_,_,d⟩ := m (below g s) ⟨x,k⟩
    exact (d x j).trans (d y c).symm
  · rintro D x ⟨s,l,k,_⟩ h
    exact k.2.2 (l.1.2 x h)
theorem each (K : SetT → SetT) (m : Selector K) :
    ∀ x, field (step g K) x → O g x := by
  intro x a
  obtain ⟨_,_,c,_⟩ := (PartialSteps.union _ (det g K m)).2 x a
  exact c.1.1
theorem opens (D : SetT) (k : ∀ x, D x → O g x) (s : Prop)
    (j : inf g D s) (u : s) : O g s := by
  refine ⟨u,j.1.1,j.2 _ ⟨nec% (show g ∧ ◇ s → g from And.left),?_⟩⟩
  intro y a
  have t := monotone s y (j.1.2 y a)
  have d := nec% (show g ∧ ◇ s → ◇ s from And.right)
  have e := nec% (show g ∧ ◇ s → g from And.left)
  exact implications _ _ _ (both e (implications _ _ _ d t)) (k y a).2.2
theorem refineAt (n : ¬vicinity) (s : Prop) (h : O g s) : ∃ x, below g s x := by
  obtain ⟨q,t,l⟩ := anywhere s n h.1
  let d := s ∧ ¬◇ q
  let x := (s ∧ ◇ q) ∧ ◇ d
  have a := nec% (show x → s from fun h => h.1.1)
  have b := nec% (show x → ◇ q from fun h => h.1.2)
  have c := nec% (show x → ◇ d from And.right)
  have f := nec% (show d → s ∧ ¬x from fun z => ⟨z.1,fun h => z.2 h.1.2⟩)
  refine ⟨x,⟨⟨⟨⟨h.1,dia_intro q t⟩,l⟩,implications _ _ _ a h.2.1,?_⟩,
    implications _ _ _ c (monotone _ _ f)⟩,a,?_⟩
  · have D := nec% (show g ∧ ◇ x → ◇ x from And.right)
    have e := nec% (show g ∧ ◇ x → g from And.left)
    have j := both e (implications _ _ _ D (monotone _ _ a))
    exact both (both (implications _ _ _ j h.2.2) (implications _ _ _ D (close _ _ b)))
      (implications _ _ _ D (close _ _ c))
  · intro k
    have z := implications _ _ _ k b
    exact not_dia_of_box_not _ (modal_K _ _ (nec% (show
      (s → ◇ q) → ¬(s ∧ ¬◇ q) from fun r v => v.2 (r v.1))) z) l
def segment (A : SetT) (W : RelT) :=
  wo A W ∧ (∀ x, A x → O g x) ∧
  (∀ y, A y → ∃ s, inf g (prior A W y) s ∧ below g s y)
theorem built (K : SetT → SetT) (m : Selector K) :
    segment g (field (step g K)) (order (step g K)) := by
  have d := PartialSteps.union _ (det g K m)
  refine ⟨d.1,each g K m,?_⟩
  intro y a
  obtain ⟨s,l,k,_⟩ := d.2 y a
  exact ⟨s,l,k⟩
theorem decreasing (A : SetT) (W : RelT) (h : segment g A W) (x y : Prop)
    (a : A x) (b : A y) (l : W x y) : later y x ∧ ¬later x y := by
  obtain ⟨s,i,k⟩ := h.2.2 y b
  have t := i.1.2 x ⟨a,l⟩
  exact ⟨implications _ _ _ k.2.1 t,fun f => k.2.2 (implications _ _ _ t f)⟩
theorem endPoint (K : SetT → SetT) (m : Selector K) (n : ¬vicinity)
    (s : Prop) (j : inf g (field (step g K)) s) : ¬s := by
  intro u
  obtain ⟨x,d,c,_⟩ := m _ (refineAt g n s (opens g _ (each g K m) s j u))
  exact halt _ (det g K m) x ⟨s,j,d,c⟩
theorem alternative (u : g) (n : ¬vicinity) (rc : RC Prop) :
    ∃ A W, segment g A W ∧ LexOrder.ordered A ∧
      (wide A ∨ (∃ p, p ∧ lower g A p) ∧ ¬∃ s, inf g A s) := by
  obtain ⟨K,m⟩ := hasSelector rc
  let A := field (step g K)
  refine ⟨A,order (step g K),built g K m,PartialSteps.ordered _ (det g K m),?_⟩
  em_cases a : ∃ p : Prop, p ∧ ∀ y, A y → later p y
  · obtain ⟨p,t,l⟩ := a
    have j := nec% (show g ∧ p → p from And.right)
    have h : lower g A (g ∧ p) :=
      ⟨nec% (show g ∧ p → g from And.left),fun y b => implications _ _ _ j (l y b)⟩
    right
    refine ⟨⟨_,⟨u,t⟩,h⟩,?_⟩
    rintro ⟨s,k⟩
    exact endPoint g K m n s k (now (And.intro u t) (k.2 _ h))
  · exact Or.inl ⟨fun x e => (each g K m x e).1,a⟩
theorem missing (u : g) (n : ¬vicinity) (rc : RC Prop) (w : boundedWO) :
    ∃ A W, segment g A W ∧ (∃ p, p ∧ lower g A p) ∧ ¬∃ s, inf g A s := by
  obtain ⟨A,W,h,d,t⟩ := alternative g u n rc
  exact ⟨A,W,h,t.elim (fun j => False.elim (w A d j)) id⟩
def layer (s y : Prop) := s ∧ ¬y
theorem disjoint (A : SetT) (W : RelT) (x y s t : Prop) (a : A x)
    (l : W x y) (j : inf g (prior A W y) t) :
    later (layer s x) (¬layer t y) := by
  have h := j.1.2 x ⟨a,l⟩
  exact modal_K _ _ (nec% (show (t → x) → layer s x → ¬layer t y from
    fun f v z => v.2 (f z.1))) h
theorem layerOK (s y : Prop) (a : below g s y) : ◇ (layer s y) ∧ ¬layer s y :=
  ⟨missed s y a.2.2,fun h => h.2 a.1.1.1⟩
theorem lost (s y : Prop) (d : later s g) (a : below g s y) :
    later (layer s y) (¬◇ y) := by
  have f : (s → g) → (g ∧ ◇ y → y) → layer s y → ¬◇ y :=
    fun k m z h => z.2 (m ⟨k z.1,h⟩)
  exact modal_K _ _ (modal_K _ _ (nec% f) d) a.1.1.2.2
theorem orderedLayers (A : SetT) (W : RelT) (x y s t : Prop) (a : A x)
    (l : W x y) (j : inf g (prior A W y) t) (b : below g s x) (d : later s g) :
    EventOrder.ahead (layer s x) (layer t y) := by
  have v := j.1.2 x ⟨a,l⟩
  exact EventOrder.stepAlong (layer s x) x _ (implications _ _ _
    (nec% (show layer t y → t from And.left)) v) ⟨b.1.2,lost g s x d b⟩
def covers (A : SetT) (W : RelT) (q : Prop) :=
  ∀ y, A y → ∀ s, inf g (prior A W y) s → later (layer s y) q
def sup (A : SetT) (W : RelT) (q : Prop) :=
  covers g A W q ∧ ∀ t, covers g A W t → later q t
theorem fromUpper (A : SetT) (W : RelT) (h : segment g A W)
    (q : Prop) (b : covers g A W q) : lower g A (g ∧ ¬q) := by
  have d := nec% (show g ∧ ¬q → g from And.left)
  refine ⟨d,?_⟩
  intro y a
  em_cases t : ∃ x, A x ∧ ¬later (g ∧ ¬q) x
  · obtain ⟨x,i,k,m⟩ := h.1.2.2.2 (fun x => ¬later (g ∧ ¬q) x) t
    obtain ⟨s,j,_⟩ := h.2.2 x i
    have l : lower g (prior A W x) (g ∧ ¬q) := by
      refine ⟨d,?_⟩
      intro z f
      em_cases v : later (g ∧ ¬q) z
      · exact v
      · rcases m z f.1 v with w|w
        · rw [w] at f
          exact False.elim (h.1.1 _ _ i i f.2 f.2)
        · exact False.elim (h.1.1 _ _ i f.1 w f.2)
    have c : (g ∧ ¬q → s) → (layer s x → q) → g ∧ ¬q → x := by
      intro f z e
      em_cases u : x
      · exact u
      · exact False.elim (e.2 (z ⟨f e,u⟩))
    exact False.elim (k (modal_K _ _ (modal_K _ _ (nec% c) (j.2 _ l)) (b x i s j)))
  · em_cases l : later (g ∧ ¬q) y
    · exact l
    · exact False.elim (t ⟨y,a,l⟩)
theorem toUpper (A : SetT) (W : RelT) (p : Prop) (u : lower g A p) :
    covers g A W (¬p) := by
  intro y a s _
  exact modal_K _ _ (nec% (show (p → y) → layer s y → ¬p from
    fun k j h => j.2 (k h))) (u.2 y a)
theorem missingLayers (A : SetT) (W : RelT) (h : segment g A W)
    (d : ¬∃ s, inf g A s) : ¬∃ q, sup g A W q := by
  rintro ⟨q,b,c⟩
  apply d
  refine ⟨g ∧ ¬q,fromUpper g A W h q b,?_⟩
  intro p u
  have n := c _ (toUpper g A W p u)
  exact both u.1 (modal_K _ _ (nec% (show (q → ¬p) → p → ¬q from
    fun k j l => k l j)) n)
#classicism_check transport unique det each opens refineAt built decreasing endPoint alternative missing disjoint layerOK lost orderedLayers fromUpper toUpper missingLayers
#classicism_types transport unique det each opens refineAt built decreasing endPoint alternative missing disjoint layerOK lost orderedLayers fromUpper toUpper missingLayers
end Classicism.MissingOpen
