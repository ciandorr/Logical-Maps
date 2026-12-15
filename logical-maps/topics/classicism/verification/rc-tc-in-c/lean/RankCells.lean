import Visibility
namespace Classicism.RankCells
open Heights FutureRec FinHist LexOrder Visibility OrderReach Reaching
set_option linter.unusedSectionVars false
abbrev Rel := Prop → Prop → Prop
variable (r : Rel)
def laws :=
  (∀ x y z, ◇ x → ◇ y → ◇ z → r x y → r y z → r x z) ∧
  (∀ x y z, ◇ x → ◇ y → ◇ z → r x y → ¬ r x z → r z y)
def growth := ∀ x, ◇ x → ∃ p : Prop, p ∧ r x p
def backwards := ∀ x y, ◇ x → later x (◇ y) → ¬r x y
def lit := ∀ x, ◇ x → ∃ p : Prop, p ∧ ∀ y, ◇ y → r p y → later y (◇ x)
def hom (x d : Prop) := ◇ d ∧ ∀ e, ◇ e → later e d → ¬r e x ∧ ¬r x e
def witness (e d : Prop) := later d e ∧ hom r e d
def rich := ∀ e, ◇ e → ∃ d, witness r e d
def common (x : Prop) := ∃ p : Prop, p ∧ ∀ d, hom r x d → later p (◇ d)
def splitRanks := ∀ x, ◇ x → ∃ p : Prop, p ∧
  ∀ y d, ◇ y → r p y → hom r x d → EventOrder.ahead d y
theorem up (o : laws r) (a : backwards r) (x y z : Prop) (d : ◇ x) (e : ◇ y)
    (f : ◇ z) (k : r x y) (m : later z y) : r x z := by
  em_cases h : r x z
  · exact h
  · exact False.elim (a z y f (implications _ _ _ m (nec% (dia_intro y)))
      (o.2 x y z d e f k h))
theorem gone (o : laws r) (a : backwards r) (x y d : Prop)
    (b : ◇ x) (f : ◇ y) (k : r x y) (m : hom r x d) : later d (¬◇ y) := by
  em_cases h : later d (¬◇ y)
  · exact h
  · have t : ¬¬◇ y → ◇ y := by
      intro v
      em_cases z : ◇ y
      · exact z
      · exact False.elim (v z)
    let c := d ∧ ¬¬◇ y
    have v := missed d (¬◇ y) h
    have n := m.2 c v (nec% (show c → d from And.left))
    have u := o.2 x y c b f v k n.2
    exact False.elim (a c y v (nec% (show c → ◇ y from fun z => t z.2)) u)
theorem levelSees (o : laws r) (a : backwards r) (g : growth r) (s : uniform)
    (x : Prop) (t : ◇ x) : common r x := by
  obtain ⟨y,i,h⟩ := g x t
  obtain ⟨p,b,u⟩ := s y i
  exact ⟨p,b,fun d m => u d m.1 (gone r o a x y d t (dia_intro y i) h m)⟩
theorem raise (o : laws r) (a : backwards r) (g : growth r) (l : lit r)
    (x : Prop) (t : ◇ x) (m : common r x) :
    ∃ p : Prop, p ∧ ∀ y d, ◇ y → r p y → hom r x d → EventOrder.ahead d y := by
  obtain ⟨u,c,k⟩ := m
  obtain ⟨w,v,j⟩ := l u (dia_intro u c)
  obtain ⟨z,h,i⟩ := g x t
  have f := dia_intro z h
  have b := dia_intro w v
  have D := dia_intro (w ∧ z) (And.intro v h)
  have q := up r o a x z _ t f D i (nec% (show w ∧ z → z from And.right))
  refine ⟨w ∧ z,⟨v,h⟩,?_⟩
  intro y d e n L
  have m' := a _ w D (nec% (show w ∧ z → ◇ w from fun p => dia_intro w p.1))
  have W := j y e (o.2 _ _ _ D e b n m')
  exact ⟨implications _ _ _ W (close _ _ (k d L)),
    gone r o a x y d t e (o.1 _ _ _ t D e q n) L⟩
theorem allSplit (o : laws r) (a : backwards r) (g : growth r) (l : lit r)
    (s : uniform) : splitRanks r :=
  fun x t => raise r o a g l x t (levelSees r o a g s x t)
def localCommon (c x : Prop) :=
  ∃ p : Prop, p ∧ ∀ d, later d c → hom r x d → later p (◇ d)
def sectionsAt (c : Prop) :=
  ∃ A, ordered A ∧ (∀ x, A x → ◇ x ∧ later x c) ∧
    ∀ e, ◇ e → later e c → ∃ x, A x ∧ ¬r e x ∧ ¬r x e
theorem sameAt (o : laws r) (x e d : Prop) (t : ◇ x) (v : ◇ e)
    (p : ¬r e x) (q : ¬r x e) (h : hom r e d) : hom r x d := by
  refine ⟨h.1,?_⟩
  intro z u l
  obtain ⟨a,b⟩ := h.2 z u l
  exact ⟨fun w => p (o.2 z x e u t v w a),fun w => b (o.2 x z e t u v w q)⟩
theorem collect (o : laws r) (m : rich r) (rc : RC Prop) (w : boundedWO)
    (c : Prop) (h : sectionsAt r c)
    (g : ∀ x, ◇ x → later x c → localCommon r c x) : visible c := by
  obtain ⟨A,b,j,i⟩ := h
  let B := fun x u => ∀ d, later d c → hom r x d → later u (◇ d)
  obtain ⟨v,a,k⟩ := EventOrder.pick A B rc w b
  refine ⟨v,a,?_⟩
  intro e t l
  obtain ⟨x,y,z,n⟩ := i e t l
  obtain ⟨p,_,s,f⟩ := k x y (g x (j _ y).1 (j _ y).2)
  obtain ⟨d,d1,d2⟩ := m e t
  have h' := sameAt r o x e d (j _ y).1 t z n d2
  have w' := s d (implications _ _ _ d1 l) h'
  exact implications _ _ _ (implications _ _ _ f w') (monotone _ _ d1)
theorem badClass (o : laws r) (m : rich r) (rc : RC Prop) (w : boundedWO)
    (c : Prop) (h : sectionsAt r c) (b : ¬visible c) :
    ∃ x, ◇ x ∧ later x c ∧ ¬localCommon r c x := by
  em_cases z : ∃ x, ◇ x ∧ later x c ∧ ¬localCommon r c x
  · exact z
  · apply False.elim
    apply b
    apply collect r o m rc w c h
    intro x t l
    em_cases s : localCommon r c x
    · exact s
    · exact False.elim (z ⟨x,t,l,s⟩)
theorem test (o : laws r) (m : rich r) (rc : RC Prop) (w : boundedWO)
    (h : ∀ u : Prop, u → sectionsAt r (¬◇ u)) (g : growth r)
    (s : splitRanks r) : uniform := by
  intro u i
  apply collect r o m rc w _ (h u i)
  intro x t _
  obtain ⟨p,e,b⟩ := s x t
  obtain ⟨q,j,l⟩ := g p (dia_intro p e)
  exact ⟨q,j,fun d _ a => (b q d (dia_intro q j) l a).1⟩
theorem highMiss (c x : Prop) (b : ¬localCommon r c x) (p : Prop) (a : p) :
    ∃ d, later d c ∧ hom r x d ∧ ◇ (p ∧ ¬◇ d) := by
  em_cases k : ∃ d, later d c ∧ hom r x d ∧ ◇ (p ∧ ¬◇ d)
  · exact k
  · apply False.elim
    apply b
    refine ⟨p,a,?_⟩
    intro d l h
    em_cases m : later p (◇ d)
    · exact m
    · exact False.elim (k ⟨d,l,h,missed _ _ m⟩)
#classicism_check up gone levelSees raise allSplit sameAt collect badClass test highMiss
#classicism_types up gone levelSees raise allSplit sameAt collect badClass test highMiss
end Classicism.RankCells
