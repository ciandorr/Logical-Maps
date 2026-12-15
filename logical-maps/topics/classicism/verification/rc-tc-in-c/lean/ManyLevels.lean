import OrbitLevels
namespace Classicism.ManyLevels
open MaskTest CurrentLevels ProductLevels GateWords Heights GuardSize
set_option linter.unusedSectionVars false
variable {σ ι : Type} [Ty σ] [Ty ι]
variable (W : Prop → σ → D σ) (J : D ι) (U : ι → D Prop)
def divides (X : Row σ) :=
  (∀ p, domR X p → ∃ i, J i ∧ U i p) ∧
  ∀ p, domR X p → ∀ i j, J i → J j → U i p → U j p → i = j
def wins (X : Row σ) :=
  ∃ i, J i ∧ part X (cut X (U i)) ∧ le (below W) (cut X (U i)) X
def rival (X : Row σ) (i : ι) (Y : Row σ) :=
  (∀ p, domR Y p ↔ domR (cut X (U i)) p) ∧
  (positive Y → le (below W) X Y) ∧
  ∃ u : Prop, u ∧ ∀ p : Prop, p → later p u → ∀ a b, Y p a → X p b → W p a b
theorem partCut (X : Row σ) (A : D Prop) (h : positive (cut X A)) :
    part X (cut X A) :=
  ⟨h,fun _ t _ => ⟨fun b => t.elim fun _ r => ⟨r.1,b⟩,fun k => k.2⟩⟩
theorem domCut (X : Row σ) (A : D Prop) (p : Prop) :
    domR (cut X A) p ↔ A p ∧ domR X p :=
  ⟨fun t => t.elim fun a r => ⟨r.1,a,r.2⟩,fun t => t.2.elim fun a h => ⟨a,t.1,h⟩⟩
theorem canPlay (d : inductionR (below W)) (X : Row σ) (v : ¬wins W J U X)
    (i : ι) (a : J i) : ∃ Y, rival W U X i Y := by
  em_cases h : positive (cut X (U i))
  · rcases total _ d X (cut X (U i)) with z|⟨Y,k,m⟩
    · exact False.elim (v ⟨i,a,partCut _ _ h,z⟩)
    obtain ⟨u,t,f⟩ := k.2.2
    refine ⟨Y,k.2.1,fun _ => m,u,t,?_⟩
    intro p b w x y g j
    have l := (domCut _ _ _).mp ((k.2.1 p).mp ⟨x,g⟩)
    exact f p b w x y g ⟨l.1,j⟩
  · obtain ⟨u,t,f⟩ := failure _ h
    exact ⟨cut X (U i),fun _ => Iff.rfl,fun k => False.elim (h k),u,t,
      fun p b w x _ g _ => False.elim (f p ⟨x,g⟩ b w)⟩
variable (K : D (Row σ) → D (Row σ))
def pick (X : Row σ) (i : ι) (Y : Row σ) :=
  rival W U X i Y ∧ K (rival W U X i) Y
def united (X : Row σ) (p : Prop) (a : σ) :=
  ∃ i Y, J i ∧ pick W U K X i Y ∧ Y p a
def demand (X : Row σ) (i : ι) (u : Prop) := ∃ Y, pick W U K X i Y ∧
    ∀ p : Prop, p → later p u → ∀ a b, Y p a → X p b → W p a b
theorem chosen (s : FutureRec.Selector K) (d : inductionR (below W))
    (X : Row σ) (v : ¬wins W J U X) (i : ι) (a : J i) :
    ∃ u : Prop, demand W U K X i u ∧ u := by
  obtain ⟨Y,c,k,_⟩ := s _ (canPlay W J U d X v i a)
  obtain ⟨u,t,f⟩ := c.2.2
  exact ⟨u,⟨Y,⟨c,k⟩,f⟩,t⟩
theorem unique (s : FutureRec.Selector K) (X : Row σ) (i : ι)
    (Y Z : Row σ) (a : pick W U K X i Y) (b : pick W U K X i Z) : Y = Z := by
  obtain ⟨_,_,_,l⟩ := s (rival W U X i) ⟨Y,a.1⟩
  exact (l Y a.2).trans (l Z b.2).symm

theorem onCell (s : FutureRec.Selector K) (X : Row σ) (q : divides J U X)
    (i : ι) (j : J i) (Y : Row σ) (m : pick W U K X i Y) :
    ∀ p a, Y p a ↔ cut (united W J U K X) (U i) p a := by
  intro p a
  constructor
  · intro h
    exact ⟨((domCut _ _ _).mp ((m.1.1 p).mp ⟨a,h⟩)).1,i,Y,j,m,h⟩
  · rintro ⟨b,k,Z,l,t,h⟩
    obtain ⟨e,g⟩ := (domCut _ _ _).mp ((t.1.1 p).mp ⟨a,h⟩)
    have ik := q.2 p g i k j l b e
    subst k
    rw [unique W U K s X i Y Z m t]
    exact h
theorem sameLevel (X Y : Row σ) (h : ∀ p a, X p a ↔ Y p a) (d : positive Y) :
    le (below W) X Y :=
  lower W X Y ⟨d,fun p _ => h p⟩
theorem combined (s : FutureRec.Selector K) (d : inductionR (below W)) (n : narrow J)
    (rc : FutureRec.RC Prop) (X : Row σ) (v : ¬wins W J U X)
    (q : divides J U X) (e : positive X) : below W (united W J U K X) X := by
  refine ⟨e,?_,?_⟩
  · intro p
    constructor
    · rintro ⟨z,i,Y,_,m,t⟩
      exact ((domCut _ _ _).mp ((m.1.1 _).mp ⟨z,t⟩)).2
    · intro h
      obtain ⟨i,j,b⟩ := q.1 p h
      obtain ⟨_,⟨Y,m,_⟩,_⟩ := chosen W J U K s d X v i j
      obtain ⟨z,t⟩ := (m.1.1 p).mpr ((domCut _ _ _).mpr ⟨b,h⟩)
      exact ⟨z,i,Y,j,m,t⟩
  · obtain ⟨u,b,l⟩ := GuardSize.choose J _ rc n (chosen W J U K s d X v)
    refine ⟨u,b,?_⟩
    rintro p a k x y ⟨i,Y,j,m,t⟩ h
    obtain ⟨r,⟨Z,c,f⟩,_,g⟩ := l i j
    have yz := unique W U K s X i Y Z m c
    exact f p a (link _ _ _ k g) x y (yz ▸ t) h
theorem win (d : inductionR (below W)) (n : narrow J)
    (rc : FutureRec.RC Prop) (rr : FutureRec.RC (Row σ)) :
    ∀ X, positive X → divides J U X → wins W J U X := by
  obtain ⟨S,s⟩ := FutureRec.hasSelector rr
  apply d (fun X => positive X → divides J U X → wins W J U X)
  intro X ih e q
  em_cases v : wins W J U X
  · exact v
  apply False.elim
  let Z := united W J U S X
  have f := combined W J U S s d n rc X v q e
  have k : divides J U Z :=
    ⟨fun p y => q.1 p ((f.2.1 p).mp y),fun p y => q.2 p ((f.2.1 p).mp y)⟩
  obtain ⟨i,j,r,m⟩ := ih Z f (down _ _ _ f) k
  obtain ⟨_,⟨Y,t,_⟩,_⟩ := chosen W J U S s d X v i j
  have h := onCell W J U S s X q i j Y t
  have a : positive Y := by
    intro u b
    obtain ⟨p,⟨y,w⟩,l,g⟩ := r.1 u b
    exact ⟨p,⟨y,(h p y).mpr w⟩,l,g⟩
  have b := CurrentLevels.trans (below W) _ _ _ (t.1.2.1 a)
    (CurrentLevels.trans (below W) _ _ _ (sameLevel W _ _ h r.1) m)
  exact asym _ d _ ⟨Z,f,b⟩

#classicism_check partCut domCut canPlay chosen unique onCell sameLevel combined win
#classicism_types partCut domCut canPlay chosen unique onCell sameLevel combined win
end Classicism.ManyLevels
