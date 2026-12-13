import FragmentOrders
namespace Classicism.OrbitLevels
open FutureRec MaskTest CurrentLevels ProductLevels GateWords Heights GuardSize
set_option linter.unusedSectionVars false
variable {σ α : Type} [Ty σ] [Ty α]
def boundedStep (α : Type) :=
  ∀ (P : D α) (r : α → D α), (∃ x, P x) → (∀ x, P x → ∃ y, P y ∧ r y x) →
  ∃ A, narrow A ∧ (∃ x, A x) ∧ ∀ x, A x → ∃ y, A y ∧ r y x
variable (W : Prop → σ → D σ)
def gap (A : D (ProductLevels.Row σ)) (X : ProductLevels.Row σ) (u : Prop) :=
  ∃ Y, A Y ∧ ProductLevels.below W Y X ∧
    ∀ p, p → later p u → ∀ a b, Y p a → X p b → W p a b
theorem joint (w : ∀ p, inductionR (W p)) (rc : RC Prop)
    (d : boundedStep (ProductLevels.Row σ)) :
    inductionR (ProductLevels.below W) := by
  intro P step a
  em_cases t : P a
  · exact t
  apply False.elim
  have h : ∀ X, ¬P X → ∃ Y, ¬P Y ∧ ProductLevels.below W Y X := by
    intro X k
    em_cases s : ∃ Y, ¬P Y ∧ ProductLevels.below W Y X
    · exact s
    · apply False.elim
      apply k
      apply step
      intro Y j
      em_cases l : P Y
      · exact l
      · exact False.elim (s ⟨Y,l,j⟩)
  obtain ⟨A,n,⟨X,z⟩,l⟩ := d _ _ ⟨a,t⟩ h
  have e : ∀ Y, A Y → ∃ u : Prop, gap W A Y u ∧ u := by
    intro Y y
    obtain ⟨Z,r,f⟩ := l Y y
    obtain ⟨u,m,g⟩ := f.2.2
    exact ⟨u,⟨Z,r,f,g⟩,m⟩
  obtain ⟨u,i,g⟩ := GuardSize.choose A (gap W A) rc n e
  obtain ⟨_,_,b⟩ := l X z
  obtain ⟨p,⟨x,k⟩,q,m⟩ := b.1 u i
  have j : ∀ y, ¬∃ Y, A Y ∧ Y p y := by
    apply w p (fun y => ¬∃ Y, A Y ∧ Y p y)
    rintro y ih ⟨Y,f,r⟩
    obtain ⟨v,⟨Z,c,s,o⟩,_,d'⟩ := g Y f
    obtain ⟨a',j⟩ := (s.2.1 p).mpr ⟨y,r⟩
    exact ih a' (o p q (link _ _ _ m d') _ _ j r) ⟨Z,c,j⟩
  exact j x ⟨X,z,k⟩

open CoverLift FailedCell PersistentChain LexOrder LevelTests FragmentOrders
def screen (B : D Prop) (D0 : D (D Prop)) :=
  ∀ A C, (∀ p, B p → (A p ↔ C p)) → D0 A → D0 C
def listTests (B : D Prop) (L : D α) (F : α → D (D Prop)) :=
  ∀ D0, screen B D0 → ∃ i, L i ∧ ∀ A, D0 A ↔ F i A
variable (B : D Prop) (E : FragmentOrders.Rel σ) (T : D σ)
theorem reads (x : σ) : screen B (test B W x) := by
  intro A C h k
  let Y := base (sect B A) x
  let Z := base (sect B C) x
  have e : ∀ p y, Y p y ↔ Z p y := fun p y =>
    ⟨fun v => ⟨⟨v.1.1,(h p v.1.1).mp v.1.2⟩,v.2⟩,
      fun v => ⟨⟨v.1.1,(h p v.1.1).mpr v.1.2⟩,v.2⟩⟩
  apply CurrentLevels.trans (ProductLevels.below W) Z Y _ _ k
  apply build
  intro X a
  have d : ∀ p, domR Y p ↔ domR Z p := fun p =>
    ⟨fun v => v.elim fun y m => ⟨y,(e p y).mp m⟩,
     fun v => v.elim fun y m => ⟨y,(e p y).mpr m⟩⟩
  have i : positive Y := by
    intro u j
    obtain ⟨p,c,v,w⟩ := a.1 u j
    exact ⟨p,(d p).mpr c,v,w⟩
  obtain ⟨u,j,c⟩ := a.2.2
  exact ⟨X,⟨i,fun p => (a.2.1 p).trans (d p).symm,u,j,fun p b m y z g t =>
    c p b m y z g ((e p z).mp t)⟩,CurrentLevels.refl _ _⟩
def bottomPart (x : σ) := T x ∧ ∀ y, T y → E x y → LevelTests.first B W x y
theorem bottomHits (d : inductionR (ProductLevels.below W)) (e : equivR E)
    (x : σ) (t : T x) : meets E (bottomPart W B E T) x := by
  obtain ⟨y,⟨a,b⟩,k⟩ := minimal B W d (fun y => T y ∧ E y x) ⟨x,t,e.1 x⟩
  exact ⟨y,⟨a,fun z i j => k z ⟨i,e.2.2 z y x (e.2.1 _ _ j) b⟩⟩,b⟩
variable (L : D α) (F : α → D (D Prop))
def cell (i : α) (x : σ) := bottomPart W B E T x ∧ ∀ A, test B W x A ↔ F i A
theorem covers (d : inductionR (ProductLevels.below W)) (e : equivR E)
    (a : enough B) (o : ordered L) (v : listTests B L F) (rp : RC (D σ))
    (s : ∀ x y, T x → T y → E x y → x ≠ y → separate B W x y) : doable E T := by
  have k : doable E (bottomPart W B E T) := by
    apply combine E L _ (cell W B E T F) e rp o
    · intro x i
      obtain ⟨j,u,h⟩ := v _ (reads W B x)
      exact ⟨j,u,i,h⟩
    · intro i _
      refine ⟨cell W B E T F i,?_,fun x f => ⟨x,f,e.1 x⟩⟩
      rintro x y ⟨⟨t,b⟩,c⟩ ⟨⟨u,f⟩,g⟩ m
      em_cases l : x = y
      · exact l
      · obtain ⟨A,j,n⟩ := LevelTests.compare B W d a x y (s x y t u m l)
          (b y u m) (f x t (e.2.1 _ _ m))
        exact False.elim (n ((g A).mpr ((c A).mp j)))
  obtain ⟨Y,p,t⟩ := k
  refine ⟨Y,p,?_⟩
  intro x b
  obtain ⟨y,i,l⟩ := bottomHits W B E T d e x b
  obtain ⟨z,h,u⟩ := t y i
  exact ⟨z,h,e.2.2 _ _ _ u l⟩
theorem main (d : boundedStep (ProductLevels.Row σ)) (e : equivR E) (a : enough B)
    (o : ordered L) (v : listTests B L F) (rp : RC (D σ)) (rc : RC Prop)
    (rl : RC (FragmentOrders.Rel σ)) (q : possible B E T) : doable E T := by
  obtain ⟨K,h⟩ := hasSelector rl
  exact covers (orient B E T K) B E T L F
    (joint _ (wfAt B E T K h q) rc d) e a o v rp (separates B E T K h q e)

#classicism_check joint reads bottomHits covers main
#classicism_types joint reads bottomHits covers main
end Classicism.OrbitLevels
