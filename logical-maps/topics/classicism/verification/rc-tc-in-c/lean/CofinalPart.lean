import NoLanding
namespace Classicism.CofinalPart
open FutureRec Blocks Switches LexOrder MaskTest Support OutputBlocks
open Reaching OpenCone Heights Forest Bisim Latent OrderGerms
set_option linter.unusedSectionVars false
variable {σ ι : Type} [Ty σ] [Ty ι]
variable (A : D σ) (q r : σ → D σ) (g : Prop) (B : D σ)
def cofinal := ∀ x, A x → ∃ y, B y ∧ ¬q y x
def closed := (∀ x, B x → A x) ∧ ∀ x y, B y → A x → r x y → B x
def guards (g : Prop) (p : Prop) := p ∧ later p g
theorem higher (s : positional A q r) (k : cofinal A q B) (t : ∀ x, B x → A x)
    (x : σ) (h : A x) : ∃ y, B y ∧ q x y := by
  obtain ⟨a,b,i⟩ := s.2.1 x h
  obtain ⟨y,d,m⟩ := k a b
  exact ⟨y,d,s.2.2.1 _ _ _ h b (t _ d) i m⟩
theorem restrictPos (s : positional A q r) (k : cofinal A q B) (t : closed A r B) :
    positional B q r := by
  refine ⟨fun x h => s.1 x (t.1 _ h),fun x v => higher A q r B s k t.1 x (t.1 x v),
    fun x y z h j l => s.2.2.1 x y z (t.1 x h) (t.1 y j) (t.1 z l),?_⟩
  intro x y a b d
  obtain ⟨u,w,m,f⟩ := s.2.2.2 x y (t.1 _ a) (t.1 _ b) d
  exact ⟨u,t.2 u y b w m,m,f⟩
theorem restrictLimit (s : transitive q) (v : positional A q r)
    (k : cofinal A q B) (t : closed A r B) (I : D ι) (j : limits A q I) :
    limits B q I := by
  intro F d
  obtain ⟨x,h,l⟩ := j F d
  obtain ⟨b,u,m⟩ := higher A q r B v k t.1 x h
  exact ⟨b,u,fun i y a e f => s y x b (l i y a (t.1 _ e) f) m⟩
theorem hitsEvery (s : positional A q r) (k : cofinal A q B) (t : closed A r B)
    (x : σ) (h : A x) : ∃ y, B y ∧ ∀ z, q y z ↔ q x z := by
  obtain ⟨a,b,u⟩ := higher A q r B s k t.1 x h
  obtain ⟨y,d,m,f⟩ := s.2.2.2 x a h (t.1 a b) u
  exact ⟨y,t.2 y a b d m,f⟩
theorem press (s : transitive q) (v : ∀ a, A a → ¬q a a) (z : RC σ) (I : D ι) (j : limits A q I)
    (M : ι → D σ) (l : ∀ a, A a → ∃ i, I i ∧ M i a) :
    ∃ i, I i ∧ cofinal A q (fun x => A x ∧ M i x) := by
  obtain ⟨b,t,w⟩ := uniform A q I M s j z
  obtain ⟨i,d,h⟩ := l b t
  refine ⟨i,d,?_⟩
  intro a u
  em_cases e : ∃ y, (A y ∧ M i y) ∧ ¬q y a
  · exact e
  · have m : bounds A q M i a := by
      refine ⟨u,?_⟩
      intro y k p
      em_cases c : q y a
      · exact c
      · exact False.elim (e ⟨y,⟨k,p⟩,c⟩)
    exact False.elim (v b t ((w i d ⟨a,m⟩).2 b t h))

variable (G : σ → D Prop)
def asks := ∀ x, A x → ∃ p : Prop, G x p ∧ p
def useAt (p : Prop) (x : σ) := ∃ t, G x t ∧ t ∧ later p t
def spreads (p : Prop) (y : σ) := ∀ x, closedCut r y x → A x → useAt G p x
def part (p : Prop) (y : σ) := A y ∧ spreads A r G p y
theorem readyAt (w : boundedWO) (z : RC Prop) (h : asks A G) (u : g)
    (y : σ) (l : ordered (closedCut r y)) :
    ∃ p : Prop, guards g p ∧ spreads A r G p y := by
  obtain ⟨K,s⟩ := hasSelector z
  let X := fun x t => G x t ∧ t
  let F := fun x t => A x ∧ X x t ∧ K (X x) t
  have d : ∀ x a b, closedCut r y x → F x a → F x b → a = b := by
    intro x a b _ v k
    obtain ⟨_,_,_,m⟩ := s (X x) (h x v.1)
    exact (m a v.2.2).trans (m b k.2.2).symm
  obtain ⟨p,t,b,v⟩ := hold _ g w l F (fun _ _ _ e => e.2.1.2) d u
  refine ⟨p,⟨t,b⟩,?_⟩
  intro x i j
  obtain ⟨a,k,m,_⟩ := s (X x) (h x j)
  exact ⟨a,k.1,k.2,v x a i ⟨j,k,m⟩⟩
theorem down (t : transitive r) (p : Prop) : closed A r (part A r G p) := by
  refine ⟨fun _ d => d.1,?_⟩
  intro x y m a v
  refine ⟨a,?_⟩
  intro z b d
  exact m.2 z (b.elim (fun e => Or.inr (e.symm ▸ v))
    (fun l => Or.inr (t z x y l v))) d
theorem atOne (w : boundedWO) (z : RC Prop) (h : asks A G) (u : g)
    (l : ∀ x, A x → ordered (closedCut r x)) (t : transitive q)
    (s : positional A q r) (k : RC σ) (j : limits A q (guards g)) :
    ∃ p : Prop, guards g p ∧ cofinal A q (part A r G p) :=
  press A q t s.1 k (guards g) j (spreads A r G)
    (fun a m => readyAt A r g G w z h u a (l a m))
def selected (p : Prop) (x : σ) := A x ∧ useAt G p x
theorem refineField (p : Prop) (x : σ) (a : part A r G p x) : selected A G p x :=
    ⟨a.1,a.2 x (Or.inl rfl) a.1⟩
def rich (p : Prop) :=
  cofinal A q (part A r G p) ∧
  (∀ x, A x → ∃ y, part A r G p y ∧ ∀ d, q y d ↔ q x d) ∧
  ∃ b, part A r G p b ∧ falls (part A r G p) q r g b
theorem main (w : boundedWO) (z : RC Prop) (h : asks A G) (u : g)
    (l : ∀ x, A x → ordered (closedCut r x)) (t : transitive q)
    (s : positional A q r) (k : RC σ) (j : limits A q (guards g))
    (e : limits A q (missed (allAt σ) g)) (v : transitive r) (m : persistent g r) :
    ∃ p : Prop, guards g p ∧ rich A q r g G p := by
  obtain ⟨p,b,a⟩ := atOne A q r g G w z h u l t s k j
  have d := down A r G v p
  have z' := restrictPos A q r _ s a d
  have f := restrictLimit A q r _ t s a d _ e
  obtain ⟨i,n,u'⟩ := fromLimits _ q g t k f
  exact ⟨p,b,a,hitsEvery A q r _ s a d,i,n,fall _ q _ g i u' z' m⟩

#classicism_check higher restrictPos restrictLimit hitsEvery press readyAt down atOne refineField main
#classicism_types higher restrictPos restrictLimit hitsEvery press readyAt down atOne refineField main
end Classicism.CofinalPart
