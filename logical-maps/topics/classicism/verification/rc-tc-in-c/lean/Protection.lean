import OpenClass
namespace Classicism.Protection
open FinHist PersistentChain Protected
set_option linter.unusedSectionVars false
variable {σ : Type} [Ty σ] (R : σ → Pred σ) (D : Pred σ)
def safe (G : Patch σ) := ∀ x y, D x → D y → R x y →
  ∀ p q, G x p → G y q → p → q → □ (p ∧ q → R x y)
def possible := ∃ G, total G ∧ safe R D G
def sat (x : σ) := ∃ y, D y ∧ R x y
theorem mono (A : Pred σ) (h : possible R D) (k : ∀ x, A x → D x) :
    possible R A := by
  obtain ⟨G,t,s⟩ := h
  exact ⟨G,t,fun x y i j => s x y (k x i) (k y j)⟩
theorem mem (e : equivR R) (x : σ) (h : D x) : sat R D x :=
  ⟨x,h,e.1 x⟩
theorem spread (e : equivR R) (x y : σ) (h : R x y) (k : sat R D y) : sat R D x :=
  k.elim fun z t => ⟨z,t.1,e.2.2 x y z h t.2⟩
variable (G : Patch σ)
def enlarge (x : σ) (r : Prop) :=
  (¬sat R D x ∧ r = True) ∨
    ∃ z p, D z ∧ R x z ∧ G z p ∧ r = (equivR R ∧ R x z ∧ p)
theorem allAt (e : equivR R) (t : total G) : total (enlarge R D G) := by
  intro x
  em_cases a : sat R D x
  · obtain ⟨z,s,k⟩ := a
    obtain ⟨p,b,v⟩ := t z
    exact ⟨_,Or.inr ⟨z,p,s,k,b,rfl⟩,e,k,v⟩
  · exact ⟨_,Or.inl ⟨a,rfl⟩,trivial⟩
theorem keep (x z y w : σ) (p q : Prop) (h : □ (p ∧ q → R z w)) :
    □ ((equivR R ∧ R x z ∧ p) ∧ (equivR R ∧ R y w ∧ q) → R x y) :=
  modal_K _ _ (nec% (show (p ∧ q → R z w) →
    (equivR R ∧ R x z ∧ p) ∧ (equivR R ∧ R y w ∧ q) → R x y from fun k a =>
    a.1.1.2.2 x z y a.1.2.1 (a.1.1.2.2 z w y (k ⟨a.1.2.2,a.2.2.2⟩)
      (a.1.1.2.1 y w a.2.2.1)))) h
theorem full (e : equivR R) (h : possible R D) : possible R (sat R D) := by
  obtain ⟨F,t,k⟩ := h
  refine ⟨enlarge R D F,allAt R D F e t,?_⟩
  rintro x y i j l p q (s|⟨z,u,d,f,b,rfl⟩) (a|⟨w,v,d',f',b',rfl⟩) m n
  · exact False.elim (s.1 i)
  · exact False.elim (s.1 i)
  · exact False.elim (a.1 j)
  · have r := e.2.2 z x w (e.2.1 x z f) (e.2.2 x y w l f')
    exact keep R x z y w u v (k z w d d' r u v b b' m.2.2 n.2.2)
def priority (H : Patch σ) (x : σ) (p : Prop) :=
  (sat R D x ∧ G x p) ∨ (¬sat R D x ∧ H x p)
theorem ready (H : Patch σ) (a : total G) (b : total H) : total (priority R D G H) := by
  intro x
  em_cases d : sat R D x
  · obtain ⟨p,k,t⟩ := a x
    exact ⟨p,Or.inl ⟨d,k⟩,t⟩
  · obtain ⟨p,k,t⟩ := b x
    exact ⟨p,Or.inr ⟨d,k⟩,t⟩
theorem join (A : Pred σ) (e : equivR R) (h : possible R D) (a : possible R A) :
    possible R (fun i => D i ∨ A i) := by
  obtain ⟨F,t,k⟩ := full R D e h
  obtain ⟨H,u,l⟩ := a
  refine ⟨priority R D F H,ready R D F H t u,?_⟩
  rintro x y i j w p q (b|b) (d|d) m n
  · exact k x y b.1 d.1 w p q b.2 d.2 m n
  · exact False.elim (d.1 (spread R D e y x (e.2.1 x y w) b.1))
  · exact False.elim (b.1 (spread R D e x y w d.1))
  · exact l x y (i.elim (fun r => False.elim (b.1 (mem R D e x r))) id)
      (j.elim (fun r => False.elim (d.1 (mem R D e y r))) id) w p q b.2 d.2 m n

open OpenClass FailedCell
theorem bounded (t : total G) : possible R (stuck R D G) := by
  refine ⟨protectBoth R D G,coverAll R D G t,?_⟩
  intro x y i j l p q k m n s
  obtain ⟨r,u,b,_,rfl⟩ := get R D G x p i k
  obtain ⟨a,v,_,c,rfl⟩ := get R D G y q j m
  have h := box_not_of_not_dia _ (b y v j.1 l c s.2)
  apply modal_K _ _ _ h
  exact nec% (show ¬(r ∧ v ∧ ¬R x y) → (r ∧ u) ∧ (a ∧ v) → R x y from by
    intro w d
    em_cases z : R x y
    · exact z
    · exact False.elim (w ⟨d.1.1,d.2.2,z⟩))
def left (x : σ) := D x ∧ ¬ sat R (stuck R D G) x
theorem fresh (e : equivR R) (t : total G) (h : ¬ possible R D) :
    ¬ possible R (left R D G) := by
  intro k
  have w := full R _ e (bounded R D G t)
  refine h (mono R _ D (join R _ _ e w k) ?_)
  intro x d
  em_cases s : sat R (stuck R D G) x
  · exact Or.inl s
  · exact Or.inr ⟨d,s⟩
theorem openPart (e : equivR R) : dense R G (left R D G) := by
  intro x d r u
  em_cases h : ∃ y p, left R D G y ∧ R x y ∧ G y p ∧ p ∧ ◇ (r ∧ p ∧ ¬R x y)
  · exact h
  apply False.elim
  apply d.2
  refine ⟨x,⟨d.1,r,u,?_⟩,e.1 x⟩
  intro y p v w a b c
  exact h ⟨y,p,⟨v,fun z => d.2 (spread R _ e x y w z)⟩,w,a,b,c⟩
theorem copy (e : equivR R) (h : good R D) : possible R D := by
  obtain ⟨T,i,_,m⟩ := h
  have k : possible R T := by
    refine ⟨fun _ p => p = equivR R,fun _ => ⟨_,rfl,e⟩,?_⟩
    rintro x y u v w p q rfl rfl _ _
    have j := i x y u v w
    rw [j]
    exact nec% (show equivR R ∧ equivR R → R y y from fun b => b.1.1 y)
  apply mono R _ D (full R T e k)
  intro x d
  obtain ⟨y,a,l⟩ := m x d
  exact ⟨y,a,e.2.1 y x l⟩

#classicism_check mono mem spread allAt keep full ready join bounded fresh openPart copy
#classicism_types mono mem spread allAt keep full ready join bounded fresh openPart copy
end Classicism.Protection
