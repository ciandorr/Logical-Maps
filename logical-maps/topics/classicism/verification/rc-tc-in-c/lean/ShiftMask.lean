import PathLabels
import TestJoins
namespace Classicism.ShiftMask
open FutureRec Blocks MaskTest LexOrder PersistentChain CurrentRec Protected
open Heights PathColor TestJoins
set_option linter.unusedSectionVars false
variable {σ ι β γ : Type} [Ty σ] [Ty ι] [Ty β] [Ty γ]
variable (R E : σ → D σ) (T : D σ) (A : D ι) (L : ι → σ → D σ)
    (B : D β) (G : β → σ → σ → D Prop) (K : D σ → D σ)
def offsets :=
  (∀ x z, T x → E x z → ∃ i, A i ∧ L i x z) ∧
  (∀ i x y z, A i → T x → T y → L i x z → L i y z → x = y)
def atMost := ∀ b x w w' p p', B b → T x → G b x w p → G b x w' p' → w = w' ∧ p = p'
def shared (x y : σ) :=
    ∃ b w v p, B b ∧ G b x w p ∧ G b y v p ∧ E x w ∧ p ∧ fragment E p w v
def recordAt (x : σ) (b : β) (i : ι) :=
    ∃ w p z, G b x w p ∧ K (fragment E p w) z ∧ L i x z
theorem different (s : Selector K) (e : equivR E) (l : offsets E T A L)
    (u : atMost T B G) (x y : σ) (a : T x) (d : T y) (n : x ≠ y)
    (h : shared E B G x y) :
    ∃ b i, B b ∧ A i ∧ recordAt E L G K x b i ∧ ¬recordAt E L G K y b i := by
  obtain ⟨b,w,v,p,c,f,m,k,t,r⟩ := h
  obtain ⟨z,g,j,o⟩ := s _ ⟨w,self E p w⟩
  obtain ⟨i,q,z'⟩ := l.1 x z a (e.2.2 x w z k (implies E e p t w z g))
  refine ⟨b,i,c,q,⟨w,p,z,f,j,z'⟩,?_⟩
  rintro ⟨v',p',y',m',j',z''⟩
  obtain ⟨u',t'⟩ := u b y v' v p' p c d m' m
  subst v'
  subst p'
  rw [← exchange E p w v r] at j'
  exact n (l.2 i x y z q a d z' (o y' j' ▸ z''))
variable (D' : D γ) (C : β → ι → D γ)
def product := ∀ b i, B b → A i → ∃ j, D' j ∧ C b i j ∧
   ∀ c k, C c k j → c = b ∧ k = i
def data (x : σ) (j : γ) := ∃ b i, C b i j ∧ recordAt E L G K x b i
theorem paintShared (e : equivR E) (l : offsets E T A L)
    (u : atMost T B G) (t : thin R) (f : ∀ x y, T x → T y → R x y → x ≠ y)
    (h : ∀ x y, T x → T y → R x y → shared E B G x y)
    (d : ordered D') (c : product A B D' C) (k : RC σ) :
    paintable R T := by
  obtain ⟨H,s⟩ := hasSelector k
  obtain ⟨q,o⟩ := d
  apply paint R T D' q (data E L G H C) o t
  intro x y a b r eqv
  obtain ⟨z,i,m,n,j,g⟩ := different E T A L B G H s e l u x y a b (f x y a b r)
    (h x y a b r)
  obtain ⟨w,v,p,v'⟩ := c z i m n
  obtain ⟨z',i',u',j'⟩ := (eqv w v).mp ⟨z,i,p,j⟩
  obtain ⟨l',m'⟩ := v' z' i' u'
  subst z'
  subst i'
  exact g j'
def lower (S : D Prop) (p : Prop) := ∀ z, S z → later p z
def meet (S : D Prop) (p : Prop) :=
    lower S p ∧ ∀ q, lower S q → later q p
theorem slide (X Y : D Prop) (u v p q : Prop) (m : meet X p) (n : meet Y q)
    (d : X u) (f : Y v) (l : ∀ z, X z → z = u ∨ Y z)
    (r : ∀ z, Y z → z = v ∨ X z) (k : u = v) : p = q ∧ later p u := by
  subst v
  refine ⟨bEq (n.2 p ?_) (m.2 q ?_),m.1 u d⟩
  · exact fun z a => m.1 z ((r z a).elim (fun h => h.symm ▸ d) id)
  · exact fun z a => n.1 z ((l z a).elim (fun h => h.symm ▸ f) id)

#classicism_check different paintShared slide
#classicism_types different paintShared slide
end Classicism.ShiftMask
