import FieldSplit
namespace Classicism.OpenClass
open FinHist Protected PersistentChain FutureRec FailedCell FieldSplit
set_option linter.unusedSectionVars false
variable {σ : Type} [Ty σ]
variable (R : σ → Pred σ) (D : Pred σ) (G : Patch σ)
def blocked (x : σ) (r : Prop) :=
  ∀ y p, D y → R x y → G y p → p → ¬ ◇ (r ∧ p ∧ ¬R x y)
def stuck (x : σ) := D x ∧ ∃ r, r ∧ blocked R D G x r
def protectBoth (x : σ) (s : Prop) :=
  (¬ stuck R D G x ∧ s = True) ∨
    ∃ r p, blocked R D G x r ∧ G x p ∧ s = (r ∧ p)
theorem coverAll (t : total G) : total (protectBoth R D G) := by
  intro x
  em_cases k : stuck R D G x
  · obtain ⟨_,r,j,b⟩ := k
    obtain ⟨p,h,m⟩ := t x
    exact ⟨_,Or.inr ⟨r,p,b,h,rfl⟩,j,m⟩
  · exact ⟨_,Or.inl ⟨k,rfl⟩,trivial⟩
theorem get (x : σ) (u : Prop) (i : stuck R D G x)
    (h : protectBoth R D G x u) :
    ∃ r p, blocked R D G x r ∧ G x p ∧ u = (r ∧ p) :=
  h.elim (fun t => False.elim (t.1 i)) id

variable (B : Pred Prop) (W : Prop → Pred Prop)
theorem goodStuck (e : equivR R) (t : total G)
    (rc : RC σ) (b : basis B W) : good R (stuck R D G) := by
  em_cases a : good R (stuck R D G)
  · exact a
  · obtain ⟨x,y,u,v,i,j,l,o,d,_,w,s⟩ := within R _ True _ e trivial
      (coverAll R D G t) rc B W b a
    obtain ⟨r,p,f,_,rfl⟩ := get R D G x u i o
    obtain ⟨q,z,_,k,rfl⟩ := get R D G y v j d
    exact False.elim (f y z j.1 l k w.2 (dia_mono _ _ (nec% (show
      True ∧ (r ∧ p) ∧ (q ∧ z) ∧ stuck R D G x ∧ stuck R D G y ∧ ¬R x y →
      r ∧ z ∧ ¬R x y from fun h => ⟨h.2.1.1,h.2.2.1.2,h.2.2.2.2.2⟩)) s))

def dense (A : Pred σ) := ∀ x, A x → ∀ r : Prop, r →
    ∃ y p, A y ∧ R x y ∧ G y p ∧ p ∧ ◇ (r ∧ p ∧ ¬R x y)
theorem remains (e : equivR R) (T : Pred σ)
    (m : ∀ x, stuck R D G x → meets R T x) : dense R G (rem R D T) := by
  intro x a r u
  em_cases h : ∃ y p, rem R D T y ∧ R x y ∧ G y p ∧ p ∧ ◇ (r ∧ p ∧ ¬R x y)
  · exact h
  · apply False.elim
    apply a.2
    apply m
    refine ⟨a.1,r,u,?_⟩
    intro y p d l g i z
    apply h
    refine ⟨y,p,⟨d,?_⟩,l,g,i,z⟩
    rintro ⟨w,k,v⟩
    exact a.2 ⟨w,k,e.2.2 _ _ _ v (e.2.1 _ _ l)⟩
theorem always (e : equivR R) (t : total G) (rc : RC σ) (b : basis B W)
    (h : ¬good R D) :
    ∃ T, single R T ∧ FinPower.inside D T ∧ ¬good R (rem R D T) ∧ dense R G (rem R D T) := by
  obtain ⟨T,i,j,m⟩ := goodStuck R D G B W e t rc b
  have u : FinPower.inside D T := fun x k => (j x k).1
  exact ⟨T,i,u,outside _ e D T i u h,remains _ _ _ e T m⟩

def list (T : Pred (Pair σ Prop)) (x : σ) :=
  ∀ y p, T (kv y p) → R x y ∧ p
def fresh (T : Pred (Pair σ Prop)) (y : σ) :=
  ∀ z p, T (kv z p) → p ∧ ¬R z y
theorem allAtOnce (e : equivR R) (c : dense R G D)
    (x : σ) (u : D x) (T : Pred (Pair σ Prop)) (w : list R T x)
    (v : Prop) (t : v) :
    ∃ y p, D y ∧ R x y ∧ G y p ∧ p ∧ ◇ (v ∧ p ∧ fresh R T y) := by
  obtain ⟨y,p,d,l,g,a,z⟩ := c x u (v ∧ equivR R ∧ list R T x) ⟨t,e,w⟩
  have k : (v ∧ equivR R ∧ list R T x) ∧ p ∧ ¬R x y → v ∧ p ∧ fresh R T y := by
    rintro ⟨⟨b,q,j⟩,r,h⟩
    exact ⟨b,r,fun a s m => ⟨(j a s m).2,fun i =>
       h (q.2.2 _ _ _ (j a s m).1 i)⟩⟩
  exact ⟨y,p,d,l,g,a,dia_mono _ _ (nec% k) z⟩
theorem original (T : Pred (Pair σ Prop)) (s : small T) (y z : σ)
    (p v q : Prop) (m : T (kv z p)) (e : ◇ (v ∧ q ∧ fresh R T y)) :
    ◇ (v ∧ q ∧ p ∧ ¬R z y) :=
  dia_mono _ _ (nec% (show (v ∧ q ∧ fresh R T y) ∧ T (kv z p) → v ∧ q ∧ p ∧ ¬R z y
    from fun h => ⟨h.1.1,h.1.2.1,h.1.2.2 z p h.2⟩))
    (dia_and_of_dia_box _ _ e (immOf s _ m))

#classicism_check coverAll get goodStuck remains always allAtOnce original
#classicism_types coverAll get goodStuck remains always allAtOnce original
end Classicism.OpenClass
