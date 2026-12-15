import OutputBlocks
namespace Classicism.LexOrder
open FutureRec Blocks Switches MaskTest Support OutputBlocks RegularCut
set_option linter.unusedSectionVars false
variable {σ ι β : Type} [Ty σ] [Ty ι] [Ty β]
def wo (A : D ι) (r : ι → D ι) :=
   OrderLaws r A ∧ Chain r A ∧ internalWF r A
def ordered (A : D ι) := ∃ r, wo A r
variable (A : D ι) (r : ι → D ι) (B : D β) (s : β → D β) (T : D σ)
    (F : ι → β → D σ)
def prior (i : ι) (u : β) (j : ι) (v : β) := r i j ∨ (i = j ∧ s u v)
def beforeAt (x y : σ) := ∃ i u, A i ∧ B u ∧ F i u x ∧
   ∀ j v, A j → B v → F j v y → prior r s i u j v
theorem laws (o : OrderLaws r A) (k : OrderLaws s B) :
    OrderLaws (beforeAt A r B s F) T := by
  constructor
  · rintro x _ ⟨i,u,d,e,h,l⟩
    exact (l i u d e h).elim (o.1 i d) (fun a => k.1 u e a.2)
  · rintro x y z _ _ _ ⟨i,u,d,e,h,l⟩ ⟨j,v,m,n,p,q⟩
    refine ⟨i,u,d,e,h,?_⟩
    intro w t a b f
    rcases l j v m n p with c|⟨c,g⟩
    · rcases q w t a b f with x|x
      · exact Or.inl (o.2 i j w d m a c x)
      · exact Or.inl (x.1 ▸ c)
    · subst j
      rcases q w t a b f with x|x
      · exact Or.inl x
      · exact Or.inr ⟨x.1,k.2 u v t e n b g x.2⟩
theorem least (o : Minima r A) (k : Minima s B) (l : displays T A B F) :
    Minima (beforeAt A r B s F) T := by
  rintro P ⟨x,t,p⟩
  obtain ⟨i,u,d,e,h⟩ := l.1 x t
  let Q := fun j v => ∃ y, T y ∧ P y ∧ F j v y
  obtain ⟨j,a,⟨v,b,f⟩,m⟩ := o (fun w => ∃ t, B t ∧ Q w t) ⟨i,d,u,e,x,t,p,h⟩
  obtain ⟨w,c,⟨y,r',s',g⟩,n⟩ := k (Q j) ⟨v,b,f⟩
  refine ⟨y,r',s',?_⟩
  intro z z' q
  em_cases h' : y = z
  · exact Or.inl h'
  · right
    refine ⟨j,w,a,c,g,?_⟩
    intro i' u' d' e' t'
    rcases m i' d' ⟨u',e',z,z',q,t'⟩ with m'|m'
    · subst i'
      rcases n u' e' ⟨z,z',q,t'⟩ with n'|n'
      · subst u'
        exact False.elim (h' (l.2 _ _ _ _ a c g t'))
      · exact Or.inr ⟨rfl,n'⟩
    · exact Or.inl m'
theorem chain (m : Minima r A) : Chain r A := by
  intro x y d e v
  obtain ⟨z,_,k,l⟩ := m (fun i => i = x ∨ i = y) ⟨x,d,Or.inl rfl⟩
  rcases k with k|k
  · subst z
    exact Or.inl ((l y e (Or.inr rfl)).elim (fun h => False.elim (v h)) id)
  · subst z
    exact Or.inr ((l x d (Or.inl rfl)).elim (fun h => False.elim (v h.symm)) id)
def trim (i j : ι) := A i ∧ r i j
theorem induction (o : OrderLaws r A) (m : Minima r A) : internalWF (trim A r) A := by
  intro P h x d
  em_cases p : P x
  · exact p
  · obtain ⟨z,b,t,l⟩ := m (fun i => ¬ P i) ⟨x,d,p⟩
    apply False.elim
    apply t
    apply h z b
    rintro j ⟨a,k⟩
    em_cases w : P j
    · exact w
    · rcases l j a w with v|v
      · subst j
        exact False.elim (o.1 z b k)
      · exact False.elim (asymOfLaw r A o z j b a v k)

theorem ofMinima (o : OrderLaws r A) (m : Minima r A) : ordered A := by
  refine ⟨trim A r,⟨?_,?_⟩,?_,induction A r o m⟩
  · exact fun i d t => o.1 i d t.2
  · exact fun i j k a b c u v => ⟨a,o.2 i j k a b c u.2 v.2⟩
  · intro i j a b d
    exact (chain A r m i j a b d).imp (fun u => ⟨a,u⟩) (fun u => ⟨b,u⟩)
theorem orderRange (a : ordered A) (b : ordered B) (l : displays T A B F) : ordered T := by
  obtain ⟨u,o,c,w⟩ := a
  obtain ⟨v,k,d,z⟩ := b
  exact ofMinima T _ (laws A u B v T F o k)
    (least A u B v T F (minOfWF u A c w) (minOfWF v B d z) l)
variable (g : Prop)
theorem lower (n : ¬vicinity) (u : g) (rc : RC σ) (l : ordered (missed T g)) :
    ordered T := by
  obtain ⟨f,b⟩ := l
  obtain ⟨J,j⟩ := byClass T g n u rc f b.1 b.2.2 b.2.1
  exact orderRange _ _ _ J ⟨f,b⟩ ⟨f,b⟩ j
def transPick (R : ι → D ι) (x : ι) :=
  A x ∧ ∀ y, A y → R x y → x = y ∨ r x y
theorem tc (R : ι → D ι) (e : PersistentChain.equivR R)
    (l : ordered (fun _ : ι => True)) : PersistentChain.TCFor R := by
  obtain ⟨q,o,d,w⟩ := l
  let H := fun _ : ι => True
  refine ⟨transPick H q R,?_⟩
  intro x
  obtain ⟨y,_,v,k⟩ := minOfWF _ _ d w (R x) ⟨x,trivial,e.1 x⟩
  refine ⟨y,v,⟨trivial,fun z _ t => k z trivial (e.2.2 x y z v t)⟩,?_⟩
  rintro z ⟨h,_,m⟩
  rcases k z trivial h with f|f
  · exact f
  · rcases m y trivial (e.2.2 z x y (e.2.1 x z h) v) with t|t
    · exact t.symm
    · exact False.elim (asymOfLaw _ _ o y z trivial trivial f t)
theorem obtainTC (n : ¬vicinity) (u : g) (rc : RC σ)
    (l : ordered (missed (fun _ : σ => True) g))
    (R : σ → D σ) (e : PersistentChain.equivR R) : PersistentChain.TCFor R :=
  tc R e (lower _ g n u rc l)

#classicism_check laws least chain induction ofMinima orderRange lower tc obtainTC
#classicism_types laws least chain induction ofMinima orderRange lower tc obtainTC
end Classicism.LexOrder
