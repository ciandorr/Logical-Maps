import EmptyFailure
namespace Classicism.QuotientBlocks
open FutureRec Blocks Switches LexOrder MaskTest Support OutputBlocks CurrentRec
open PersistentChain OrderedCovers CoverLift SliceLift Unavoidable EmptyFailure
set_option linter.unusedSectionVars false
variable {σ ι : Type} [Ty σ] [Ty ι]
variable (E : σ → D σ) (T : D σ) (g : Prop) (K : D σ → D σ)
variable (A : D ι) (q : ι → D ι)
def equalPos (i j : ι) := ∀ k, A k → (q k i ↔ q k j)
def initial := ∀ i, A i → ∃ B : D ι, ordered B ∧ (∀ k, B k → A k) ∧
    ∀ j, A j → q j i → ∃ k, B k ∧ equalPos A q j k
def earlierHit (H : History ι σ) (i : ι) (x : σ) :=
   ∃ j y, A j ∧ q j i ∧ H j y ∧ E y x
def remains (i : ι) (H : History ι σ) (x : σ) := T x ∧ g ∧ ¬ earlierHit E A q H i x
def allOutputs (i : ι) (H : History ι σ) (x : σ) :=
  remains E T g A q i H x ∧
    ∃ X, small T g X ∧ coex X (remains E T g A q i H) ∧ K X x
abbrev layer := series q A (allOutputs E T g K A q)
abbrev result := ∀ i, A i → good (allOutputs E T g K A q) (layer E T g K A q) i
abbrev request (i : ι) := remains E T g A q i (layer E T g K A q)
variable (i j : ι) (H J : History ι σ)
theorem sameRequest (a : equalPos A q i j)
    (b : ∀ k, A k → q k i → ∀ z, H k z ↔ J k z) :
    coex (remains E T g A q i H) (remains E T g A q j J) := by
  intro x
  constructor
  · rintro ⟨l,u,t⟩
    refine ⟨l,u,?_⟩
    rintro ⟨k,y,c,r,w,d⟩
    have v := (a k c).mpr r
    exact t ⟨k,y,c,v,(b k c v y).mpr w,d⟩
  · rintro ⟨l,u,t⟩
    refine ⟨l,u,?_⟩
    rintro ⟨k,y,c,r,w,d⟩
    exact t ⟨k,y,c,(a k c).mp r,(b k c r y).mp w,d⟩
theorem sameOut (a : equalPos A q i j)
    (b : ∀ k, A k → q k i → ∀ z, H k z ↔ J k z)
    (x : σ) (t : allOutputs E T g K A q i H x) : allOutputs E T g K A q j J x := by
  obtain ⟨l,X,k,m,p⟩ := t
  have v := sameRequest E T g A q i j H J a b
  exact ⟨(v x).mp l,X,k,fun z => (m z).trans (v z),p⟩
theorem solvedAt (o : OrderLaws q A) (w : internalWF q A) : result E T g K A q :=
  solve q A _ o w (fun k _ L N t => sameOut E T g K A q k k L N (fun _ _ => Iff.rfl) t)
theorem coherent (h : result E T g K A q) (a : A i) (b : A j) (v : equalPos A q i j)
    (x : σ) (d : layer E T g K A q i x) : layer E T g K A q j x :=
  (h j b x).mpr (sameOut E T g K A q i j _ _ v (fun _ _ _ _ => Iff.rfl) x ((h i a x).mp d))
theorem supported : small T g (request E T g K A q i) :=
  nec% (show ∀ x, request E T g K A q i x → T x ∧ g from fun _ d => ⟨d.1,d.2.1⟩)
theorem goes (s : Selector K) (h : result E T g K A q) (a : A i)
    (v : ∃ x, request E T g K A q i x) : ∃ x, layer E T g K A q i x := by
  obtain ⟨x,t,k,_⟩ := s _ v
  exact ⟨x,(h i a x).mpr ⟨t,_,supported E T g K A q i,fun _ => Iff.rfl,k⟩⟩
theorem disjoint (h : result E T g K A q) (a : A i) (b : A j)
    (x y : σ) (t : layer E T g K A q i x) (v : layer E T g K A q j y)
    (l : E x y) : ¬q i j :=
  fun r => ((h j b y).mp v).1.2.2 ⟨i,x,a,r,t,l⟩

def namer (Z : D σ) (x : σ) :=
    let Y := subtr (request E T g K A q i) Z
    missed T g Z ∧ Y x ∧ K Y x
theorem named (s : Selector K) (h : result E T g K A q) (a : A i)
    (x : σ) (t : layer E T g K A q i x) : see (namer E T g K A q i) x := by
  obtain ⟨v,X,k,d,m⟩ := (h i a x).mp t
  let Y := request E T g K A q i
  have f := (d x).mpr v
  obtain ⟨_,_,_,u⟩ := s X ⟨x,f⟩
  refine ⟨subtr Y X,?_,?_⟩
  · change missed T g (subtr Y X) ∧ subtr Y (subtr Y X) x ∧ K (subtr Y (subtr Y X)) x
    rw [invol Y X]
    exact ⟨sameLayer T g Y X (supported E T g K A q i) k d,f,m⟩
  · intro z r
    have l : K (subtr Y (subtr Y X)) z := r.2.2
    rw [invol Y X] at l
    exact (u x m).trans (u z l).symm
theorem partialAt (s : Selector K) (h : result E T g K A q) (a : A i)
    (e : equivR E) (b : restricted (missed T g)) : doable E (layer E T g K A q i) := by
  em_cases k : doable E (layer E T g K A q i)
  · exact k
  · obtain ⟨d,w,n⟩ := hardField E _ e k _ (namer E T g K A q i)
      (fun _ _ t => t.1) (named E T g K A q i s h a)
    exact False.elim (n (b _ d w))
def accumulated (x : σ) := ∃ j, A j ∧ q j i ∧ layer E T g K A q j x
theorem through (s : Selector K) (h : result E T g K A q) (a : A i)
    (e : equivR E) (b : restricted (missed T g)) (d : initial A q) (z : RC (D σ)) :
    doable E (accumulated E T g K A q i) := by
  obtain ⟨B,o,l,t⟩ := d i a
  apply CoverLift.combine E B _ (layer E T g K A q) e z o
  · rintro x ⟨j,v,p,m⟩
    obtain ⟨k,r,c⟩ := t j v p
    exact ⟨k,r,coherent E T g K A q j k h v (l k r) c x m⟩
  · exact fun j v => partialAt E T g K A q j s h (l j v) e b
theorem nonempty (s : Selector K) (h : result E T g K A q) (a : A i)
    (e : equivR E) (b : restricted (missed T g)) (d : initial A q) (z : RC (D σ))
    (n : ¬doable E T) (u : g) : ∃ x, layer E T g K A q i x := by
  apply goes E T g K A q i s h a
  em_cases k : ∃ x, request E T g K A q i x
  · exact k
  · obtain ⟨Y,m,v⟩ := through E T g K A q i s h a e b d z
    apply False.elim
    apply n
    refine ⟨Y,m,?_⟩
    intro x t
    em_cases r : earlierHit E A q (layer E T g K A q) i x
    · obtain ⟨j,y,l,p,f,g'⟩ := r
      obtain ⟨w,c,o⟩ := v y ⟨j,l,p,f⟩
      exact ⟨w,c,e.2.2 _ _ _ o g'⟩
    · exact False.elim (k ⟨x,t,u,r⟩)

def sameOrStrict :=
  ∀ i j, A i → A j → ¬q i j → ¬q j i → equalPos A q i j
def quotient (F : σ → ι → Prop) :=
  (∀ i, A i → ∃ x, T x ∧ F x i) ∧
  (∀ x y i j, T x → T y → A i → A j → F x i → F y j → E x y → equalPos A q i j) ∧
  (∀ x y i j, T x → T y → A i → A j → F x i → E x y → equalPos A q i j → F y j)
def atLevel (x : σ) (i : ι) := T x ∧ A i ∧ ∃ y, layer E T g K A q i y ∧ E y x
theorem onto (s : Selector K) (h : result E T g K A q)
    (e : equivR E) (b : restricted (missed T g)) (d : initial A q) (z : RC (D σ))
    (n : ¬doable E T) (u : g) (r : sameOrStrict A q) :
    quotient E T A q (atLevel E T g K A q) := by
  refine ⟨?_,?_,?_⟩
  · intro i a
    obtain ⟨x,m⟩ := nonempty E T g K A q i s h a e b d z n u
    have t := ((h i a x).mp m).1.1
    exact ⟨x,t,t,a,x,m,e.1 x⟩
  · rintro x y i j _ _ a l ⟨_,_,w,f,v⟩ ⟨_,_,w',f',v'⟩ k
    have p := e.2.2 w y w' (e.2.2 _ _ _ v k) (e.2.1 _ _ v')
    exact r i j a l (disjoint E T g K A q i j h a l w w' f f' p)
      (disjoint E T g K A q j i h l a w' w f' f (e.2.1 _ _ p))
  · rintro x y i j _ t a l ⟨_,_,w,f,v⟩ k p
    exact ⟨t,l,w,coherent E T g K A q i j h a l p w f,e.2.2 _ _ _ v k⟩
theorem eitherWay (e : equivR E) (n : ¬doable E T) (u : g) (rc : RC σ)
    (z : RC (D σ)) (o : OrderLaws q A) (w : internalWF q A)
    (d : initial A q) (r : sameOrStrict A q) :
    (∃ R, bad (missed T g) R) ∨ ∃ F, quotient E T A q F := by
  em_cases b : restricted (missed T g)
  · obtain ⟨K,s⟩ := hasSelector rc
    exact Or.inr ⟨_,onto E T g K A q s (solvedAt E T g K A q o w) e b d z n u r⟩
  · left
    em_cases m : ∃ R, bad (missed T g) R
    · exact m
    · apply False.elim
      apply b
      intro R l f
      em_cases k : TCFor R
      · exact k
      · exact False.elim (m ⟨R,l,f,k⟩)
def few :=
  ∀ F : σ → ι → Prop, (∀ x i j, T x → A i → A j → F x i → F x j → equalPos A q i j) →
    ¬∀ i, A i → ∃ x, T x ∧ F x i
theorem bounded (e : equivR E) (n : ¬doable E T) (u : g) (rc : RC σ)
    (z : RC (D σ)) (o : OrderLaws q A) (w : internalWF q A)
    (d : initial A q) (r : sameOrStrict A q) (v : few T A q) :
    ∃ R, bad (missed T g) R := by
  rcases eitherWay E T g A q e n u rc z o w d r with k|⟨F,k⟩
  · exact k
  · exact False.elim (v F (fun x i j t a l f h => k.2.1 x x i j t t a l f h (e.1 x)) k.1)

#classicism_check sameRequest sameOut solvedAt coherent supported goes disjoint named partialAt through nonempty onto eitherWay bounded
#classicism_types sameRequest sameOut solvedAt coherent supported goes disjoint named partialAt through nonempty onto eitherWay bounded
end Classicism.QuotientBlocks
