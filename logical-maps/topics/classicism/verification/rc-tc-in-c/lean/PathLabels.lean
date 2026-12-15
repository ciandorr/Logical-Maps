import PathColor
import ProfileDC
namespace Classicism.PathLabels
open FutureRec Blocks MaskTest LexOrder PersistentChain CurrentRec CoverLift Thinning
open ProfileCell ProfileLabels ProfileDC FragmentLabels SetChoices PathColor
set_option linter.unusedSectionVars false
variable {σ ι β : Type} [Ty σ] [Ty ι] [Ty β]
variable (E : σ → D σ) (T J : D σ) (K : D (MapL σ σ) → D (MapL σ σ))
def mark (x y i : σ) := ∃ L, K (index J (block E T x)) L ∧ L y i
theorem assign (s : Selector K) (h : size J E T) (x : σ) (a : T x) :
    index J (block E T x) (mark E T J K x) := by
  obtain ⟨L,⟨p,u⟩,m,v⟩ := s _ (h x a)
  constructor
  · intro y b
    obtain ⟨i,c,d,l⟩ := p y b
    refine ⟨i,c,⟨L,m,d⟩,?_⟩
    rintro j ⟨H,g,w⟩
    exact l j (v H g ▸ w)
  · rintro y z i d f ⟨H,l,b⟩ ⟨G,r,c⟩
    exact u y z i d f (v H l ▸ b) (v G r ▸ c)
variable (L : σ → σ → D σ)
def arc (i j x y : σ) :=
  T x ∧ T y ∧ E x y ∧ E y x ∧ x ≠ y ∧ L x y i ∧ L y x j
def assigns := ∀ x, T x → index J (block E T x) (L x)
theorem partialMap (h : assigns E T J L) (i j : σ) : thin (arc E T L i j) := by
  constructor
  · rintro x y z ⟨a,b,r,_,_,d,_⟩ ⟨_,c,f,_,_,g,_⟩
    exact (h x a).2 y z i ⟨b,r⟩ ⟨c,f⟩ d g
  · rintro x y z ⟨b,a,_,r,_,_,d⟩ ⟨c,_,_,f,_,_,g⟩
    exact (h x a).2 y z j ⟨b,r⟩ ⟨c,f⟩ d g
theorem someArc (h : assigns E T J L) (e : equivR E) (x y : σ)
    (a : T x) (b : T y) (r : E x y) (k : x ≠ y) :
    ∃ i j, J i ∧ J j ∧ arc E T L i j x y := by
  obtain ⟨i,c,m,_⟩ := (h x a).1 y ⟨b,r⟩
  obtain ⟨j,d,g,_⟩ := (h y b).1 x ⟨a,e.2.1 x y r⟩
  exact ⟨i,j,c,d,a,b,r,e.2.1 x y r,k,m,g⟩
variable (R : σ → D σ) (U : D (D σ) → D (D σ))
def eligible (S : D σ) := ∃ V, colors R T S V
def red (x : σ) := ∃ S, U (eligible T R) S ∧ S x
def blue (x : σ) := ∃ S V, U (eligible T R) S ∧ U (colors R T S) V ∧ V x
theorem separate (s : Selector U) (p : paintable R T) (x y : σ) (a : T x)
    (b : T y) (r : R x y) (l : red T R U x ↔ red T R U y)
    (m : blue T R U x ↔ blue T R U y) : False := by
  obtain ⟨S,h,w,d⟩ := s (eligible T R) p
  obtain ⟨V,⟨j,k,t⟩,u,f⟩ := s (colors R T S) h
  have z : ∀ v, red T R U v ↔ S v := by
    intro v
    constructor
    · rintro ⟨Y,g,o⟩
      exact d Y g ▸ o
    · exact fun o => ⟨S,w,o⟩
  have q : ∀ v, blue T R U v ↔ V v := by
    intro v
    constructor
    · rintro ⟨Y,Z,g,i,o⟩
      have n := d Y g
      subst Y
      exact f Z i ▸ o
    · exact fun o => ⟨S,V,w,u,o⟩
  have c := (z x).symm.trans (l.trans (z y))
  have v := (q x).symm.trans (m.trans (q y))
  have g : ¬S x := fun o => j x y o (c.mp o) (Or.inl r)
  have i : ¬V x := fun o => k x y o (v.mp o) (Or.inl r)
  exact t x y ⟨⟨a,g⟩,i⟩ ⟨⟨b,fun o => g (c.mpr o)⟩,fun o => i (v.mpr o)⟩ (Or.inl r)

variable (A : D ι) (q : ι → D ι) (B : D β) (C : σ → σ → D β)
def encoded := ∀ i j, J i → J j → ∃ b, B b ∧ C i j b ∧
   ∀ u v, C u v b → u = i ∧ v = j
def packed (M : σ → σ → D σ) (x : σ) (b : β) := ∃ i j, C i j b ∧ M i j x
theorem recover (c : encoded J B C) (M : σ → σ → D σ) (P : D β) (x y : σ)
    (f : matchOn B P (packed C M x)) (g : matchOn B P (packed C M y))
    (i j : σ) (a : J i) (b : J j) : M i j x ↔ M i j y := by
  obtain ⟨z,t,u,v⟩ := c i j a b
  have d : ∀ w, packed C M w z ↔ M i j w := by
    intro w
    constructor
    · rintro ⟨i',j',h,m⟩
      obtain ⟨p,r⟩ := v i' j' h
      subst i'
      subst j'
      exact m
    · exact fun h => ⟨i,j,u,h⟩
  exact (d x).symm.trans (((f z t).symm.trans (g z t)).trans (d y))
theorem shrink (o : wo A q) (e : equivR E) (r : RC (D σ)) (k : RC σ)
    (n : ¬doable E T) (w : tooLong E T A q) (d : setDC q A B) (F : σ → D β) :
    ∃ P, ¬doable E (cell T B F P) := by
  em_cases v : ∃ P, ¬doable E (cell T B F P)
  · exact v
  · apply False.elim
    apply failDC E T A q B F o e r k n w _ d
    intro P
    em_cases l : doable E (cell T B F P)
    · exact l
    · exact False.elim (v ⟨P,l⟩)
theorem obstruct (o : wo A q) (e : equivR E) (r : RC (D σ)) (k : RC σ)
    (n : ¬doable E T) (w : tooLong E T A q) (d : setDC q A B)
    (c : encoded J B C) (h : assigns E T J L) (s : Selector U) :
    ∃ i j, J i ∧ J j ∧ ¬paintable (arc E T L i j) T := by
  let M := fun i j => red T (arc E T L i j) U
  let N := fun i j => blue T (arc E T L i j) U
  obtain ⟨P,p⟩ := shrink E T A q B o e r k n w d (packed C M)
  let X := cell T B (packed C M) P
  have w' := restrictLength E T A q w X (fun _ b => b.1)
  obtain ⟨Q,m⟩ := shrink E X A q B o e r k p w' d (packed C N)
  em_cases f : ∃ i j, J i ∧ J j ∧ ¬paintable (arc E T L i j) T
  · exact f
  · apply False.elim
    apply m
    refine ⟨_,?_,fun x v => ⟨x,v,e.1 x⟩⟩
    intro x y a b g
    em_cases z : x = y
    · exact z
    · obtain ⟨i,j,u,v,t⟩ := someArc E T J L h e x y a.1.1 b.1.1 g z
      apply False.elim
      apply f
      refine ⟨i,j,u,v,?_⟩
      intro paint'
      exact separate T _ U s paint' x y a.1.1 b.1.1 t
        (recover J B C c M P x y a.1.2 b.1.2 i j u v)
        (recover J B C c N Q x y a.2 b.2 i j u v)
theorem path (o : wo A q) (e : equivR E) (r : RC (D σ)) (k : RC σ)
    (n : ¬doable E T) (w : tooLong E T A q) (d : setDC q A B)
    (c : encoded J B C) (u : size J E T) (l : RC (MapL σ σ)) :
    ∃ F, thin F ∧ (∀ x y, F x y → T x ∧ T y ∧ E x y ∧ x ≠ y) ∧ ¬paintable F T := by
  obtain ⟨G,s⟩ := hasSelector l
  obtain ⟨H,t⟩ := hasSelector r
  have a := assign E T J G s u
  obtain ⟨i,j,_,_,v⟩ := obstruct E T J (mark E T J G) H A q B C o e r k n w d c a t
  refine ⟨_,partialMap E T J _ a i j,?_,v⟩
  rintro x y ⟨b,f,g,_,z,_⟩
  exact ⟨b,f,g,z⟩

#classicism_check assign partialMap someArc separate recover shrink obstruct path
#classicism_types assign partialMap someArc separate recover shrink obstruct path
end Classicism.PathLabels
