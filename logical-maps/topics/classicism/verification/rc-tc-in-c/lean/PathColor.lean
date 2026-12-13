import ProfileLabels
namespace Classicism.PathColor
open FutureRec Blocks MaskTest LexOrder CurrentRec RegularCut
set_option linter.unusedSectionVars false
variable {σ ι : Type} [Ty σ] [Ty ι]
variable (R : σ → D σ) (T : D σ)
def adj (x y : σ) := R x y ∨ R y x
def sparse := ∀ x y z u, adj R x y → adj R x z → adj R x u → y = z ∨ y = u ∨ z = u
def thin := (∀ x y z, R x y → R x z → y = z) ∧
  (∀ x y z, R y x → R z x → y = z)
theorem degree (t : thin R) : sparse R := by
  rintro x y z u (a|a) (b|b) (c|c)
  · exact Or.inl (t.1 x y z a b)
  · exact Or.inl (t.1 x y z a b)
  · exact Or.inr (Or.inl (t.1 x y u a c))
  · exact Or.inr (Or.inr (t.2 x z u b c))
  · exact Or.inr (Or.inr (t.1 x z u b c))
  · exact Or.inr (Or.inl (t.2 x y u a c))
  · exact Or.inl (t.2 x y z a b)
  · exact Or.inl (t.2 x y z a b)
theorem swap (x y : σ) (a : adj R x y) : adj R y x := a.symm
def independent := ∀ x y, T x → T y → adj R x y → False
variable (A : D ι) (q : ι → D ι) (P : σ → D ι)
def unequal (x y : σ) := ¬∀ i, A i → (P x i ↔ P y i)
def distinguishes := ∀ x y, T x → T y → R x y → unequal A P x y
def tag (x : σ) (i : ι) :=
  ∃ y, T y ∧ R x y ∧ ¬(P x i ↔ P y i) ∧ ∀ j, A j → q j i → (P x j ↔ P y j)
theorem existsTag (o : wo A q) (h : distinguishes R T A P) (x y : σ)
    (d : T x) (b : T y) (r : R x y) : ∃ i, A i ∧ tag R T A q P x i := by
  have k : ∃ j, A j ∧ ¬(P x j ↔ P y j) := by
    em_cases m : ∃ j, A j ∧ ¬(P x j ↔ P y j)
    · exact m
    · apply False.elim
      apply h x y d b r
      intro j a
      em_cases v : P x j ↔ P y j
      · exact v
      · exact False.elim (m ⟨j,a,v⟩)
  obtain ⟨i,a,f,l⟩ := minOfWF q A o.2.1 o.2.2 _ k
  refine ⟨i,a,y,b,r,f,?_⟩
  intro j u p
  em_cases v : P x j ↔ P y j
  · exact v
  · rcases l j u v with z|z
    · subst j
      exact False.elim (o.1.1 i a p)
    · exact False.elim (asymOfLaw q A o.1 i j a u z p)
def used (I : ι → D σ) (i : ι) (H : History ι σ) (x : σ) :=
  T x ∧ I i x ∧ ¬∃ j y, A j ∧ q j i ∧ H j y ∧ adj R x y
theorem localRule (I : ι → D σ) : Local q A (used R T A q I) := by
  rintro i _ H J h x ⟨u,v,t⟩
  refine ⟨u,v,?_⟩
  rintro ⟨j,y,b,p,k,l⟩
  exact t ⟨j,y,b,p,(h j b p y).mpr k,l⟩

def near (S : D σ) (x : σ) := S x ∨ ∃ y, S y ∧ adj R x y
def subset (X Y : D σ) := ∀ x, X x → Y x
def part (S : D σ) := subset S T ∧ independent R S
def off (S : D σ) (x : σ) := T x ∧ ¬near R S x
def join (S V : D σ) (x : σ) := S x ∨ V x
theorem together (S V : D σ) (m : part R T S) (n : part R (off R T S) V) :
    part R T (join S V) := by
  constructor
  · intro x d
    exact d.elim (m.1 x) (fun b => (n.1 x b).1)
  · rintro x y (h|h) (t|t) r
    · exact m.2 x y h t r
    · exact (n.1 y t).2 (Or.inr ⟨x,h,swap R x y r⟩)
    · exact (n.1 x h).2 (Or.inr ⟨y,t,r⟩)
    · exact n.2 x y h t r
theorem within (S V : D σ) (x : σ) (h : ¬near R (join S V) x) :
    ¬near R S x ∧ ¬near R V x := by
  constructor
  · rintro (b|⟨y,c,d⟩)
    · exact h (Or.inl (Or.inl b))
    · exact h (Or.inr ⟨y,Or.inl c,d⟩)
  · rintro (b|⟨y,c,d⟩)
    · exact h (Or.inl (Or.inr b))
    · exact h (Or.inr ⟨y,Or.inr c,d⟩)
theorem sweep (I : ι → D σ) (o : wo A q) (l : ∀ i, A i → independent R (I i)) :
    ∃ S, part R T S ∧ ∀ x, T x → ¬near R S x → ∀ i, A i → ¬I i x := by
  let H := series q A (used R T A q I)
  let S := fun x => ∃ i, A i ∧ H i x
  have d := solve q A (used R T A q I) o.1 o.2.2 (localRule R T A q I)
  refine ⟨S,⟨?_,?_⟩,?_⟩
  · rintro x ⟨i,a,h⟩
    exact ((d i a x).mp h).1
  · rintro x y ⟨i,a,h⟩ ⟨j,b,k⟩ r
    obtain ⟨_,u,p⟩ := (d i a x).mp h
    obtain ⟨_,v,z⟩ := (d j b y).mp k
    em_cases m : i = j
    · subst j
      exact l i a x y u v r
    · rcases o.2.1 i j a b m with f|f
      · exact z ⟨i,x,a,f,h,swap R x y r⟩
      · exact p ⟨j,y,b,f,k,r⟩
  · intro x t n i a f
    apply n
    left
    refine ⟨i,a,(d i a x).mpr ⟨t,f,?_⟩⟩
    rintro ⟨j,y,b,_,h,r⟩
    exact n (Or.inr ⟨y,⟨j,b,h⟩,r⟩)

def zone (b : Prop) (i : ι) (x : σ) := tag R T A q P x i ∧ (P x i ↔ b)
theorem noEdge (t : thin R) (b : Prop) (i : ι) (x y : σ)
    (h : zone R T A q P b i x) (k : zone R T A q P b i y) (v : R x y) : False := by
  obtain ⟨z,_,l,m,_⟩ := h.1
  have e := t.1 x z y l v
  subst z
  exact m (h.2.trans k.2.symm)
theorem isolated (t : thin R) (b : Prop) (i : ι) :
    independent R (zone R T A q P b i) := by
  rintro x y h k (v|v)
  · exact noEdge R T A q P t b i x y h k v
  · exact noEdge R T A q P t b i y x k h v
theorem maximal (o : wo A q) (t : thin R) (h : distinguishes R T A P) :
    ∃ S, part R T S ∧ ∀ x, T x → near R S x := by
  obtain ⟨U,u,p⟩ := sweep R T A q (zone R T A q P True) o
    (fun i _ => isolated R T A q P t True i)
  obtain ⟨V,v,l⟩ := sweep R (off R T U) A q (zone R T A q P False) o
    (fun i _ => isolated R T A q P t False i)
  let W := join U V
  have j := together R T U V u v
  have k : ∀ x, off R T W x → ∀ y, T y → ¬R x y := by
    rintro x ⟨a,b⟩ y d r
    obtain ⟨i,c,m⟩ := existsTag R T A q P o h x y a d r
    obtain ⟨e,f⟩ := within R U V x b
    em_cases z : P x i
    · exact p x a e i c ⟨m,⟨fun _ => trivial,fun _ => z⟩⟩
    · exact l x ⟨a,e⟩ f i c ⟨m,⟨z,False.elim⟩⟩
  have g : independent R (off R T W) := by
    rintro x y m n (r|r)
    · exact k x m y n.1 r
    · exact k y n x m.1 r
  refine ⟨_,together R T W (off R T W) j ⟨fun _ a => a,g⟩,?_⟩
  intro x m
  em_cases z : near R W x
  · rcases z with a|⟨y,d,r⟩
    · exact Or.inl (Or.inl a)
    · exact Or.inr ⟨y,Or.inl d,r⟩
  · exact Or.inl (Or.inr ⟨m,z⟩)
def rest (S : D σ) (x : σ) := T x ∧ ¬S x
def colors (S V : D σ) := independent R S ∧ independent R V ∧
    independent R (rest (rest T S) V)
def paintable := ∃ S V, colors R T S V
theorem paint (o : wo A q) (t : thin R) (h : distinguishes R T A P) :
    paintable R T := by
  obtain ⟨U,u,p⟩ := maximal R T A q P o t h
  obtain ⟨V,v,l⟩ := maximal R (rest T U) A q P o t (fun x y b c => h x y b.1 c.1)
  refine ⟨U,V,u.2,v.2,?_⟩
  intro x y a b r
  obtain ⟨z,c,m⟩ := (p x a.1.1).resolve_left a.1.2
  obtain ⟨w,d,n⟩ := (l x a.1).resolve_left a.2
  rcases degree R t x y z w r m n with f|f|f
  · exact b.1.2 (f.symm ▸ c)
  · exact b.2 (f.symm ▸ d)
  · exact (v.1 w d).2 (f ▸ c)

#classicism_check degree swap existsTag localRule together within sweep noEdge isolated maximal paint
#classicism_types degree swap existsTag localRule together within sweep noEdge isolated maximal paint
end Classicism.PathColor
