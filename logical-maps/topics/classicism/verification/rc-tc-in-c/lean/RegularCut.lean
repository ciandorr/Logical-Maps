import SetChoices
/- Regularity formulated entirely with represented strict embeddings.
   The candidate cofinal family is given as blocks in a represented well-order. -/
namespace Classicism.RegularCut
open FutureRec Blocks SetChoices
set_option linter.unusedSectionVars false
variable {ι α σ τ : Type} [Ty ι] [Ty α] [Ty σ] [Ty τ]
variable (q : α → α → Prop) (A : α → Prop) (T : τ → Prop)
def good := OrderLaws q A ∧ Chain q A ∧ internalWF q A ∧ setDC q A T

theorem minOfWF (d : Chain q A) (wf : internalWF q A) : Minima q A := by
  rintro P ⟨x,a,p⟩
  let L := fun b => A b ∧ P b ∧ ∀ y, A y → P y → b = y ∨ q b y
  em_cases h : ∃ b, L b
  · exact h
  · have u : ∀ b, A b → ¬P b := by
      apply wf (fun b => ¬P b)
      intro b v ih pb
      apply h
      refine ⟨b,v,pb,?_⟩
      intro y ay py
      em_cases k : b = y
      · exact Or.inl k
      · exact Or.inr ((d b y v ay k).elim id (fun t => False.elim (ih y t py)))
    exact False.elim (u x a p)

theorem asymOfLaw (e : OrderLaws q A) : Asym q A :=
  fun x y a b l r => e.1 x a (e.2 x y x a b a l r)

variable (G : α → σ → Prop)
def tracked :=
  (∀ a, A a → Row (G a)) ∧ (∀ a b x, A a → A b → G a x → G b x → a = b)
def rangeG (x : σ) := ∃ a, A a ∧ G a x
def pushed (x y : σ) := ∃ a b, A a ∧ A b ∧ G a x ∧ G b y ∧ q a b
theorem compareAt (k : tracked A G) (a b : α) (x y : σ) (u : A a) (v : A b)
    (f : G a x) (g : G b y) : pushed q A G x y ↔ q a b := by
  constructor
  · rintro ⟨c,d,h,j,i,l,t⟩
    have e := k.2 a c x u h f i
    have r := k.2 b d y v j g l
    subst c; subst d; exact t
  · exact fun t => ⟨a,b,u,v,f,g,t⟩

theorem rangeLaws (k : tracked A G) (o : OrderLaws q A) :
    OrderLaws (pushed q A G) (rangeG A G) := by
  constructor
  · rintro x ⟨a,u,f⟩ p
    exact o.1 a u ((compareAt q A G k a a x x u u f f).mp p)
  · rintro x y z ⟨a,u,f⟩ ⟨b,v,g⟩ ⟨c,w,h⟩ p r
    exact (compareAt q A G k a c x z u w f h).mpr (o.2 a b c u v w
      ((compareAt q A G k a b x y u v f g).mp p)
      ((compareAt q A G k b c y z v w g h).mp r))

theorem rangeLinear (k : tracked A G) (d : Chain q A) :
    Chain (pushed q A G) (rangeG A G) := by
  rintro x y ⟨a,u,f⟩ ⟨b,v,g⟩ n
  have t : a ≠ b := by
    intro e
    subst b
    obtain ⟨z,_,l⟩ := k.1 a u
    exact n ((l x f).trans (l y g).symm)
  exact (d a b u v t).imp (compareAt q A G k a b x y u v f g).mpr
    (compareAt q A G k b a y x v u g f).mpr

theorem rangeWF (k : tracked A G) (wf : internalWF q A) :
    internalWF (pushed q A G) (rangeG A G) := by
  intro P h
  have v : ∀ a, A a → ∀ x, G a x → P x := by
    apply wf (fun a => ∀ x, G a x → P x)
    intro a u ih x f
    apply h x ⟨a,u,f⟩
    rintro y ⟨b,c,t,l,g,w,p⟩
    have e := k.2 a c x u l f w
    subst c
    exact ih b p y g
  rintro x ⟨a,u,f⟩
  exact v a u x f

variable (L : σ → τ → τ → Prop)
theorem copyGood (c : alphabet T L) (k : tracked A G) (h : good q A T) :
    good (pushed q A G) (rangeG A G) T := by
  have o := rangeLaws q A G k h.1
  have w := rangeWF q A G k h.2.2.1
  refine ⟨o,rangeLinear q A G k h.2.1,w,?_⟩
  apply reorderSets _ _ T q A L G o w (minOfWF q A h.2.1 h.2.2.1)
    (asymOfLaw q A h.1) _ _ c h.2.2.2
  · exact fun _ v => v
  · intro a x y u p r
    obtain ⟨z,_,t⟩ := k.1 a u
    exact (t x p).trans (t y r).symm

/- A bounded strict embedding of a copy into a suborder of the original order
   would yield a point moving down, then an even earlier one by induction. -/
variable (W : α → Prop) (S : σ → σ → Prop) (Z : σ → Prop)
def lower := ∃ b, W b ∧ ∃ F : σ → α → Prop,
  (∀ x, Z x → ∃ y, W y ∧ F x y ∧ q y b) ∧
  (∀ x y a d, Z x → Z y → W a → W d → F x a → F y d → S x y → q a d)

theorem noLower (w : ∀ a, W a → A a) (wf : internalWF q A) (k : tracked A G) :
    ¬lower q W (pushed q A G) (rangeG A G) := by
  rintro ⟨b,u,F,t,e⟩
  let P := fun a => ∀ x y, G a x → W y → F x y → ¬ q y a
  have h : ∀ a, A a → P a := by
    apply wf P
    intro a v ih x y f s g l
    obtain ⟨z,p,_⟩ := k.1 y (w y s)
    have m : rangeG A G z := ⟨y,w y s,p⟩
    obtain ⟨c,d,j,_⟩ := t z m
    exact ih y l z c p d j (e z x c y m ⟨a,v,f⟩ d s j g
      ⟨y,a,w y s,v,p,f,l⟩)
  obtain ⟨x,f,_⟩ := k.1 b (w b u)
  obtain ⟨y,s,g,l⟩ := t x ⟨b,w b u,f⟩
  exact h b (w b u) x y f s g l

variable (r : ι → ι → Prop) (D : ι → Prop) (B : ι → α → Prop)
variable (R : ι → α → σ → Prop) (E : σ → σ → Prop)
theorem regularCut (c : alphabet T L) (ne : ∃ t, T t)
    (e : FutureRec.Equivalence E) (n : NoTransversal E)
    (o : OrderLaws q A) (d : Chain q A) (wf : internalWF q A)
    (s : Split q A r D B) (mark : labelled D B R)
    (out : setDC r D T) (inn : ∀ i, D i → setDC q (B i) T) :
    ∃ S' : σ → σ → Prop, ∃ Z' : σ → Prop, good S' Z' T ∧
      (∀ i, D i → ¬ lower q (B i) S' Z') ∧ Partial E Z' ∧ ∃ x, ∀ y, Z' y → ¬ E x y := by
  have m := closeSum q A T r D B L R c mark s out inn
  obtain ⟨t,f⟩ := ne
  have dc := taggedOrdinary q A T L c t f m
  obtain ⟨H,h,a,p,z,g⟩ := extendByDC q A E (fun _ => False) (fun _ _ => True)
    e n d (fun _ _ j => False.elim j) (fun _ _ x => ⟨x,trivial,e.1 x⟩) wf dc
  have k : tracked A H := ⟨h,fun x y v u w l j => (a.2 x y v v u w l j (e.1 v)).1⟩
  have b : ∀ x, rangeG A H x → pool (fun _ => False) A H x := fun _ r' => Or.inr r'
  exact ⟨_,_,copyGood q A T H L c k ⟨o,d,wf,m⟩,
    fun i di => noLower q A H (B i) (s.2.1 i · di) wf k,
    fun x y v w => p x y (b x v) (b y w),z,fun y v => g y (b y v)⟩

#classicism_check minOfWF asymOfLaw compareAt rangeLaws rangeLinear rangeWF copyGood noLower regularCut
#classicism_types minOfWF asymOfLaw compareAt rangeLaws rangeLinear rangeWF copyGood noLower regularCut
end Classicism.RegularCut
