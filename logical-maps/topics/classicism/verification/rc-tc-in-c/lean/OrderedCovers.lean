import LexOrder
namespace Classicism.OrderedCovers
open Blocks Switches MaskTest Support FutureRec LexOrder RegularCut
set_option linter.unusedSectionVars false
variable {ι σ : Type} [Ty ι] [Ty σ]
abbrev Rel (σ : Type) := σ → σ → Prop
variable (A : D ι) (r : Rel ι) (T : D σ) (U : ι → D σ) (L : ι → Rel σ)
def covers := ∀ x, T x → ∃ i, A i ∧ U i x
def before (x y : σ) := ∃ i, A i ∧ U i x ∧
    ∀ j, A j → U j y → r i j ∨ (i = j ∧ L i x y)
theorem laws (k : OrderLaws r A) (f : ∀ i, A i → OrderLaws (L i) (U i)) :
    OrderLaws (before A r U L) T := by
  constructor
  · rintro x _ ⟨i,u,v,h⟩
    exact (h i u v).elim (k.1 i u) (fun a => (f i u).1 x v a.2)
  · rintro x y z _ _ _ ⟨i,d,h,l⟩ ⟨j,m,p,q⟩
    refine ⟨i,d,h,?_⟩
    intro w a s
    rcases l j m p with c|⟨c,g⟩
    · rcases q w a s with b|b
      · exact Or.inl (k.2 i j w d m a c b)
      · exact Or.inl (b.1 ▸ c)
    · subst j
      rcases q w a s with b|⟨b,v⟩
      · exact Or.inl b
      · subst w
        exact Or.inr ⟨rfl,(f i d).2 x y z h p s g v⟩
theorem least (k : Minima r A) (f : ∀ i, A i → Minima (L i) (U i))
    (l : covers A T U) : Minima (before A r U L) T := by
  rintro P ⟨x,t,p⟩
  obtain ⟨i,d,h⟩ := l x t
  obtain ⟨j,b,⟨y,g,e,v⟩,m⟩ := k (fun j => ∃ z, U j z ∧ T z ∧ P z) ⟨i,d,x,h,t,p⟩
  obtain ⟨z,c,⟨u,w⟩,n⟩ := f j b (fun a => T a ∧ P a) ⟨y,g,e,v⟩
  refine ⟨z,u,w,?_⟩
  intro s s' q
  em_cases a : z = s
  · exact Or.inl a
  · right
    refine ⟨j,b,c,?_⟩
    intro i' d' t'
    rcases m i' d' ⟨s,t',s',q⟩ with m'|m'
    · subst i'
      exact Or.inr ⟨rfl,(n s t' ⟨s',q⟩).elim (fun h => False.elim (a h)) id⟩
    · exact Or.inl m'
def assign (K : D (Rel σ) → D (Rel σ)) (i : ι) (x y : σ) :=
    ∃ w, K (wo (U i)) w ∧ w x y
theorem tables (K : D (Rel σ) → D (Rel σ)) (s : Selector K) (i : ι) (a : ordered (U i)) :
    OrderLaws (assign U K i) (U i) ∧ Minima (assign U K i) (U i) := by
  obtain ⟨q,⟨o,c,w⟩,v,h⟩ := s _ a
  have f : ∀ x y, assign U K i x y ↔ q x y := by
    intro x y
    constructor
    · rintro ⟨p,l,j⟩
      rw [h p l] at j
      exact j
    · exact fun j => ⟨q,v,j⟩
  refine ⟨⟨fun x b t => o.1 x b ((f x x).mp t),
      fun x y z b d e t l => (f x z).mpr (o.2 x y z b d e ((f x y).mp t) ((f y z).mp l))⟩,?_⟩
  intro P k
  obtain ⟨x,b,d,l⟩ := minOfWF q _ c w P k
  exact ⟨x,b,d,fun y m p => (l y m p).imp id (f x y).mpr⟩
theorem union (rc : RC (Rel σ)) (o : ordered A) (k : ∀ i, A i → ordered (U i))
    (l : covers A T U) : ordered T := by
  obtain ⟨q,m,c,w⟩ := o
  obtain ⟨K,t⟩ := hasSelector rc
  exact ofMinima _ _ (laws A q T U (assign U K) m (fun i d => (tables U K t i (k i d)).1))
    (least A q T U (assign U K) (minOfWF q A c w) (fun i d => (tables U K t i (k i d)).2) l)

theorem suborder (l : ordered A) (P : D ι) (k : ∀ i, P i → A i) : ordered P := by
  obtain ⟨q,o,c,w⟩ := l
  apply ofMinima P q
  · exact ⟨fun i t => o.1 i (k i t),fun i j z a b d =>
      o.2 i j z (k i a) (k j b) (k z d)⟩
  · rintro V ⟨i,d,v⟩
    obtain ⟨j,_,h,f⟩ := minOfWF _ _ c w (fun j => P j ∧ V j) ⟨i,k i d,d,v⟩
    exact ⟨j,h.1,h.2,fun z t u => f z (k z t) ⟨t,u⟩⟩
variable (g : Prop) (B : Prop → Prop)
def together (b : Prop) := small T (g ∧ ¬b)
theorem viaTruth (l : MaskBasis.base B) :
    covers (fun b => B b ∧ b) (missed T g) (together T g) := by
  intro Y v
  obtain ⟨p,u,d⟩ := compress T g Y v
  obtain ⟨b,f,h,r⟩ := l p u
  have m : (b → p) → (∀ x, Y x → T x ∧ g ∧ ¬p) → ∀ x, Y x → T x ∧ g ∧ ¬b :=
    fun a w x k => ⟨(w x k).1,(w x k).2.1,fun z => (w x k).2.2 (a z)⟩
  exact ⟨b,⟨f,h⟩,modal_K _ _ (modal_K _ _ (nec% m) r) d⟩
theorem up (n : ¬vicinity) (u : g) (rc : RC σ) (p : RC (Rel (D σ)))
    (l : MaskBasis.base B) (w : ordered B)
    (h : ∀ b, B b → b → ordered (together T g b)) : ordered T :=
  lower T g n u rc (union _ _ _ p
    (suborder B w (fun b => B b ∧ b) (fun _ t => t.1))
    (fun b k => h b k.1 k.2) (viaTruth T g B l))
theorem badRegion (n : ¬vicinity) (u : g) (rc : RC σ) (p : RC (Rel (D σ)))
    (l : MaskBasis.base B) (w : ordered B) (h : ¬ordered T) :
    ∃ b : Prop, B b ∧ b ∧ ¬ordered (small T (g ∧ ¬b)) := by
  em_cases d : ∃ b : Prop, B b ∧ b ∧ ¬ordered (small T (g ∧ ¬b))
  · exact d
  · apply False.elim
    apply h
    apply up T g B n u rc p l w
    intro b e f
    em_cases v : ordered (together T g b)
    · exact v
    · exact False.elim (d ⟨b,e,f,v⟩)

#classicism_check laws least tables union suborder viaTruth up badRegion
#classicism_types laws least tables union suborder viaTruth up badRegion
end Classicism.OrderedCovers
