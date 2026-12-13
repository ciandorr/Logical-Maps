import FutureRec
import FailedCell
namespace Classicism.Protected
open FinHist FailedCell PersistentChain FutureRec
set_option linter.unusedSectionVars false
variable {σ : Type} [Ty σ]
abbrev Patch (σ : Type) := σ → Pred Prop
def total (G : Patch σ) := ∀ x, ∃ p, G x p ∧ p
variable (R : σ → Pred σ) (G : Patch σ)
def coherent := ∀ x y, R x y → ∀ p q : Prop, G x p → p → G y q → q →
    □ (p ∧ q → Q R x y)
def fragment (q : Prop) (x y : σ) := □ (q → Q R x y)
theorem self (q : Prop) (x : σ) : fragment R q x x :=
  nec% (show q → Q R x x from fun _ _ => Iff.rfl)
theorem implies (e : equivR R) (q : Prop) (w : q) (x y : σ)
    (u : fragment R q x y) : R x y :=
  (box_elim u w y).mpr (e.1 y)
theorem exchange (q : Prop) (x y : σ) (u : fragment R q x y) :
    fragment R q x = fragment R q y := by
  have z : fragment R q x y → ∀ a, fragment R q x a ↔ fragment R q y a := by
    intro t a
    constructor
    · exact modal_K _ _ (modal_K _ _ (nec% (show (q → Q R x y) →
        (q → Q R x a) → q → Q R y a from fun b c h i => (b h i).symm.trans (c h i))) t)
    · exact modal_K _ _ (modal_K _ _ (nec% (show (q → Q R x y) →
        (q → Q R y a) → q → Q R x a from fun b c h i => (b h i).trans (c h i))) t)
  exact intensionality _ _ (modal_K _ _ (nec% z) (modal_four _ u))

def fits (r : Prop) (x : σ) := r ∧ ∃ p, G x p ∧ p ∧ □ (r → p)
def available (x : σ) (r : Prop) := ∃ y, R x y ∧ fits G r y
theorem agree (h : coherent R G) (r : Prop) (x y : σ) (k : R x y)
    (a : fits G r x) (b : fits G r y) : fragment R r x y := by
  obtain ⟨_,p,u,v,w⟩ := a
  obtain ⟨_,q,i,j,l⟩ := b
  exact modal_K _ _ (modal_K _ _ (modal_K _ _ (nec% (show
    (p ∧ q → Q R x y) → (r → p) → (r → q) → r → Q R x y from
    fun f s t d => f ⟨s d,t d⟩)) (h x y k p q u v i j)) w) l
theorem sameDom (e : equivR R) (x y : σ) (u : R x y) (r : Prop) :
    available R G x r → available R G y r := by
  rintro ⟨z,v,w⟩
  exact ⟨z,e.2.2 _ _ _ (e.2.1 _ _ u) v,w⟩

def assigned (A : Patch σ) :=
  (∀ x, ∃ r, A x r ∧ available R G x r) ∧
  ∀ x y, R x y → ∀ r s, A x r → A y s → r = s
def take (A : Patch σ) (K : Pred σ → Pred σ) (y : σ) :=
  ∃ a x r, A a r ∧ R a x ∧ fits G r x ∧ K (fragment R r x) y ∧ fragment R r x y

theorem output (e : equivR R) (h : coherent R G) (rc : RC σ)
    (A : Patch σ) (a : assigned R G A) : TCFor R := by
  obtain ⟨K,t⟩ := hasSelector rc
  refine ⟨take R G A K,?_⟩
  intro u
  obtain ⟨r,b,x,w,f⟩ := a.1 u
  obtain ⟨y,l,i,j⟩ := t (fragment R r x) ⟨x,self R r x⟩
  refine ⟨y,e.2.2 _ _ _ w (implies _ e r f.1 _ _ l),⟨u,x,r,b,w,f,i,l⟩,?_⟩
  rintro z ⟨d,v,m,s,q,o,g,c,k⟩
  have mz := implies _ e s g.1 _ _ k
  have um := e.2.2 _ _ _ d (e.2.1 _ _ mz)
  have uv := e.2.2 _ _ _ um (e.2.1 _ _ o)
  have xm := e.2.2 _ _ _ (e.2.1 _ _ w) um
  have rs := a.2 u v uv r s b q
  rw [← rs] at g c
  rw [← exchange R r x m (agree R G h r x m xm f g)] at c
  exact (j z c).symm
def first (B : Pred Prop) (W : Prop → Pred Prop) (D : Pred Prop) (r : Prop) :=
  B r ∧ D r ∧ ∀ s, B s → D s → s = r ∨ W r s
def basis (B : Pred Prop) (W : Prop → Pred Prop) :=
  (∀ p : Prop, p → ∃ r, B r ∧ r ∧ □ (r → p)) ∧
  (∀ D, (∃ r, B r ∧ D r) → ∃ r, first B W D r) ∧
  ∀ r s, B r → B s → W r s → ¬W s r
def least (B : Pred Prop) (W : Prop → Pred Prop) (x : σ) := first B W (available R G x)
theorem ranked (e : equivR R) (t : total G) (B : Pred Prop) (W : Prop → Pred Prop)
    (b : basis B W) : assigned R G (least R G B W) := by
  constructor
  · intro x
    obtain ⟨p,o,u⟩ := t x
    obtain ⟨r,d,l,k⟩ := b.1 p u
    obtain ⟨s,q⟩ := b.2.1 (available R G x) ⟨r,d,x,e.1 x,l,p,o,u,k⟩
    exact ⟨s,q,q.2.1⟩
  · intro x y a r s i j
    rcases j.2.2 r i.1 (sameDom _ _ e x y a r i.2.1) with k|k
    · exact k
    · rcases i.2.2 s j.1 (sameDom _ _ e y x (e.2.1 _ _ a) s j.2.1) with z|z
      · exact z.symm
      · exact False.elim (b.2.2 _ _ j.1 i.1 k z)
theorem ofBasis (e : equivR R) (t : total G) (h : coherent R G) (rc : RC σ)
    (B : Pred Prop) (W : Prop → Pred Prop) (b : basis B W) : TCFor R :=
  output _ _ e h rc _ (ranked _ _ e t B W b)

def down (D : Pred Prop) := (∃ r, D r) ∧ (∀ r, D r → r) ∧
    ∀ r s : Prop, D r → s → □ (s → r) → D s
def uniform (F : Pred Prop → Pred Prop) :=
  (∀ D, down D → ∃ r, F D r ∧ D r) ∧
  ∀ D E, down D → down E → (∀ r, D r ↔ E r) → ∀ r s, F D r → F E s → r = s
theorem domain (e : equivR R) (t : total G) (x : σ) : down (available R G x) := by
  obtain ⟨r,a,b⟩ := t x
  refine ⟨⟨r,x,e.1 x,b,r,a,b,nec% (show r → r from id)⟩,?_,?_⟩
  · rintro s ⟨_,_,u,_⟩
    exact u
  · rintro s q ⟨y,w,_,p,i,j,h⟩ v m
    exact ⟨y,w,v,p,i,j,modal_K _ _ (modal_K _ _ (nec% (show
      (s → p) → (q → s) → q → p from fun f g z => f (g z))) h) m⟩
theorem ofDown (e : equivR R) (t : total G) (h : coherent R G) (rc : RC σ)
    (F : Pred Prop → Pred Prop) (f : uniform F) : TCFor R := by
  apply output R G e h rc (fun x => F (available R G x))
  exact ⟨fun x => f.1 _ (domain R G e t x),fun x y u =>
    f.2 _ _ (domain R G e t x) (domain R G e t y)
      (fun r => ⟨sameDom _ _ e x y u r,sameDom _ _ e y x (e.2.1 _ _ u) r⟩)⟩

def protection (T : Pred σ) (x : σ) (p : Prop) := ∃ a, T a ∧ R x a ∧ p = Q R x a
theorem equipped (e : equivR R) (h : TCFor R) :
    ∃ H, total H ∧ coherent R H := by
  obtain ⟨T,t⟩ := h
  refine ⟨protection R T,?_,?_⟩
  · intro x
    obtain ⟨a,r,k,_⟩ := t x
    exact ⟨_,⟨a,k,r,rfl⟩,fun z =>
      ⟨e.2.2 a x z (e.2.1 _ _ r),e.2.2 x a z r⟩⟩
  · rintro x y u _ _ ⟨a,d,v,rfl⟩ _ ⟨b,i,j,rfl⟩ _
    obtain ⟨_,_,_,w⟩ := t x
    have m := (w a ⟨v,d⟩).symm.trans (w b ⟨e.2.2 _ _ _ u j,i⟩)
    rw [m]
    exact nec% (show Q R x b ∧ Q R y b → Q R x y from
      fun k z => (k.1 z).trans (k.2 z).symm)

def split (x y : σ) := ∃ p q, G x p ∧ p ∧ G y q ∧ q ∧ ◇ (p ∧ q ∧ ¬ Q R x y)
theorem either (e : equivR R) (t : total G) (rc : RC σ)
    (B : Pred Prop) (W : Prop → Pred Prop) (b : basis B W)
    (h : ¬TCFor R) : ∃ x y, R x y ∧ split R G x y := by
  em_cases k : ∃ x y, R x y ∧ split R G x y
  · exact k
  · apply False.elim
    apply h
    apply ofBasis R G e t _ rc B W b
    intro x y u p q i j l m
    em_cases z : □ (p ∧ q → Q R x y)
    · exact z
    · have a : ¬ (p ∧ q → Q R x y) → p ∧ q ∧ ¬ Q R x y := by
        intro f
        em_cases c : p ∧ q
        · exact ⟨c.1,c.2,fun w => f (fun _ => w)⟩
        · exact False.elim (f (fun w => False.elim (c w)))
      exact False.elim (k ⟨x,y,u,p,q,i,j,l,m,dia_mono _ _ (nec% a)
        (dia_not_of_not_box _ z)⟩)

#classicism_check self implies exchange agree sameDom output ranked ofBasis domain ofDown equipped either
#classicism_types self implies exchange agree sameDom output ranked ofBasis domain ofDown equipped either
end Classicism.Protected
