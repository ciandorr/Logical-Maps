import Protected
import Blocks
namespace Classicism.ClassLabels
open FinHist FailedCell PersistentChain FutureRec
set_option linter.unusedSectionVars false
variable {ι σ β : Type} [Ty ι] [Ty σ] [Ty β]
variable (R : σ → Pred σ) (K : Pred σ → Pred σ) (A : Pred ι) (L : ι → Pred σ) (p : Prop)
def names (i : ι) (x : σ) := A i ∧ ∀ z, L i z ↔ R x z
def coversClass (x : σ) := ∃ i, names R A L i x
def protectedAt := ∀ x i j, names R A L i x → names R A L j x →
  □ (p → ∀ z, L i z ↔ L j z)
def request (i : ι) (z : σ) := p ∧ L i z
def picked (y : σ) := ∃ i, names R A L i y ∧ K (request L p i) y
theorem relabel (e : equivR R) (i : ι) (x y : σ) (h : names R A L i x) (c : R x y) :
    names R A L i y :=
  ⟨h.1, fun z => (h.2 z).trans
    ⟨e.2.2 y x z (e.2.1 _ _ c),e.2.2 x y z c⟩⟩
theorem common (b : protectedAt R A L p) (x : σ) (i j : ι)
    (h : names R A L i x) (k : names R A L j x) :
    request L p i = request L p j :=
  intensionality _ _ (modal_K _ _ (nec% (show (p → ∀ z, L i z ↔ L j z) →
    ∀ z, request L p i z ↔ request L p j z from fun m z =>
      ⟨fun a => ⟨a.1,(m a.1 z).mp a.2⟩,fun a => ⟨a.1,(m a.1 z).mpr a.2⟩⟩))
    (b x i j h k))
theorem represented (e : equivR R) (s : Selector K) (w : p) (x : σ)
    (h : coversClass R A L x) : ∃ y, R x y ∧ picked R K A L p y := by
  obtain ⟨i,a⟩ := h
  obtain ⟨y,j,t,_⟩ := s (request L p i) ⟨x,w,(a.2 x).mpr (e.1 x)⟩
  have c := (a.2 y).mp j.2
  exact ⟨y,c,i,relabel R A L e i x y a c,t⟩
theorem canonical (e : equivR R) (s : Selector K) (w : p) (b : protectedAt R A L p) :
    single R (picked R K A L p) := by
  rintro x y ⟨i,a,h⟩ ⟨j,d,k⟩ c
  have u := relabel R A L e i x y a c
  rw [common R A L p b y i j u d] at h
  obtain ⟨_,_,_,r⟩ := s (request L p j) ⟨y,w,(d.2 y).mpr (e.1 y)⟩
  exact (r x h).trans (r y k).symm
theorem transversal (e : equivR R) (s : Selector K) (w : p)
    (b : protectedAt R A L p) (t : ∀ x, coversClass R A L x) :
    TCFor R := by
  refine ⟨picked R K A L p,?_⟩
  intro x
  obtain ⟨y,k,l⟩ := represented R K A L p e s w x (t x)
  exact ⟨y,k,l,fun z d => canonical R K A L p e s w b y z l d.2
    (e.2.2 y x z (e.2.1 _ _ k) d.1)⟩
variable (J : ι → Pred σ)
def saturation (i : ι) (x : σ) := ∃ y, J i y ∧ R y x
def reaches (x : σ) := ∃ i, A i ∧ (∃ y, J i y) ∧ ∀ y, J i y → R x y
theorem saturated (e : equivR R) (x : σ) (w : reaches R A J x) :
    coversClass R A (saturation R J) x := by
  obtain ⟨i,d,⟨y,h⟩,v⟩ := w
  refine ⟨i,d,fun z => ⟨?_,?_⟩⟩
  · rintro ⟨a,b,c⟩
    exact e.2.2 _ _ _ (v _ b) c
  · exact fun k => ⟨y,h,e.2.2 _ _ _ (e.2.1 _ _ (v y h)) k⟩
variable (q : β → Pred β) (D : Pred β) (V : β → Pred ι)
    (M : β → ι → Pred σ) (B : β → Pred Prop)
def earliest (x : σ) (a : β) :=
  D a ∧ coversClass R (V a) (M a) x ∧
    ∀ b, D b → coversClass R (V b) (M b) x → a = b ∨ q a b
def masks := ∀ a, D a → ∃ r, r ∧ B a r ∧ protectedAt R (V a) (M a) r ∧
  ∀ p, B a p → p = r
def firstValues (x : σ) := ∃ a, earliest R q D V M x a ∧
    ∃ r, B a r ∧ picked R K (V a) (M a) r x
theorem along (e : equivR R) (x y : σ) (c : R x y) (h : coversClass R A L x) :
    coversClass R A L y := h.elim fun i k => ⟨i,relabel R A L e i x y k c⟩
theorem sameFirst (e : equivR R) (x y : σ) (c : R x y) (a : β)
    (h : earliest R q D V M x a) : earliest R q D V M y a :=
  ⟨h.1,along R _ _ e x y c h.2.1,
    fun b d k => h.2.2 b d (along R _ _ e y x (e.2.1 _ _ c) k)⟩
theorem firstUnique (k : Blocks.Asym q D) (x : σ) (a b : β)
    (m : earliest R q D V M x a) (n : earliest R q D V M x b) : a = b :=
  (m.2.2 _ n.1 n.2.1).elim id fun h =>
    (n.2.2 _ m.1 m.2.1).elim Eq.symm fun t => False.elim (k a b m.1 n.1 h t)
theorem selected (e : equivR R) (s : Selector K) (k : Blocks.Asym q D)
    (l : masks R D V M B) : single R (firstValues R K q D V M B) := by
  rintro x y ⟨a,h,p,t,i⟩ ⟨b,j,r,w,f⟩ c
  have v := firstUnique R q D V M k y a b (sameFirst R q D V M e x y c a h) j
  subst b
  obtain ⟨z,g',_,m,o⟩ := l a h.1
  rw [o p t] at i
  rw [o r w] at f
  exact canonical R K _ _ z e s g' m x y i f c
theorem union (e : equivR R) (s : Selector K) (k : Blocks.Asym q D)
    (j : Blocks.Minima q D) (l : masks R D V M B)
    (w : ∀ x, ∃ a, D a ∧ coversClass R (V a) (M a) x) : TCFor R := by
  refine ⟨firstValues R K q D V M B,?_⟩
  intro x
  obtain ⟨a,d,u,h⟩ := j (fun b => coversClass R (V b) (M b) x) (w x)
  obtain ⟨r,m,b,_⟩ := l a d
  obtain ⟨y,t,v⟩ := represented R K _ _ r e s m x u
  have f : firstValues R K q D V M B y :=
    ⟨a,sameFirst R q D V M e x y t _ ⟨d,u,h⟩,r,b,v⟩
  exact ⟨y,t,f,fun z c => selected R K _ _ _ _ _ e s k l y z f c.2
    (e.2.2 _ _ _ (e.2.1 _ _ t) c.1)⟩
theorem assemble (e : equivR R) (s : Selector K) (k : Blocks.Asym q D)
    (j : Blocks.Minima q D) (t : RC Prop)
    (h : ∀ a, D a → ∃ r, r ∧ protectedAt R (V a) (M a) r)
    (w : ∀ x, ∃ a, D a ∧ coversClass R (V a) (M a) x) : TCFor R := by
  obtain ⟨Z,b⟩ := hasSelector t
  let Y := fun a r => r ∧ protectedAt R (V a) (M a) r
  apply union R K q D V M (fun a => Z (Y a)) e s k j _ w
  intro a d
  obtain ⟨r,g,v,l⟩ := b (Y a) (h a d)
  exact ⟨r,g.1,v,g.2,l⟩
#classicism_check relabel common represented canonical transversal saturated along sameFirst firstUnique selected union assemble
#classicism_types relabel common represented canonical transversal saturated along sameFirst firstUnique selected union assemble
end Classicism.ClassLabels
