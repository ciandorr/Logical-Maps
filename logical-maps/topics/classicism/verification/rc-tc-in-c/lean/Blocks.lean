import FutureRec

/- Choice by blocks in C. The request may depend on any current predecessor
   values, but it must respect CURRENT agreement there. -/
namespace Classicism.Blocks
open FutureRec
set_option linter.unusedSectionVars false
variable {ι α σ : Type} [Ty ι] [Ty α] [Ty σ]
variable (q : α → α → Prop) (A : α → Prop) (U : α → (α → σ → Prop) → σ → Prop)

def Local := ∀ x, A x → ∀ H J, (∀ y, A y → q y x → ∀ z, H y z ↔ J y z) →
  ∀ v, U x H v → U x J v
def Serial := ∀ x, A x → ∀ H, ∃ v, U x H v
def Works (H : α → σ → Prop) := ∀ x, A x → Row (H x) ∧ ∀ v, H x v → U x H v
def DC (q : α → α → Prop) (A : α → Prop) (σ : Type) :=
  ∀ U : α → (α → σ → Prop) → σ → Prop, Local q A U → Serial A U →
    ∃ H, Works A U H

theorem fromAccessible (a : ∀ x, A x → accessible q x) (rc : RC σ)
    (ne : ∃ v : σ, v = v) : DC q A σ := by
  intro V loc ser
  let W := fun x H v => A x → V x H v
  have h : ∀ x H, ∃ v, W x H v := by
    intro x H
    em_cases t : A x
    · obtain ⟨v,b⟩ := ser x t H
      exact ⟨v,fun _ => b⟩
    · exact ne.elim fun v _ => ⟨v,fun b => False.elim (t b)⟩
  obtain ⟨G,hG⟩ := dependentChoice _ W (nec% (trimInduction q)) rc h
  refine ⟨G,?_⟩
  intro x ax
  refine ⟨(hG x).1,fun v hv => loc x ax _ G ?_ _ ((hG x).2 v hv ax)⟩
  exact fun y ay l z => ⟨fun t => t.2,fun t => ⟨⟨l,a y ay⟩,t⟩⟩

variable (r : ι → ι → Prop) (D : ι → Prop) (B : ι → α → Prop)
def Split := (∀ x, A x → ∃ i, D i ∧ B i x) ∧
  (∀ i x, D i → B i x → A x) ∧
  (∀ i j x, D i → D j → B i x → B j x → i = j) ∧
  (∀ i j x y, D i → D j → B i x → B j y → q y x → i ≠ j → r j i)

def total (L : ι → (α → σ → Prop) → Prop) (x : α) (v : σ) :=
  ∃ j, D j ∧ B j x ∧ ∃ F, L j F ∧ F x v

def paste (i : ι) (L : ι → (α → σ → Prop) → Prop) (H : α → σ → Prop) (x : α) (v : σ) :=
  (B i x ∧ H x v) ∨ (¬ B i x ∧ total D B L x v)

def innerRule (i : ι) (L : ι → (α → σ → Prop) → Prop) (x : α)
    (H : α → σ → Prop) (v : σ) := U x (paste D B i L H) v
def outerRule (i : ι) (L : ι → (α → σ → Prop) → Prop) := Works (B i) (innerRule U D B i L)

theorem innerLocal (s : Split q A r D B) (h : Local q A U) (i : ι) (d : D i) (L) :
    Local q (B i) (innerRule U D B i L) := by
  intro x bx H J k
  apply h x (s.2.1 i x d bx)
  intro y _ l v
  exact ⟨fun t => t.elim (fun p => Or.inl ⟨p.1,(k y p.1 l v).mp p.2⟩) Or.inr,
    fun t => t.elim (fun p => Or.inl ⟨p.1,(k y p.1 l v).mpr p.2⟩) Or.inr⟩

theorem outerLocal (s : Split q A r D B) (h : Local q A U) :
    Local r D (outerRule U D B) := by
  intro i di L M k H t x bx
  refine ⟨(t x bx).1,fun v hv => h x (s.2.1 i x di bx) (paste D B i L H)
    (paste D B i M H) ?_ _ ((t x bx).2 v hv)⟩
  intro y ay l w
  constructor
  · rintro (p | ⟨n,j,dj,by',F,g,f⟩)
    · exact Or.inl p
    · have u := s.2.2.2 i j x y di dj bx by' l (fun e => n (e.symm ▸ by'))
      exact Or.inr ⟨n,j,dj,by',F,(k j dj u F).mp g,f⟩
  · rintro (p | ⟨n,j,dj,by',F,g,f⟩)
    · exact Or.inl p
    · have u := s.2.2.2 i j x y di dj bx by' l (fun e => n (e.symm ▸ by'))
      exact Or.inr ⟨n,j,dj,by',F,(k j dj u F).mpr g,f⟩

theorem isRow (s : Split q A r D B) (L : ι → (α → σ → Prop) → Prop)
    (k : ∀ i, D i → Row (L i)) (i : ι) (di : D i) (F) (f : L i F)
    (x : α) (bx : B i x) (v : σ) : total D B L x v ↔ F x v := by
  constructor
  · rintro ⟨j,dj,by',G,g,p⟩
    have t := s.2.2.1 i j x di dj bx by'
    subst j
    obtain ⟨z,_,u⟩ := k i di
    have e := (u _ g).trans (u _ f).symm
    exact e ▸ p
  · exact fun p => ⟨i,di,bx,F,f,p⟩

theorem combine (s : Split q A r D B) (h : Local q A U)
    (L : ι → (α → σ → Prop) → Prop) (w : Works D (outerRule U D B) L) :
    Works A U (total D B L) := by
  intro x ax
  obtain ⟨i,di,bx⟩ := s.1 x ax
  obtain ⟨F,f,_⟩ := (w i di).1
  have k := isRow q A r D B s L (fun j dj => (w j dj).1) i di F f
  have t := (w i di).2 F f x bx
  constructor
  · obtain ⟨z,a,u⟩ := t.1
    exact ⟨z,(k x bx z).mpr a,fun y hy => u _ ((k x bx y).mp hy)⟩
  · intro v hv
    apply h x ax (paste D B i L F) _ _ v (t.2 _ ((k x bx v).mp hv))
    intro y _ _ b
    em_cases e : B i y
    · exact ⟨fun a => a.elim (fun p => (k y e b).mpr p.2)
        (fun p => False.elim (p.1 e)),fun a => Or.inl ⟨e,(k y e b).mp a⟩⟩
    · exact ⟨fun a => a.elim (fun p => False.elim (e p.1)) (fun p => p.2),
        fun a => Or.inr ⟨e,a⟩⟩

theorem byBlocks (s : Split q A r D B) (out : DC r D (α → σ → Prop))
    (inn : ∀ i, D i → DC q (B i) σ) : DC q A σ := by
  intro V h ser
  have v : Serial D (outerRule V D B) := by
    intro i di L
    apply inn i di _ (innerLocal q A V r D B s h i di L)
    exact fun x bx H => ser x (s.2.1 i x di bx) (paste D B i L H)
  obtain ⟨L,w⟩ := out _ (outerLocal q A V r D B s h) v
  exact ⟨_,combine q A V r D B s h L w⟩

theorem shrink (Z : α → Prop) (e : ∀ x, Z x → A x) (ne : ∃ v : σ, v = v)
    (d : DC q A σ) : DC q Z σ := by
  intro V h s
  let W := fun x H v => Z x → V x H v
  have l : Local q A W := fun x _ H J k v w z =>
    h x z H J (fun y zy => k y (e _ zy)) v (w z)
  have u : Serial A W := by
    intro x _ H
    em_cases z : Z x
    · obtain ⟨v,p⟩ := s x z H
      exact ⟨v,fun _ => p⟩
    · exact ne.elim fun v _ => ⟨v,fun t => False.elim (z t)⟩
  obtain ⟨H,t⟩ := d W l u
  exact ⟨H,fun x z => ⟨(t x (e _ z)).1,fun v w => (t x (e _ z)).2 v w z⟩⟩

theorem empty (z : ∀ x, ¬A x) : DC q A σ :=
  fun _ _ _ => ⟨fun _ _ => False,fun x a => False.elim (z x a)⟩

def OrderLaws := (∀ x, A x → ¬q x x) ∧
  (∀ x y z, A x → A y → A z → q x y → q y z → q x z)
def cone (a x : α) := A x ∧ (x = a ∨ q x a)
def past (a x : α) := A x ∧ q x a

theorem onTop (o : OrderLaws q A) (a : α) (aa : A a) (d : DC q (past q A a) σ) :
    DC q (cone q A a) σ := by
  intro V h s
  have e : ∀ x, past q A a x → cone q A a x := fun _ z => ⟨z.1,Or.inr z.2⟩
  have l : Local q (past q A a) V := by
    intro x t H J k
    apply h x (e x t)
    exact fun y u v => k y ⟨u.1,o.2 y x a u.1 t.1 aa v t.2⟩ v
  obtain ⟨H,w⟩ := d V l (fun x t => s x (e _ t))
  obtain ⟨b,vb⟩ := s a ⟨aa,Or.inl rfl⟩ H
  let J := fun (x : α) (v : σ) => (x = a ∧ v = b) ∨ (x ≠ a ∧ H x v)
  have f : ∀ y, q y a → ∀ v, H y v ↔ J y v := by
    intro y t v
    have n : y ≠ a := fun g => o.1 a aa (g ▸ t)
    exact ⟨fun v' => Or.inr ⟨n,v'⟩,fun p => p.elim
      (fun b' => False.elim (n b'.1)) (fun u => u.2)⟩
  have g : ∀ v, J a v → v = b := fun _ j => j.elim (fun p => p.2)
    (fun p => False.elim (p.1 rfl))
  refine ⟨J,?_⟩
  intro x u
  rcases u.2 with k | t
  · subst x
    refine ⟨⟨b,Or.inl ⟨rfl,rfl⟩,g⟩,?_⟩
    intro v hv
    rw [g v hv]
    exact h a u H J (fun y _ p => f y p) b vb
  · have m := w x ⟨u.1,t⟩
    obtain ⟨z,hz,p⟩ := m.1
    refine ⟨⟨z,(f x t z).mp hz,fun v j => p _ ((f x t v).mpr j)⟩,?_⟩
    intro v hv
    exact h x u H J (fun y l' b' => f y (o.2 y x a l'.1 u.1 aa b' t))
      v (m.2 _ ((f x t v).mpr hv))

def Minima := ∀ P : ι → Prop, (∃ i, D i ∧ P i) →
  ∃ i, D i ∧ P i ∧ ∀ j, D j → P j → i = j ∨ r i j
def Asym := ∀ i j, D i → D j → r i j → ¬r j i
variable (N : ι → α → Prop)
def Unique := ∀ i x y, D i → N i x → N i y → x = y
def Reaches := ∀ x, A x → ∃ i, D i ∧ N i x
def hits (i : ι) (x : α) := ∃ y, A y ∧ N i y ∧ (x = y ∨ q x y)
def slice (i : ι) (x : α) := A x ∧ hits q A N i x ∧
  ∀ j, D j → hits q A N j x → i = j ∨ r i j

theorem splitByFirst (o : OrderLaws q A) (m : Minima r D) (asym : Asym r D)
    (c : Reaches A D N) : Split q A r D (slice q A r D N) := by
  refine ⟨?_,fun _ _ _ v => v.1,?_,?_⟩
  · intro x ax
    obtain ⟨i,t,k⟩ := c _ ax
    obtain ⟨j,d,h,l⟩ := m (fun j => hits q A N j x) ⟨i,t,x,ax,k,Or.inl rfl⟩
    exact ⟨j,d,ax,h,l⟩
  · intro i j x di dj u v
    exact (u.2.2 j dj v.2.1).elim id fun a =>
      (v.2.2 i di u.2.1).elim Eq.symm fun b => False.elim (asym i j di dj a b)
  · intro i j x y di _ u v l ne
    obtain ⟨z,az,k,p⟩ := u.2.1
    have h : q y z := p.elim (fun e => e ▸ l) (o.2 y x z v.1 u.1 az l)
    exact (v.2.2 i di ⟨z,az,k,Or.inr h⟩).elim (fun e => False.elim (ne e.symm)) id

theorem assemble (o : OrderLaws q A) (m : Minima r D) (asym : Asym r D)
    (c : Reaches A D N) (u : Unique D N) (ne : ∃ v : σ, v = v)
    (out : DC r D (α → σ → Prop)) (each : ∀ a, A a → DC q (cone q A a) σ) :
    DC q A σ := by
  apply byBlocks q A r D _ (splitByFirst q A r D N o m asym c) out
  intro i di
  em_cases t : ∃ z, A z ∧ N i z
  · obtain ⟨z,az,n⟩ := t
    refine shrink q _ _ ?_ ne (each z az)
    intro x h
    obtain ⟨y,_,ny,p⟩ := h.2.1
    exact ⟨h.1,(u i y z di ny n) ▸ p⟩
  · apply empty
    intro x h
    obtain ⟨y,ay,n,_⟩ := h.2.1
    exact t ⟨y,ay,n⟩

theorem reorder (o : OrderLaws q A) (wf : internalWF q A) (m : Minima r D)
    (asym : Asym r D) (c : Reaches A D N) (u : Unique D N)
    (ne : ∃ v : σ, v = v) (out : DC r D (α → σ → Prop)) :
    DC q A σ := by
  apply assemble q A r D N o m asym c u ne out
  apply wf (fun a => DC q (cone q A a) σ)
  intro a aa ih
  apply onTop q A o a aa
  have v : OrderLaws q (past q A a) :=
    ⟨fun x t => o.1 x t.1, fun x y z b d e => o.2 x y z b.1 d.1 e.1⟩
  apply assemble q (past q A a) r D N v m asym (fun x b => c x b.1) u ne out
  intro x hx
  exact shrink q _ _ (fun _ b => ⟨b.1.1,b.2⟩) ne (ih x hx.2)

theorem reorderAccessible (o : OrderLaws q A) (wf : internalWF q A) (m : Minima r D)
    (asym : Asym r D) (c : Reaches A D N) (u : Unique D N)
    (ne : ∃ v : σ, v = v) (acc : ∀ i, D i → accessible r i)
    (rc : RC (α → σ → Prop)) :
    DC q A σ :=
  reorder q A r D N o wf m asym c u ne
    (fromAccessible r D acc rc ⟨fun _ _ => False,rfl⟩)

variable (E : σ → σ → Prop) (P : σ → Prop) (C : α → σ → Prop)

def eligible (x : α) (H : α → σ → Prop) := avoid E P A C x (cut q H x)
def request (x : α) (H : α → σ → Prop) (v : σ) :=
  eligible q A E P C x H v ∨ ¬∃ w, eligible q A E P C x H w

theorem eligibleLocal : Local q A (eligible q A E P C) := by
  intro x _ H J k v h
  exact ⟨h.1,h.2.1,fun b y d w => h.2.2 b y d ⟨w.1,(k b d w.1 y).mpr w.2⟩⟩

theorem requestLocal : Local q A (request q A E P C) := by
  intro x ax H J k v w
  exact w.elim (fun p => Or.inl (eligibleLocal q A E P C x ax H J k v p))
    (fun n => Or.inr fun s => s.elim fun z t => n ⟨z,eligibleLocal q A E P C x ax J H
      (fun b d l y => (k b d l y).symm) z t⟩)

theorem requestSerial (ne : ∃ v : σ, v = v) : Serial A (request q A E P C) := by
  intro x _ H
  em_cases t : ∃ w, eligible q A E P C x H w
  · exact t.elim fun z k => ⟨z,Or.inl k⟩
  · exact ne.elim fun z _ => ⟨z,Or.inr t⟩

def success (H : α → σ → Prop) (x : α) (v : σ) :=
  H x v ∧ eligible q A E P C x H v

theorem successSep (e : FutureRec.Equivalence E) (d : Chain q A)
    (H : α → σ → Prop) (h : Works A (request q A E P C) H) :
    Separates E P A C (success q A E P C H) := by
  refine ⟨fun _ _ _ t => ⟨t.2.1,t.2.2.1⟩,?_⟩
  intro x y v w ax ay a b p
  em_cases n : x = y
  · subst y
    obtain ⟨z,_,u⟩ := (h x ax).1
    exact ⟨rfl,(u v a.1).trans (u w b.1).symm⟩
  · rcases d x y ax ay n with l|l
    · exact False.elim (b.2.2.2 x v ax ⟨l,a.1⟩ (e.2.1 _ _ p))
    · exact False.elim (a.2.2.2 y w ay ⟨l,b.1⟩ p)

theorem noFailure (e : FutureRec.Equivalence E) (n : NoTransversal E)
    (d : Chain q A) (p : Partial E P) (c : ∀ a, A a → Cover E (C a))
    (wf : internalWF q A) (H : α → σ → Prop) (h : Works A (request q A E P C) H) :
    ∀ x, A x → ∀ v, H x v → eligible q A E P C x H v := by
  let G := success q A E P C H
  have t := poolPartial E P A C G e p (successSep q A E P C e d H h)
  have u := leftover E _ n t
  apply wf (fun x => ∀ v, H x v → eligible q A E P C x H v)
  intro x ax ih v hv
  rcases (h x ax).2 v hv with w | m
  · exact w
  · obtain ⟨z,k⟩ := enough q E P A C G e c u x ax
    exact False.elim (m ⟨z,eligibleLocal q A E P C x ax G H
      (fun b _ l y => ⟨fun f => f.1,fun f => ⟨f,ih b l y f⟩⟩) z k⟩)

theorem extendByDC (e : FutureRec.Equivalence E) (n : NoTransversal E)
    (d : Chain q A) (p : Partial E P) (c : ∀ a, A a → Cover E (C a))
    (wf : internalWF q A) (dc : DC q A σ) :
    ∃ G : α → σ → Prop, (∀ a, A a → Row (G a)) ∧ Separates E P A C G ∧
      Partial E (pool P A G) ∧ ∃ x, ∀ y, pool P A G y → ¬E x y := by
  obtain ⟨z,_⟩ := leftover E P n p
  obtain ⟨H,h⟩ := dc _ (requestLocal q A E P C) (requestSerial q A E P C ⟨z,rfl⟩)
  have s := successSep q A E P C e d H h
  have t := poolPartial E P A C _ e p s
  refine ⟨_,?_,s,t,leftover E _ n t⟩
  intro a b
  obtain ⟨v,w,u⟩ := (h a b).1
  exact ⟨v,⟨w,noFailure q A E P C e n d p c wf H h a b v w⟩,fun y f => u y f.1⟩

section Peano
variable {β : Type} [Rel β]
variable (T : β → Prop) (l : β → β → Prop) (p : Prop) (o : β) (s : β → β)
def numeric (b a : β) := p ∧ T b ∧ T a ∧ l b a
def guardedLaws := p → T o ∧ (∀ x, T x → T (s x)) ∧
    (∀ b, T b → ¬l b o) ∧ (∀ a b, T a → T b → l b (s a) → b = a ∨ l b a)
def numInd := ∀ P : β → Prop, P o → (∀ x, T x → P x → P (s x)) → ∀ x, T x → P x

theorem zeroStep (h : guardedLaws T l p o s) :
    ∀ b, numeric T l p b o → accessible (numeric T l p) b :=
  fun b v => False.elim ((h v.1).2.2.1 b v.2.1 v.2.2.2)

theorem accDownForNum (a : β) (v : accessible (numeric T l p) a) :
    below (numeric T l p) (accessible (numeric T l p)) a := by
  let r := numeric T l p
  apply box_elim v (fun b => below r (accessible r) b)
  exact nec% (show ∀ b, below r (fun c => below r (accessible r) c) b →
    below r (accessible r) b from
      fun b => liftBelow r _ _ b (nec% (accProgress r)))

theorem numStep (a : β) (h : guardedLaws T l p o s) (u : p → T a)
    (v : accessible (numeric T l p) a) :
    ∀ b, numeric T l p b (s a) → accessible (numeric T l p) b := by
  rintro b ⟨hp,t,_,k⟩
  rcases (h hp).2.2.2 a b (u hp) t k with e|w
  · exact e.symm ▸ v
  · exact box_elim (accDownForNum T l p a v) b ⟨hp,t,u hp,w⟩

theorem numAccessible (h : □ (guardedLaws T l p o s)) (ind : numInd T o s) :
    ∀ a, T a → accessible (numeric T l p) a := by
  have g : ∀ a, T a → □ (p → T a) ∧ accessible (numeric T l p) a := by
    apply ind (fun x => □ (p → T x) ∧ accessible (numeric T l p) x)
    · exact ⟨modal_K _ _ (nec% (show guardedLaws T l p o s → p → T o from
        fun u t => (u t).1)) h, accProgress _ _ (modal_K _ _ (nec% (zeroStep T l p o s)) h)⟩
    · rintro a _ ⟨u,v⟩
      refine ⟨modal_K _ _ (modal_K _ _ (nec% (show guardedLaws T l p o s →
        (p → T a) → p → T (s a) from fun z j t => (z t).2.1 a (j t))) h) u, ?_⟩
      exact accProgress _ _ (modal_K _ _ (modal_K _ _
        (modal_K _ _ (nec% (numStep T l p o s a)) h) u) (modal_four _ v))
  exact fun a t => (g a t).2
end Peano

#classicism_check fromAccessible innerLocal outerLocal isRow combine byBlocks shrink empty onTop splitByFirst assemble reorder reorderAccessible eligibleLocal requestLocal requestSerial successSep noFailure extendByDC zeroStep accDownForNum numStep numAccessible
#classicism_types fromAccessible innerLocal outerLocal isRow combine byBlocks shrink empty onTop splitByFirst assemble reorder reorderAccessible eligibleLocal requestLocal requestSerial successSep noFailure extendByDC zeroStep accDownForNum numStep numAccessible
end Classicism.Blocks
