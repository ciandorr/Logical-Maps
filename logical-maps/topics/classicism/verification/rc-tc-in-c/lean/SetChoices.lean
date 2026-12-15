import Blocks

/- Dependent choice with outputs given up to current coextension on T.
   A whole history on one block can have exactly the same output type. -/
namespace Classicism.SetChoices
open FutureRec Blocks
set_option linter.unusedSectionVars false
variable {ι α τ σ : Type} [Ty ι] [Ty α] [Ty τ] [Ty σ]
variable (q : α → α → Prop) (A : α → Prop) (T : τ → Prop)
variable (U : α → (α → τ → Prop) → (τ → Prop) → Prop)

def same (X Y : τ → Prop) := ∀ t, T t → (X t ↔ Y t)
theorem selfSame (X : τ → Prop) : same T X X := fun _ _ => Iff.rfl
def respects := ∀ x, A x → ∀ H J : α → τ → Prop,
    (∀ y, A y → q y x → same T (H y) (J y)) →
    ∀ X Y, same T X Y → U x H X → U x J Y
def possible := ∀ x, A x → ∀ H, ∃ X, U x H X
def doneAt (H : α → τ → Prop) := ∀ x, A x → U x H (H x)
def setDC := ∀ V : α → (α → τ → Prop) → (τ → Prop) → Prop,
  respects q A T V → possible A V → ∃ H, doneAt A V H

def read (H : α → (τ → Prop) → Prop) (x : α) (t : τ) :=
  ∃ Y, H x Y ∧ Y t

theorem fromDC (d : DC q A (τ → Prop)) : setDC q A T := by
  intro V l s
  let W := fun x H Y => V x (read H) Y
  have u : Local q A W := by
    intro x ax H J k Y
    apply l x ax (read H) (read J) _ _ _ (selfSame T Y)
    exact fun y ay b t _ =>
      ⟨fun w => w.elim fun Z p => ⟨Z,(k y ay b Z).mp p.1,p.2⟩,
       fun w => w.elim fun Z p => ⟨Z,(k y ay b Z).mpr p.1,p.2⟩⟩
  obtain ⟨H,h⟩ := d W u (fun x a J => s x a (read J))
  refine ⟨read H,?_⟩
  intro x a
  obtain ⟨Y,y,f⟩ := (h x a).1
  apply l x a (read H) (read H) (fun b _ _ => selfSame T _) Y _ _ ((h x a).2 Y y)
  exact fun t _ => ⟨fun v => ⟨Y,y,v⟩,fun w => w.elim fun Z p => (f Z p.1) ▸ p.2⟩

variable (r : ι → ι → Prop) (D : ι → Prop) (B : ι → α → Prop)
variable (K : ι → α → τ → τ → Prop)
def packing :=
  (∀ i x t, D i → B i x → T t → ∃ w, T w ∧ K i x t w) ∧
  (∀ i x y t u w, D i → B i x → B i y → T t → T u → T w →
    K i x t w → K i y u w → x = y ∧ t = u)
def encode (i : ι) (H : α → τ → Prop) (w : τ) :=
  ∃ x t, B i x ∧ T t ∧ K i x t w ∧ H x t
def decode (i : ι) (Y : τ → Prop) (x : α) (t : τ) :=
  ∃ w, T w ∧ K i x t w ∧ Y w

theorem decoded (k : packing T D B K) (i : ι) (d : D i) (H : α → τ → Prop)
    (x : α) (b : B i x) :
    same T (H x) (decode T K i (encode T B K i H) x) := by
  intro t z
  constructor
  · intro h
    obtain ⟨w,u,v⟩ := k.1 i x t d b z
    exact ⟨w,u,v,x,t,b,z,v,h⟩
  · rintro ⟨w,u,v,y,s,g,f,l,h⟩
    obtain ⟨a,c⟩ := k.2 i x y t s w d b g z f u v l
    subst y; subst s; exact h

theorem decodeCong (i : ι) (X Y : τ → Prop) (e : same T X Y) (x : α) :
    same T (decode T K i X x) (decode T K i Y x) :=
  fun _ _ => ⟨fun p => p.elim fun w a => ⟨w,a.1,a.2.1,(e w a.1).mp a.2.2⟩,
    fun p => p.elim fun w a => ⟨w,a.1,a.2.1,(e w a.1).mpr a.2.2⟩⟩

def whole (L : ι → τ → Prop) (x : α) (t : τ) :=
  ∃ j, D j ∧ B j x ∧ decode T K j (L j) x t
def mix (i : ι) (L : ι → τ → Prop) (H : α → τ → Prop) (x : α) (t : τ) :=
  (B i x ∧ H x t) ∨ (¬B i x ∧ whole T D B K L x t)
def inside (i : ι) (L : ι → τ → Prop) (x : α) (H : α → τ → Prop) :=
  U x (mix T D B K i L H)
def outside (i : ι) (L : ι → τ → Prop) (Y : τ → Prop) :=
  doneAt (B i) (inside T U D B K i L) (decode T K i Y)

theorem insideRespects (s : Split q A r D B) (l : respects q A T U) (i : ι) (d : D i) (L) :
    respects q (B i) T (inside T U D B K i L) := by
  intro x b H J h
  apply l x (s.2.1 i x d b)
  intro y _ e t z
  exact ⟨fun v => v.elim (fun a => Or.inl ⟨a.1,(h y a.1 e t z).mp a.2⟩) Or.inr,
    fun v => v.elim (fun a => Or.inl ⟨a.1,(h y a.1 e t z).mpr a.2⟩) Or.inr⟩

theorem outsideRespects (s : Split q A r D B) (l : respects q A T U) :
    respects r D T (outside T U D B K) := by
  intro i d L M f X Y h u x b
  apply l x (s.2.1 i x d b) (mix T D B K i L (decode T K i X))
    (mix T D B K i M (decode T K i Y)) _ _ _ (decodeCong T K i X Y h x) (u x b)
  intro y _ v t z
  constructor
  · rintro (a|⟨n,j,dj,c,p⟩)
    · exact Or.inl ⟨a.1,(decodeCong T K i X Y h y t z).mp a.2⟩
    · have w := s.2.2.2 i j x y d dj b c v (fun e => n (e.symm ▸ c))
      exact Or.inr ⟨n,j,dj,c,(decodeCong T K j _ _ (f j dj w) y t z).mp p⟩
  · rintro (a|⟨n,j,dj,c,p⟩)
    · exact Or.inl ⟨a.1,(decodeCong T K i X Y h y t z).mpr a.2⟩
    · have w := s.2.2.2 i j x y d dj b c v (fun e => n (e.symm ▸ c))
      exact Or.inr ⟨n,j,dj,c,(decodeCong T K j _ _ (f j dj w) y t z).mpr p⟩

theorem outsidePossible (s : Split q A r D B) (l : respects q A T U) (p : possible A U)
    (k : packing T D B K) (inner : ∀ i, D i → setDC q (B i) T) :
    possible D (outside T U D B K) := by
  intro i d L
  have a := insideRespects q A T U r D B K s l i d L
  obtain ⟨H,u⟩ := inner i d _ a (fun x b F => p x (s.2.1 i x d b) (mix T D B K i L F))
  refine ⟨encode T B K i H,?_⟩
  intro x b
  have e := decoded T D B K k i d H
  exact a x b H _ (fun y by' _ => e y by') _ _ (e x b) (u x b)

theorem wholeAt (s : Split q A r D B) (L : ι → τ → Prop) (i : ι) (d : D i)
    (x : α) (b : B i x) :
    same T (decode T K i (L i) x) (whole T D B K L x) := by
  intro t _
  constructor
  · exact fun a => ⟨i,d,b,a⟩
  · rintro ⟨j,dj,c,p⟩
    have e := s.2.2.1 i j x d dj b c
    subst j; exact p

theorem combineSets (s : Split q A r D B) (l : respects q A T U) (L)
    (v : doneAt D (outside T U D B K) L) : doneAt A U (whole T D B K L) := by
  intro x a
  obtain ⟨i,d,b⟩ := s.1 x a
  have e := wholeAt q A T r D B K s L i d
  apply l x a (mix T D B K i L (decode T K i (L i))) _ _ _ _ (e x b) (v i d x b)
  intro y _ _ t z
  em_cases by' : B i y
  · exact ⟨fun p => p.elim (fun u => (e y by' t z).mp u.2)
      (fun u => False.elim (u.1 by')),fun p => Or.inl ⟨by',(e y by' t z).mpr p⟩⟩
  · exact ⟨fun p => p.elim (fun u => False.elim (by' u.1)) (fun u => u.2),
      fun p => Or.inr ⟨by',p⟩⟩

theorem blockSets (s : Split q A r D B) (k : packing T D B K)
    (outer : setDC r D T) (inner : ∀ i, D i → setDC q (B i) T) :
    setDC q A T := by
  intro V l p
  obtain ⟨L,v⟩ := outer _ (outsideRespects q A T V r D B K s l)
    (outsidePossible q A T V r D B K s l p k inner)
  exact ⟨_,combineSets q A T V r D B K s l L v⟩


/- Recover ordinary current-history DC from subset outputs by disjoint codes. -/
variable (I : σ → τ → Prop)
def disjoint := (∀ x, ∃ t, T t ∧ I x t) ∧
    (∀ x y t, T t → I x t → I y t → x = y)
def unpack (H : α → τ → Prop) (x : α) (v : σ) := ∃ t, T t ∧ I v t ∧ H x t
variable (V : α → (α → σ → Prop) → σ → Prop)
def tagged (x : α) (H : α → τ → Prop) (Y : τ → Prop) :=
  ∃ v, V x (unpack T I H) v ∧ same T (I v) Y

theorem taggedLocal (l : Local q A V) : respects q A T (tagged T I V) := by
  rintro x a H J k X Y f ⟨v,h,w⟩
  refine ⟨v,l x a _ _ ?_ v h,fun t z => (w t z).trans (f t z)⟩
  intro y ay e b
  exact ⟨fun m => m.elim fun t p => ⟨t,p.1,p.2.1,(k y ay e t p.1).mp p.2.2⟩,
    fun m => m.elim fun t p => ⟨t,p.1,p.2.1,(k y ay e t p.1).mpr p.2.2⟩⟩

theorem ordinary (d : setDC q A T) (c : disjoint T I) : DC q A σ := by
  intro W l p
  have a : possible A (tagged T I W) := fun x ax H =>
    (p x ax (unpack T I H)).elim fun v h => ⟨I v,v,h,selfSame T _⟩
  obtain ⟨H,h⟩ := d _ (taggedLocal q A T I W l) a
  refine ⟨unpack T I H,?_⟩
  intro x ax
  obtain ⟨v,k,e⟩ := h x ax
  obtain ⟨t,z,m⟩ := c.1 v
  have u : ∀ y, unpack T I H x y → y = v :=
    fun y hy => hy.elim fun b g => c.2 y v b g.1 g.2.1 ((e b g.1).mpr g.2.2)
  exact ⟨⟨v,⟨t,z,m,(e t z).mp m⟩,u⟩,fun y hy => (u y hy).symm ▸ k⟩

/- Building actual list codes using any unbounded chain of markers.
   No condition is imposed on future versions of the marker order. -/
section Words
variable {β : Type} [Ty β]
variable (m : β → β → Prop) (D' : β → Prop)
def noneAt (β σ : Type) : β → σ → Prop := fun _ _ => False
def add (G : β → σ → Prop) (i : β) (x : σ) : β → σ → Prop :=
  fun j y => G j y ∨ (j = i ∧ y = x)
def fresh (G : β → σ → Prop) (i : β) := D' i ∧ ∀ j y, G j y → m j i
def words (G : β → σ → Prop) :=
  ∀ P : (β → σ → Prop) → Prop, P (noneAt β σ) →
    (∀ H i x, P H → fresh m D' H i → P (add H i x)) → P G
def wordAdd (x : σ) (G H : β → σ → Prop) := ∃ i, fresh m D' G i ∧ H = add G i x
def extent (G H : β → σ → Prop) := ∀ i x, G i x ↔ H i x

theorem nil : words m D' (noneAt β σ) := fun _ h _ => h
theorem extendWord (G : β → σ → Prop) (i : β) (x : σ)
    (w : words m D' G) (f : fresh m D' G i) :
    words m D' (add G i x) := fun P n s => s G i x (w P n s) f

theorem casesWord (G : β → σ → Prop) (w : words m D' G) :
    G = noneAt β σ ∨ ∃ H i x, words m D' H ∧ fresh m D' H i ∧ G = add H i x := by
  let P := fun F : β → σ → Prop => words m D' F ∧
    (F = noneAt β σ ∨ ∃ H i x, words m D' H ∧ fresh m D' H i ∧ F = add H i x)
  have k : P G := w P ⟨nil m D',Or.inl rfl⟩
    (fun H i x u f => ⟨extendWord m D' H i x u.1 f, Or.inr ⟨H,i,x,u.1,f,rfl⟩⟩)
  exact k.2

theorem lastMatch (a : Asym m D') (G H : β → σ → Prop) (i j : β) (x y : σ)
    (u : fresh m D' G i) (v : fresh m D' H j)
    (e : extent (add G i x) (add H j y)) :
    i = j ∧ x = y ∧ extent G H := by
  have p := (e i x).mp (Or.inr ⟨rfl,rfl⟩)
  have q' := (e j y).mpr (Or.inr ⟨rfl,rfl⟩)
  have z : i = j ∧ x = y := by
    rcases p with h | h
    · rcases q' with k | k
      · exact False.elim (a i j u.1 v.1 (v.2 _ _ h) (u.2 _ _ k))
      · exact ⟨k.1.symm,k.2.symm⟩
    · exact h
  obtain ⟨rfl,rfl⟩ := z
  refine ⟨rfl,rfl,?_⟩
  intro b t
  constructor
  · intro f
    rcases (e b t).mp (Or.inl f) with g|⟨rfl,_⟩
    · exact g
    · have h := u.2 _ _ f
      exact False.elim (a _ _ u.1 u.1 h h)
  · intro f
    rcases (e b t).mpr (Or.inl f) with g|⟨rfl,_⟩
    · exact g
    · have h := v.2 _ _ f
      exact False.elim (a _ _ v.1 v.1 h h)


theorem wordsUnique (a : Asym m D') (G : β → σ → Prop) (w : words m D' G) :
    ∀ H, words m D' H → extent G H → G = H := by
  apply w (fun F => ∀ H, words m D' H → extent F H → F = H)
  · intro H h e
    rcases casesWord m D' H h with p|⟨F,i,x,_,_,rfl⟩
    · exact p.symm
    · exact False.elim ((e i x).mpr (Or.inr ⟨rfl,rfl⟩))
  · intro F i x ih u H h e
    rcases casesWord m D' H h with rfl|⟨J,j,y,k,v,rfl⟩
    · exact False.elim ((e i x).mp (Or.inr ⟨rfl,rfl⟩))
    · obtain ⟨rfl,rfl,p⟩ := lastMatch m D' a F J i j x y u v e
      rw [ih J k p]

theorem canExtend (o : OrderLaws m D') (unb : ∀ i, D' i → ∃ j, D' j ∧ m i j)
    (start : ∃ i, D' i) (G : β → σ → Prop) (w : words m D' G) :
    ∃ i, fresh m D' G i := by
  have occ : ∀ F : β → σ → Prop, words m D' F → ∀ i y, F i y → D' i := by
    intro F a
    apply a (fun J => ∀ i y, J i y → D' i)
    · exact fun _ _ h => False.elim h
    · intro H i x ih u b y h
      exact h.elim (ih b y) fun z => z.1.symm ▸ u.1
  rcases casesWord m D' G w with rfl|⟨F,i,x,k,u,rfl⟩
  · exact start.elim fun i d => ⟨i,d,fun _ _ n => False.elim n⟩
  · obtain ⟨j,b,h⟩ := unb i u.1
    refine ⟨j,b,?_⟩
    intro l y p
    exact p.elim (fun g => o.2 l i j (occ F k l y g) u.1 b (u.2 l y g) h)
      fun z => z.1.symm ▸ h

theorem wordPacking (a : Asym m D') (o : OrderLaws m D')
    (unb : ∀ i, D' i → ∃ j, D' j ∧ m i j) (start : ∃ i, D' i)
    (I' : ι → Prop) (B' : ι → σ → Prop) :
    packing (words m D') I' B' (fun _ => wordAdd m D') := by
  constructor
  · intro _ x G _ _ w
    obtain ⟨i,u⟩ := canExtend m D' o unb start G w
    exact ⟨add G i x,extendWord m D' G i x w u,i,u,rfl⟩
  · rintro _ x y G H J _ _ _ w z _ ⟨i,u,rfl⟩ ⟨j,v,e⟩
    have t : extent (add G i x) (add H j y) := by rw [e]; exact fun _ _ => Iff.rfl
    obtain ⟨_,h,k⟩ := lastMatch m D' a G H i j x y u v t
    exact ⟨h,wordsUnique m D' a G w H z k⟩
end Words


section LiftPacking
variable (L : σ → τ → τ → Prop)
def alphabet :=
  (∀ x t, T t → ∃ w, T w ∧ L x t w) ∧
  (∀ x y t u w, T t → T u → T w → L x t w → L y u w → x = y ∧ t = u)

theorem taggedOrdinary (c : alphabet T L) (z : τ) (t : T z) (d : setDC q A T) :
    DC q A σ := by
  apply ordinary q A T (fun x => L x z) d
  exact ⟨fun x => c.1 x z t,fun x y w f a b => (c.2 x y z z w t t f a b).1⟩

variable (R : ι → α → σ → Prop)
def labelled :=
  (∀ i x, D i → B i x → ∃ y, R i x y) ∧
  (∀ i x x' y, D i → B i x → B i x' → R i x y → R i x' y → x = x')

def jointly (i : ι) (x : α) (t w : τ) := ∃ y, R i x y ∧ L y t w
theorem combinedCode (c : alphabet T L) (e : labelled D B R) :
    packing T D B (jointly L R) := by
  constructor
  · intro i x t d b h
    obtain ⟨y,u⟩ := e.1 i x d b
    obtain ⟨w,g,v⟩ := c.1 y t h
    exact ⟨w,g,y,u,v⟩
  · rintro i x x' t u w d b b' f g h ⟨y,p,l⟩ ⟨y',p',l'⟩
    obtain ⟨rfl,k⟩ := c.2 y y' t u w f g h l l'
    exact ⟨e.2 i x x' y d b b' p p',k⟩

theorem closeSum (c : alphabet T L) (e : labelled D B R)
    (s : Split q A r D B) (outer : setDC r D T) (inner : ∀ i, D i → setDC q (B i) T) :
    setDC q A T :=
  blockSets q A T r D B _ s (combinedCode T D B L R c e) outer inner

theorem shrinkSets (Z : α → Prop) (e : ∀ x, Z x → A x)
    (d : setDC q A T) : setDC q Z T := by
  intro W h s
  let V := fun x H v => Z x → W x H v
  have l : respects q A T V := fun x _ H J k X Y f w z =>
    h x z H J (fun y zy => k y (e _ zy)) X Y f (w z)
  have u : possible A V := by
    intro x _ H
    em_cases z : Z x
    · obtain ⟨v,p⟩ := s x z H
      exact ⟨v,fun _ => p⟩
    · exact ⟨fun _ => False,fun t => False.elim (z t)⟩
  obtain ⟨H,t⟩ := d V l u
  exact ⟨H,fun x z => t x (e _ z) z⟩

theorem emptySets (z : ∀ x, ¬A x) : setDC q A T :=
  fun _ _ _ => ⟨fun _ _ => False,fun x a => False.elim (z x a)⟩

theorem oneMore (o : OrderLaws q A) (a : α) (aa : A a) (d : setDC q (past q A a) T) :
    setDC q (cone q A a) T := by
  intro W h s
  have e : ∀ x, past q A a x → cone q A a x := fun _ z => ⟨z.1,Or.inr z.2⟩
  have l : respects q (past q A a) T W := by
    intro x t H J k
    apply h x (e x t)
    exact fun y u v => k y ⟨u.1,o.2 y x a u.1 t.1 aa v t.2⟩ v
  obtain ⟨H,w⟩ := d W l (fun x t => s x (e _ t))
  obtain ⟨b,vb⟩ := s a ⟨aa,Or.inl rfl⟩ H
  let J := fun (x : α) (v : τ) => (x = a ∧ b v) ∨ (x ≠ a ∧ H x v)
  have f : ∀ y, q y a → same T (H y) (J y) := by
    intro y t v _
    have n : y ≠ a := fun g => o.1 a aa (g ▸ t)
    exact ⟨fun v' => Or.inr ⟨n,v'⟩,fun p => p.elim
      (fun b' => False.elim (n b'.1)) (fun u => u.2)⟩
  refine ⟨J,?_⟩
  intro x u
  rcases u.2 with k | t
  · subst x
    refine h a u H J (fun y _ p => f y p) b (J a) ?_ vb
    exact fun v _ => ⟨fun h' => Or.inl ⟨rfl,h'⟩,fun j => j.elim (fun p => p.2)
      (fun p => False.elim (p.1 rfl))⟩
  · exact h x u H J (fun y l' b' => f y (o.2 y x a l'.1 u.1 aa b' t))
       _ _ (f x t) (w x ⟨u.1,t⟩)
end LiftPacking

section ReorderSets
variable (L : α → τ → τ → Prop) (N : ι → α → Prop)
theorem assembleSets (o : OrderLaws q A) (m : Minima r D) (asym : Asym r D)
    (c : Reaches A D N) (u : Unique D N) (p : alphabet T L)
    (out : setDC r D T) (each : ∀ a, A a → setDC q (cone q A a) T) :
    setDC q A T := by
  let R := fun (_ : ι) (x y : α) => x = y
  have g : labelled D (slice q A r D N) R :=
    ⟨fun _ x _ _ => ⟨x,rfl⟩,fun _ _ _ _ _ _ _ a b => a.trans b.symm⟩
  apply closeSum q A T r D _ L R p g (splitByFirst q A r D N o m asym c) out
  intro i di
  em_cases t : ∃ z, A z ∧ N i z
  · obtain ⟨z,az,n⟩ := t
    refine shrinkSets q _ T _ ?_ (each z az)
    intro x h
    obtain ⟨y,_,ny,v⟩ := h.2.1
    exact ⟨h.1,(u i y z di ny n) ▸ v⟩
  · apply emptySets
    intro x h
    obtain ⟨y,ay,n,_⟩ := h.2.1
    exact t ⟨y,ay,n⟩

theorem reorderSets (o : OrderLaws q A) (wf : internalWF q A) (m : Minima r D)
    (asym : Asym r D) (c : Reaches A D N) (u : Unique D N)
    (p : alphabet T L) (out : setDC r D T) :
    setDC q A T := by
  apply assembleSets q A T r D L N o m asym c u p out
  apply wf (fun a => setDC q (cone q A a) T)
  intro a aa ih
  apply oneMore q A T o a aa
  have v : OrderLaws q (past q A a) :=
    ⟨fun x t => o.1 x t.1, fun x y z b d e => o.2 x y z b.1 d.1 e.1⟩
  apply assembleSets q (past q A a) T r D L N v m asym (fun x b => c x b.1) u p out
  intro x hx
  exact shrinkSets q _ _ _ (fun _ b => ⟨b.1.1,b.2⟩) (ih x hx.2)
end ReorderSets


theorem wordsAlphabet {β : Type} [Ty β] (m : β → β → Prop) (S : β → Prop)
    (a : Asym m S) (o : OrderLaws m S)
    (unb : ∀ i, S i → ∃ j, S j ∧ m i j) (start : ∃ i, S i) :
    alphabet (words m S) (wordAdd (σ := σ) m S) := by
  obtain ⟨i,d⟩ := start
  have k := wordPacking m S a o unb ⟨i,d⟩ S (fun _ (_ : σ) => True)
  exact ⟨fun x t h => k.1 i x t d trivial h,fun x y t u w => k.2 i x y t u w d trivial trivial⟩

#classicism_check selfSame fromDC decoded decodeCong insideRespects outsideRespects outsidePossible wholeAt combineSets blockSets taggedLocal ordinary nil extendWord casesWord lastMatch wordsUnique canExtend wordPacking taggedOrdinary combinedCode closeSum shrinkSets emptySets oneMore assembleSets reorderSets wordsAlphabet
#classicism_types selfSame fromDC decoded decodeCong insideRespects outsideRespects outsidePossible wholeAt combineSets blockSets taggedLocal ordinary nil extendWord casesWord lastMatch wordsUnique canExtend wordPacking taggedOrdinary combinedCode closeSum shrinkSets emptySets oneMore assembleSets reorderSets wordsAlphabet
end Classicism.SetChoices
