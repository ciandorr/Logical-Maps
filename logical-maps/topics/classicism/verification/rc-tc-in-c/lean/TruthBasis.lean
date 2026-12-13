import Protected
namespace Classicism.TruthBasis
open FinHist Protected
abbrev SetT := Pred Prop
abbrev RelT := Prop → SetT
abbrev Trial := SetT → SetT
def miss (A : SetT) (q : Prop) := q ∧ ∀ p, A p → ¬ □ (p → q)
def prior (A : SetT) (W : RelT) (a : Prop) (p : Prop) := A p ∧ W p a
def wo (A : SetT) (W : RelT) :=
  (∀ p q, A p → A q → W p q → ¬ W q p) ∧
  (∀ p q r, A p → A q → A r → W p q → W q r → W p r) ∧
  (∀ p q, A p → A q → p = q ∨ W p q ∨ W q p) ∧
  ∀ D, (∃ p, A p ∧ D p) → ∃ p, first A W D p
def tries (F : Trial) (A : SetT) (W : RelT) :=
  wo A W ∧ ∀ a, A a → miss (prior A W a) a ∧ F (miss (prior A W a)) a
theorem toDown (A : SetT) (k : ∃ q, miss A q) : down (miss A) := by
  refine ⟨k,fun _ h => h.1,?_⟩
  intro r s b t d
  exact ⟨t,fun p u v => b.2 p u (modal_K _ _ (modal_K _ _ (nec%
    (show (s → r) → (p → s) → p → r from fun f g z => f (g z))) d) v)⟩
theorem equalMiss (A B : SetT) (h : ∀ q, A q ↔ B q) :
    ∀ q, miss A q → miss B q :=
  fun _ v => ⟨v.1,fun p u => v.2 p ((h p).mpr u)⟩
def agrees (A : SetT) (W : RelT) (B : SetT) (V : RelT) (a : Prop) :=
  A a ∧ B a ∧ ∀ y, prior A W a y ↔ prior B V a y
theorem reverse (A B : SetT) (W V : RelT) (a : Prop) (k : agrees A W B V a) :
    agrees B V A W a := ⟨k.2.1,k.1,fun y => (k.2.2 y).symm⟩
def gap (A : SetT) (W : RelT) (B : SetT) (V : RelT) (a : Prop) :=
  A a ∧ ¬agrees A W B V a ∧ ∀ y, prior A W a y → agrees A W B V y
theorem leastGap (A B : SetT) (W V : RelT) (w : wo A W)
    (k : ∃ p, A p ∧ ¬agrees A W B V p) : ∃ p, gap A W B V p := by
  obtain ⟨p,d,i,h⟩ := w.2.2.2 (fun a => ¬agrees A W B V a) k
  refine ⟨p,d,i,?_⟩
  intro y u
  em_cases z : agrees A W B V y
  · exact z
  · rcases h y u.1 z with l|l
    · rw [l] at u
      exact False.elim (w.1 p p d d u.2 u.2)
    · exact False.elim (w.1 _ _ d u.1 l u.2)
theorem nestedGaps (A B : SetT) (W V : RelT) (w : wo A W) (v : wo B V)
    (a b : Prop) (i : gap A W B V a) (j : gap B V A W b) :
    ∀ y, prior A W a y → prior B V b y := by
  intro y t
  have h := i.2.2 y t
  refine ⟨h.2.1,?_⟩
  rcases v.2.2.1 y b h.2.1 j.1 with q|q|q
  · rw [q] at h
    exact False.elim (j.2.1 (reverse _ _ _ _ b h))
  · exact q
  · have r := (h.2.2 b).mpr ⟨j.1,q⟩
    have m := w.2.1 b y a r.1 t.1 i.1 r.2 t.2
    exact False.elim (j.2.1 (reverse _ _ _ _ b (i.2.2 b ⟨r.1,m⟩)))

def initial (A : SetT) (W : RelT) (B : SetT) (V : RelT) :=
  ∀ a, A a → agrees A W B V a
theorem alternative (A B : SetT) (W V : RelT) (w : wo A W) :
    initial A W B V ∨ ∃ p, gap A W B V p := by
  em_cases k : ∃ p, A p ∧ ¬agrees A W B V p
  · exact Or.inr (leastGap _ _ _ _ w k)
  · left
    intro a b
    em_cases t : agrees A W B V a
    · exact t
    · exact False.elim (k ⟨a,b,t⟩)
variable (F : Trial)
theorem compare (f : uniform F) (A B : SetT) (W V : RelT)
    (u : tries F A W) (t : tries F B V) :
    initial A W B V ∨ initial B V A W := by
  rcases alternative A B W V u.1 with z|⟨a,i⟩
  · exact Or.inl z
  rcases alternative B A V W t.1 with z|⟨b,j⟩
  · exact Or.inr z
  have l := nestedGaps _ _ _ _ u.1 t.1 a b i j
  have r := nestedGaps _ _ _ _ t.1 u.1 b a j i
  have e := u.2 a i.1
  have d := t.2 b j.1
  have m := equalMiss _ _ (fun y => Iff.intro (l y) (r y))
  have n := equalMiss _ _ (fun y => Iff.intro (r y) (l y))
  have s := f.2 _ _ (toDown _ ⟨a,e.1⟩) (toDown _ ⟨b,d.1⟩)
    (fun q => ⟨m q,n q⟩) a b e.2 d.2
  have k : ∀ y, prior A W a y ↔ prior B V b y := fun y => ⟨l y,r y⟩
  rw [← s] at k j
  exact False.elim (i.2.1 ⟨i.1,j.1,k⟩)

def field (p : Prop) := ∃ A W, tries F A W ∧ A p
def order (p q : Prop) := ∃ A W, tries F A W ∧ A p ∧ A q ∧ W p q
theorem puts (A : SetT) (W : RelT) (u : tries F A W) (p : Prop) (k : A p) :
    field F p := ⟨A,W,u,k⟩
theorem before (f : uniform F) (A : SetT) (W : RelT)
    (u : tries F A W) (a : Prop) (i : A a) :
    ∀ p, prior (field F) (order F) a p ↔ prior A W a p := by
  intro p
  constructor
  · rintro ⟨_,B,V,t,b,d,m⟩
    rcases compare F f A B W V u t with q|q
    · exact ((q a i).2.2 p).mpr ⟨b,m⟩
    · exact ((q a d).2.2 p).mp ⟨b,m⟩
  · exact fun h => ⟨puts F A W u p h.1,A,W,u,h.1,i,h.2⟩

theorem linear (f : uniform F) (p q : Prop) (i : field F p) (j : field F q) :
    p = q ∨ order F p q ∨ order F q p := by
  obtain ⟨A,W,u,a⟩ := i
  obtain ⟨B,V,t,b⟩ := j
  have common : ∃ C U, tries F C U ∧ C p ∧ C q := by
    rcases compare F f A B W V u t with h|h
    · exact ⟨B,V,t,(h p a).2.1,b⟩
    · exact ⟨A,W,u,a,(h q b).2.1⟩
  obtain ⟨C,U,w,k,l⟩ := common
  rcases w.1.2.2.1 _ _ k l with r|r|r
  · exact Or.inl r
  · exact Or.inr (Or.inl ⟨C,U,w,k,l,r⟩)
  · exact Or.inr (Or.inr ⟨C,U,w,l,k,r⟩)
theorem asym (f : uniform F) (p q : Prop) (_a : field F p) (b : field F q)
    (h : order F p q) (d : order F q p) : False := by
  obtain ⟨A,W,u,i,j,s⟩ := h
  exact u.1.1 p q i j s (((before F f A W u p i q).mp ⟨b,d⟩).2)
theorem trans (f : uniform F) (p q r : Prop) (a : field F p) (_b : field F q)
    (_c : field F r) (h : order F p q) (d : order F q r) : order F p r := by
  obtain ⟨A,W,u,i,j,s⟩ := d
  have k := (before F f A W u q i p).mp ⟨a,h⟩
  exact ⟨A,W,u,k.1,j,u.1.2.1 _ _ _ k.1 i j k.2 s⟩
theorem minimum (f : uniform F) (D : SetT) (v : ∃ p, field F p ∧ D p) :
    ∃ p, first (field F) (order F) D p := by
  obtain ⟨p,⟨A,W,u,i⟩,d⟩ := v
  obtain ⟨q,j,k,t⟩ := u.1.2.2.2 D ⟨p,i,d⟩
  refine ⟨q,puts F A W u q j,k,?_⟩
  intro r a b
  rcases linear F f r q a (puts F A W u q j) with e|e|e
  · exact Or.inl e
  · have h := (before F f A W u q j r).mp ⟨a,e⟩
    rcases t r h.1 b with z|z
    · exact Or.inl z
    · exact False.elim (u.1.1 _ _ j h.1 z h.2)
  · exact Or.inr e
theorem union (f : uniform F) : tries F (field F) (order F) := by
  refine ⟨⟨asym F f,trans F f,linear F f,minimum F f⟩,?_⟩
  intro a i
  obtain ⟨A,W,u,k⟩ := i
  have h := before F f A W u a k
  have l := equalMiss _ _ h
  have r := equalMiss _ _ (fun y => (h y).symm)
  obtain ⟨x,y⟩ := u.2 a k
  have v := toDown _ ⟨a,r a x⟩
  obtain ⟨b,c,_⟩ := f.1 _ v
  have s := f.2 _ _ (toDown _ ⟨a,x⟩) v (fun q => ⟨r q,l q⟩) a b y c
  exact ⟨r a x,s.symm ▸ c⟩

def after (A : SetT) (W : RelT) (x p q : Prop) := A p ∧ (q = x ∨ A q ∧ W p q)
theorem old (A : SetT) (W : RelT) (x p q : Prop) (n : ¬A x)
    (k : after A W x p q) (u : A q) : W p q :=
  k.2.elim (fun e => False.elim (n (e ▸ u))) And.right
theorem extendWO (A : SetT) (W : RelT) (w : wo A W) (x : Prop) (n : ¬A x) :
    wo (addH A x) (after A W x) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro p q _ _ a b
    exact w.1 p q a.1 b.1 (old _ _ _ _ _ n a b.1) (old _ _ _ _ _ n b a.1)
  · intro p q r _ _ _ a b
    refine ⟨a.1,b.2.imp id ?_⟩
    exact fun e => ⟨e.1,w.2.1 _ _ _ a.1 b.1 e.1 (old _ _ _ _ _ n a b.1) e.2⟩
  · rintro p q (a|a) (b|b)
    · rcases w.2.2.1 p q a b with t|t|t
      · exact Or.inl t
      · exact Or.inr (Or.inl ⟨a,Or.inr ⟨b,t⟩⟩)
      · exact Or.inr (Or.inr ⟨b,Or.inr ⟨a,t⟩⟩)
    · exact Or.inr (Or.inl ⟨a,Or.inl b⟩)
    · exact Or.inr (Or.inr ⟨b,Or.inl a⟩)
    · exact Or.inl (a.trans b.symm)
  · intro D k
    em_cases h : ∃ p, A p ∧ D p
    · obtain ⟨p,a,b,d⟩ := w.2.2.2 D h
      refine ⟨p,Or.inl a,b,?_⟩
      rintro s (i|i) j
      · exact (d s i j).imp id (fun l => ⟨a,Or.inr ⟨i,l⟩⟩)
      · exact Or.inr ⟨a,Or.inl i⟩
    · have z : ∀ p, addH A x p → D p → p = x :=
        fun p i j => i.elim (fun a => False.elim (h ⟨p,a,j⟩)) id
      obtain ⟨p,a,b⟩ := k
      exact ⟨p,a,b,fun s i j => Or.inl ((z s i j).trans (z p a b).symm)⟩

theorem transfer (f : uniform F) (A B : SetT) (x : Prop)
    (h : ∀ p, A p ↔ B p) (u : miss A x ∧ F (miss A) x) :
    miss B x ∧ F (miss B) x := by
  have l := equalMiss _ _ h
  have r := equalMiss _ _ (fun p => (h p).symm)
  have v := toDown _ ⟨x,l x u.1⟩
  obtain ⟨b,c,_⟩ := f.1 _ v
  have s := f.2 _ _ (toDown _ ⟨x,u.1⟩) v (fun q => ⟨l q,r q⟩) x b u.2 c
  exact ⟨l x u.1,s.symm ▸ c⟩
theorem extend (f : uniform F) (A : SetT) (W : RelT) (h : tries F A W)
    (x : Prop) (u : miss A x ∧ F (miss A) x) :
    tries F (addH A x) (after A W x) := by
  have n : ¬A x := fun d => u.1.2 x d (nec% (show x → x from id))
  refine ⟨extendWO _ _ h.1 x n,?_⟩
  rintro p (t|t)
  · apply transfer F f _ _ p _ (h.2 p t)
    exact fun a => ⟨fun v => ⟨Or.inl v.1,v.1,Or.inr ⟨t,v.2⟩⟩,
      fun v => ⟨v.2.1,old _ _ _ _ _ n v.2 t⟩⟩
  · rw [t]
    exact transfer F f _ _ _ (fun a => ⟨fun i => ⟨Or.inl i,i,Or.inl rfl⟩,
      fun i => i.2.1⟩) u
theorem makeBasis (f : uniform F) : basis (field F) (order F) := by
  refine ⟨?_,minimum F f,asym F f⟩
  intro p h
  em_cases u : ∃ r, field F r ∧ r ∧ □ (r → p)
  · exact u
  · have v := union F f
    have i : miss (field F) p := ⟨h,fun r k s => u ⟨r,k,(v.2 r k).1.1,s⟩⟩
    obtain ⟨x,b,c⟩ := f.1 _ (toDown _ ⟨p,i⟩)
    have m := extend F f _ _ v x ⟨c,b⟩
    exact False.elim (c.2 x (puts F _ _ m x (Or.inr rfl)) (nec% (show x → x from id)))

theorem descent (B : SetT) (W : RelT) (b : basis B W) : uniform (first B W) := by
  constructor
  · intro D g
    obtain ⟨p,t⟩ := g.1
    obtain ⟨r,a,u,v⟩ := b.1 p (g.2.1 p t)
    obtain ⟨s,k⟩ := b.2.1 D ⟨r,a,g.2.2 p r t u v⟩
    exact ⟨s,k,k.2.1⟩
  · intro D E _ _ i r s j k
    rcases k.2.2 r j.1 ((i r).mp j.2.1) with a|a
    · exact a
    rcases j.2.2 s k.1 ((i s).mpr k.2.1) with d|d
    · exact d.symm
    · exact False.elim (b.2.2 s r k.1 j.1 a d)
theorem equivalence :
    (∃ F, uniform F) ↔ ∃ B W, basis B W :=
  ⟨fun h => h.elim fun G g => ⟨_,_,makeBasis G g⟩,
   fun h => h.elim fun B k => k.elim fun W b => ⟨_,descent B W b⟩⟩

#classicism_check toDown equalMiss reverse leastGap nestedGaps alternative compare puts before linear asym trans minimum union old extendWO transfer extend makeBasis descent equivalence
#classicism_types toDown equalMiss reverse leastGap nestedGaps alternative compare puts before linear asym trans minimum union old extendWO transfer extend makeBasis descent equivalence
end Classicism.TruthBasis
