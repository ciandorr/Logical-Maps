import TruthBasis
import LexOrder
namespace Classicism.PartialSteps
open FinHist Protected
open TruthBasis (SetT Trial RelT wo prior agrees initial alternative nestedGaps extendWO after old)
def uniform (F : Trial) :=
  (∀ A B, (∀ p, A p ↔ B p) → ∀ x, F A x → F B x) ∧
  (∀ A x y, F A x → F A y → x = y) ∧
  (∀ A x, F A x → ¬A x)
def tries (F : Trial) (A : SetT) (W : RelT) :=
  wo A W ∧ ∀ a, A a → F (prior A W a) a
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
  have s := f.2.1 _ a b e (f.1 _ _ (fun y => ⟨r y,l y⟩) _ d)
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
  exact f.1 _ _ (fun y => (h y).symm) a (u.2 a k)
theorem extend (f : uniform F) (A : SetT) (W : RelT) (h : tries F A W)
    (x : Prop) (u : F A x) :
    tries F (addH A x) (after A W x) := by
  have n : ¬A x := f.2.2 A x u
  refine ⟨extendWO _ _ h.1 x n,?_⟩
  rintro p (t|t)
  · apply f.1 _ _ _ p (h.2 p t)
    exact fun a => ⟨fun v => ⟨Or.inl v.1,v.1,Or.inr ⟨t,v.2⟩⟩,
      fun v => ⟨v.2.1,old _ _ _ _ _ n v.2 t⟩⟩
  · rw [t]
    exact f.1 _ _ (fun a => ⟨fun i => ⟨Or.inl i,i,Or.inl rfl⟩,
      fun i => i.2.1⟩) _ u
theorem halt (f : uniform F) : ∀ x, ¬F (field F) x := by
  intro x u
  have h := extend F f _ _ (union F f) x u
  exact f.2.2 _ _ u (puts F _ _ h x (Or.inr rfl))
theorem ordered (f : uniform F) : LexOrder.ordered (field F) := by
  apply LexOrder.ofMinima _ (order F)
  · exact ⟨fun i d k => asym F f _ _ d d k k,trans F f⟩
  · intro D h
    obtain ⟨p,a,t,k⟩ := minimum F f D h
    exact ⟨p,a,t,fun q l m => (k q l m).imp Eq.symm id⟩
#classicism_check compare puts before linear asym trans minimum union extend halt ordered
#classicism_types compare puts before linear asym trans minimum union extend halt ordered
end Classicism.PartialSteps
