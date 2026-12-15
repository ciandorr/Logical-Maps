import CutSwitch
namespace Classicism.WideBand
open FutureRec Blocks Switches LexOrder MaskTest Support OutputBlocks
open Reaching OpenCone Heights Forest Latent CofinalPart HeightBasis CutSwitch
set_option linter.unusedSectionVars false
variable {σ : Type} [Ty σ]
variable (A : D σ) (q r : σ → D σ) (g c : Prop) (b x : σ)
def over (h : D σ) (y : σ) :=
  later c (y = x) ∧ ∃ w, cell A q x w ∧ r w y ∧ h = maskAt c w
def high (z : σ) :=
  ∀ a, A a → ∃ w y, A y ∧ q a y ∧ later c (y = x) ∧
     cell A q x w ∧ r w y ∧ later c (z = w)
theorem beyond (a : σ) (t : transitive q) (s : positional A q r)
    (m : A x) (i : A a) : ∃ u, A u ∧ q x u ∧ q a u := by
  em_cases j : q a x
  · obtain ⟨u,d,k⟩ := s.2.1 x m
    exact ⟨u,d,k,t _ _ _ j k⟩
  · obtain ⟨u,d,k⟩ := s.2.1 a i
    em_cases v : q x u
    · exact ⟨u,d,v,k⟩
    · exact False.elim (j (s.2.2.1 _ _ _ i d m k v))
theorem atMany (t : transitive q) (s : positional A q r) (v : projects A q g b)
    (m : tail A q b x) (n : ¬c) (l : later c g)
    (a : σ) (i : A a) :
    ∃ y h, A y ∧ q a y ∧ missed (allAt σ) g h ∧ over A q r c x h y := by
  obtain ⟨u,d,j,k⟩ := beyond A q r x a t s m.1 i
  obtain ⟨y,e,f,h⟩ := v x m c n l u d
  obtain ⟨w,o,p,z⟩ := s.2.2.2 x y m.1 e (s.2.2.1 _ _ _ m.1 d e j f)
  exact ⟨y,_,e,s.2.2.1 _ _ _ i d e k f,masked g c w n l,h,w,⟨o,z⟩,p,rfl⟩
theorem sameOn (w z : σ) (k : maskAt c z = maskAt c w) : later c (z = w) := by
  have i := covered c z
  rw [k] at i
  exact equalOn c w z i
theorem broad (t : transitive q) (s : positional A q r)
    (j : limits A q (missed (allAt σ) g)) (u : RC σ)
    (v : projects A q g b) (m : tail A q b x) (n : ¬c) (l : later c g) :
    ∃ z, cell A q x z ∧ high A q r c x z := by
  obtain ⟨a,i,f⟩ := uniform A q _ (over A q r c x) t j u
  obtain ⟨y,h,d,k,w,o⟩ := atMany A q r g c b x t s v m n l a i
  obtain ⟨z,j',_,p⟩ := o.2
  have big : cofinal A q (fun y => A y ∧ over A q r c x h y) := by
    intro e g'
    em_cases b' : ∃ y, (A y ∧ over A q r c x h y) ∧ ¬q y e
    · exact b'
    · have hb : bounds A q (over A q r c x) h e := by
        refine ⟨g',?_⟩
        intro z i m
        em_cases j : q z e
        · exact j
        · exact False.elim (b' ⟨z,⟨i,m⟩,j⟩)
      exact False.elim (s.1 a i (t a y a k ((f h w ⟨e,hb⟩).2 y d o)))
  refine ⟨z,j',?_⟩
  intro e g'
  obtain ⟨y',⟨d',f',w',j'',m',r'⟩,k'⟩ := higher A q r _ s big (fun _ l => l.1) e g'
  exact ⟨w',y',d',k',f',j'',m',sameOn c w' z (p.symm.trans r')⟩

variable (z w y : σ)
theorem lower (m : persistent g r) (l : later c g) (i : r w y)
    (j : later c (z = w)) (o : later c (y = x)) : later c (r z x) := by
  have h : z = w → y = x → r w y → r z x := by
    intro t u k
    rw [t,←u]
    exact k
  exact mpG (mpG (mpG (carry (nec% h)) j) o) (GateWords.link _ _ _ l (m w y i).2)
theorem shortNow (m : persistent g r) (l : later c g) (i : A x)
    (v : high A q r c x z) : later c (r z x) := by
  obtain ⟨w,y,_,_,h,_,k,s⟩ := v x i
  exact lower r g c x z w y m l k s h
variable (X Z W Y T U : N σ)
theorem within (l : later c g) (j : later c (Z = W)) (o : later c (Y = X))
    (a : prior g W T) (b : prior g T Y) : band g c Z X T :=
  ⟨(priorMember g _ _ a).2,
    lower _ g c T Z W T (priorPersistent g) l a j (carry (nec% (show T = T from rfl))),
    lower _ g c X T T Y (priorPersistent g) l b (carry (nec% (show T = T from rfl))) o⟩
variable (K : (σ → Prop) → σ → Prop) (E : σ → σ → Prop)
def middle (T : N σ) := prior g W T ∧ prior g T Y
def copies :=
  ∀ T, middle g W Y T → twins g Z (copy g K E Z X T) ∧
    edge g c Z (copy g K E Z X T) ∧ edge g c (copy g K E Z X T) X ∧
    ∀ U, middle g W Y U → prior g T U →
      edge g c (copy g K E Z X T) (copy g K E Z X U) ∧ copy g K E Z X T ≠ copy g K E Z X U
theorem transfers (a0 : ∃ a : σ, a = a) (p : BranchEnd.active g K E)
    (l : later c g) (v : ◇ c) (n : ¬prior g Z X)
    (j : later c (Z = W)) (o : later c (Y = X)) (k : prior g W Y) :
    copies g c X Z W Y K E := by
  have h := lower _ g c X Z W Y (priorPersistent g) l k j o
  intro T b
  have f := within g c X Z W Y T l j o b.1 b.2
  have d := receives g c K E Z T X a0 p h f
  refine ⟨matchCut g K E Z T X a0 p n,d.1,d.2,?_⟩
  intro U s r
  have e := within g c X Z W Y U l j o s.1 s.2
  exact ⟨mapsEdge g c K E Z T U X a0 p h f e l r,
    CutSwitch.distinct g c K E Z T U X a0 p h f e l r v⟩
variable (Q : N σ → N σ → Prop)
theorem arbitrarily (a0 : ∃ a : σ, a = a) (p : BranchEnd.active g K E)
    (l : later c g) (v : ◇ c) (k : orderedRanks Q (prior g))
    (e : cell (member g) Q X Z) (h : high (member g) Q (prior g) c X Z) :
    ∀ a, member g a → ∃ W Y, cell (member g) Q X W ∧ prior g W Y ∧
      Q a Y ∧ copies g c X Z W Y K E := by
  intro a m
  obtain ⟨W,Y,_,b,o,i,r,j⟩ := h a m
  exact ⟨W,Y,i,r,b,transfers g c X Z W Y K E a0 p l v (fun t => k Z X t e.2) j o r⟩

#classicism_check beyond atMany sameOn broad lower shortNow within transfers arbitrarily
#classicism_types beyond atMany sameOn broad lower shortNow within transfers arbitrarily
end Classicism.WideBand
