import Lookup
import FailedCell
namespace Classicism.CoverLift
open FutureRec Blocks PersistentChain FailedCell LexOrder OrderedCovers RegularCut Lookup
set_option linter.unusedSectionVars false
variable {σ ι β : Type} [Ty σ] [Ty ι] [Ty β]
variable (E : σ → σ → Prop)
def supports (X Y : σ → Prop) := single E Y ∧ ∀ x, X x → meets E Y x
def doable (X : σ → Prop) := ∃ Y, supports E X Y
variable (P : β → σ → Prop)
def only (b : β) (x : σ) := P b x ∧ ∀ y, P b y → x = y
def see (x : σ) := ∃ b, only P b x
def lift (b c : β) := b = c ∨ ∃ x y, only P b x ∧ only P c y ∧ E x y
def images (D : β → Prop) (x : σ) := ∃ b, D b ∧ only P b x
theorem uniq (b : β) (x y : σ) (d : only P b x) (v : only P b y) :
    x = y := d.2 y v.1
theorem lifting (e : equivR E) : equivR (lift E P) := by
  refine ⟨fun _ => Or.inl rfl,?_,?_⟩
  · rintro a b (k|⟨x,y,m,n,h⟩)
    · exact Or.inl k.symm
    · exact Or.inr ⟨y,x,n,m,e.2.1 _ _ h⟩
  · intro a b c d f
    rcases d with d|⟨x,y,m,n,h⟩
    · exact d.symm ▸ f
    rcases f with f|⟨u,v,p,q,r⟩
    · exact Or.inr ⟨x,y,m,f ▸ n,h⟩
    have l := uniq P b y u n p
    exact Or.inr ⟨x,v,m,q,e.2.2 x y v h (l.symm ▸ r)⟩
theorem seen (e : equivR E) (k : TCFor (lift E P)) : doable E (see P) := by
  obtain ⟨D,h⟩ := k
  refine ⟨images P D,?_,?_⟩
  · rintro x y ⟨b,m,f⟩ ⟨c,n,g⟩ t
    obtain ⟨u,_,_,l⟩ := h b
    have q := (l b ⟨Or.inl rfl,m⟩).symm.trans (l c ⟨Or.inr ⟨x,y,f,g,t⟩,n⟩)
    exact uniq P b x y f (q.symm ▸ g)
  · rintro x ⟨b,f⟩
    obtain ⟨c,q,t,_⟩ := h b
    rcases q with q|⟨y,z,m,n,v⟩
    · exact ⟨x,⟨b,q.symm ▸ t,f⟩,e.1 x⟩
    · have l := uniq P b x y f m
      exact ⟨z,⟨c,t,n⟩,e.2.1 _ _ (l.symm ▸ v)⟩
variable (A : ι → Prop) (r : ι → ι → Prop) (T : σ → Prop) (U : ι → σ → Prop)
def reached (i : ι) (x : σ) := ∃ y, U i y ∧ E y x
def firstIndex (i : ι) (x : σ) :=
  A i ∧ reached E U i x ∧ ∀ j, A j → reached E U j x → i = j ∨ r i j
def picked (K : ((σ → Prop) → Prop) → (σ → Prop) → Prop) (x : σ) :=
    ∃ i Y, firstIndex E A r U i x ∧ K (supports E (U i)) Y ∧ Y x
theorem move (e : equivR E) (i : ι) (x y : σ) (k : reached E U i x) (d : E x y) :
    reached E U i y :=
  k.elim fun z a => ⟨z,a.1,e.2.2 z x y a.2 d⟩
theorem sameIndex (e : equivR E) (o : OrderLaws r A) (i j : ι) (x y : σ)
    (h : firstIndex E A r U i x) (k : firstIndex E A r U j y) (d : E x y) : i = j := by
  rcases h.2.2 j k.1 (move E U e j y x k.2.1 (e.2.1 _ _ d)) with p|p
  · exact p
  rcases k.2.2 i h.1 (move E U e i x y h.2.1 d) with q|q
  · exact q.symm
  · exact False.elim (asymOfLaw _ _ o _ _ h.1 k.1 p q)

theorem combine (e : equivR E) (rc : RC (σ → Prop))
    (w : ordered A) (t : covers A T U) (s : ∀ i, A i → doable E (U i)) :
    doable E T := by
  obtain ⟨q,o,c,v⟩ := w
  obtain ⟨K,u⟩ := hasSelector rc
  refine ⟨picked E A q U K,?_,?_⟩
  · rintro x y ⟨i,X,h,m,f⟩ ⟨j,Y,k,n,g⟩ d
    have b := sameIndex E A q U e o i j x y h k d
    subst j
    obtain ⟨Z,l,_,p⟩ := u _ (s i h.1)
    rw [p X m] at f
    rw [p Y n] at g
    exact l.1 x y f g d
  · intro x b
    obtain ⟨i,a,f⟩ := t x b
    obtain ⟨j,h,⟨z,l,k⟩,n⟩ := minOfWF _ _ c v
      (fun r => reached E U r x) ⟨i,a,x,f,e.1 x⟩
    obtain ⟨Y,w,d,_⟩ := u _ (s j h)
    obtain ⟨y,m,r'⟩ := w.2 z l
    have g := e.2.2 _ _ _ r' k
    exact ⟨y,⟨j,Y,⟨h,⟨z,l,e.2.1 _ _ r'⟩,fun i' t' u' => n i' t'
      (move E U e i' y x u' g)⟩,d,m⟩,g⟩
theorem allDone (e : equivR E) (k : doable E (fun _ : σ => True)) : TCFor E := by
  obtain ⟨Y,s,w⟩ := k
  refine ⟨Y,?_⟩
  intro x
  obtain ⟨y,h,b⟩ := w x trivial
  exact ⟨y,e.2.1 _ _ b,h,fun z f => s y z h f.2 (e.2.2 _ _ _ b f.1)⟩
def family (P : ι → ι → Prop → σ → Prop) (i : ι) (x : σ) :=
    ∃ j, A j ∧ see (P i j) x
def allTC (γ : Type) := ∀ R : γ → γ → Prop, equivR R → TCFor R
theorem transferred (e : equivR E) (rc : RC (σ → Prop)) (w : ordered A) (d : allTC Prop)
    (P : ι → ι → Prop → σ → Prop) (k : coded A T P) : doable E T := by
  apply combine E A T (family A P) e rc w
  · intro x h
    obtain ⟨i,j,b,a,l,_,m,n⟩ := k x h
    exact ⟨i,a,j,l,b,m,n⟩
  · intro i _
    apply combine E A _ (fun j => see (P i j)) e rc w
    · exact fun _ h => h
    · exact fun j _ => seen E _ e (d _ (lifting E _ e))
open Switches LongWords MaskBasis MaskTest
theorem reduce (g : Prop) (n : ¬vicinity) (u : g) (r' : RC (Table (Seq σ))) (z : RC σ)
    (rc : RC (CurrentRec.History (D (Seq σ)) (D σ))) (m : RC (D σ))
    (f : everyFalse (tape (σ := σ)) g) (l : everyFalse (fun _ : σ => True) g)
    (d : allTC Prop) : allTC σ := by
  obtain ⟨J,h,P,k⟩ := alternative _ _ n u r' z rc f l
  exact fun R e => allDone R e (transferred R J _ e m h.1 d P k)

#classicism_check uniq lifting seen move sameIndex combine allDone transferred reduce
#classicism_types uniq lifting seen move sameIndex combine allDone transferred reduce
end Classicism.CoverLift
