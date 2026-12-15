import ClosedIdeals
import Latent
import EmptyFailure
namespace Classicism.RowImages
open FutureRec Blocks MaskTest GateWords Heights GuardSize Latent
open Switches PersistentChain CoverLift OpenCone EmptyFailure SliceLift
set_option linter.unusedSectionVars false
variable {σ ι : Type} [Ty σ] [Ty ι]
variable {β γ : Type} [Ty β] [Ty γ]
variable (A : D ι) (T : ι → D σ) (E : ι → σ → D σ)
abbrev Seq (ι σ : Type) := ι → D σ
def point (F : Seq ι σ) (i : ι) (x : σ) := ∀ z, F i z ↔ z = x
def total (F : Seq ι σ) := ∀ i, A i → ∃ x, T i x ∧ point F i x
def apart (i : ι) (x : σ) (c : Prop) :=
  ∀ y, T i y → later c (y = x) → E i x y
def visible (i : ι) (x : σ) := ∀ p : Prop, p →
  ∃ c : Prop, ¬c ∧ later c p ∧ apart T E i x c
def eligible (F : Seq ι σ) :=
  ∀ i, A i → ∃ x, T i x ∧ point F i x ∧ visible T E i x
theorem exactEntry (F : Seq ι σ) (i : ι) (x : σ) (h : point F i x) : F i x :=
  (h x).mpr rfl
theorem rowUnique (F : Seq ι σ) (i : ι) (x y : σ) (h : point F i x)
    (k : point F i y) : x = y := (k x).mp (exactEntry _ _ _ h)
theorem bigger (i : ι) (x : σ) (c d : Prop) (b : later c d)
    (h : apart T E i x c) : apart T E i x d :=
  fun y k t => h y k (link _ _ _ b t)
def pin (F : Seq ι σ) (i : ι) (p : Prop) := ∃ x, point F i x ∧ p = point F i x
theorem pinGraph (F : Seq ι σ) : graph A (pin F) := by
  constructor
  · rintro i p q _ ⟨x,a,l⟩ ⟨y,b,m⟩
    have t := rowUnique F i x y a b
    subst y
    exact l.trans m.symm
  · rintro i p _ ⟨x,k,v⟩
    exact (Iff.of_eq v).mpr k
variable (F : Seq ι σ) (g : Prop)
theorem common (a : narrow A) (u : g) :
    ∃ p : Prop, p ∧ later p g ∧ ∀ i x, A i → point F i x → later p (point F i x) := by
  obtain ⟨r,t,h⟩ := a (pin F) (pinGraph A F)
  exact ⟨r ∧ g,⟨t,u⟩,rightMeet _ _,fun i x v k =>
    link _ _ _ (leftMeet _ _) (h i _ v ⟨x,k,rfl⟩)⟩
def omitBit (p : Prop) (i : ι) (q : Prop) :=
  ∃ x, T i x ∧ point F i x ∧ apart T E i x (p ∧ ¬q)
theorem canOmit (h : eligible A T E F) (p : Prop) (u : p) :
    ∀ i, A i → ∃ q : Prop, omitBit T E F p i q ∧ q := by
  intro i t
  obtain ⟨x,v,k,e⟩ := h i t
  obtain ⟨c,f,j,l⟩ := e p u
  have b : later c (p ∧ ¬¬c) :=
    both j (nec% (show c → ¬¬c from fun d n => n d))
  exact ⟨¬c,⟨x,v,k,bigger _ _ _ _ _ _ b l⟩,f⟩
def good (c : Prop) :=
  ¬c ∧ later c g ∧ ∀ i, A i → ∃ x, T i x ∧ point F i x ∧ later c (point F i x) ∧ apart T E i x c
theorem singleCondition (a : narrow A) (s : RC Prop) (u : g) (h : eligible A T E F) :
    ∃ c, good A T E F g c := by
  obtain ⟨p,w,j,l⟩ := common A F g a u
  obtain ⟨r,t,k⟩ := GuardSize.choose A _ s a (canOmit A T E F h p w)
  refine ⟨p ∧ ¬r,fun v => v.2 t,link _ _ _ (leftMeet _ _) j,?_⟩
  intro i v
  obtain ⟨q,⟨x,d,b,f⟩,_,m⟩ := k i v
  have z : later (p ∧ ¬q) (p ∧ ¬r) :=
    modal_K _ _ (nec% (show (r → q) → p ∧ ¬q → p ∧ ¬r from
      fun e y => ⟨y.1,fun c => y.2 (e c)⟩)) m
  exact ⟨x,d,b,link _ _ _ (leftMeet _ _) (l i x v b),bigger _ _ _ _ _ _ z f⟩

abbrev Slot (ι σ : Type) := D (Seq ι σ)
def addr (i : ι) (x : σ) : Slot ι σ := fun R => R i x
theorem inject (i j : ι) (x y : σ) (h : addr i x = addr j y) : i = j ∧ x = y := by
  have k := congrFun h (fun a b => i = a ∧ x = b)
  exact (Iff.of_eq k).mp ⟨rfl,rfl⟩
def code (c : Prop) (L : Slot ι σ) := c ∧ ∃ i x, F i x ∧ L = addr i x
def read (W : D (Slot ι σ)) (i : ι) (x : σ) := W (addr i x)
def emptyCodes := Support.missed (allAt (Slot ι σ)) g
theorem coding (c : Prop) (f : ¬c) (v : later c g) :
    emptyCodes (ι := ι) (σ := σ) g (code F c) :=
  ⟨modal_K _ _ (nec% (show (c → g) → ∀ L, code F c L → allAt _ L ∧ g from
    fun t _ k => ⟨trivial,t k.1⟩)) v,fun _ => ⟨fun h => f h.1,fun k => False.elim k⟩⟩
theorem atEntry (c : Prop) (i : ι) (x : σ) :
    read (code F c) i x ↔ c ∧ F i x := by
  constructor
  · rintro ⟨w,j,y,b,e⟩
    obtain ⟨k,l⟩ := inject i j x y e
    subst j
    subst y
    exact ⟨w,b⟩
  · exact fun h => ⟨h.1,i,x,h.2,rfl⟩
theorem known (c : Prop) (i : ι) (x : σ) (k : later c (point F i x)) :
    fixedBy (read (code F c) i) x := by
  have l : (c → point F i x) → ∀ y, read (code F c) i y → x = y := by
    intro p y d
    have f := (atEntry F c i y).mp d
    exact ((p f.1 y).mp f.2).symm
  exact modal_K _ _ (nec% l) k
theorem sound (c : Prop) (i : ι) (x y : σ) (k : later c (point F i x))
    (m : fixedBy (read (code F c) i) y) : later c (y = x) := by
  have l : (c → point F i x) → (∀ z, read (code F c) i z → y = z) → c → y = x :=
    fun a b t => b x ((atEntry F c i x).mpr ⟨t,exactEntry _ _ _ (a t)⟩)
  exact modal_K _ _ (modal_K _ _ (nec% l) k) m
def sameValues (H : Seq ι σ) :=
  total A T F ∧ total A T H ∧ ∀ i, A i → ∀ x y, F i x → H i y → E i x y
def fits (W : D (Slot ι σ)) (H : Seq ι σ) :=
   ∀ i, A i → ∃ y, T i y ∧ point H i y ∧ fixedBy (read W i) y
theorem fitsSelf (c : Prop) (h : good A T E F g c) : fits A T (code F c) F := by
  intro i v
  obtain ⟨x,d,b,k,_⟩ := h.2.2 i v
  exact ⟨x,d,b,known F c i x k⟩
theorem fitsMatch (c : Prop) (h : good A T E F g c) (H : Seq ι σ)
    (w : fits A T (code F c) H) : sameValues A T E F H := by
  refine ⟨?_,?_,?_⟩
  · intro i t
    obtain ⟨x,b,d,_⟩ := h.2.2 i t
    exact ⟨x,b,d⟩
  · intro i t
    obtain ⟨x,b,d,_⟩ := w i t
    exact ⟨x,b,d⟩
  · intro i t x y m n
    obtain ⟨u,_,d,k,e⟩ := h.2.2 i t
    obtain ⟨v,b,j,l⟩ := w i t
    have a := (d x).mp m
    have f := (j y).mp n
    subst x
    subst y
    exact e v b (sound F c i u v k l)

variable (R : β → D β) (B : D β) (U : β → D (Seq ι σ))
def separates := ∀ x y F H, U x F → U y H → sameValues A T E F H → R x y
def instances (W : D (Slot ι σ)) (x : β) :=
   emptyCodes g W ∧ ∃ H, U x H ∧ fits A T W H
theorem supply (a : narrow A) (s : RC Prop) (u : g) (h : separates A T E R U)
    (x : β) (v : U x F) (d : eligible A T E F) :
    ∃ W, instances A T g U W x ∧ ∀ y, instances A T g U W y → R x y := by
  obtain ⟨c,k⟩ := singleCondition A T E F g a s u d
  refine ⟨_,⟨coding F g c k.1 k.2.1,F,v,fitsSelf A T E F g c k⟩,?_⟩
  rintro y ⟨_,H,l,m⟩
  exact h x y F H v l (fitsMatch A T E F g c k H m)
theorem coverBy (e : equivR R) (s : RC β) (C : D γ) (P : γ → D β)
    (onC : ∀ w x, P w x → C w)
    (f : ∀ x, B x → ∃ w, P w x ∧ ∀ y, P w y → R x y)
    (d : restricted C) : doable R B := by
  obtain ⟨K,k⟩ := hasSelector s
  let J := fun w x => P w x ∧ K (P w) x
  have c : TCFor (lift R J) := by
    apply d _ (lifting R J e)
    rintro w z (h|⟨x,y,l,_,_⟩)
    · exact Or.inr h
    · exact Or.inl (onC w x l.1.1)
  obtain ⟨V,m,n⟩ := seen R J e c
  refine ⟨V,m,?_⟩
  intro x v
  obtain ⟨w,b,t⟩ := f x v
  obtain ⟨y,p,q,r⟩ := k (P w) ⟨x,b⟩
  have i : see J y := ⟨w,⟨p,q⟩,fun _ l => (r _ l.2).symm⟩
  obtain ⟨z,u,l⟩ := n y i
  exact ⟨z,u,e.2.2 _ _ _ l (e.2.1 _ _ (t y p))⟩
theorem series (a : narrow A) (s : RC Prop) (u : g) (h : separates A T E R U)
    (e : equivR R) (z : RC β)
    (f : ∀ x, B x → ∃ H, U x H ∧ eligible A T E H)
    (d : restricted (emptyCodes (ι := ι) (σ := σ) g)) : doable R B := by
  apply coverBy R B e z _ (instances A T g U) (fun _ _ k => k.1) _ d
  intro x v
  obtain ⟨H,l,m⟩ := f x v
  exact supply A T E H g R U a s u h x l m

#classicism_check exactEntry rowUnique bigger pinGraph common canOmit singleCondition inject coding atEntry known sound fitsSelf fitsMatch supply coverBy series
#classicism_types exactEntry rowUnique bigger pinGraph common canOmit singleCondition inject coding atEntry known sound fitsSelf fitsMatch supply coverBy series
end Classicism.RowImages
