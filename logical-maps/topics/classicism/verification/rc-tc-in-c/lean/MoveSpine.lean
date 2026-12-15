import DenseSpine
namespace Classicism.MoveSpine
open FutureRec Heights Forest CurrentHeight MaskTest DenseCut DenseSpine
open CutSwitch NarrowChain ForceFit BranchEnd RegularNames
set_option linter.unusedSectionVars false
variable {σ : Type} [Ty σ]
variable (g c q p : Prop) (x y : N σ) (K : D σ → D σ) (E : σ → D σ)
abbrev labAt := ForceFit.label p (fun z => Contract.cut q p z y) (Contract.cut q p) K E
theorem describes (s : later p q) (u : p) (a0 : ∃ a : σ, a = a) (v : active q K E) :
    ∀ z, prior p z (reduced q p y K E) ↔ ∃ i, prior q i y ∧ labAt q p y K E i = z := by
  have t := ForceFit.embedding p (fun z => Contract.cut q p z y) (Contract.cut q p) K E
    (modal_K _ _ (nec% (Contract.cutLaws q p)) (bare s))
    (modal_K _ _ (nec% (NarrowChain.field q p y)) (bare s)) a0 (GuardCompare.narrow s v)
  intro i
  refine (t.1 i).trans ?_
  exact ⟨fun e => e.elim fun z h => ⟨z,h.1.2,h.2⟩,fun e => e.elim fun z h => ⟨z,⟨u,h.1⟩,h.2⟩⟩
theorem preserve (s : later p q) (u : p) (l : later c p)
    (a0 : ∃ a : σ, a = a) (v : active q K E) (h : sound q c y) :
    sound p c (reduced q p y K E) := by
  intro P k
  let f := labAt q p y K E
  let t := reduced q p y K E
  have b := h (fun z => P (f z)) (fun z d =>
    k _ ((describes q p y K E s u a0 v _).mpr ⟨z,d,rfl⟩))
  have j : later p q → p → (∃ a : σ, a = a) → active q K E →
      (∀ z, prior q z y → core c (P (f z))) → ∀ z, prior p z t → core c (P z) := by
    intro a i m e w z d
    obtain ⟨r,k',rfl⟩ := (describes q p y K E a i m e z).mp d
    exact w _ k'
  obtain ⟨a,_⟩ := a0
  exact mpG (mpG (mpG (mpG (mpG (carry (nec% j)) (carry (bare s))) l)
    (carry (nec% (show ∃ a : σ, a = a from ⟨a,rfl⟩)))) (carry (bare v))) b
theorem translate (w : window g c q) (k : □ (keeps g c)) :
    later c (q = g) := ChainReturn.guards g c q w.2.1 w.2.2 k
theorem change (w : window g c q) (d : window g c p) (k : □ (keeps g c)) :
    later c (q = p) :=
  mpG (mpG (carry (nec% (show q = g → p = g → q = p from fun i j => i.trans j.symm)))
    (translate g c q w k)) (translate g c p d k)
theorem monotone (w : window g c q) (d : window g c p) (k : □ (keeps g c)) (s : later p q)
    (a0 : ∃ a : σ, a = a) (v : active g K E) (M : D (N σ)) (h : image q c x M) :
    image p c x M := by
  obtain ⟨z,j,rfl⟩ := h
  have e := change g c q p w d k
  have f := GuardCompare.narrow w.2.1 v
  have b := NarrowChain.same c q p z K E e a0 f j.1
  refine ⟨_,⟨isRank p _ _,?_,preserve c q p z K E s d.1 d.2.2 a0 f j.2.2⟩,codeEq c _ _ b⟩
  have i : q = p → reduced q p z K E = z → prior q z x → prior p (reduced q p z K E) x := by
    intro r t m
    rw [t,← r]
    exact m
  exact mpG (mpG (mpG (carry (nec% i)) e) b) j.2.1

def union (M : D (N σ)) := ∃ h, window g c h ∧ image h c x M
def cmp (M L : D (N σ)) := union g c x M ∧ less g c M L
variable (M L : D (N σ))
theorem inUnion (w : window g c q) (h : image q c x M) : union g c x M := ⟨q,w,h⟩
theorem joint (k : □ (keeps g c)) (a0 : ∃ a : σ, a = a) (v : active g K E)
    (h : union g c x M) (j : union g c x L) :
    ∃ t, window g c t ∧ image t c x M ∧ image t c x L := by
  obtain ⟨r,w,d⟩ := h
  obtain ⟨t,u,l⟩ := j
  have i : later (r ∧ t) r := nec% (show r ∧ t → r from And.left)
  have e : later (r ∧ t) t := nec% (show r ∧ t → t from And.right)
  have b : window g c (r ∧ t) :=
    ⟨⟨w.1,u.1⟩,GuardCompare.narrow i w.2.1,both w.2.2 u.2.2⟩
  exact ⟨_,b,monotone g c r _ x K E w b k i a0 v M d,monotone g c t _ x K E u b k e a0 v L l⟩
theorem lessChange (e : later c (q = g)) : less q c M L ↔ less g c M L := by
  have r : q = g → (∀ i j, M i → L j → prior q i j) → ∀ i j, M i → L j → prior g i j :=
    fun w h => w ▸ h
  have t : q = g → (∀ i j, M i → L j → prior g i j) → ∀ i j, M i → L j → prior q i j :=
    fun w h => w.symm ▸ h
  exact ⟨fun h => mpG (mpG (carry (nec% r)) e) h,fun h => mpG (mpG (carry (nec% t)) e) h⟩
theorem linear (k : □ (keeps g c)) (a0 : ∃ a : σ, a = a) (v : active g K E) :
    Chain (cmp g c x) (union g c x) := by
  intro i j h d n
  obtain ⟨r,w,a,b⟩ := joint g c x K E i j k a0 v h d
  have e := translate g c r w k
  exact (chain r c x w.2.2 i j a b n).imp
    (fun l => ⟨h,(lessChange g c r _ _ e).mp l.2⟩)
    (fun l => ⟨d,(lessChange g c r _ _ e).mp l.2⟩)
theorem earlier (w : window g c q) (k : □ (keeps g c)) (a0 : ∃ a : σ, a = a)
    (v : active g K E) (m : ◇ c) (h : image q c x M) (i : cmp g c x L M) : image q c x L := by
  obtain ⟨b,j,rfl⟩ := h
  obtain ⟨r,_,t⟩ := i.1
  obtain ⟨y,_,rfl⟩ := t
  have u := (lessChange g c q _ _ (translate g c q w k)).mpr i.2
  obtain ⟨z,l,o⟩ := hits q c b y j.2.2 (notPoss c m _ ((DenseSpine.compare q c y b).mp u))
  have t' := DenseSpine.here q c x z (inheritPart q c x b z w.2.2 j l)
  em_cases n : code c y = code c z
  · rw [n]
    exact t'
  · have b' := linear g c x K E k a0 v _ _ i.1 (inUnion g c q x _ w t') n
    have bad : prior g y z → y ≠ z := fun h e => strict g z (e ▸ h)
    have bad' : prior g z y → y ≠ z := fun h e => strict g z (e ▸ h)
    exact False.elim (o (b'.elim
      (fun h => mpG (carry (nec% bad)) ((DenseSpine.compare g c y z).mp h.2))
      (fun h => mpG (carry (nec% bad')) ((DenseSpine.compare g c z y).mp h.2))))

theorem wf (k : □ (keeps g c)) (a0 : ∃ a : σ, a = a)
    (v : active g K E) (m : ◇ c) : internalWF (cmp g c x) (union g c x) := by
  intro P h
  rintro U ⟨b,w,u⟩
  apply DenseSpine.induct b c x w.2.2 m P _ U u
  intro T d ih
  apply h _ (inUnion g c b x T w d)
  intro J e
  exact ih J ⟨earlier g c b x K E T J w k a0 v m d e,
    (lessChange g c b J T (translate g c b w k)).mpr e.2⟩
theorem order (k : □ (keeps g c)) (a0 : ∃ a : σ, a = a)
    (v : active g K E) (m : ◇ c) : LexOrder.wo (union g c x) (cmp g c x) := by
  refine ⟨⟨?_,?_⟩,linear g c x K E k a0 v,wf g c x K E k a0 v m⟩
  · rintro _ ⟨r,_,y,_,rfl⟩ h
    exact noEdge g c y m ((DenseSpine.compare g c _ _).mp h.2)
  · rintro _ _ _ ⟨r,_,a,_,rfl⟩ ⟨t,_,b,_,rfl⟩ ⟨z,_,d,_,rfl⟩ i j
    exact ⟨i.1,(DenseSpine.compare g c a d).mpr (mpG (mpG (carry (nec% ((forestLaws g).1 a b d)))
      ((DenseSpine.compare g c a b).mp i.2)) ((DenseSpine.compare g c b d).mp j.2))⟩
theorem maximum (s : later c g) (u : g) (k : □ (keeps g c)) (a0 : ∃ a : σ, a = a)
    (v : active g K E) (m : ◇ c) (b : Reaching.boundedWO) (z : RC Prop) :
    ∃ p, window g c p ∧ ∀ M, union g c x M ↔ image p c x M := by
  have o := order g c x K E k a0 v m
  have d : decreases g c (union g c x) (fun L r => image r c x L) :=
    fun T _ r t i j e => monotone g c r t x K E i j k e a0 v T
  obtain ⟨t,i,h⟩ := common g c _ _ s u b ⟨_,o⟩ z d
  exact ⟨t,i,fun T => ⟨fun f => h T f f,inUnion g c t x T i⟩⟩

#classicism_check describes preserve translate change monotone inUnion joint lessChange linear earlier wf order maximum
#classicism_types describes preserve translate change monotone inUnion joint lessChange linear earlier wf order maximum
end Classicism.MoveSpine
