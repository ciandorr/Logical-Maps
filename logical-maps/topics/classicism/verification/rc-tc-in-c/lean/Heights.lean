import PersistentChain

namespace Classicism.Heights
open PersistentChain
set_option linter.unusedSectionVars false
variable {σ α β : Type} [Ty σ] [Ty α] [Ty β]

def later (g p : Prop) := □ (g → p)
theorem now {g p : Prop} (u : g) (k : later g p) : p := box_elim k u
theorem carry {g p : Prop} (k : □ p) : later g p :=
  modal_K _ _ (nec% (show p → g → p from fun a _ => a)) k
theorem again {g p : Prop} (k : later g p) : later g (later g p) :=
  carry (modal_four _ k)
theorem mpG {g p q : Prop} (h : later g (p → q)) (k : later g p) : later g q :=
  modal_K _ _ (modal_K _ _ (nec% (show (g → p → q) → (g → p) → (g → q)
    from fun a b c => a c (b c))) h) k
theorem both {g p q : Prop} (h : later g p) (k : later g q) : later g (p ∧ q) :=
  mpG (mpG (carry (nec% (show p → q → p ∧ q from And.intro))) h) k
theorem trueThere (g : Prop) : later g g := nec% (show g → g from id)
theorem bare {g p : Prop} (k : later g p) : □ (later g p) := modal_four _ k
theorem unguard {g p q : Prop} (k : later g (p → q)) (pG : □ (p → g)) : □ (p → q) :=
  modal_K _ _ (modal_K _ _ (nec% (show (g → p → q) → (p → g) → p → q
    from fun h f t => h (f t) t)) k) pG

variable (g : Prop)
def steady (D : α → Prop) := ∀ a, D a → later g (D a)
def wi (D : α → Prop) := ∀ P : α → Prop, (∀ a, D a → later g (P a)) →
  later g (∀ a, D a → P a)

theorem wiReplace (D E : α → Prop) (u : g) (h : later g (∀ x, D x ↔ E x))
    (w : wi g D) : wi g E := by
  intro P k
  have t := w P (fun a d => k a ((now u h a).mp d))
  exact mpG (mpG (carry (nec% (show (∀ x, D x ↔ E x) → (∀ x, D x → P x) →
    ∀ x, E x → P x from fun e v x y => v x ((e x).mpr y)))) h) t

variable (R : σ → σ → Prop) (K : (σ → Prop) → σ → Prop)
def tower (a : σ → Prop) := later g (T (cand R g) (nextStep R g K) a)
def seg (a b : σ → Prop) := tower g R K b ∧ lt b a
def height (a : σ → Prop) := tower g R K a ∧ later g (wi g (seg g R K a))
def strictStep := ∀ a, cand R g a → ¬ le (nextStep R g K a) a
def active := later g (strictStep g R K)

theorem fromNoTC (e : equivR R) (h : chooses R K) (n : ¬TCFor R) (u : g) :
    strictStep g R K := by
  intro a c l
  obtain ⟨x,v,p,d⟩ := h a
  rcases d with f|k
  · apply n
    refine ⟨a,?_⟩
    intro z
    obtain ⟨y,b,s⟩ := f z
    have t := (s y).mp (e.1 y)
    refine ⟨y,t,b,?_⟩
    rintro w ⟨wz,aw⟩
    have r := e.2.2 y z w (e.2.1 _ _ t) wz
    exact (box_elim c).1 y w b aw (fun i => ⟨e.2.2 _ _ _ (e.2.1 _ _ r),e.2.2 _ _ _ r⟩)
  · exact k ⟨x,box_elim l x (Or.inr ⟨u,v,p,k⟩),fun _ => Iff.rfl⟩

theorem towerInside (u : g) {a} (t : tower g R K a) : cand R g a :=
  inside _ _ (moves R g K) (now u t)
theorem linear (u : g) {a b} (t : tower g R K a) (w : tower g R K b) :
    le a b ∨ le b a := linearT _ _ (moves R g K) (now u t) (now u w)
theorem towerStep {a} (t : tower g R K a) : tower g R K (nextStep R g K a) :=
  mpG (carry (nec% (stepT (cand R g) (nextStep R g K) a))) t
theorem towerAdvance (u : g) {a b} (t : tower g R K b) (h : seg g R K b a) :
    le (nextStep R g K a) b :=
  (pivots _ _ (moves R g K) (now u t)).2 a (now u h.1) h.2

variable (Z : (σ → Prop) → Prop)
def initial := (∀ a, Z a → tower g R K a) ∧
  (∀ a b, Z a → seg g R K a b → Z b)
def closedCut := later g (initial g R K Z ∧ steady g Z ∧ wi g Z)
def following (b : σ → Prop) := ∃ a, Z a ∧ b = nextStep R g K a
def sumCut (x : σ) := g ∧ ∃ a, Z a ∧ nextStep R g K a x

theorem unionValid (k : closedCut g R K Z) :
    PT R (sumCut g R K Z) ∧ ∀ x, sumCut g R K Z x → g := by
  refine ⟨?_,fun _ w => w.1⟩
  rintro x y ⟨u,a,p,l⟩ ⟨_,b,r,j⟩ q
  have m := (now u k).1.1
  have f := towerStep g R K (m a p)
  have h := towerStep g R K (m b r)
  rcases linear g R K u f h with v|v
  · exact (box_elim (towerInside g R K u h)).1 _ _ (box_elim v _ l) j q
  · exact (box_elim (towerInside g R K u f)).1 _ _ l (box_elim v _ j) q

theorem upperStep (u : g) (k : closedCut g R K Z) (a : σ → Prop) (z : Z a) :
    le (nextStep R g K a) (sumCut g R K Z) := by
  have c := towerInside g R K u (towerStep g R K ((now u k).1.1 a z))
  exact modal_K _ _ (modal_K _ _ (nec% (show (PT R (nextStep R g K a) ∧
    ∀ x, nextStep R g K a x → g) → (g → Z a) →
    sub (nextStep R g K a) (sumCut g R K Z) from
    fun d t x h => ⟨d.2 x h,a,t (d.2 x h),h⟩)) c) ((now u k).2.1 a z)

theorem least (u : g) (k : closedCut g R K Z) (b : σ → Prop)
    (v : ∀ a, Z a → le (nextStep R g K a) b) : le (sumCut g R K Z) b := by
  have l := (now u k).2.2 (fun a => le (nextStep R g K a) b)
    (fun a p => carry (modal_four _ (v a p)))
  exact modal_K _ _ (nec% (show (g → ∀ a, Z a → le (nextStep R g K a) b) →
    sub (sumCut g R K Z) b from fun t _ w =>
      w.2.elim fun a j => box_elim (t w.1 a j.1) _ j.2)) l

theorem sumLub (u : g) (k : closedCut g R K Z) :
    Lub (cand R g) (following g R K Z) (sumCut g R K Z) := by
  refine ⟨modal_K _ _ (nec% (unionValid g R K Z)) (bare k),?_,?_⟩
  · rintro b ⟨a,h,rfl⟩
    exact upperStep g R K Z u k a h
  · intro b _ l
    exact least g R K Z u k b (fun a h => l _ ⟨a,h,rfl⟩)

theorem ordinarySum (u : g) (k : closedCut g R K Z) :
    T (cand R g) (nextStep R g K) (sumCut g R K Z) := by
  apply limitT _ _ _ _ _ (sumLub g R K Z u k)
  rintro b ⟨a,h,rfl⟩
  exact now u (towerStep g R K ((now u k).1.1 a h))

theorem sumTower (k : closedCut g R K Z) : tower g R K (sumCut g R K Z) :=
  mpG (mpG (carry (nec% (ordinarySum g R K Z))) (trueThere g)) (again k)

theorem sumSegment (u : g) (k : closedCut g R K Z) (s : strictStep g R K) :
    ∀ a, Z a ↔ seg g R K (sumCut g R K Z) a := by
  intro a
  have m := (now u k).1
  constructor
  · intro z
    have w := m.1 a z
    have l := towerInside g R K u w
    have f := upperStep g R K Z u k a z
    exact ⟨w,trans ((moves R g K a l).2) f,fun h => s a l (trans f h)⟩
  · rintro ⟨a',t⟩
    em_cases z : Z a
    · exact z
    · apply False.elim
      apply t.2
      apply least g R K Z u k a
      intro b y
      have v := m.1 b y
      have p := (splitTower _ _ (moves R g K) (pivots _ _ (moves R g K) (now u v))
        (now u a')).resolve_right
      em_cases l : le (nextStep R g K b) a
      · exact l
      · have b' := p l
        em_cases d : le b a
        · exact False.elim (z ((anti b' d).symm ▸ y))
        · exact False.elim (z (m.2 b a y ⟨a',b',d⟩))


theorem sumHeight (k : closedCut g R K Z) (s : active g R K) :
    height g R K (sumCut g R K Z) := by
  let E := seg g R K (sumCut g R K Z)
  have h : later g (∀ a, Z a ↔ E a) :=
    mpG (mpG (mpG (carry (nec% (sumSegment g R K Z))) (trueThere g)) (again k)) s
  have w : later g (wi g Z) := mpG (carry (nec% (show
      initial g R K Z ∧ steady g Z ∧ wi g Z → wi g Z from fun l => l.2.2))) k
  exact ⟨sumTower g R K Z k,
    mpG (mpG (mpG (carry (nec% (wiReplace g Z E))) (trueThere g)) (again h)) w⟩

theorem bounded (u : g) (k : closedCut g R K Z) (s : active g R K) :
    ∃ a, height g R K a ∧ ¬ Z a ∧ ∀ b, Z b → lt b a := by
  have h := sumSegment g R K Z u k (now u s)
  exact ⟨_,sumHeight g R K Z k s,fun p => ((h _).mp p).2.2 (refl _),
    fun b p => ((h b).mp p).2⟩

theorem persists (a : σ → Prop) (w : height g R K a) : later g (height g R K a) :=
  both (again w.1) (again w.2)

theorem strictFuture (a b : σ → Prop) (u : g) (s : strictStep g R K)
    (w : tower g R K a) (l : le (nextStep R g K a) b) : lt a b := by
  have c := towerInside g R K u w
  exact ⟨trans ((moves R g K a c).2) l,fun v => s _ c (trans l v)⟩

theorem segSteady (u : g) (s : active g R K) (a : σ → Prop) (h : tower g R K a) :
    steady g (seg g R K a) := by
  intro b t
  have l := towerAdvance g R K u h t
  exact both (again t.1) (mpG (mpG (mpG (mpG
    (carry (nec% (strictFuture g R K b a))) (trueThere g)) s)
    (again t.1)) (carry (modal_four _ l)))

theorem getWI (a b : σ → Prop) (u : g) (w : wi g (seg g R K a))
    (t : seg g R K a b) : wi g (seg g R K b) := by
  intro P p
  have h : ∀ x, seg g R K a x → later g (lt x b → P x) := by
    intro x v
    rcases linear g R K u v.1 t.1 with l|l
    · em_cases k : le b x
      · exact mpG (carry (nec% (show le b x → lt x b → P x from
          fun e z => False.elim (z.2 e)))) (carry (modal_four _ k))
      · exact mpG (carry (nec% (show P x → lt x b → P x from fun j _ => j)))
          (p _ ⟨v.1,l,k⟩)
    · exact mpG (carry (nec% (show le b x → lt x b → P x from
        fun e z => False.elim (z.2 e)))) (carry (modal_four _ l))
  have y := w (fun x => lt x b → P x) h
  exact mpG (mpG (carry (nec% (show le b a →
    (∀ x, seg g R K a x → lt x b → P x) → ∀ x, seg g R K b x → P x from
    fun l j x v => j x ⟨v.1,trans v.2.1 l,fun m => v.2.2 (trans l m)⟩ v.2)))
      (carry (modal_four _ t.2.1))) y

theorem heightInitial (u : g) (s : active g R K) :
    initial g R K (height g R K) := by
  refine ⟨fun _ h => h.1,?_⟩
  intro a b h t
  exact ⟨t.1,mpG (mpG (mpG (carry (nec% (getWI g R K a b))) (trueThere g)) h.2)
    (segSteady g R K u s a h.1 b t)⟩

theorem notRigid (u : g) (s : active g R K) : ¬later g (wi g (height g R K)) := by
  intro w
  have k : closedCut g R K (height g R K) :=
    both (mpG (mpG (carry (nec% (heightInitial g R K))) (trueThere g)) (again s))
      (both (carry (nec% (persists g R K))) w)
  obtain ⟨a,h,n,_⟩ := bounded g R K _ u k s
  exact n h

#classicism_check now carry again mpG both trueThere bare unguard wiReplace fromNoTC towerInside linear towerStep towerAdvance unionValid upperStep least sumLub ordinarySum sumTower sumSegment sumHeight bounded persists strictFuture segSteady getWI heightInitial notRigid
#classicism_types now carry again mpG both trueThere bare unguard wiReplace fromNoTC towerInside linear towerStep towerAdvance unionValid upperStep least sumLub ordinarySum sumTower sumSegment sumHeight bounded persists strictFuture segSteady getWI heightInitial notRigid
end Classicism.Heights
