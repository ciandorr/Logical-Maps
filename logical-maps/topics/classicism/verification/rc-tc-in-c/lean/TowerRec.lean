import PersistentChain
import FutureRec

namespace Classicism.TowerRec
open PersistentChain FutureRec
set_option linter.unusedSectionVars false
variable {ι σ : Type} [Ty ι] [Ty σ]
variable (r : ι → ι → Prop)
theorem accDown (a : ι) (w : accessible r a) : below r (accessible r) a := by
  apply box_elim w (fun b => below r (accessible r) b)
  exact nec% (show ∀ b, below r (fun c => below r (accessible r) c) b →
    below r (accessible r) b from
      fun b => liftBelow r _ _ b (nec% (accProgress r)))

variable (X : (σ → Prop) → Prop) (f : (σ → Prop) → (σ → Prop))
def predT (b a : σ → Prop) : Prop := T X f b ∧ lt b a
def safe (a : σ → Prop) := M X f a ∧ accessible (predT X f) a
def unionSafe (i : σ) := ∃ a, safe X f a ∧ a i

theorem safePers (a : σ → Prop) (s : safe X f a) : □ (safe X f a) :=
  modal_K _ _ (modal_K _ _ (nec% (show M X f a → accessible (predT X f) a → safe X f a
    from fun u v => ⟨u,v⟩)) (modal_four _ s.1)) (modal_four _ s.2)

theorem predStep (a : σ → Prop) (h : Steps X f) (s : safe X f a) :
    ∀ b, predT X f b (f a) → accessible (predT X f) b := by
  rintro b ⟨hb,w⟩
  have t := box_elim s.1
  have k := (splitTower X f h (pivots X f h t) hb).elim id
    (fun u => False.elim (w.2 u))
  em_cases p : le a b
  · rw [anti k p]
    exact s.2
  · exact box_elim (accDown _ _ s.2) b ⟨hb,k,p⟩

theorem safeStep (h : □ (Steps X f)) (a : σ → Prop) (s : safe X f a) : safe X f (f a) :=
  ⟨stepM X f a s.1,accProgress _ _ (modal_K _ _
    (modal_K _ _ (nec% (predStep X f a)) h) (safePers X f a s))⟩

theorem predLimit (a : σ → Prop) (h : Steps X f) (l : Lub X (safe X f) a) :
    ∀ b, predT X f b a → accessible (predT X f) b := by
  rintro b ⟨hb,w⟩
  em_cases p : accessible (predT X f) b
  · exact p
  · apply False.elim
    apply w.2
    apply l.2.2 b (inside X f h hb)
    intro z sz
    em_cases u : le z b
    · exact u
    · have k := (linearT X f h hb (box_elim sz.1)).elim id (fun v => False.elim (u v))
      exact False.elim (p (box_elim (accDown _ _ sz.2) b ⟨hb,k,u⟩))

theorem safeLimit (h : □ (Steps X f)) (a : σ → Prop) (l : □ (Lub X (safe X f) a)) :
    safe X f a :=
  ⟨modal_K _ _ (nec% (limitT X f (safe X f) a (fun _ hz => box_elim hz.1))) l,
   accProgress _ _ (modal_K _ _ (modal_K _ _ (nec% (predLimit X f a)) h) l)⟩

theorem safeUpper (a : σ → Prop) (s : safe X f a) : le a (unionSafe X f) :=
  modal_K _ _ (nec% (show safe X f a → sub a (unionSafe X f) from
    fun v _ hx => ⟨a,v,hx⟩)) (safePers X f a s)

theorem safeFixed (h : □ (Steps X f)) (l : □ (Lub X (safe X f) (unionSafe X f))) :
    X (unionSafe X f) ∧ f (unionSafe X f) = unionSafe X f := by
  have s := safeLimit X f h _ l
  have j := (box_elim l).1
  exact ⟨j,anti (safeUpper X f _ (safeStep X f h _ s)) (box_elim h _ j).2⟩

theorem safeChain (h : Steps X f) : Chain (predT X f) (safe X f) := by
  intro a b sa sb ne
  have u := box_elim sa.1
  have v := box_elim sb.1
  exact (linearT X f h u v).elim
    (fun k => Or.inl ⟨u,k,fun w => ne (anti k w)⟩)
    (fun k => Or.inr ⟨v,k,fun w => ne (anti w k)⟩)

variable (E : ι → ι → Prop) (B : ι → Prop) (C : (σ → Prop) → ι → Prop)
theorem safeClasses (h : Steps X f) (rc : RC ι) (e : FutureRec.Equivalence E)
    (n : NoTransversal E) (p : Partial E B) (c : ∀ a, safe X f a → Cover E (C a)) :
    ∃ H : (σ → Prop) → ι → Prop, (∀ a, safe X f a → Row (H a)) ∧
      Separates E B (safe X f) C H ∧ Partial E (pool B (safe X f) H) ∧
      ∃ x, ∀ y, pool B (safe X f) H y → ¬E x y :=
  classesForAccessible _ E B _ C (safeChain X f h) (fun _ v => v.2) rc e n p c

variable (R : σ → σ → Prop) (g : Prop) (K : (σ → Prop) → σ → Prop)
def stages := safe (cand R g) (nextStep R g K)
def allStages := unionSafe (cand R g) (nextStep R g K)

theorem partialAll : PT R (allStages R g K) ∧ ∀ x, allStages R g K x → g := by
  constructor
  · rintro x y ⟨a,ha,ax⟩ ⟨b,hb,by'⟩ q
    rcases levels_linear R g K ha.1 hb.1 with k|k
    · exact (box_elim (inside _ _ (moves R g K) (box_elim hb.1))).1
        _ _ (box_elim k _ ax) by' q
    · exact (box_elim (inside _ _ (moves R g K) (box_elim ha.1))).1
        _ _ ax (box_elim k _ by') q
  · rintro x ⟨a,ha,ax⟩
    exact (box_elim (inside _ _ (moves R g K) (box_elim ha.1))).2 x ax

theorem Qequiv : FutureRec.Equivalence (Q R) :=
  ⟨fun _ _ => Iff.rfl,fun _ _ h z => (h z).symm,
    fun _ _ _ h k z => (h z).trans (k z)⟩

theorem missedDespiteUnion (n : NoTransversal (Q R)) (rc : RC σ)
    (D : (σ → Prop) → σ → Prop) (c : ∀ a, stages R g K a → Cover (Q R) (D a)) :
    ∃ H : (σ → Prop) → σ → Prop, (∀ a, stages R g K a → Row (H a)) ∧
      Separates (Q R) (allStages R g K) (stages R g K) D H ∧
      Partial (Q R) (pool (allStages R g K) (stages R g K) H) ∧
      ∃ x, ∀ y, pool (allStages R g K) (stages R g K) H y → ¬Q R x y :=
  safeClasses _ _ _ _ D (moves R g K) rc (Qequiv R) n (partialAll R g K).1 c

theorem noPersistentLub (n : NoTransversal (Q R)) (h : chooses R K) (hg : g) :
    ¬ □ (Lub (cand R g) (stages R g K) (allStages R g K)) := by
  intro l
  have j : nextStep R g K (allStages R g K) = allStages R g K :=
    (safeFixed _ _ (nec% (moves R g K)) l).2
  apply n
  refine ⟨allStages R g K,(partialAll R g K).1,?_⟩
  obtain ⟨x,k,u,w⟩ := h (allStages R g K)
  rcases w with a|nh
  · intro z
    obtain ⟨y,hy,q⟩ := a z
    exact ⟨y,hy,(Qequiv R).2.1 _ _ q⟩
  · have b : nextStep R g K (allStages R g K) x := Or.inr ⟨hg,k,u,nh⟩
    rw [j] at b
    exact False.elim (nh ⟨x,b,fun _ => Iff.rfl⟩)

#classicism_check accDown safePers predStep safeStep predLimit safeLimit safeUpper safeFixed safeChain safeClasses partialAll Qequiv missedDespiteUnion noPersistentLub
#classicism_types accDown safePers predStep safeStep predLimit safeLimit safeUpper safeFixed safeChain safeClasses partialAll Qequiv missedDespiteUnion noPersistentLub
end Classicism.TowerRec
