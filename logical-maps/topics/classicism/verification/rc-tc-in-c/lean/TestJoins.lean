import AmbientGap
namespace Classicism.TestJoins
open PersistentChain AmbientGap
set_option linter.unusedSectionVars false
variable {σ : Type} [Ty σ]
def test (N a : σ → Prop) := ∃ x, N x ∧ a x
def below (p q : Prop) := □ (p → q)
def sup (Z : (σ → Prop) → Prop) (N : σ → Prop) (p : Prop) :=
  (∀ a, Z a → below (test N a) p) ∧
  ∀ q, (∀ a, Z a → below (test N a) q) → below p q
theorem bRefl (p : Prop) : below p p := nec% (show p → p from id)
theorem bTrans {p q r : Prop} (u : below p q) (v : below q r) : below p r :=
  modal_K _ _ (modal_K _ _ (nec% (show (p → q) → (q → r) → p → r from
    fun f h x => h (f x))) u) v
theorem bEq {p q : Prop} (u : below p q) (w : below q p) : p = q :=
  modalized_fregean p q
    (modal_K _ _ (modal_K _ _ (nec% (show (p → q) → (q → p) → (p ↔ q)
      from Iff.intro)) u) w)
variable (Z : (σ → Prop) → Prop) (S N L : σ → Prop) (p q : Prop)
theorem unique (u : sup Z N p) (w : sup Z N q) : p = q :=
  bEq (u.2 q w.1) (w.2 p u.1)
theorem testMono (h : le N L) : below (test S N) (test S L) :=
  modal_K _ _ (nec% (show sub N L → test S N → test S L from
    fun k a => a.elim fun x v => ⟨x,v.1,k x v.2⟩)) h
theorem adjoint : below (test N S) p ↔ le S (fun x => N x → p) :=
  ⟨fun k => modal_K _ _ (nec% (show (test N S → p) → sub S (fun x => N x → p)
    from fun h x v w => h ⟨x,w,v⟩)) k,
    fun k => modal_K _ _ (nec% (show sub S (fun x => N x → p) → test N S → p
    from fun h v => v.elim fun x w => h x w.2 w.1)) k⟩
theorem point (h : ambient Z S) : sup Z N (test N S) := by
  refine ⟨fun a y => testMono N _ _ (h.1 a y),?_⟩
  intro r t
  exact (adjoint S N r).mpr (h.2 _ (fun a y => (adjoint a N r).mp (t a y)))

def adequate (Z : (σ → Prop) → Prop) (S : σ → Prop) :=
  ∀ N, sup Z N (test N S)
theorem reflect (h : below (test (fun x => ¬L x) N) False) : le N L := by
  have k : (test (fun x => ¬L x) N → False) → sub N L := by
    intro n x hx
    em_cases t : L x
    · exact t
    · exact False.elim (n ⟨x,t,hx⟩)
  exact modal_K _ _ (nec% k) h
theorem disjoint (h : le N L) : below (test (fun x => ¬L x) N) False :=
  modal_K _ _ (nec% (show sub N L → test (fun x => ¬L x) N → False from
    fun k u => u.elim fun x t => t.1 (k x t.2))) h
theorem exactCriterion : ambient Z S ↔ adequate Z S := by
  refine ⟨fun k J => point Z S J k,?_⟩
  intro h
  exact ⟨fun a k => reflect a S (bTrans ((h (fun x => ¬S x)).1 a k)
    (disjoint S S (refl S))),
    fun U k => reflect S U ((h (fun x => ¬U x)).2 False
      (fun a t => disjoint a U (k a t)))⟩

theorem respects (u : sup Z N p) (w : sup Z L q) :
    below (sub N L) (p → q) := by
  have e : below p (sub N L → q) := by
    apply u.2
    intro a k
    exact modal_K _ _ (nec% (show (test L a → q) → test N a → sub N L → q from
      fun f h j => h.elim fun x t => f ⟨x,j x t.1,t.2⟩)) (w.1 a k)
  exact modal_K _ _ (nec% (show (p → sub N L → q) → sub N L → p → q
    from fun h d b => h b d)) e

theorem linear (u : sup Z N p) (r : Prop) :
    sup Z (fun x => r ∧ N x) (r ∧ p) := by
  constructor
  · intro a k
    exact modal_K _ _ (nec% (show (test N a → p) → test (fun x => r ∧ N x) a → r ∧ p
      from fun f h => h.elim fun x t => ⟨t.1.1, f ⟨x,t.1.2,t.2⟩⟩)) (u.1 a k)
  · intro s k
    have e : below p (r → s) := u.2 _ (fun a l => modal_K _ _
      (nec% (show (test (fun x => r ∧ N x) a → s) → test N a → r → s from
        fun f h v => h.elim fun x t => f ⟨x,⟨v,t.1⟩,t.2⟩)) (k a l))
    exact modal_K _ _ (nec% (show (p → r → s) → r ∧ p → s from fun h t => h t.2 t.1)) e

theorem additive (u : sup Z N p) (w : sup Z L q) :
    sup Z (fun x => N x ∨ L x) (p ∨ q) := by
  constructor
  · intro a k
    exact modal_K _ _ (modal_K _ _ (nec% (show (test N a → p) → (test L a → q) →
      test (fun x => N x ∨ L x) a → p ∨ q from
      fun f j h => h.elim fun x t => t.1.imp (fun i => f ⟨x,i,t.2⟩)
        (fun i => j ⟨x,i,t.2⟩))) (u.1 a k)) (w.1 a k)
  · intro s k
    have e : below p s := u.2 _ (fun a l => modal_K _ _
      (nec% (show (test (fun x => N x ∨ L x) a → s) → test N a → s from
        fun f h => h.elim fun x t => f ⟨x,Or.inl t.1,t.2⟩)) (k a l))
    have f : below q s := w.2 _ (fun a l => modal_K _ _
      (nec% (show (test (fun x => N x ∨ L x) a → s) → test L a → s from
        fun h v => v.elim fun x t => h ⟨x,Or.inr t.1,t.2⟩)) (k a l))
    exact modal_K _ _ (modal_K _ _ (nec% (show (p → s) → (q → s) → p ∨ q → s
      from fun i j y => y.elim i j)) e) f

theorem noTest (R : σ → σ → Prop) (g : Prop) (K : (σ → Prop) → σ → Prop)
    (s : Heights.strictStep g R K) : ¬adequate (allStages R g K) S :=
  fun a => noJoin R g S K s ((exactCriterion _ _).mpr a)

#classicism_check bRefl bTrans bEq unique testMono adjoint point reflect disjoint exactCriterion respects linear additive noTest
#classicism_types bRefl bTrans bEq unique testMono adjoint point reflect disjoint exactCriterion respects linear additive noTest
end Classicism.TestJoins
