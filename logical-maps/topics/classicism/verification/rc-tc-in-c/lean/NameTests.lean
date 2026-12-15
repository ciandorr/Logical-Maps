import TestJoins
import FutureRec
namespace Classicism.NameTests
open PersistentChain AmbientGap TestJoins Heights
set_option linter.unusedSectionVars false
variable {σ : Type} [Ty σ]
variable (g : Prop) (K : (σ → Prop) → σ → Prop)
def choice := ∀ P, ∃ x, K P x ∧ (∀ y, K P y → y = x) ∧ ((∃ y, P y) → P x)
def support (N : σ → Prop) := le N (fun _ => g)
def name (N : σ → Prop) := support g N ∧ later g (FutureRec.Row N)
def pick (P : σ → Prop) (x : σ) := g ∧ K P x
theorem picked (P : σ → Prop) (u : g) (h : choice K) : FutureRec.Row (pick g K P) := by
  obtain ⟨x,t,v,_⟩ := h P
  exact ⟨x,⟨u,t⟩,fun y s => v y s.2⟩
theorem isName (P : σ → Prop) (h : later g (choice K)) : name g (pick g K P) :=
  ⟨nec% (show sub (pick g K P) (fun _ => g) from fun _ v => v.1),
    mpG (mpG (carry (nec% (picked g K P))) (trueThere g)) h⟩
theorem attains (P : σ → Prop) (h : later g (choice K)) :
    test (pick g K P) P = (g ∧ ∃ y, P y) := by
  have k : (g → choice K) → (test (pick g K P) P ↔ (g ∧ ∃ y, P y)) := by
    intro j
    constructor
    · rintro ⟨x,t,v⟩
      exact ⟨t.1,x,v⟩
    · rintro ⟨u,v⟩
      obtain ⟨x,w,_,z⟩ := j u P
      exact ⟨x,⟨u,w⟩,z v⟩
  exact modalized_fregean _ _ (modal_K _ _ (nec% k) h)

variable (S U N H : σ → Prop)
theorem scores (u : g → choice K) (t : sub S (fun _ => g))
    (k : test (pick g K (fun x => S x ∧ ¬U x)) S →
      test (pick g K (fun x => S x ∧ ¬U x)) U) : sub S U := by
  intro x y
  em_cases z : U x
  · exact z
  · obtain ⟨a,c,d,w⟩ := u (t _ y) (fun i => S i ∧ ¬ U i)
    have m := w ⟨x,y,z⟩
    obtain ⟨b,r,s⟩ := k ⟨a,⟨t _ y,c⟩,m.1⟩
    exact False.elim (m.2 ((d b r.2) ▸ s))
theorem enough (h : later g (choice K)) (t : support g S)
    (k : ∀ J, name g J → below (test J S) (test J U)) : le S U :=
  modal_K _ _ (modal_K _ _ (modal_K _ _ (nec% (scores g K S U)) h) t)
    (k _ (isName g K _ h))

variable (Z : (σ → Prop) → Prop)
def adequateNames := ∀ J, name g J → sup Z J (test J S)
theorem namesCriterion (h : later g (choice K)) (t : support g S)
    (z : ∀ a, Z a → support g a) :
    ambient Z S ↔ adequateNames g S Z := by
  refine ⟨fun j J _ => point Z S J j,?_⟩
  intro k
  exact ⟨fun a v => enough g K a S h (z a v) (fun J j => (k J j).1 a v),
    fun B b => enough g K S B h t (fun J j => (k J j).2 (test J B)
      (fun a y => testMono J _ _ (b a y)))⟩

theorem rowAgreement (r : FutureRec.Row N) (k : test N H) : sub N H := by
  obtain ⟨x,_,j⟩ := r
  obtain ⟨y,t,w⟩ := k
  intro a b
  exact ((j y t).trans (j a b).symm) ▸ w
theorem agrees (n : name g N) : below (test N H) (sub N H) := by
  have f : (g → FutureRec.Row N) → sub N (fun _ => g) → test N H → sub N H :=
    fun k s v => rowAgreement N H (k (v.elim fun x e => s x e.1)) v
  exact modal_K _ _ (modal_K _ _ (nec% f) n.2) n.1
theorem compatibleValue (p q : Prop) (n : name g N) (m : name g H)
    (u : sup Z N p) (w : sup Z H q) : below (test N H) (p ↔ q) := by
  have i := bTrans (agrees g N H n) (respects Z N H p q u w)
  have b : below (test N H) (test H N) :=
    nec% (show test N H → test H N from fun h => h.elim fun x t => ⟨x,t.2,t.1⟩)
  have j := bTrans b (bTrans (agrees g H N m) (respects Z H N q p w u))
  exact modal_K _ _ (modal_K _ _ (nec% (show (test N H → p → q) →
    (test N H → q → p) → (test N H → (p ↔ q))
    from fun a d e => ⟨a e,d e⟩)) i) j
theorem exclusive (n : name g N) (d : □ (∀ x, S x → ¬U x)) :
    below (test N S) (¬ test N U) := by
  have k : (g → FutureRec.Row N) → sub N (fun _ => g) → (∀ x, S x → ¬U x) →
      test N S → ¬ test N U := by
    rintro u v i ⟨x,l,s⟩ q
    exact i x s (rowAgreement N U (u (v x l)) q x l)
  exact modal_K _ _ (modal_K _ _ (modal_K _ _ (nec% k) n.2) n.1) d

#classicism_check picked isName attains scores enough namesCriterion rowAgreement agrees compatibleValue exclusive
#classicism_types picked isName attains scores enough namesCriterion rowAgreement agrees compatibleValue exclusive
end Classicism.NameTests
