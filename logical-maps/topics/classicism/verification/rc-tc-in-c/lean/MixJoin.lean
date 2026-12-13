import PatchJoin
import Heights
namespace Classicism.MixJoin
open FinHist Protected PersistentChain AmbientGap FutureRec Heights
set_option linter.unusedSectionVars false
variable {σ : Type} [Ty σ] (E : σ → Pred σ) (H : Prop → Pred σ)
def test (d : Prop) := ∃ y, H d y
def ceiling (q : Prop) := ∀ d y, H d y → later d q
def supremum (q : Prop) := ceiling H q ∧ ∀ p, ceiling H p → later q p
def bits (P : Pred σ) := ∃ d y, H d y ∧ P = fun z => d ∧ E y z
def blend (S : Pred σ) := ∀ d y, H d y → later d (∀ z, S z ↔ E y z)
def apart := ∀ d y c x, H d y → H c x → later d (c → Q E y x)
def live := ∀ d y, H d y → later d (equivR E)
def localPick (S : Pred σ) :=
  ∀ d y, H d y → later d (∃ z, S z ∧ E y z) ∧ later d (∀ z, S z → E y z)
theorem clip (q : Prop) (k : supremum H q) (S : Pred σ) (b : blend E H S) :
    ambient (bits E H) (fun z => q ∧ S z) := by
  constructor
  · rintro P ⟨d,y,h,rfl⟩
    exact modal_K _ _ (nec% (show (d → q ∧ (∀ z, S z ↔ E y z)) →
      sub (fun z => d ∧ E y z) (fun z => q ∧ S z) from fun f z a =>
        ⟨(f a.1).1, ((f a.1).2 z).mpr a.2⟩)) (both (k.1 d y h) (b d y h))
  intro U u
  have t : ceiling H (sub S U) := by
    intro d y h
    have a := u _ ⟨d,y,h,rfl⟩
    exact modal_K _ _ (modal_K _ _ (nec% (show sub (fun z => d ∧ E y z) U →
      (d → ∀ z, S z ↔ E y z) → d → sub S U from fun f i e z w =>
        f z ⟨e,(i e z).mp w⟩)) a) (b d y h)
  exact modal_K _ _ (nec% (show (q → sub S U) → sub (fun z => q ∧ S z) U from
    fun f z a => f a.1 z a.2)) (k.2 _ t)
theorem outer (S : Pred σ) (a : ambient (bits E H) S) (l : live E H) :
    supremum H (∃ z, S z) := by
  constructor
  · intro d y h
    exact modal_K _ _ (modal_K _ _ (nec% (show sub (fun z => d ∧ E y z) S →
      (d → equivR E) → d → ∃ z, S z from fun f k v =>
        ⟨y,f y ⟨v,(k v).1 y⟩⟩)) (a.1 _ ⟨d,y,h,rfl⟩)) (l d y h)
  intro q k
  have b : le S (fun _ => q) := by
    apply a.2
    rintro P ⟨d,y,h,rfl⟩
    exact modal_K _ _ (nec% (show (d → q) → sub (fun z => d ∧ E y z) (fun _ => q)
      from fun u _ w => u w.1)) (k d y h)
  exact modal_K _ _ (nec% (show sub S (fun _ => q) → (∃ z, S z) → q from
    fun u v => v.elim fun z w => u z w)) b
theorem exactOn (S : Pred σ) (a : ambient (bits E H) S) (k : apart E H) : blend E H S := by
  intro d y h
  have l := a.1 _ ⟨d,y,h,rfl⟩
  have u : le S (fun z => d → E y z) := by
    apply a.2
    rintro P ⟨c,x,j,rfl⟩
    exact modal_K _ _ (nec% (show (d → c → Q E y x) →
      sub (fun z => c ∧ E x z) (fun z => d → E y z) from
      fun i z w t => (i t w.1 z).mpr w.2)) (k d y c x h j)
  exact modal_K _ _ (modal_K _ _ (nec% (show sub (fun z => d ∧ E y z) S →
    sub S (fun z => d → E y z) → d → ∀ z, S z ↔ E y z from
    fun i j t z => ⟨fun w => j z w t,fun w => i z ⟨t,w⟩⟩)) l) u

theorem enlarge (l : live E H) (S : Pred σ) (p : localPick E H S) :
    blend E H (fun z => ∃ u, S u ∧ E u z) := by
  intro d y h
  have v : equivR E ∧ (∃ z, S z ∧ E y z) ∧ (∀ z, S z → E y z) →
      ∀ z, (∃ u, S u ∧ E u z) ↔ E y z := by
    rintro ⟨e,⟨u,a,b⟩,j⟩ z
    constructor
    · rintro ⟨w,m,n⟩
      exact e.2.2 _ _ _ (j w m) n
    · exact fun t => ⟨u,a,e.2.2 _ _ _ (e.2.1 _ _ b) t⟩
  exact mpG (carry (nec% v)) (both (l d y h) (both (p d y h).1 (p d y h).2))
theorem pick (l : live E H) (S : Pred σ) (b : blend E H S) : localPick E H S := by
  intro d y h
  exact ⟨mpG (carry (nec% (show equivR E ∧ (∀ z, S z ↔ E y z) → ∃ z, S z ∧ E y z
    from fun u => ⟨y,(u.2 y).mpr (u.1.1 y),u.1.1 y⟩))) (both (l d y h) (b d y h)),
    mpG (carry (nec% (show (∀ z, S z ↔ E y z) → ∀ z, S z → E y z from
      fun u z => (u z).mp))) (b d y h)⟩
theorem criterion (l : live E H) (k : apart E H) :
    (∃ S, ambient (bits E H) S) ↔ (∃ q, supremum H q) ∧ (∃ P, localPick E H P) := by
  constructor
  · rintro ⟨S,a⟩
    exact ⟨⟨_,outer E H S a l⟩,⟨S,pick E H l S (exactOn E H S a k)⟩⟩
  · rintro ⟨⟨q,b⟩,⟨S,p⟩⟩
    exact ⟨_,clip E H q b _ (enlarge E H l S p)⟩
def fresh (c : Prop) (y : σ) (S : Pred σ) := c ∧ ∃ z, E y z ∧ ¬ S z
theorem newGuard (c : Prop) (y : σ) (S : Pred σ)
    (u : ¬le (fun z => c ∧ E y z) S) : ◇ (fresh E c y S) := by
  em_cases t : ◇ (fresh E c y S)
  · exact t
  apply False.elim
  apply u
  have k : ¬fresh E c y S → sub (fun z => c ∧ E y z) S := by
    intro h z w
    em_cases m : S z
    · exact m
    exact False.elim (h ⟨w.1,z,w.2,m⟩)
  exact modal_K _ _ (nec% k) (box_not_of_not_dia _ t)
theorem disjoint (c d : Prop) (x y : σ) (S : Pred σ)
    (a : le (fun z => d ∧ E x z) S) (b : later d (c → Q E x y)) :
    later d (¬fresh E c y S) :=
  modal_K _ _ (modal_K _ _ (nec% (show sub (fun z => d ∧ E x z) S →
    (d → c → Q E x y) → d → ¬fresh E c y S from fun f l h v =>
      v.2.elim fun z w => w.2 (f z ⟨h,(l h v.1 z).mpr w.1⟩))) a) b

#classicism_check clip outer exactOn enlarge pick criterion newGuard disjoint
#classicism_types clip outer exactOn enlarge pick criterion newGuard disjoint
end Classicism.MixJoin
