import BranchEnd
import RegularCut
namespace Classicism.BranchCore
open Forest BranchEnd FutureRec Heights
set_option linter.unusedSectionVars false
variable {ι α σ : Type} [Ty ι] [Ty α] [Ty σ]
variable (r : ι → ι → Prop) (D P : ι → Prop)
def step := ∀ a, D a → (∀ b, r b a → P b) → P a
def ask (x : ι) := step r D P → (∀ a b, D a → r b a → D b) → D x → P x
theorem aux : progressive r (ask r D P) := by
  exact nec% (show ∀ a, below r (ask r D P) a → ask r D P a
    from fun a h j s t => j a t (fun b k => box_elim h b k j s (s a b t k)))

theorem wf (f : ∀ a b, D a → r b a → D b) (h : ∀ a, D a → accessible r a) :
    internalWF r D :=
  fun Q t a k => accAt r _ (aux r D Q) a (h a k) t f k
theorem ordinary (h : ∀ a, accessible r a) : internalWF r (fun _ => True) :=
  wf r _ (fun _ _ _ _ => True.intro) (fun a _ => h a)

variable (g : Prop) (T : Tree α → Prop)
def subset := ∀ x, T x → member g x
def stem := subset g T ∧ down g T ∧ Chain (prior g) T
def core (x : Tree α) := g ∧ member g x ∧ later g (T x)

theorem minimum (h : stem g T) : Blocks.Minima (prior g) T :=
  RegularCut.minOfWF _ _ h.2.2 (wf _ _ h.2.1 (fun a _ => wellFounded g a))

theorem inside (x : Tree α) (p : core g T x) : T x := now p.1 p.2.2
theorem keepMember (x : Tree α) (t : member g x) : □ (member g x) := by
  obtain ⟨z,rfl⟩ := t
  exact nec% (show member g (Bisim.node (base g) z) from ⟨z,rfl⟩)
theorem stays (x : Tree α) (p : core g T x) : later g (core g T x) :=
  both (trueThere g) (both (carry (keepMember g x p.2.1)) (again p.2.2))
theorem downCore (v : later g (stem g T)) : down g (core g T) := by
  intro a b c h
  refine ⟨c.1,(priorMember g b a h).1,?_⟩
  exact mpG (mpG (mpG (carry (nec% (show stem g T → T a → prior g b a → T b
    from fun u => u.2.1 a b))) v) c.2.2) (priorPersistent g b a h).2
theorem coreIsBranch (v : later g (stem g T)) : branch g (core g T) :=
  ⟨fun _ h => ⟨h.1,h.2.1,stays g T _ h⟩,downCore g T v,
    fun a b h k => (now h.1 v).2.2 a b (inside g T a h) (inside g T b k)⟩

theorem best (C : Tree α → Prop) (k : branch g C)
    (p : later g (∀ x, C x → T x)) : ∀ x, C x → core g T x := by
  intro x h
  have t := k.1 x h
  refine ⟨t.1,t.2.1,?_⟩
  exact mpG (mpG (carry (nec% (show (∀ x, C x → T x) → C x → T x
    from fun q => q x))) p) t.2.2


variable (S : Tree (σ → Prop) → Prop) (K : (σ → Prop) → σ → Prop)
    (E : σ → σ → Prop)
def capped := endOf g K E (core g S)
def openEnd := ¬∃ a, member g a ∧ ∀ x, prior g x a ↔ S x
theorem capLaw (a0 : ∃ x : σ, x = x) (v : active g K E) (h : later g (stem g S)) :
    □ (∀ z, prior g z (capped g S K E) ↔ core g S z) :=
  represents g K E _ a0 (modal_K _ _ (nec% (coreIsBranch g S)) (bare h)) v
theorem loss (i : g) (a0 : ∃ x : σ, x = x) (v : active g K E) (h : later g (stem g S))
    (w : openEnd g S) : ∃ x, S x ∧ ¬later g (S x) := by
  em_cases t : ∃ x, S x ∧ ¬later g (S x)
  · exact t
  · apply False.elim
    apply w
    refine ⟨capped g S K E,isRank g _ _,?_⟩
    intro x
    apply (box_elim (capLaw g S K E a0 v h) x).trans
    constructor
    · exact inside g S x
    · intro l
      em_cases u : later g (S x)
      · exact ⟨i,(now i h).1 _ l,u⟩
      · exact False.elim (t ⟨x,l,u⟩)

theorem boundary (i : g) (a0 : ∃ x : σ, x = x) (v : active g K E)
    (h : later g (stem g S)) (w : openEnd g S) :
    ∃ x, S x ∧ ¬later g (S x) ∧ ∀ b, prior g b x ↔ prior g b (capped g S K E) := by
  have q := now i h
  obtain ⟨x,u,n,k⟩ := minimum g S q (fun b => ¬later g (S b)) (loss g S K E i a0 v h w)
  refine ⟨x,u,n,?_⟩
  intro b
  refine Iff.trans ?_ (box_elim (capLaw g S K E a0 v h) b).symm
  constructor
  · intro l
    have d := q.2.1 x b u l
    refine ⟨i,q.1 _ d,?_⟩
    em_cases t : later g (S b)
    · exact t
    · rcases k b d t with e|j
      · subst b
        exact False.elim (strict g _ l)
      · exact False.elim (strict g _ ((forestLaws g).1 _ _ _ l j))
  · intro p
    have t : b ≠ x := fun e => n (e ▸ p.2.2)
    exact (q.2.2 b x (inside g S b p) u t).elim id
      (fun j => False.elim (n (downCore g S h b x p j).2.2))


variable (q : Prop) (a : Tree α)
def brief := later g (q → ¬later g q)
def modified (x : Tree α) := prior g x a ∨ (q ∧ stem g T ∧ T a ∧ T x)
theorem cutStem : stem g (fun x => prior g x a) := by
  have w := cutBranch g a
  exact ⟨fun x h => (w.1 x h).2.1,w.2⟩
theorem adjust (u : q) (s : stem g T) (d : T a) :
    ∀ x, modified g T q a x ↔ T x :=
  fun x => ⟨fun h => h.elim (s.2.1 a x d) (fun j => j.2.2.2),
    fun t => Or.inr ⟨u,s,d,t⟩⟩
theorem newStem : stem g (modified g T q a) := by
  em_cases h : q ∧ stem g T ∧ T a
  · have e := adjust g T q a h.1 h.2.1 h.2.2
    have s := h.2.1
    exact ⟨fun x p => s.1 x ((e x).mp p),
        fun x y d m => (e y).mpr (s.2.1 x y ((e x).mp d) m),
        fun x y p t => s.2.2 x y ((e x).mp p) ((e y).mp t)⟩
  · have e : ∀ x, modified g T q a x → prior g x a :=
      fun _ p => p.elim id (fun k => False.elim (h ⟨k.1,k.2.1,k.2.2.1⟩))
    have s := cutStem g a
    exact ⟨fun x p => s.1 x (e x p),
      fun x y d m => Or.inl (s.2.1 x y (e x d) m),
      fun x y p t => s.2.2 x y (e x p) (e y t)⟩
theorem drops (v : brief g q) :
    ¬core g (modified g T q a) a := by
  intro p
  have k : later g q := mpG (carry (nec% (show modified g T q a a → q
    from fun h => h.elim (fun t => False.elim (strict g a t)) And.left))) p.2.2
  exact now p.1 v (now p.1 k) k
theorem modifiedCut (v : brief g q) :
    ∀ x, core g (modified g T q a) x ↔ prior g x a := by
  intro x
  constructor
  · intro p
    rcases inside g _ _ p with k|⟨_,s,t,w⟩
    · exact k
    · em_cases h : x = a
      · subst x
        exact False.elim (drops g T q a v p)
      · have j := downCore g _ (carry (nec% (newStem g T q a)))
        exact (s.2.2 x a w t h).elim id (fun k => False.elim (drops g T q a v (j x a p k)))
  · intro e
    have l := priorPersistent g x a e
    exact ⟨l.1,(priorMember g x a e).1,
      mpG (carry (nec% (show prior g x a → modified g T q a x from Or.inl))) l.2⟩
theorem modifyId (v : brief g q) :
    core g (modified g T q a) = (fun x => prior g x a) :=
  intensionality _ _ (modal_K _ _ (nec% (modifiedCut g T q a)) (bare v))
theorem capModified (a0 : ∃ x : σ, x = x) (v : active g K E) (z : brief g q)
    (x : Tree (σ → Prop)) (m : member g x) :
    capped g (modified g S q x) K E = x := by
  unfold capped
  rw [modifyId g S q x z]
  exact roundTrip g K E a0 v x m
theorem short (p : Prop) : brief g (p ∧ ¬later g p) := by
  exact carry (nec% (show p ∧ ¬later g p → ¬later g (p ∧ ¬later g p)
    from fun h t => h.2 (mpG (carry (nec% (show p ∧ ¬later g p → p from And.left))) t)))

#classicism_check aux wf ordinary minimum inside keepMember stays downCore coreIsBranch best capLaw loss boundary cutStem adjust newStem drops modifiedCut modifyId capModified short
#classicism_types aux wf ordinary minimum inside keepMember stays downCore coreIsBranch best capLaw loss boundary cutStem adjust newStem drops modifiedCut modifyId capModified short
end Classicism.BranchCore
