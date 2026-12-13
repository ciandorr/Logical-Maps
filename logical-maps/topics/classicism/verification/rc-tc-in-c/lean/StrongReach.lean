import OrderReach
namespace Classicism.StrongReach
open FinHist FutureRec Heights Protected Reaching LexOrder OrderReach
set_option linter.unusedSectionVars false
variable {σ : Type} [Ty σ]
variable (r : σ → Pred σ) (G : Patch σ)
def respects := ∀ y z x, twin r y z → r z x → r y x
def strictGuard (x : σ) (p : Prop) := ready G p x ∧
  ∀ y, r y x → ∀ q, G y q → q → later (p ∧ q) (r y x)
def strong := protects r G ∧
  ∀ x y, r y x → ∀ p q, G x p → p → G y q → q → later (p ∧ q) (r y x)
theorem compare (v : strong r G) (p : Prop) (x y : σ) (a : ready G p x)
    (b : ready G p y) (m : r y x) : later p (r y x) := by
  obtain ⟨g,o,t,k⟩ := a
  obtain ⟨h,w,l,s⟩ := b
  exact implications p _ _ (both k s) (v.2 x y m g h o t w l)
theorem inherited (a : protects r G) : strong r (strictGuard r G) := by
  constructor
  · intro x y e p q u _ v _
    obtain ⟨g,o,t,k⟩ := u.1
    obtain ⟨h,w,l,s⟩ := v.1
    have m := implications _ _ _ (nec% (show p ∧ q → p from And.left)) k
    have n := implications _ _ _ (nec% (show p ∧ q → q from And.right)) s
    exact implications _ _ _ (both m n) (a x y e g h o t w l)
  · intro x y d p q u _ v _
    obtain ⟨h,w,l,s⟩ := v.1
    have m := nec% (show p ∧ q → p from And.left)
    have n := implications _ _ _ (nec% (show p ∧ q → q from And.right)) s
    exact implications _ _ _ (both m n) (u.2 y d h w l)
def askFor (x z : σ) (p : Prop) :=
  ∃ h, G z h ∧ h ∧ p = (h ∧ r z x)
theorem askExists (t : total G) (x z : σ) : ∃ p, askFor r G x z p := by
  obtain ⟨h,l,w⟩ := t z
  exact ⟨_,h,l,w,rfl⟩
theorem firstCap (x : σ) (A : Pred σ) (w : ordered A) (k : ∀ z, A z → r z x)
    (t : total G) (u : boundedWO) (rc : RC Prop) :
    ∃ p : Prop, p ∧ ∀ z, A z → ∃ h, G z h ∧ h ∧ later p (h ∧ r z x) := by
  obtain ⟨K,s⟩ := hasSelector rc
  let F := fun z p => askFor r G x z p ∧ K (askFor r G x z) p
  have d : ∀ i p q, A i → F i p → F i q → p = q := by
    intro z p q _ h j
    obtain ⟨_,_,_,l⟩ := s _ (askExists r G t x z)
    exact (l _ h.2).trans (l _ j.2).symm
  have c : ∀ i p, A i → F i p → p := by
    rintro i p m ⟨⟨h,_,l,e⟩,_⟩
    subst p
    exact ⟨l,k i m⟩
  obtain ⟨p,v,b⟩ := boundGraph A u w F d c
  refine ⟨p,v,?_⟩
  intro z m
  obtain ⟨q,j,o,_⟩ := s _ (askExists r G t x z)
  have a := b z q m ⟨j,o⟩
  obtain ⟨h,i,l,e⟩ := j
  subst q
  exact ⟨h,i,l,a⟩
theorem totalStrong (a : protects r G) (t : total G) (u : boundedWO) (rc : RC Prop)
    (v : respects r) (o : sections r (fun _ => True)) : total (strictGuard r G) := by
  intro x
  obtain ⟨A,w,k,j⟩ := o x trivial
  obtain ⟨p,d,b⟩ := firstCap r G x A w k t u rc
  obtain ⟨g,i,l⟩ := t x
  let c := g ∧ p ∧ respects r
  refine ⟨c,⟨⟨g,i,l,nec% (show c → g from And.left)⟩,?_⟩,l,d,v⟩
  intro y m q f n
  obtain ⟨z,o',e⟩ := j y m
  obtain ⟨h,i',l',k'⟩ := b z o'
  have H := implications _ _ _ (nec% (show c ∧ q → p from fun s => s.1.2.1)) k'
  have J := implications _ _ _ H (nec% (show h ∧ r z x → h from And.left))
  have L := implications _ _ _ H (nec% (show h ∧ r z x → r z x from And.right))
  have B := both (nec% (show c ∧ q → q from And.right)) J
  have E := implications _ _ _ B (a y z e q h f n i' l')
  have R := nec% (show c ∧ q → twin r y z → r z x → r y x from
    fun s => s.1.2.2 y z x)
  exact mpG (mpG R E) L
#classicism_check compare inherited askExists firstCap totalStrong
#classicism_types compare inherited askExists firstCap totalStrong
end Classicism.StrongReach
