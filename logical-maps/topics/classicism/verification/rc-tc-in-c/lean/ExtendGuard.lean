import TowerRec
namespace Classicism.ExtendGuard
open FutureRec
set_option linter.unusedSectionVars false
variable {ι τ : Type} [Ty ι] [Ty τ]
variable (r s : ι → ι → Prop) (p q : Prop)
def inc := ∀ x y, s x y → r x y
theorem shrinkStep (P : ι → Prop) (u : □ (inc r s)) (h : progressive s P) :
    ∀ a, below r P a → P a := by
  intro a v
  exact box_elim h a (modal_K _ _ (modal_K _ _ (nec% (show inc r s →
    (∀ b, r b a → P b) → ∀ b, s b a → P b from
    fun t z b m => z b (t b a m))) u) v)
theorem shrink (P : ι → Prop) (u : □ (inc r s)) (h : progressive s P) :
    progressive r P :=
  modal_K _ _ (modal_K _ _ (nec% (shrinkStep r s P)) (modal_four _ u)) (modal_four _ h)
theorem shrinkAt (a : ι) (u : □ (inc r s)) (k : accessible r a) :
    ∀ P, progressive s P → P a :=
  fun P h => accAt r P (shrink r s P u h) a k
theorem mono (a : ι) (u : □ (inc r s)) (k : accessible r a) :
    accessible s a :=
  modal_K _ _ (modal_K _ _ (nec% (shrinkAt r s a)) (modal_four _ u)) (modal_four _ k)

def dep (b a : ι) := p ∧ r b a
def reached (a : ι) := accessible (dep r p) a
def gate (a : ι) := p ∧ ∀ b, r b a → reached r p b
theorem keep (a : ι) (e : □ (q → p)) (h : reached r p a) : reached r q a :=
  mono _ _ a (modal_K _ _ (nec% (show (q → p) → inc (dep r p) (dep r q)
    from fun k _ _ v => ⟨k v.1,v.2⟩)) e) h
theorem restrictGate (a : ι) : □ (gate r p a → p) :=
  nec% (show gate r p a → p from And.left)
theorem step (a : ι) : reached r (gate r p a) a := by
  apply accProgress
  exact nec% (show ∀ b, dep r (gate r p a) b a → reached r (gate r p a) b from
    fun b v => keep r p _ b (restrictGate r p a) (v.1.2 b v.2))
theorem extend (a : ι) (k : gate r p a) : ∃ t : Prop, t ∧ □ (t → p) ∧
    reached r t a ∧ ∀ b, reached r p b → reached r t b :=
  ⟨_,k,restrictGate r p a,step r p a,fun b => keep r p _ b (restrictGate r p a)⟩
def same := ∀ a b, r a b ↔ s a b
theorem localize (e : same r s) :
    ∃ t : Prop, t ∧ ∀ a, accessible s a → reached r t a :=
  ⟨_,e,fun a => mono s (dep r (same r s)) a (nec% (show inc s (dep r (same r s))
    from fun x y h => (h.1 x y).mp h.2))⟩

def can (a : ι) := ∃ t : Prop, t ∧ reached r t a
theorem lower (a b : ι) (h : p) (t : reached r p a) (m : r b a) : reached r p b :=
  box_elim (TowerRec.accDown _ _ t) b ⟨h,m⟩
theorem lowerCan (a b : ι) (u : can r a) (m : r b a) : can r b := by
  obtain ⟨w,k,j⟩ := u
  exact ⟨w,k,lower r w a b k j m⟩
variable (D : ι → Prop)
def firstMiss (a : ι) := D a ∧ ¬reached r p a ∧ ∀ b, r b a → reached r p b
def trouble := ∀ t : Prop, t → ¬ ∀ a, D a → reached r t a

theorem existsMiss (w : internalWF r D) (bad : trouble r D) (u : p) : ∃ a, firstMiss r p D a := by
  em_cases e : ∃ a, firstMiss r p D a
  · exact e
  · apply False.elim
    apply bad _ u
    apply w
    intro a h y
    em_cases z : reached r p a
    · exact z
    · exact False.elim (e ⟨a,h,z,y⟩)

theorem belongs (a : ι) (u : p) (f : firstMiss r p D a) : can r a :=
  ⟨gate r p a,⟨u,f.2.2⟩,step r p a⟩
theorem further (c : Chain r D) (u : p) (a b : ι) (h : D a) (k : reached r p a)
    (f : firstMiss r p D b) : r a b := by
  have n : a ≠ b := fun t => f.2.1 (t ▸ k)
  exact (c a b h f.1 n).elim id (fun j => False.elim (f.2.1 (lower r p a b u k j)))

theorem nextMiss (w : internalWF r D) (c : Chain r D) (bad : trouble r D)
    (u : p) (a : ι) (f : firstMiss r p D a) :
    ∃ b, firstMiss r (gate r p a) D b ∧ r a b := by
  have z : gate r p a := ⟨u,f.2.2⟩
  obtain ⟨b,t⟩ := existsMiss r _ D w bad z
  exact ⟨b,t,further r _ D c z a b f.1 (step r p a) t⟩
variable (B : τ → Prop) (G : τ → Prop)
def basis := (∀ i, B i → G i) ∧ ∀ w : Prop, w → ∃ i, B i ∧ □ (G i → w)
theorem cofinal (w : internalWF r D) (c : Chain r D) (bad : trouble r D)
    (k : basis B G) (a : ι) (h : D a) (t : can r a) :
    ∃ i b, B i ∧ firstMiss r (G i) D b ∧ can r b ∧ r a b := by
  obtain ⟨u,z,l⟩ := t
  obtain ⟨i,b,j⟩ := k.2 u z
  have s := k.1 i b
  obtain ⟨y,v⟩ := existsMiss r _ D w bad s
  exact ⟨i,y,b,v,belongs r _ D y s v,further r _ D c s a y h (keep r _ _ a j l) v⟩

#classicism_check shrinkStep shrink shrinkAt mono keep restrictGate step extend localize lower lowerCan existsMiss belongs further nextMiss cofinal
#classicism_types shrinkStep shrink shrinkAt mono keep restrictGate step extend localize lower lowerCan existsMiss belongs further nextMiss cofinal
end Classicism.ExtendGuard
