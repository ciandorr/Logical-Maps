import SharedMasks
namespace Classicism.MaskClosure
open FutureRec Blocks Switches LexOrder MaskTest Support OutputBlocks CurrentRec
open PersistentChain OrderedCovers CoverLift SliceLift Unavoidable EmptyFailure
open QuotientBlocks Latent OpenCone Heights GateWords
set_option linter.unusedSectionVars false
variable {σ ι : Type} [Ty σ] [Ty ι]
variable (g : Prop) (D' U : D σ) (x : σ)
def contact := ∀ c : Prop, ¬c → later c g → ∃ y, D' y ∧ later c (y = x)
theorem contains (d : D' x) : contact g D' x :=
  fun _ _ _ => ⟨x,d,carry (nec% (show x = x from rfl))⟩
theorem larger (h : contact g D' x) (k : ∀ y, D' y → U y) : contact g U x := by
  intro c f l
  obtain ⟨y,v,b⟩ := h c f l
  exact ⟨y,k y v,b⟩
theorem trans (h : contact g D' x) (k : ∀ y, D' y → contact g U y) :
    contact g U x := by
  intro c f l
  obtain ⟨y,v,b⟩ := h c f l
  obtain ⟨z,m,d⟩ := k y v c f l
  exact ⟨z,m,mpG (mpG (carry (nec% (show z = y → y = x → z = x from Eq.trans))) d) b⟩
theorem coordinate (p : Prop) (h : contact g D' x) (t : ¬p) (v : later p g) :
    contact g (fun y => D' y ∧ later p (y = x)) x := by
  intro c f l
  obtain ⟨y,d,m⟩ := h (p ∨ c) (fun b => b.elim t f)
    (modal_K _ _ (modal_K _ _ (nec% (show (p → g) → (c → g) → p ∨ c → g from
       fun i j a => a.elim i j)) v) l)
  exact ⟨y,⟨d,link _ _ _ (nec% (show p → p ∨ c from Or.inl)) m⟩,
    link _ _ _ (nec% (show c → p ∨ c from Or.inr)) m⟩
theorem basis (h : contact g D' x) (u : g) (n : ¬D' x) :
    HeightBasis.baseBy D' (fun y => g ∧ y ≠ x) :=
  HeightBasis.byExclusion (fun a b : σ => a = b) g x D' _ h
    (fun _ d => ⟨u,fun k => n (k ▸ d)⟩) (fun _ _ => trueThere _)
theorem pinFails (h : contact g D' x) (u : g) (n : ¬D' x) (v : ¬vicinity)
    (p : Prop) (a : p) (b : ∀ y, D' y → later p (D' y)) : False := by
  let w := p ∧ ¬D' x
  have k : w := ⟨a,n⟩
  refine HeightBasis.noMeet _ _ (basis g D' x h u n) v (g ∧ w) ⟨u,k⟩ ?_
  intro y m
  have f : (p → D' y) → g ∧ w → g ∧ y ≠ x :=
    fun j i => ⟨i.1,fun t => i.2.2 (t ▸ j i.2.1)⟩
  exact modal_K _ _ (nec% f) (b y m)
variable (A : D ι) (V : ι → D σ)
def found (i : ι) (p : Prop) := ∃ y, V i y ∧ later (g ∧ ¬p) (y = x)
theorem allHere (h : contact g D' x) (a : GuardSize.narrow A) (s : RC Prop)
    (f : covers A D' V) : ∃ i, A i ∧ contact g (V i) x := by
  have t : GuardSize.enough (fun p : Prop => p) :=
    fun p u => ⟨p,u,u,trueThere _⟩
  have l : ∀ q : Prop, q → q → ∃ i, A i ∧ found g x V i q := by
    intro q d _
    obtain ⟨y,k,v⟩ := h (g ∧ ¬q) (fun m => m.2 d) (GuardSize.leftMeet g _)
    obtain ⟨i,b,n⟩ := f y k
    exact ⟨i,b,y,n,v⟩
  obtain ⟨i,b,z⟩ := GuardSize.cell A _ _ s a t l
  refine ⟨i,b,?_⟩
  intro c e j
  obtain ⟨q,⟨_,y,d,w⟩,_,m⟩ := z _ e
  have r : later c (¬q) :=
    modal_K _ _ (nec% (show (q → ¬c) → c → ¬q from fun h a b => h b a)) m
  exact ⟨y,d,link _ _ _ (both j r) w⟩

#classicism_check contains larger trans coordinate basis pinFails allHere
#classicism_types contains larger trans coordinate basis pinFails allHere
end Classicism.MaskClosure
