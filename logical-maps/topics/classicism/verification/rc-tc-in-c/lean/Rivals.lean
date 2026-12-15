import SharedMasks
namespace Classicism.Rivals
open FutureRec Blocks Switches LexOrder MaskTest OutputBlocks
open PersistentChain CoverLift SliceLift Unavoidable EmptyFailure
open Latent OpenCone Heights GateWords GuardSize RowImages
set_option linter.unusedSectionVars false
variable {ι σ β : Type} [Ty ι] [Ty σ] [Ty β]
variable (A : D ι) (T : ι → D σ) (E : ι → σ → D σ)
variable (g : Prop) (R : β → D β) (B : D β) (U : β → D (Seq ι σ))
def special (x : β) :=
  ∃ W, instances A T g U W x ∧ ∀ y, instances A T g U W y → R x y
def difficult (x : β) := B x ∧ ¬special A T g R U x
theorem positive (e : equivR R) (z : RC β) (n : ¬doable R B)
    (d : restricted (emptyCodes (ι := ι) (σ := σ) g)) :
    ¬doable R (difficult A T g R B U) :=
  PositiveType.avoid R B e n _ (coverBy R _ e z _ (instances A T g U)
    (fun _ _ k => k.1) (fun _ v => v) d)
theorem reply (x : β) (h : difficult A T g R B U x) (W : D (Slot ι σ))
    (t : instances A T g U W x) : ∃ y, instances A T g U W y ∧ ¬R x y := by
  em_cases w : ∃ y, instances A T g U W y ∧ ¬R x y
  · exact w
  · apply False.elim
    apply h.2
    refine ⟨W,t,?_⟩
    intro y b
    em_cases k : R x y
    · exact k
    · exact False.elim (w ⟨y,b,k⟩)
variable (F : Seq ι σ) (p : Prop)
def protectedRow (i : ι) (z : σ) :=
  ∃ c, ¬c ∧ later c p ∧ apart T E i z c
def secure (i : ι) :=
  ∃ z, point F i z ∧ protectedRow T E p i z
def agreeAt (i : ι) (r : Prop) :=
  secure T E F p i → omitBit T E F p i r
theorem canPin (v : total A T F) (i : ι) (a : A i) :
    ∃ r : Prop, agreeAt T E F p i r ∧ r := by
  em_cases w : secure T E F p i
  · obtain ⟨x,k,c,f,h,d⟩ := w
    obtain ⟨z,b,l⟩ := v i a
    have m := rowUnique F i z x l k
    subst z
    have u : later c (p ∧ ¬¬c) :=
      both h (nec% (show c → ¬¬c from fun e y => y e))
    exact ⟨¬c,fun _ => ⟨x,b,k,bigger _ _ _ _ _ _ u d⟩,f⟩
  · exact ⟨True,fun t => False.elim (w t),trivial⟩
theorem combined (v : total A T F) (a : narrow A) (s : RC Prop) :
    ∃ r : Prop, r ∧ ∀ i z, A i → point F i z → secure T E F p i →
       apart T E i z (p ∧ ¬r) := by
  obtain ⟨r,u,h⟩ := GuardSize.choose A _ s a (canPin A T E F p v)
  refine ⟨r,u,?_⟩
  intro i z t k m
  obtain ⟨q,b,_,l⟩ := h i t
  obtain ⟨x,_,j,d⟩ := b m
  have f := rowUnique F i x z j k
  subst x
  have n : later (p ∧ ¬q) (p ∧ ¬r) :=
    modal_K _ _ (nec% (show (r → q) → p ∧ ¬q → p ∧ ¬r from
      fun e y => ⟨y.1,fun c => y.2 (e c)⟩)) l
  exact bigger _ _ _ _ _ _ n d
def pinned := later p g ∧ ∀ i z, A i → point F i z → later p (point F i z)
def echo (u : Prop) (H : Seq ι σ) :=
   ∀ i, A i → ∀ z w, point F i z → point H i w →
      later (p ∧ ¬u) (w = z) ∧ (secure T E F p i → E i z w)
theorem move (x : β) (h : difficult A T g R B U x) (t : U x F)
    (v : total A T F) (a : narrow A) (s : RC Prop)
    (k : pinned A g F p) (u : Prop) (b : u) :
    ∃ y H, U y H ∧ ¬R x y ∧ total A T H ∧ echo A T E F p u H := by
  obtain ⟨r,m,l⟩ := combined A T E F p v a s
  let c := p ∧ (¬r ∨ ¬u)
  have d : ¬c := fun w => w.2.elim (fun f => f m) (fun f => f b)
  have j := leftMeet p (¬r ∨ ¬u)
  have w : fits A T (code F c) F := by
    intro i z
    obtain ⟨x',o,a'⟩ := v i z
    exact ⟨x',o,a',known F c i x' (link _ _ _ j (k.2 i x' z a'))⟩
  obtain ⟨y,⟨_,H,o,a'⟩,f⟩ := reply A T g R B U x h _
    ⟨coding F g c d (link _ _ _ j k.1),F,t,w⟩
  refine ⟨y,H,o,f,?_,?_⟩
  · intro i e
    obtain ⟨z,n,b',_⟩ := a' i e
    exact ⟨z,n,b'⟩
  · intro i e z w' m' n'
    obtain ⟨w'',q,l',i'⟩ := a' i e
    have xw := rowUnique H i w'' w' l' n'
    subst w''
    have idc := sound F c i z w' (link _ _ _ j (k.2 i z e m')) i'
    have v₁ : later (p ∧ ¬u) c :=
      nec% (show p ∧ ¬u → c from fun y => ⟨y.1,Or.inr y.2⟩)
    have v₂ : later (p ∧ ¬r) c :=
      nec% (show p ∧ ¬r → c from fun y => ⟨y.1,Or.inl y.2⟩)
    exact ⟨link _ _ _ v₁ idc,fun a'' => l i z e m' a'' w' q (link _ _ _ v₂ idc)⟩

variable (i : ι) (z : σ)
def others (w : σ) := T i w ∧ ¬ E i z w
theorem outside (k : point F i z) (v : ¬secure T E F p i)
    (c : Prop) (d : ¬c) (h : later c p) :
    ∃ w, others T E i z w ∧ later c (w = z) := by
  em_cases t : ∃ w, others T E i z w ∧ later c (w = z)
  · exact t
  · apply False.elim
    apply v
    refine ⟨z,k,c,d,h,?_⟩
    intro w a b
    em_cases n : E i z w
    · exact n
    · exact False.elim (t ⟨w,⟨a,n⟩,b⟩)
theorem otherBasis (k : point F i z) (v : ¬secure T E F p i) (u : p) (d : E i z z) :
    HeightBasis.baseBy (others T E i z) (fun w => p ∧ w ≠ z) := by
  have h : HeightBasis.tailStep (fun w z : σ => w = z) p z (others T E i z) :=
    outside T E F p i z k v
  refine HeightBasis.byExclusion _ _ _ _ _ h ?_ (fun _ _ => trueThere _)
  exact fun _ r => ⟨u,fun m => r.2 (m.symm ▸ d)⟩
theorem large (k : point F i z) (v : ¬secure T E F p i) (u : p) (d : E i z z)
    (n : ¬vicinity) : ¬narrow (others T E i z) := by
  intro h
  let f := fun w => p ∧ w ≠ z
  have m := otherBasis T E F p i z k v u d
  obtain ⟨q,w,l⟩ := h (fun x t => t = f x)
    ⟨fun _ _ _ _ a b => a.trans b.symm,fun x _ b t => (Iff.of_eq t).mpr (m.1 x b)⟩
  exact HeightBasis.noMeet _ _ m n _ w (fun x a => l x _ a rfl)

#classicism_check positive reply canPin combined move outside otherBasis large
#classicism_types positive reply canPin combined move outside otherBasis large
end Classicism.Rivals
