import MaskClosure
namespace Classicism.DenseHeight
open FutureRec Blocks Switches LexOrder MaskTest Support OutputBlocks CurrentRec
open PersistentChain OrderedCovers CoverLift SliceLift Unavoidable EmptyFailure
open Forest Bisim QuotientBlocks Latent OpenCone Heights GateWords MaskClosure
set_option linter.unusedSectionVars false
variable {σ : Type} [Ty σ]
variable (A : D σ) (q : σ → D σ) (g : Prop)
variable (a b d : σ)
def band (x : σ) := A x ∧ ¬q x a ∧ q x b
def rank (i x : σ) := A x ∧ equalPos A q x i
def request (M : D σ) (x : σ) := A x ∧ ¬q x a ∧ fixedBy M x
theorem boundedBand (z : RC σ) (u : limits A q (missed (allAt σ) g)) :
    ∃ b, A b ∧ ∀ M, missed (allAt σ) g M → (∃ y, request A q a M y) →
       ∃ y, band A q a b y ∧ fixedBy M y := by
  obtain ⟨K,k⟩ := hasSelector z
  let F := fun M y => request A q a M y ∧ K (request A q a M) y
  have m : ∀ M, missed (allAt σ) g M → ∀ x y, F M x → F M y → x = y := by
    intro M _ x y v w
    obtain ⟨_,_,_,l⟩ := k _ ⟨x,v.1⟩
    exact (l x v.2).trans (l y w.2).symm
  obtain ⟨w,h,r⟩ := u F m
  refine ⟨w,h,?_⟩
  intro M t e
  obtain ⟨x,l,v,_⟩ := k _ e
  exact ⟨x,⟨l.1,l.2.1,r M x t l.1 ⟨l,v⟩⟩,l.2.2⟩
theorem near (z : RC σ) (u : limits A q (missed (allAt σ) g)) (j : A a)
    (p : projects A q g d) :
    ∃ b, A b ∧ ∀ x, tail A q d x → contact g (band A q a b) x := by
  obtain ⟨i,h,m⟩ := boundedBand A q g a z u
  refine ⟨i,h,?_⟩
  intro x w c f l
  obtain ⟨y,v,t,e⟩ := p x w c f l a j
  have k : fixedBy (maskAt c x) y :=
    modal_K _ _ (nec% (show (c → y = x) → ∀ z, maskAt c x z → y = z from
      fun r _ h => (r h.1).trans h.2)) e
  obtain ⟨z',m',k'⟩ := m _ (masked g c x f l) ⟨y,v,t,k⟩
  exact ⟨z',m',equalOn c x z' k'⟩
theorem atRank (s : RC Prop) (w : Reaching.boundedWO) (v : initial A q)
    (h : A b) (x : σ) (t : contact g (band A q a b) x) :
    ∃ y, band A q a b y ∧ contact g (rank A q y) x := by
  obtain ⟨B,o,r,f⟩ := v b h
  let V := fun i z => band A q a b z ∧ equalPos A q z i
  have m : covers B (band A q a b) V := by
    intro y k
    obtain ⟨i,l,n⟩ := f y k.1 k.2.2
    exact ⟨i,l,k,n⟩
  obtain ⟨i,_,l⟩ := allHere g _ x B V t (GuardSize.fromOrder B w o) s m
  obtain ⟨y,k,_⟩ := l False (fun f => f) (nec% (show False → g from False.elim))
  refine ⟨y,k.1,larger g _ _ x l ?_⟩
  intro z j
  exact ⟨j.1.1,fun p t => (j.2 p t).trans (k.2 p t).symm⟩
theorem heights (s : RC Prop) (z : RC σ) (w : Reaching.boundedWO) (v : initial A q)
    (t : transitive q) (u : limits A q (missed (allAt σ) g)) :
    ∃ d, A d ∧ ∀ a, A a → ∃ b, A b ∧ ∀ x, tail A q d x →
      ∃ y, band A q a b y ∧ contact g (rank A q y) x := by
  obtain ⟨i,h,l⟩ := fromLimits A q g t z u
  refine ⟨i,h,?_⟩
  intro m j
  obtain ⟨n,k,r⟩ := near A q g m i z u j l
  exact ⟨n,k,fun x y => atRank A q g m n s w v k x (r x y)⟩

#classicism_check boundedBand near atRank heights
#classicism_types boundedBand near atRank heights
end Classicism.DenseHeight
