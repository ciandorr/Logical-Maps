import DenseHeight
namespace Classicism.PinnedHeight
open DenseHeight SharedMasks
open FutureRec Blocks Switches LexOrder MaskTest Support OutputBlocks CurrentRec
open PersistentChain OrderedCovers CoverLift SliceLift Unavoidable EmptyFailure
open Forest Bisim QuotientBlocks Latent OpenCone Heights GateWords MaskClosure
set_option linter.unusedSectionVars false
variable {σ : Type} [Ty σ]
variable (A : D σ) (q : σ → D σ) (g : Prop)
variable (a b d : σ)
variable (P : D σ → D σ)
def request (M : D σ) (x : σ) := A x ∧ ¬q x a ∧ P M x
theorem boundedBand (z : RC σ) (u : limits A q (missed (allAt σ) g)) :
    ∃ b, A b ∧ ∀ M, missed (allAt σ) g M → (∃ y, request A q a P M y) →
       ∃ y, band A q a b y ∧ P M y := by
  obtain ⟨K,k⟩ := hasSelector z
  let F := fun M y => request A q a P M y ∧ K (request A q a P M) y
  have m : ∀ M, missed (allAt σ) g M → ∀ x y, F M x → F M y → x = y := by
    intro M _ x y v w
    obtain ⟨_,_,_,l⟩ := k _ ⟨x,v.1⟩
    exact (l x v.2).trans (l y w.2).symm
  obtain ⟨w,h,r⟩ := u F m
  refine ⟨w,h,?_⟩
  intro M t e
  obtain ⟨x,l,v,_⟩ := k _ e
  exact ⟨x,⟨l.1,l.2.1,r M x t l.1 ⟨l,v⟩⟩,l.2.2⟩
theorem bands (z : RC σ) (u : limits A q (missed (allAt σ) g)) (t : transitive q) :
    ∃ d, A d ∧ ∀ a, A a → ∃ b, A b ∧ ∀ M, missed (allAt σ) g M →
      ∀ x, tail A q d x → P M x → ∃ y, band A q a b y ∧ P M y := by
  obtain ⟨i,h,w⟩ := uniform A q _ P t u z
  refine ⟨i,h,?_⟩
  intro m j
  obtain ⟨n,k,r⟩ := boundedBand A q g m P z u
  refine ⟨n,k,?_⟩
  intro M e x f l
  apply r M e
  em_cases v : ∃ y, request A q m P M y
  · exact v
  · have y : bounds A q P M m := by
      refine ⟨j,?_⟩
      intro z' a' p
      em_cases o : q z' m
      · exact o
      · exact False.elim (v ⟨z',a',o,p⟩)
    exact False.elim (f.2 ((w M e ⟨m,y⟩).2 x f.1 l))
theorem focused (D' : D σ) (s : RC Prop) (w : Reaching.boundedWO) (v : initial A q)
    (h : A b) (x : σ) (t : contact g (fun z => band A q a b z ∧ D' z) x) :
    ∃ y, band A q a b y ∧ contact g (fun z => rank A q y z ∧ D' z) x := by
  obtain ⟨B,o,r,f⟩ := v b h
  let V := fun i z => (band A q a b z ∧ D' z) ∧ equalPos A q z i
  have m : covers B (fun z => band A q a b z ∧ D' z) V := by
    intro y k
    obtain ⟨i,l,n⟩ := f y k.1.1 k.1.2.2
    exact ⟨i,l,k,n⟩
  obtain ⟨i,_,l⟩ := allHere g _ x B V t (GuardSize.fromOrder B w o) s m
  obtain ⟨y,k,_⟩ := l False (fun f => f) (nec% (show False → g from False.elim))
  refine ⟨y,k.1.1,larger g _ _ x l ?_⟩
  intro z j
  exact ⟨⟨j.1.1.1,fun p t => (j.2 p t).trans (k.2 p t).symm⟩,j.1.2⟩

variable (G : σ → D Prop)
def sameGuard (p : Prop) (z : σ) := ∃ r, G z r ∧ r ∧ later g (p ↔ r)
theorem commonHeight (s : RC Prop) (z : RC σ) (w : Reaching.boundedWO) (v : initial A q)
    (t : transitive q) (u : limits A q (missed (allAt σ) g)) :
    ∃ d, A d ∧ ∀ a, A a → ∃ b, A b ∧ ∀ x, tail A q d x →
      ∀ p, G x p → p → ∃ y, band A q a b y ∧
        contact (region (σ := σ) g p) (fun f => rank A q y f ∧ sameGuard g G p f) x := by
  obtain ⟨i,h,l⟩ := bands A q g (test g G) z u t
  refine ⟨i,h,?_⟩
  intro m j
  obtain ⟨n,k,r⟩ := l m j
  refine ⟨n,k,?_⟩
  intro x e p b' v'
  apply focused A q (region (σ := σ) g p) m n (sameGuard g G p) s w v k x
  intro c f a'
  have u₁ := link _ _ _ a' (nec% (show region (σ := σ) g p → g from And.left))
  have u₂ := link _ _ _ a' (nec% (show region (σ := σ) g p → p from fun a => a.2.1))
  have u₃ := link _ _ _ a' (nec% (show region (σ := σ) g p → two σ from fun a => a.2.2))
  obtain ⟨y,d,a''⟩ := r _ (label g x p c v' f u₁) x e (pass g G x p c b' v' u₃)
  have m' := recover g G x y p c u₁ u₂ u₃ a''
  exact ⟨y,⟨d,m'.2⟩,m'.1⟩

#classicism_check boundedBand bands focused commonHeight
#classicism_types boundedBand bands focused commonHeight
end Classicism.PinnedHeight
