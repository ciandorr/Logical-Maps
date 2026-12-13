import PinnedHeight
import Rivals
namespace Classicism.TupleHeight
open FutureRec Blocks Switches LexOrder MaskTest Support OutputBlocks CurrentRec
open PersistentChain OrderedCovers CoverLift SliceLift Unavoidable EmptyFailure
open Forest Bisim QuotientBlocks Latent OpenCone Heights GateWords MaskClosure
open DenseHeight SharedMasks PinnedHeight RowImages
set_option linter.unusedSectionVars false
variable {ι σ : Type} [Ty ι] [Ty σ]
variable (A : D (Seq ι σ)) (q : Seq ι σ → D (Seq ι σ)) (g : Prop)
variable (J : D ι) (F H : Seq ι σ) (p c : Prop)
def holdAt (U : Seq ι σ) (r : Prop) := Rivals.pinned J g U r
def paired := ∀ i, J i → ∀ x y, point F i x → point H i y → later c (y = x)
def linked := sameGuard g (holdAt g J) p H ∧ later c (H = F)
theorem allRows (k : Rivals.pinned J g F p) (h : linked g J F H p c)
    (d : later c (region (σ := Seq ι σ) g p)) : paired J F H c := by
  obtain ⟨⟨r,t,_,l⟩,m⟩ := h
  have a := link _ _ _ d (nec% (show region (σ := Seq ι σ) g p → g from And.left))
  have b := link _ _ _ d (nec% (show region (σ := Seq ι σ) g p → p from fun v => v.2.1))
  have e := mpG (mpG (carry (nec% (show (p ↔ r) → p → r from Iff.mp)))
     (link _ _ _ a l)) b
  intro i u x y v w
  have f : H = F → point H i y → point F i x → y = x :=
    fun j z v' => rowUnique F i y x (j ▸ z) v'
  exact mpG (mpG (mpG (carry (nec% f)) m) (link _ _ _ e (t.2 i y u w)))
    (link _ _ _ b (k.2 i x u v))
def nearRows (D' : D (Seq ι σ)) :=
  ∀ c : Prop, ¬c → later c (region (σ := Seq ι σ) g p) →
    ∃ U, D' U ∧ later c (U = F) ∧ paired J F U c
theorem simultaneous (s : RC Prop) (z : RC (Seq ι σ)) (w : Reaching.boundedWO)
    (v : initial A q) (t : transitive q) (u : limits A q (missed (allAt (Seq ι σ)) g))
    (k : GuardSize.narrow J) (m : g) :
    ∃ d, A d ∧ ∀ a, A a → ∃ b, A b ∧ ∀ X, tail A q d X →
      ∃ p, p ∧ Rivals.pinned J g X p ∧ ∃ Y, band A q a b Y ∧ nearRows g J X p (rank A q Y) := by
  obtain ⟨i,h,l⟩ := commonHeight A q g (holdAt g J) s z w v t u
  refine ⟨i,h,?_⟩
  intro y a
  obtain ⟨j,b,d⟩ := l y a
  refine ⟨j,b,?_⟩
  intro X o
  obtain ⟨r,n,f,k'⟩ := RowImages.common J X g k m
  have e : Rivals.pinned J g X r := ⟨f,k'⟩
  obtain ⟨Y,p',m'⟩ := d X o r e n
  refine ⟨r,n,e,Y,p',?_⟩
  intro q' f' t'
  obtain ⟨U,⟨a',w'⟩,v'⟩ := m' q' f' t'
  exact ⟨U,a',v',allRows g J X U r q' e ⟨w',v'⟩ t'⟩

#classicism_check allRows simultaneous
#classicism_types allRows simultaneous
end Classicism.TupleHeight
