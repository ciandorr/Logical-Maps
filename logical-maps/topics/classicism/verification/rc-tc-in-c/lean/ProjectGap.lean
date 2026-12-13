import ProjectCut
namespace Classicism.ProjectGap
open Forest Heights FinHist Uniform FutureRec GuardCompare CurrentHeight MaskTest
open Overlap CutSwitch BranchEnd DenseFilter ProjectCut SharedCut
set_option linter.unusedSectionVars false
variable {α σ : Type} [Ty α] [Ty σ] (g c : Prop) (K : D σ → D σ) (E : σ → D σ)
variable (z : N σ)
def hit (α : Type) := ∃ x : Tree α, shared g x ∧ f g c K E x = z
def extra (α : Type) := shared c z ∧ ¬hit g c K E z α
def noLoss (g : Prop) (α : Type) := ∀ x : Tree α, permanent g x → shared g x
theorem lower (s : later c g) (a0 : ∃ a : σ, a = a) (v : active c K E)
    (u : c) (y : N σ) (h : hit g c K E z α) (l : prior c y z) :
    hit g c K E y α := by
  obtain ⟨x,b,rfl⟩ := h
  obtain ⟨j,k,e⟩ := (cutAt g c K E x s a0 v u y).mp l
  exact ⟨j,(branched g).2.1 _ _ b k,e⟩
theorem bound (d : dense g c) (a0 : ∃ a : σ, a = a) (v : active c K E) (u : c)
    (h : extra g c K E z α) (x : Tree α) (w : shared g x) : prior c (f g c K E x) z := by
  have t : shared c (f g c K E x) := (commonIff g c K E x d a0 v u w.1).mpr w
  have e : f g c K E x ≠ z := fun l => h.2 ⟨x,w,l⟩
  exact ((branched c).2.2 _ _ t h.1 e).elim id (fun k =>
    False.elim (h.2 (lower g c K E _ d.1 a0 v u z ⟨x,w,rfl⟩ k)))
theorem noLossAt (d : dense g c) (a0 : ∃ a : σ, a = a) (v : active c K E) (u : c)
    (h : extra g c K E z α) : noLoss g α := by
  intro x k
  have i := goes g c K E x d.1 a0 v u k
  have law := commonIff g c K E x d a0 v u k
  em_cases e : f g c K E x = z
  · apply law.mp
    rw [e]
    exact h.1
  · rcases (stablePart c).1.2.2 _ _ i h.1.1 e with j|j
    · exact law.mp ((branched c).2.1 _ _ h.1 j)
    · obtain ⟨b,l,r⟩ := (cutAt g c K E x d.1 a0 v u z).mp j
      have t := (stablePart g).1.2.1 _ _ k l
      exact False.elim (h.2 ⟨b,(commonIff g c K E b d a0 v u t).mp (r.symm ▸ h.1),r⟩)
theorem allBelow (d : dense g c) (a0 : ∃ a : σ, a = a) (v : active c K E) (u : c)
    (h : extra g c K E z α) :
    ∀ x : Tree α, permanent g x → prior c (f g c K E x) z :=
  fun x k => bound g c K E z d a0 v u h x (noLossAt g c K E z d a0 v u h x k)

theorem extendsTo (d : dense g c) (k : later c (noLoss g α)) :
    later g (noLoss g α) := by
  have t : dense g c → later c (noLoss g α) → noLoss g α := by
    intro b a x w
    apply And.intro w
    refine ⟨w.1,w.2.1,?_⟩
    have j : later c (pack g (segment g x)) :=
      mpG (mpG (carry (nec% (show noLoss g α → permanent g x → pack g (segment g x) from
        fun i l => (i x l).2.2.2))) a) (narrow b.1 ((stablePart g).1.1 _ w).2.2)
    em_cases u : pack g (segment g x)
    · exact u
    · apply False.elim
      apply Escape.failure _ _ u
      have f : dense g c → later c (pack g (segment g x)) → g →
          ¬Escape.found g (segment g x) := by
        intro e r m n
        have l : later c (¬Escape.found g (segment g x)) :=
          mpG (mpG (carry (nec% (show g → pack g (segment g x) →
            ¬Escape.found g (segment g x) from
            fun b' d' => now b' ((Escape.classified _ _).mp d')))) e.1) r
        have z := narrow e.1 (Escape.foundStays _ _ n)
        exact now m e.2 (mpG (mpG (carry (nec% (show
          (c → ¬Escape.found g (segment g x)) → (c → Escape.found g (segment g x)) →
          ¬ c from fun a' b' t' => a' t' (b' t')))) (carry l)) (carry z))
      exact mpG (mpG (mpG (carry (nec% f)) (carry (kept g c b))) (carry (bare j))) (trueThere g)
  exact mpG (mpG (carry (nec% t)) (carry (kept g c d))) (carry (bare k))
theorem permanentLoss (d : dense g c) (a0 : ∃ a : σ, a = a) (v : active c K E)
    (h : later c (extra g c K E z α)) : later g (noLoss g α) :=
  extendsTo g c d (mpG (mpG (mpG (mpG (mpG (carry (nec% (noLossAt g c K E z)))
    (carry (kept _ _ d))) (carry (SmallRank.nonempty a0))) (again v)) (trueThere c)) h)

#classicism_check lower bound noLossAt allBelow extendsTo permanentLoss
#classicism_types lower bound noLossAt allBelow extendsTo permanentLoss
end Classicism.ProjectGap
