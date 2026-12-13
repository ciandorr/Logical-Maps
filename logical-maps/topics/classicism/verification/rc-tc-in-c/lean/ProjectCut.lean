import TransferTest
namespace Classicism.ProjectCut
open Forest Heights FinHist Uniform FutureRec GuardCompare CurrentHeight MaskTest
open Overlap CutSwitch BranchEnd RemoteMap
set_option linter.unusedSectionVars false
variable {α σ : Type} [Ty α] [Ty σ] (g c : Prop) (K : D σ → D σ) (E : σ → D σ)
abbrev f := reduce (α := α) g c K E
def matchCut (x : Tree α) :=
  CutBound.onto (segment g x) (segment c (f g c K E x)) (f g c K E)
def exact (x : Tree α) :=
  TransferTest.bij (segment g x) (segment c (f g c K E x)) (f g c K E)
variable (x : Tree α)
theorem cutAt (s : later c g) (a0 : ∃ a : σ, a = a) (v : active c K E) (u : c) :
    matchCut g c K E x := by
  have t := SmallRank.represents c _ K E x a0 v (law g c s)
  intro y
  refine (t y).trans ?_
  exact ⟨fun k => k.elim fun i e => ⟨i,e.1.2,e.2⟩,
    fun k => k.elim fun i e => ⟨i,⟨u,e.1⟩,e.2⟩⟩
theorem edge (s : later c g) (a0 : ∃ a : σ, a = a) (v : active c K E) (u : c) (y : Tree α)
    (e : prior g y x) : prior c (f g c K E y) (f g c K E x) :=
  (cutAt g c K E x s a0 v u _).mpr ⟨y,e,rfl⟩
theorem bijAt (s : later c g) (a0 : ∃ a : σ, a = a) (v : active c K E) (u : c) :
    exact g c K E x := by
  refine ⟨cutAt g c K E x s a0 v u,?_⟩
  intro y z i j e
  rcases (forestLaws g).2.1 y z x i j with k|k|k
  · exact k
  · have m := edge g c K E z s a0 v u y k
    rw [e] at m
    exact False.elim (strict c _ m)
  · have m := edge g c K E y s a0 v u z k
    rw [e] at m
    exact False.elim (strict c _ m)
theorem exactThere (s : later c g) (a0 : ∃ a : σ, a = a) (v : active c K E) :
    later c (exact g c K E x) :=
  mpG (mpG (mpG (mpG (carry (nec% (bijAt g c K E x))) (again s))
    (carry (SmallRank.nonempty a0))) (again v)) (trueThere c)
theorem steadyThere (s : later c g) : later c (steady c (segment g x)) :=
  mpG (carry (nec% (show later c g → steady c (segment g x) from
    fun t => relSteady t _ (stay g x)))) (again s)

theorem equivalentPack (s : later c g) (a0 : ∃ a : σ, a = a) (v : active c K E) :
    pack c (segment c (f g c K E x)) ↔ pack c (segment g x) :=
  TransferTest.eqPack c _ _ _ (steadyThere g c x s) (exactThere g c K E x s a0 v)
theorem equivalentWi (s : later c g) (a0 : ∃ a : σ, a = a) (v : active c K E) :
    later c (wi c (segment c (f g c K E x))) ↔ later c (wi c (segment g x)) :=
  TransferTest.permanent c _ _ _ (steadyThere g c x s) (exactThere g c K E x s a0 v)
theorem permanentIff (s : later c g) (a0 : ∃ a : σ, a = a) (v : active c K E) (u : c) :
    permanent c (f g c K E x) ↔ later c (wi c (segment g x)) := by
  have t := equivalentWi g c K E x s a0 v
  constructor
  · exact fun h => t.mp (mpG (carry (nec% (show ready c (f g c K E x) →
      wi c (segment c (f g c K E x)) from And.right))) h.2.2)
  · intro k
    have m : member c (f g c K E x) := isRank _ _ _
    exact ⟨u,m,both (carry (BranchCore.keepMember _ _ m)) (t.mpr k)⟩
theorem goes (s : later c g) (a0 : ∃ a : σ, a = a) (v : active c K E) (u : c)
    (k : permanent g x) : permanent c (f g c K E x) := by
  apply (permanentIff g c K E x s a0 v u).mpr
  exact mpG (mpG (carry (nec% (show later c g → ready g x → wi c (segment g x) from
    fun b t => relWI b _ t.2))) (again s)) (narrow s k.2.2)
theorem good (d : DenseFilter.dense g c) (a0 : ∃ a : σ, a = a) (v : active c K E) (u : c)
    (k : UniformForest.sound g x) : UniformForest.sound c (f g c K E x) :=
  ⟨u,isRank _ _ _,(equivalentPack g c K E x d.1 a0 v).mpr
    (DenseFilter.passes g c _ d (carry (nec% (stay g x))) k.2.2)⟩
theorem commonIff (d : DenseFilter.dense g c) (a0 : ∃ a : σ, a = a) (v : active c K E)
    (u : c) (k : permanent g x) : SharedCut.shared c (f g c K E x) ↔ SharedCut.shared g x := by
  have w : later g (BothTests.tight g (segment g x)) :=
    mpG (carry (nec% (show ready g x → BothTests.tight g (segment g x) from
      fun r => ⟨stay g x,r.2⟩))) k.2.2
  exact ⟨fun h => ⟨k,k.1,k.2.1,(DenseFilter.stable g c _ d w).mp
    ((equivalentPack g c K E x d.1 a0 v).mp h.2.2.2)⟩,
    fun h => ⟨goes g c K E x d.1 a0 v u k,good g c K E x d a0 v u h.2⟩⟩

#classicism_check cutAt edge bijAt exactThere steadyThere equivalentPack equivalentWi permanentIff goes good commonIff
#classicism_types cutAt edge bijAt exactThere steadyThere equivalentPack equivalentWi permanentIff goes good commonIff
end Classicism.ProjectCut
