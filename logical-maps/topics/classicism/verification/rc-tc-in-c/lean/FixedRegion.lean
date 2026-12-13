import RemoteMap
namespace Classicism.FixedRegion
open FutureRec Heights Forest CurrentHeight MaskTest CutSwitch PersistentChain BranchTower AtomicJoin
open Catalogue BranchEnd RemoteMap
set_option linter.unusedSectionVars false
variable {σ : Type} [Ty σ]
variable (g c : Prop) (K : D σ → D σ) (E : σ → D σ)
variable (B Q : D (N σ))
theorem same (s : later c g) (k : □ (keeps g c)) (a0 : ∃ a : σ, a = a) (v : active g K E) :
    later c (send g c K E K E B = endOf g K E B) :=
  NarrowChain.same c g c (endOf g K E B) K E
    (mpG (carry (nec% (show c = g → g = c from Eq.symm)))
      (ChainReturn.guards g c c s (trueThere c) k)) a0 v (isRank g _ _)
theorem identity (s : later c g) (k : □ (keeps g c)) (a0 : ∃ a : σ, a = a)
    (v : active g K E) (h : source g K E B) :
    transfer g c K E K E B = (fun z => c ∧ B z) := by
  have m := same g c K E B s k a0 v
  have l := ChainReturn.guards g c c s (trueThere c) k
  have a := represents g K E B a0 (RemoteTower.branchAt g K E B a0 v h) v
  let i := send g c K E K E B
  let j := endOf g K E B
  have u : (c → i = j) → (c → c = g) → (∀ z, prior g z j ↔ B z) →
       ∀ z, prior c z i ↔ c ∧ B z := by
    intro f t q z
    constructor
    · intro d
      have b := (priorPersistent c _ _ d).1
      exact ⟨b,(q _).mp (by rw [← f b,← t b]; exact d)⟩
    · intro e
      rw [f e.1,t e.1]
      exact (q _).mpr e.2
  exact intensionality _ _ (modal_K _ _ (modal_K _ _ (modal_K _ _ (nec% u) m) l) a)
theorem reverse (s : later c g) (k : □ (keeps g c)) (a0 : ∃ a : σ, a = a)
    (v : active g K E) (p : ◇ c) (d : ¬entire g c K E K E) :
    ∃ Q, stages c K E Q ∧ hull c (RemoteTower.labels g K E) Q := by
  have t := GuardCompare.narrow s v
  obtain ⟨S,h,j⟩ := Catalogue.first _ K E _ _ _ a0 t p
    (moved g c K E K E s a0 t a0 v p) (RemoteTower.law g K E) (RemoteTower.order g K E a0 v) d
  refine ⟨S,h,?_,?_⟩
  · rintro _ ⟨V,w,rfl⟩
    exact mpG (mpG (carry (nec% (show send g c K E K E V = endOf g K E V →
      S (send g c K E K E V) → S (endOf g K E V) from fun e y => e ▸ y)))
      (same g c K E V s k a0 v)) (j.1 _ ⟨V,w,rfl⟩)
  · intro P u
    apply j.2
    rintro _ ⟨V,w,rfl⟩
    exact mpG (mpG (carry (nec% (show send g c K E K E V = endOf g K E V →
      P (endOf g K E V) → P (send g c K E K E V) from fun e y => e.symm ▸ y)))
      (same g c K E V s k a0 v)) (u _ ⟨V,w,rfl⟩)
theorem longer (s : later c g) (k : □ (keeps g c)) (a0 : ∃ a : σ, a = a)
    (v : active g K E) (p : ◇ c) :
    ¬entire g c K E K E ↔ JoinDomain.existsAt (RemoteTower.labels g K E) c :=
  ⟨fun h => (reverse g c K E s k a0 v p h).elim fun Q f => ⟨Q,f.2⟩,
    growthOfJoin g c K E K E s a0 (GuardCompare.narrow s v) a0 v p⟩

#classicism_check same identity reverse longer
#classicism_types same identity reverse longer
end Classicism.FixedRegion
