import ForceFit
namespace Classicism.GuardChain
open FutureRec Heights Forest CurrentHeight MaskTest DenseCut CutSwitch JoinOrder BranchEnd
open Reaching PersistentOrder ExtendGuard
set_option linter.unusedSectionVars false
variable {σ : Type} [Ty σ]
variable (g c : Prop) (A : D (N σ)) (r : N σ → D (N σ)) (x : N σ) (t : Prop)
def eligible := (∀ a, A a → forced g c a x) ∧ ∀ i j, A i → A j → r i j → forced g c i j
def live := passes A r t ∧ g ∧ ¬c ∧ eligible g c A r x
abbrev items := subfield A (live g c A r x t)
abbrev compare := edges A r (live g c A r x t)
theorem restrict : later (live g c A r x t) t :=
  nec% (show live g c A r x t → t from fun h => h.1.1)
theorem consistent : laws (live g c A r x t) (compare g c A r x t) := by
  refine ⟨?_,?_,?_,?_⟩
  · rintro i j k ⟨a,b,d,e⟩ ⟨_,_,f,h⟩
    exact ⟨a,b,f,a.1.2.1.1.2 _ _ _ b d f e h⟩
  · rintro i j k ⟨a,b,e,d⟩ ⟨_,m,_,f⟩
    em_cases v : i = j
    · exact Or.inl v
    · exact Or.inr ((a.1.2.1.2.1 i j b m v).imp (fun z => ⟨a,b,m,z⟩) (fun z => ⟨a,m,b,z⟩))
  · rintro i j ⟨a,b,m,d⟩
    have w := restrict g c A r x t
    exact ⟨a,both (trueThere _) (both (GateWords.link _ _ _ w (a.1.2.2.1 i b))
      (both (GateWords.link _ _ _ w (a.1.2.2.1 j m))
        (GateWords.link _ _ _ w (a.1.2.2.2.1 i j b m d))))⟩
  · rintro i j ⟨a,b,_,_⟩
    apply ExtendGuard.mono (ExtendGuard.dep r t)
    · exact nec% (show inc (ExtendGuard.dep r t) (compare g c A r x t)
        from fun _ _ v => ⟨v.1.1.1,v.2.2.2⟩)
    · exact a.1.2.2.2.2 i b
theorem onField : BranchEnd.field (live g c A r x t) (compare g c A r x t) (items g c A r x t) := by
  constructor
  · rintro i ⟨a,b⟩
    exact ⟨a,both (trueThere _) (GuardCompare.narrow (restrict g c A r x t) (a.1.2.2.1 i b))⟩
  · rintro i j ⟨a,b⟩ ⟨_,d⟩ h
    exact (a.1.2.1.2.1 _ _ b d h).imp (fun m => ⟨a,b,d,m⟩) (fun m => ⟨a,d,b,m⟩)
theorem agrees : fit g c (items g c A r x t) (compare g c A r x t) x :=
  ⟨fun a v => v.1.2.2.2.1 a v.2,fun i j v => v.1.2.2.2.2 i j v.2.1 v.2.2.1 v.2.2.2⟩
theorem start (s : later c g) (k : □ (keeps g c)) :
    profile g c (live g c A r x t) (items g c A r x t) (compare g c A r x t) x :=
  ⟨⟨s,k,nec% (show aside g c (live g c A r x t) from fun m => ⟨m.2.1,m.2.2.1⟩)⟩,
    nec% (consistent g c A r x t),nec% (ForceFit.induct _ _ (nec% (consistent g c A r x t))),
    nec% (onField g c A r x t),nec% (agrees g c A r x t)⟩
def realizes := ∃ q : Prop, q ∧ later q g ∧ later c q ∧ ∃ y : N σ,
    member q y ∧ later c (y = x) ∧ ∃ F, depicts A r q y F
variable (K : D σ → D σ) (E : σ → D σ)
theorem fromLive (s : later c g) (k : □ (keeps g c)) (h : live g c A r x t)
    (a0 : ∃ a : σ, a = a) (v : BranchEnd.active g K E) (m : member g x) :
    realizes g c A r x := by
  let p := live g c A r x t
  have w := start g c A r x t s k
  obtain ⟨F,d,j⟩ := ForceFit.here _ _ _ _ _ _ K E w h.2.2.1 a0 v
  refine ⟨p ∨ c,Or.inl h,inside _ _ _ w.1,nec% (show c → p ∨ c from Or.inr),_,
    isRank _ _ _,ForceFit.matchAtC _ _ _ _ _ _ K E w a0 v m,F,?_,?_⟩
  · intro y
    refine (d y).trans ?_
    exact ⟨fun e => e.elim fun a u => ⟨a,u.1.2,u.2⟩,
      fun e => e.elim fun a u => ⟨a,⟨h,u.1⟩,u.2⟩⟩
  · exact fun i l a b e => j i l ⟨h,a⟩ ⟨h,b⟩ ⟨h,a,b,e⟩
theorem attain (s : later c g) (k : □ (keeps g c)) (f : ¬c) (u : g)
    (a0 : ∃ a : σ, a = a) (v : BranchEnd.active g K E) (m : member g x)
    (b : boundedWO) (o : LexOrder.wo A r) (z : RC Prop) (h : eligible g c A r x) :
    realizes g c A r x := by
  obtain ⟨p,w,_,j⟩ := allAtOnce A r g b o z u
  exact fromLive g c A r x p K E s k ⟨⟨w,j⟩,u,f,h⟩ a0 v m

#classicism_check restrict consistent onField agrees start fromLive attain
#classicism_types restrict consistent onField agrees start fromLive attain
end Classicism.GuardChain
