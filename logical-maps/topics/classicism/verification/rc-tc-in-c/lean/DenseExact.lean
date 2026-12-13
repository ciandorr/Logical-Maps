import DenseTrim
namespace Classicism.DenseExact
open FutureRec Heights Forest CurrentHeight RegularNames Uniform MaskTest DenseCut CutSwitch DenseTrim
set_option linter.unusedSectionVars false
variable {σ : Type} [Ty σ] (g c : Prop) (K : (σ → Prop) → σ → Prop) (E : σ → σ → Prop)
variable (x a : N σ)
def confined (x : N σ) := ∀ u, member g u → poss c (u = x) → CurrentLevels.le (prior g) u x
def stable (x : N σ) := ∀ a, twins g x a → later c (¬prior g a x)
def throughout (D : N σ → Prop) (x : N σ) := D x ∧ ∀ y, prior g y x → D y
theorem extra (w : twins g x a) (u : N σ) (t : prior g a u) :
    CurrentLevels.lt (prior g) x u := by
  refine ⟨a,t,CurrentLevels.build _ _ _ ?_⟩
  exact fun i k => CurrentLevels.edge _ _ _ ((w.2 i).mpr k)
theorem ofBound (a0 : ∃ a : σ, a = a) (v : BranchEnd.active g K E) (b : g)
    (i : confined g c x) : stable g c x := by
  intro y w
  apply byPoss
  intro h
  let t := RaiseCut.carryUp g K E x y
  have r : prior g y t := RaiseCut.raised g K E x y a0 v w.1 b
  have m : poss c (t = x) :=
    liftPoss (carry (RaiseCut.onEdge g (prior g y x) K E x y a0 v w.1 (trueThere _))) h
  exact CurrentLevels.excludes _ (ordinary g) t x (i t (priorMember g _ _ r).2 m)
    (extra g x y w t r)
theorem fromStable (a0 : ∃ a : σ, a = a) (v : BranchEnd.active g K E)
    (s : later c g) (f : □ (keeps g c)) (e : stable g c x)
    (i : ∀ w, prior g w x → sound g c w) : sound g c x := by
  intro P p
  let t := BranchEnd.endOf g K E (bounded g c x P)
  have r : □ (cut g c x t P) :=
    BranchEnd.represents g K E _ a0 (modal_K _ _ (nec% (isBranch g c x P)) (bare s)) v
  have w : twins g x t := ⟨isRank g _ _,fun y => (box_elim r y).trans
    ⟨And.left,includes g c x y P i p⟩⟩
  exact entire g c x t P s f r w.1 (e t w)
theorem passes (a0 : ∃ a : σ, a = a) (v : BranchEnd.active g K E)
    (s : later c g) (f : □ (keeps g c)) :
    ∀ z : N σ, throughout g (stable g c) z → sound g c z := by
  apply ordinary g (fun z => throughout g (stable g c) z → sound g c z)
  intro z ih w
  exact fromStable g c K E z a0 v s f w.1 (fun y k => ih y k
      ⟨w.2 y k,fun u h => w.2 u ((forestLaws g).1 _ _ _ h k)⟩)
theorem implies (s : later c g) (h : sound g c x) :
    throughout g (confined g c) x :=
  ⟨fun u _ w => upper g c x u s h w,fun a t u _ w => upper g c a u s (inherits g c _ _ s h t) w⟩
theorem noMove (a0 : ∃ a : σ, a = a) (v : BranchEnd.active g K E) (b : g)
    (h : throughout g (confined g c) x) : throughout g (stable g c) x :=
  ⟨ofBound g c K E x a0 v b h.1,fun y t => ofBound g c K E y a0 v b (h.2 y t)⟩
theorem exactMatch (a0 : ∃ a : σ, a = a) (v : BranchEnd.active g K E)
    (s : later c g) (f : □ (keeps g c)) (b : g) :
    sound g c x ↔ throughout g (confined g c) x :=
  ⟨implies g c x s, fun h => passes g c K E a0 v s f x (noMove g c K E x a0 v b h)⟩
theorem exactTwin (a0 : ∃ a : σ, a = a) (v : BranchEnd.active g K E)
    (s : later c g) (f : □ (keeps g c)) (b : g) :
    sound g c x ↔ throughout g (stable g c) x :=
  ⟨fun h => noMove g c K E x a0 v b (implies g c x s h),passes g c K E a0 v s f x⟩

#classicism_check extra ofBound fromStable passes implies noMove exactMatch exactTwin
#classicism_types extra ofBound fromStable passes implies noMove exactMatch exactTwin
end Classicism.DenseExact
