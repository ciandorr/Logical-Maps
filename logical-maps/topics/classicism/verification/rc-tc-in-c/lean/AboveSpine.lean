import DenseFill
namespace Classicism.AboveSpine
open FutureRec Heights Forest CurrentHeight MaskTest DenseCut CutSwitch BranchEnd
open NarrowChain RegularNames DenseSpine DenseFill DenseTrim MoveSpine Uniform
set_option linter.unusedSectionVars false
variable {σ : Type} [Ty σ]
variable (g c q : Prop) (x i a : N σ)
variable (K : D σ → D σ) (E : σ → D σ)
def escape := ∃ a, member g a ∧ poss c (prior g a x) ∧
    ∀ i, earlierCode g c x i → forced g c i a
theorem completeOf (k : □ (keeps g c)) (u : copy g c x) : complete g c x := by
  obtain ⟨p,w,y,_,e,h⟩ := u
  have r := MoveSpine.translate g c p w k
  intro P l
  have v : ∀ i, prior p i y → later c (P i) := by
    intro z d
    have b : forced p c z x := mpG (mpG (carry (nec% (show y = x → prior p z y →
      prior p z x from fun j t => j ▸ t))) e) (guardEdge p c w.2.2 _ _ d)
    exact l z ⟨p,w,z,⟨(priorMember p _ _ d).1,b,inherits p c y z w.2.2 h d⟩,rfl⟩
  have f : p = g → y = x → (∀ z, prior p z y → core c (P z)) →
      ∀ z, prior g z x → core c (P z) := by
    intro t j m
    rw [← t,← j]
    exact m
  exact mpG (mpG (mpG (carry (nec% f)) r) e) (h P v)
theorem noRoom (h : complete g c x) : ¬escape g c x := by
  rintro ⟨y,_,v,t⟩
  have j := h (fun z => y ≠ z) (fun z d => mpG (carry (nec% (show prior g z y → y ≠ z
    from fun l e => strict g y (e.symm ▸ l)))) (t z d))
  have b : c → (∀ z, prior g z x → core c (y ≠ z)) → ¬prior g y x :=
    fun u e w => now u (e y w) (carry (nec% (show ¬ y ≠ y from fun n => n rfl)))
  exact v (mpG (mpG (carry (nec% b)) (trueThere c)) j)
variable (P : D (N σ))
theorem allEarlier (k : □ (keeps g c)) (j : ∀ w, earlierCode g c x w → later c (P w))
    (d : earlierCode g c x i) : safe g c P i := by
  obtain ⟨p,w,z,b,h⟩ := d
  have u := fromCode c z i h
  have t := MoveSpine.translate g c p w k
  have l : ∀ y, prior p y z → later c (P y) :=
    fun y e => j y ⟨p,w,y,inheritPart p c x z y w.2.2 b e,rfl⟩
  have r : p = g → z = i → core c (P z) → (∀ y, prior p y z → core c (P y)) → row g c P i := by
    intro e m a f
    rw [← e,← m]
    exact ⟨a,f⟩
  exact mpG (mpG (mpG (mpG (carry (nec% r)) t) u)
    (corePersist c _ (intoCore c _ (j z ⟨p,w,z,b,rfl⟩)))) (b.2.2 P l)
theorem ifNoRoom (s : later c g) (k : □ (keeps g c))
    (a0 : ∃ a : σ, a = a) (v : active g K E) (n : ¬escape g c x) :
    complete g c x := by
  intro Q j
  let t := endOf g K E (bounded g c x Q)
  have r : □ (cut g c x t Q) :=
    BranchEnd.represents g K E _ a0 (modal_K _ _ (nec% (isBranch g c x Q)) (bare s)) v
  apply entire g c x t Q s k r (isRank g _ _)
  apply byPoss
  intro u
  apply n
  refine ⟨t,isRank _ _ _,u,?_⟩
  intro i d
  have h : cut g c x t Q → prior g i x → safe g c Q i → prior g i t :=
    fun l b z => (l i).mpr ⟨b,z⟩
  exact mpG (mpG (mpG (carry (nec% h)) (carry r)) (lies g c x i d k))
    (again (allEarlier g c x i Q k j d))
theorem criteria (s : later c g) (k : □ (keeps g c)) (f : ¬c) (u : g)
    (a0 : ∃ a : σ, a = a) (v : active g K E) (m : member g x)
    (b : Reaching.boundedWO) (z : RC Prop) (n : ◇ c) (t : RC (N σ)) :
    copy g c x ↔ ¬escape g c x :=
  ⟨fun a => noRoom g c x (completeOf g c x k a),
    fun h => obtainCopy g c x K E s k f u a0 v m b z n t (ifNoRoom g c x K E s k a0 v h)⟩

#classicism_check completeOf noRoom allEarlier ifNoRoom criteria
#classicism_types completeOf noRoom allEarlier ifNoRoom criteria
end Classicism.AboveSpine
