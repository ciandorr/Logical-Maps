import StageLabels
import AtomicJoin

namespace Classicism.OrdinaryStage
open PersistentChain Simultaneous Heights
set_option linter.unusedSectionVars false
variable {σ ι : Type} [Ty σ] [Ty ι] (g : Prop)

def stage (d : Stage σ) := T (dom g) (advance g) d
theorem insideStage {d : Stage σ} (p : stage g d) : dom g d :=
  inside _ _ (steps g) p
theorem successor {d : Stage σ} (p : stage g d) : stage g (advance g d) :=
  stepT _ _ d p
theorem belowStep {c d : Stage σ} (p : stage g c) (q : stage g d) (l : lt c d) :
    le (advance g c) d :=
  (pivots _ _ (steps g) q).2 c p l

theorem inductionStage (P : Stage σ → Prop)
    (h : ∀ d, stage g d → (∀ c, stage g c → lt c d → P c) → P d)
    (d : Stage σ) (t : stage g d) : P d := by
  em_cases k : P d
  · exact k
  · let Y := fun z => stage g z ∧ ¬P z
    obtain ⟨b,⟨v,w⟩,j⟩ := woT _ _ (steps g) Y (fun _ y => y.1) d t ⟨t,k⟩
    apply False.elim
    apply w
    apply h b v
    intro c u i
    em_cases pc : P c
    · exact pc
    · exact False.elim (i.2 (j c ⟨u,pc⟩))

theorem down (d U : Stage σ) (k : dom g d) : dom g (fun z => d z ∧ U z) :=
  modal_K _ _ (nec% (show good g d → good g (fun z => d z ∧ U z) from
    fun y => ⟨fun S L a b v w => y.1 S L a b v.1 w.1,fun z v => y.2 z v.1⟩)) k

theorem meetBound (d U V : Stage σ) (p : le V d) (q : le V U) :
    le V (fun z => d z ∧ U z) :=
  modal_K _ _ (modal_K _ _ (nec% (show sub V d → sub V U →
    sub V (fun z => d z ∧ U z) from fun h k z v => ⟨h z v,k z v⟩)) p) q

theorem least (U d : Stage σ) (t : stage g d)
    (b : ∀ c, stage g c → lt c d → le (advance g c) U) : le d U := by
  let P := fun a => stage g a ∧
    ((∀ c, stage g c → lt c a → le (advance g c) U) → le a U)
  suffices Closed (dom g) (advance g) P from (show P d from t P this).2 b
  constructor
  · rintro a ⟨p,r⟩
    have l := ((steps g) a (insideStage g p)).2
    refine ⟨successor g p,?_⟩
    intro h
    em_cases k : le (advance g a) a
    · rw [anti k l] at h ⊢
      exact r h
    · exact h a p ⟨l,k⟩
  · intro Y a p l
    refine ⟨limitT _ _ _ _ (fun c u => (p c u).1) l,?_⟩
    intro h
    have m := l.2.2 _ (down g a U l.1) (fun c u =>
      meetBound a U c (l.2.1 c u) ((p c u).2 (fun z v i =>
        h z v ⟨trans i.1 (l.2.1 c u),fun t' => i.2 (trans (l.2.1 c u) t')⟩)))
    exact trans m (nec% (show sub (fun z => a z ∧ U z) U from fun _ v => v.2))
variable (R : σ → σ → Prop)
variable (A B : ι → (σ → Prop) → σ → Prop) (D : ι → Prop)
def agrees (d : Stage σ) :=
  ∀ i, D i → ∀ x, part R (A i) d x ↔ part R (B i) d x
def check (d : Stage σ) (z : Code σ) :=
  ∀ i, D i → ∀ x, (z = tag R (A i) x → part R (B i) d x) ∧
                     (z = tag R (B i) x → part R (A i) d x)
theorem restriction (v d : Stage σ) (p : agrees R A B D v) (q : sub v d) :
    sub v (check R A B D d) := by
  intro z b i t x
  constructor
  · intro e
    subst z
    exact q _ ((p i t x).mp b)
  · intro e
    subst z
    exact q _ ((p i t x).mpr b)
theorem applies (d : Stage σ) (p : sub d (check R A B D d)) :
    agrees R A B D d :=
  fun i t x => ⟨fun y => (p _ y i t x).1 rfl,fun y => (p _ y i t x).2 rfl⟩

theorem past (d : Stage σ) (p : stage g d)
    (h : ∀ c, stage g c → lt c d → □ (agrees R A B D (advance g c))) :
    □ (agrees R A B D d) := by
  apply modal_K _ _ (nec% (applies R A B D d))
  apply least g _ d p
  intro c v i
  exact modal_K _ _ (modal_K _ _ (nec% (restriction R A B D (advance g c) d)) (h c v i))
    (belowStep g v p i)

theorem intensify (d : Stage σ) (p : □ (agrees R A B D d))
    (i : ι) (u : □ (D i)) : part R (A i) d = part R (B i) d :=
  intensionality _ _ (modal_K _ _ (modal_K _ _ (nec% (show agrees R A B D d → D i →
    ∀ x, part R (A i) d x ↔ part R (B i) d x from fun h => h i)) p) u)

theorem singlePast (K L : (σ → Prop) → σ → Prop) (d : Stage σ) (p : stage g d)
    (h : ∀ c, stage g c → lt c d → part R K (advance g c) = part R L (advance g c)) :
    part R K d = part R L d := by
  let a := fun _ : Prop => K
  let b := fun _ : Prop => L
  let r := fun _ : Prop => True
  apply intensify R a b r d _ True box_true
  apply past g R a b r d p
  intro c v i
  exact modal_K _ _ (nec% (show part R K (advance g c) = part R L (advance g c) →
    agrees R a b r (advance g c) from
      fun e _ _ x => Iff.of_eq (congrFun e x))) (necessity_of_identity _ _ (h c v i))

#classicism_check insideStage successor belowStep inductionStage down meetBound least restriction applies past intensify singlePast
#classicism_types insideStage successor belowStep inductionStage down meetBound least restriction applies past intensify singlePast
end Classicism.OrdinaryStage
