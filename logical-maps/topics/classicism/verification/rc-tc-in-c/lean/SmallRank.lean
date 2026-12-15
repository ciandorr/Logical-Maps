import RemoteTower
namespace Classicism.SmallRank
open FutureRec Heights Forest CurrentHeight MaskTest CutSwitch BranchEnd
set_option linter.unusedSectionVars false
variable {ι σ : Type} [Ty ι] [Ty σ]
variable (c : Prop) (r : ι → D ι) (K : D σ → D σ) (E : σ → D σ)
variable (x y : ι)
def row := fun z => r z y
def L := BranchEnd.lab r (row r y) K E
def relation := BranchEnd.target r (row r y) (L r K E y)
def root := rank c (relation r K E y) (BranchEnd.full (σ := σ))
def pos := rank c (relation r K E y) (Compression.mask (row r y) (L r K E y) x)
theorem nonempty (a0 : ∃ a : σ, a = a) : □ (∃ a : σ, a = a) := by
  obtain ⟨t,_⟩ := a0
  exact nec% (show ∃ a : σ, a = a from ⟨t,rfl⟩)
theorem reach (w : legal c r) : ∀ y, accessible r y := by
  intro y
  apply accProgress
  exact modal_K _ _ (nec% (show laws c r → ∀ z, r z y → accessible r z from
    fun i z => i.2.2.2 z y)) w
theorem induct (w : legal c r) : inductionOn r := fun P t a => accAt _ P t a (reach c r w a)
theorem fieldOf (w : laws c r) : field c r (row r y) :=
  ⟨fun _ k => w.2.2.1 _ _ k,fun _ _ h k n =>
   (w.2.1 _ _ _ h k).elim (fun e => False.elim (n e)) id⟩
theorem faithfulOn (a0 : ∃ a : σ, a = a) (v : active c K E) (w : legal c r) :
    □ (faithful (row r y) (L r K E y)) := by
  have m := modal_K _ _ (nec% (induct c r)) (modal_four _ w)
  exact modal_K _ _ (modal_K _ _ (modal_K _ _ (modal_K _ _
    (nec% (okLab c r (row r y) K E)) (nonempty a0))
    (modal_four _ m)) (modal_K _ _ (nec% (fieldOf c r y)) w)) (bare v)
theorem valid (a0 : ∃ a : σ, a = a) (v : active c K E) (w : legal c r) :
    legal c (relation r K E y) :=
  modal_K _ _ (modal_K _ _ (modal_K _ _ (modal_K _ _
    (nec% (lawsTarget c r (row r y) (L r K E y))) (modal_four _ (faithfulOn c r K E y a0 v w)))
    (modal_K _ _ (nec% (reach c r)) (modal_four _ w))) (modal_K _ _ (nec% (fieldOf c r y)) w)) w
theorem atTop (a0 : ∃ a : σ, a = a) (v : active c K E) (w : legal c r) :
    ∀ i, prior c i (root c r K E y) ↔ ∃ z, r z y ∧ pos c r K E z y = i := by
  intro i
  constructor
  · intro h
    obtain ⟨z,k,rfl⟩ := liftRank c _ _ _ h
    obtain ⟨a,d,rfl⟩ := (preTop _ _ _ z).mp k
    exact ⟨a,d,rfl⟩
  · rintro ⟨a,d,rfl⟩
    exact rankLt c _ _ _ (valid c r K E y a0 v w) (toTop _ _ _ a d)
theorem atPos (a0 : ∃ a : σ, a = a) (v : active c K E) (w : legal c r) (h : r x y) :
    ∀ i, prior c i (pos c r K E x y) ↔ ∃ z, r z x ∧ pos c r K E z y = i := by
  intro i
  constructor
  · intro d
    obtain ⟨z,k,rfl⟩ := liftRank c _ _ _ d
    obtain ⟨a,f,rfl⟩ := BranchEnd.reflect r _ _ (box_elim (faithfulOn c r K E y a0 v w)) x z k
    exact ⟨a,f,rfl⟩
  · rintro ⟨a,d,rfl⟩
    exact rankLt c _ _ _ (valid c r K E y a0 v w)
      (toEdge _ _ _ _ _ ((box_elim w).1 _ _ _ d h) h d)

def agrees := ∀ z, r x z → pos c r K E x z = root c r K E x
theorem cuts (a0 : ∃ a : σ, a = a) (v : active c K E) (w : legal c r)
    (h : c → r x y) (m : ∀ b, r b x → agrees c r K E b) :
    ∀ i, prior c i (pos c r K E x y) ↔ prior c i (root c r K E x) := by
  intro i
  em_cases t : c
  · refine (atPos c r K E x y a0 v w (h t) i).trans (Iff.trans ?_ (atTop c r K E x a0 v w i).symm)
    have u : ∀ b, r b x → pos c r K E b y = pos c r K E b x :=
      fun b l => (m b l y ((box_elim w).1 _ _ _ l (h t))).trans (m b l x l).symm
    exact ⟨fun k => k.elim fun b e => ⟨b,e.1,(u b e.1).symm.trans e.2⟩,
      fun k => k.elim fun b e => ⟨b,e.1,(u b e.1).trans e.2⟩⟩
  · exact ⟨fun k => False.elim (t (priorPersistent c _ _ k).1),
      fun k => False.elim (t (priorPersistent c _ _ k).1)⟩
theorem progressAt (a0 : ∃ a : σ, a = a) (v : active c K E) (w : legal c r) :
    ∀ a, below r (agrees c r K E) a → agrees c r K E a := by
  intro i f j h
  apply Forest.ext c _ _ (isRank c _ _) (isRank c _ _)
  exact modal_K _ _ (modal_K _ _ (modal_K _ _ (modal_K _ _ (modal_K _ _
    (nec% (cuts c r K E i j)) (nonempty a0)) (bare v)) (modal_four _ w))
    ((box_elim w).2.2.1 _ _ h).2) f
theorem total (a0 : ∃ a : σ, a = a) (v : active c K E) (w : legal c r) :
    ∀ a, agrees c r K E a :=
  induct c r w (agrees c r K E)
    (modal_K _ _ (modal_K _ _ (modal_K _ _ (nec% (progressAt c r K E)) (nonempty a0))
       (bare v)) (modal_four _ w))
theorem represents (a0 : ∃ a : σ, a = a) (v : active c K E) (w : legal c r) :
    ∀ i, prior c i (root c r K E y) ↔ ∃ z, r z y ∧ root c r K E z = i := by
  intro i
  refine (atTop c r K E y a0 v w i).trans ?_
  have t := total c r K E a0 v w
  exact ⟨fun h => h.elim fun b e => ⟨b,e.1,(t b y e.1).symm.trans e.2⟩,
      fun h => h.elim fun b e => ⟨b,e.1,(t b y e.1).trans e.2⟩⟩
theorem everywhere (a0 : ∃ a : σ, a = a) (v : active c K E) (w : legal c r) :
    □ (∀ i, prior c i (root c r K E y) ↔ ∃ z, r z y ∧ root c r K E z = i) :=
  modal_K _ _ (modal_K _ _ (modal_K _ _ (nec% (represents c r K E y)) (nonempty a0))
    (bare v)) (modal_four _ w)

#classicism_check nonempty reach induct fieldOf faithfulOn valid atTop atPos cuts progressAt total represents everywhere
#classicism_types nonempty reach induct fieldOf faithfulOn valid atTop atPos cuts progressAt total represents everywhere
end Classicism.SmallRank
