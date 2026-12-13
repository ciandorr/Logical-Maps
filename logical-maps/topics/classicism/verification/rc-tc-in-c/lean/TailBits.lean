import FailureBlocks
namespace Classicism.TailBits
open ParityGuard FailureBlocks Heights TestJoins FutureRec Blocks MaskTest
set_option linter.unusedSectionVars false
variable {ι : Type} [Ty ι]
variable (A : D ι) (q : ι → D ι) (P H : ι → D Prop) (B : D Prop)
    (X Y : D ι) (u v : Prop)
def writes := ∀ i, A i → ∀ d, cellAt P H i d →
    (X i → later d u) ∧ (¬X i → later d (¬u))
def agrees := ∃ b, B b ∧ bound A P (b ∧ ¬(u ↔ v))
def tail := ∃ j, A j ∧ ∀ i, A i → ¬q i j → (X i ↔ Y i)
def reaches :=
    ∀ b, B b → ∃ j, A j ∧ ∀ i, A i → ¬q i j → ∃ d, cellAt P H i d ∧ meets d b
def trims :=
    ∀ j, A j → ∃ b, B b ∧ ∀ i, A i → q i j → ∀ d, cellAt P H i d → later b (¬d)
theorem bit (d b : Prop) (r : Prop) (h : r → later d u)
    (m : meets d b) (t : later (b ∧ ¬(u ↔ v)) (¬d)) (w : later d (¬v)) : ¬r := by
  intro a
  apply (touch d b).mp m
  have k : later d (¬(u ↔ v)) :=
    mpG (mpG (carry (nec% (show u → ¬v → ¬(u ↔ v) from
      fun f g p => g (p.mp f)))) (h a)) w
  exact modal_K _ _ (modal_K _ _ (nec% (show (d → ¬(u ↔ v)) →
    (b ∧ ¬(u ↔ v) → ¬d) → b → ¬d from fun e g s l => g ⟨s,e l⟩ l)) k) t
theorem eventual (h : writes A P H X u) (k : writes A P H Y v)
    (r : reaches A q P H B) (e : agrees A P B u v) : tail A q X Y := by
  obtain ⟨b,l,t⟩ := e
  obtain ⟨j,a,f⟩ := r b l
  refine ⟨j,a,?_⟩
  intro i z w
  obtain ⟨d,g,m⟩ := f i z w
  have t' := missOfLower A P H _ t i z d g
  have s : later (b ∧ ¬(v ↔ u)) (¬d) :=
    bTrans (nec% (show b ∧ ¬(v ↔ u) → b ∧ ¬(u ↔ v)
      from fun t => ⟨t.1,fun o => t.2 o.symm⟩)) t'
  constructor
  · intro x
    em_cases y : Y i
    · exact y
    · exact False.elim (bit u v d b (X i) (h i z d g).1 m t'
        ((k i z d g).2 y) x)
  · intro y
    em_cases x : X i
    · exact x
    · exact False.elim (bit v u d b (Y i) (k i z d g).1 m s
        ((h i z d g).2 x) y)

theorem same (h : writes A P H X u) (k : writes A P H Y v)
    (i : ι) (a : A i) (d : Prop) (f : cellAt P H i d) (b : X i ↔ Y i) :
    later d (u ↔ v) := by
  em_cases l : X i
  · exact mpG (mpG (carry (nec% (show u → v → (u ↔ v)
      from fun z w => ⟨fun _ => w,fun _ => z⟩))) ((h i a d f).1 l))
      ((k i a d f).1 (b.mp l))
  · exact mpG (mpG (carry (nec% (show ¬u → ¬v → (u ↔ v)
      from fun z w => ⟨fun o => False.elim (z o),fun o => False.elim (w o)⟩)))
      ((h i a d f).2 l)) ((k i a d f).2 (fun t => l (b.mpr t)))
theorem fromTail (h : writes A P H X u) (k : writes A P H Y v)
    (o : internalWF q A) (c : cuts A q P H)
    (r : trims A q P H B) (e : tail A q X Y) : agrees A P B u v := by
  obtain ⟨j,a,l⟩ := e
  obtain ⟨b,w,t⟩ := r j a
  refine ⟨b,w,lowerOfMiss A q P H o c _ ?_⟩
  intro i z d f
  em_cases m : q i j
  · exact bTrans (nec% (show b ∧ ¬(u ↔ v) → b from And.left)) (t i z m d f)
  · exact modal_K _ _ (nec% (show (d → (u ↔ v)) → b ∧ ¬(u ↔ v) → ¬d
      from fun p a t => a.2 (p t))) (same A P H X Y u v h k i z d f (l i z m))

open PersistentChain LexOrder CurrentRec PathColor RangeChoice ProfileCell FragmentLabels SetChoices CoverLift
variable {σ β : Type} [Ty σ] [Ty β]
variable (I : D ι) (J : D β) (U : ι → β → D Prop)
def splits := ∀ M : ι → D β, ∃ p, ∀ j b, I j → J b →
    (M j b → ∀ z, U j b z → later z p) ∧ (¬M j b → ∀ z, U j b z → later z (¬p))
theorem tables (a : ∀ j b, I j → J b → ∃ p, U j b p ∧ ¬later p False)
    (s : splits I J U) : universal I J (readBit U) := by
  intro M
  obtain ⟨u,h⟩ := s M
  refine ⟨u,?_⟩
  intro j l b w
  constructor
  · rintro ⟨p,r,n,m⟩
    em_cases f : M j b
    · exact f
    · exact False.elim (n (mpG ((h j b l w).2 f p r) m))
  · intro f
    obtain ⟨p,r,n⟩ := a j b l w
    exact ⟨p,r,n,(h j b l w).1 f p r⟩
theorem transfer (E : σ → D σ) (T : D σ) (F : σ → D β)
    (e : equivR E) (m : size I E T) (f : faithful E T J F)
    (i : ι) (d : I i) (a : ∀ j b, I j → J b → ∃ p, U j b p ∧ ¬later p False)
    (s : splits I J U) (t : TCFor (rangeEq I J (readBit U))) : doable E T :=
  byRange E T I J F _ i e m (tables I J U a s) f d t

#classicism_check bit eventual same fromTail tables transfer
#classicism_types bit eventual same fromTail tables transfer
end Classicism.TailBits
