import ClosedTrees
namespace Classicism.FixedTrees
open FinHist FutureRec Heights Fold ClosedTrees
set_option linter.unusedSectionVars false
variable {ι σ : Type} [Ty ι] [Ty σ]
variable (I : Pred ι) (L : ι → ι → Pred ι) (z : ι) (g : Prop)
def decided (p q : Prop) := later p q ∨ later p (¬q)
def resolved (p : Prop) (T : Pred ι) := ∀ w, I w → decided p (T w)
def stableCopies (p : Prop) :=
  ∀ R : ι → Pred ι, ∃ P : ι → Pred ι, ∀ i, I i →
    resolved I p (P i) ∧ ∀ j, I j → (P i j ↔ R i j)
def fixed (T : Pred ι) := good I L z g T ∧ resolved I (guard I L z g) T
def full := ∀ v, I v → v ≠ z →
  ∃ i w, I i ∧ I w ∧ later (guard I L z g) (L i w v)
def bit (P : ι → Pred ι) (i w : ι) :=
  guard I L z g ∧ I w ∧ P i w
theorem sameSign {p q r : Prop} (m : p) (u : decided p q) (v : decided p r)
    (b : q ↔ r) : later p (q ↔ r) := by
  rcases u with k|k <;> rcases v with j|j
  · exact mpG (mpG (carry (nec% (show q → r → (q ↔ r) from fun x y =>
      ⟨fun _ => y,fun _ => x⟩))) k) j
  · exact False.elim (now m j (b.mp (now m k)))
  · exact False.elim (now m k (b.mpr (now m j)))
  · exact mpG (mpG (carry (nec% (show ¬q → ¬r → (q ↔ r) from fun x y =>
      ⟨fun t => False.elim (x t),fun t => False.elim (y t)⟩))) k) j
theorem identical (m : guard I L z g) (k : wi (guard I L z g) I)
    (T : Pred ι) (f : fixed I L z g T) (P : ι → Pred ι) (i : ι)
    (a : resolved I (guard I L z g) (P i)) (b : ∀ w, I w → (P i w ↔ T w)) :
    bit I L z g P i = T := by
  have l := k (fun w => P i w ↔ T w)
    (fun w d => sameSign m (a w d) (f.2 w d) (b w d))
  apply intensionality
  exact modal_K _ _ (modal_K _ _ (nec% (show
      (guard I L z g → ∀ w, I w → (P i w ↔ T w)) →
      (∀ w, T w → guard I L z g ∧ I w) → ∀ w, bit I L z g P i w ↔ T w
      from fun x y w => ⟨fun t => (x t.1 w t.2.1).mp t.2.2,
        fun t => ⟨(y w t).1,(y w t).2,(x (y w t).1 w (y w t).2).mpr t⟩⟩))
    l) f.1.2.1
theorem liftList (m : guard I L z g) (k : wi (guard I L z g) I)
    (s : stableCopies I (guard I L z g)) (F : ι → Pred (Pred ι))
    (a : CrossCodes.graph I (fixed I L z g) F) :
    ∃ H : ι → Pred ι, ∀ i, I i → fixed I L z g (H i) ∧ ∀ T, F i T → H i = T := by
  obtain ⟨P,b⟩ := s (fun i w => ∃ T, F i T ∧ T w)
  refine ⟨bit I L z g P,?_⟩
  intro i d
  obtain ⟨T,u,v,x⟩ := a i d
  have h : bit I L z g P i = T := by
    apply identical I L z g m k T u P i (b i d).1
    intro w e
    refine ((b i d).2 w e).trans ⟨?_,fun t => ⟨T,v,t⟩⟩
    rintro ⟨Y,j,l⟩
    exact x Y j ▸ l
  exact ⟨h.symm ▸ u,fun Y j => h.trans (x Y j).symm⟩
variable (H : ι → Pred ι)
theorem atPair (m : guard I L z g) (i w v : ι) (a : label I L z g i)
    (b : safe I L z g (H i)) (d : I w) (t : I v) (l : L i w v) :
    root I L z g H v ↔ H i w := by
  have j := box_elim a m
  constructor
  · intro r
    exact (read I L z g H i a b w).mp ⟨m,d,v,t,l,r⟩
  · exact fun h => ⟨m,t,Or.inr ⟨i,w,j,d,l,a,b,h⟩⟩
theorem transfer {p q r : Prop} (h : later p (q ↔ r)) (a : decided p r) :
    decided p q := by
  rcases a with k|k
  · exact Or.inl (mpG (mpG (carry (nec% (show (q ↔ r) → r → q from Iff.mpr))) h) k)
  · exact Or.inr (mpG (mpG (carry (nec% (show (q ↔ r) → ¬r → ¬q from
      fun w j t => j (w.mp t)))) h) k)
theorem fixedRoot (m : guard I L z g) (p : ∀ i, I i → label I L z g i)
    (c : full I L z g) (r : ∀ i, I i → fixed I L z g (H i)) :
    fixed I L z g (root I L z g H) := by
  refine ⟨rootGood I L z g H m,?_⟩
  intro v t
  em_cases e : v = z
  · rw [e]
    exact Or.inl (nec% (show guard I L z g → root I L z g H z from
      fun u => ⟨u,u.2.1,Or.inl rfl⟩))
  obtain ⟨i,w,j,d,l⟩ := c v t e
  apply transfer _ ((r i j).2 w d)
  exact mpG (mpG (mpG (mpG (mpG (mpG (carry (nec% (show guard I L z g →
    label I L z g i → safe I L z g (H i) → I w → I v → L i w v →
    (root I L z g H v ↔ H i w) from fun u => atPair I L z g H u i w v)))
    (trueThere _)) (again (p i j))) (carry (persistent I L z g _ (r i j).1.2)))
    (p w d)) (p v t)) l
theorem collective (m : guard I L z g) (p : ∀ i, I i → label I L z g i)
    (c : full I L z g) (k : wi (guard I L z g) I)
    (s : stableCopies I (guard I L z g)) :
    closedUp I L z g (fixed I L z g) := by
  apply toClosed I L z g _ (fun _ h => h.1) p
  intro F a
  obtain ⟨J,t⟩ := liftList I L z g m k s F a
  exact ⟨J,fixedRoot I L z g J m p c (fun i d => (t i d).1),
    fun i d Y f => ⟨i,d,(t i d).2 Y f⟩⟩
def blank (_ : ι) (_ : ι) := False
theorem start (m : guard I L z g) (p : ∀ i, I i → label I L z g i) (c : full I L z g) :
    ∃ T, fixed I L z g T := by
  refine ⟨_,rootGood I L z g blank m,?_⟩
  intro v t
  em_cases e : v = z
  · rw [e]
    exact Or.inl (nec% (show guard I L z g → root I L z g blank z from
      fun u => ⟨u,u.2.1,Or.inl rfl⟩))
  · have n : later (guard I L z g) (v ≠ z) := by
      obtain ⟨i,w,j,d,l⟩ := c v t e
      exact mpG (mpG (mpG (mpG (carry (nec% (show guard I L z g → I i → I w →
        L i w v → v ≠ z from fun u a b o k => u.2.2.2.2 i w a b (k ▸ o))))
          (trueThere _)) (p i j)) (p w d)) l
    exact Or.inr (mpG (carry (nec% (show v ≠ z → ¬root I L z g blank v from
      fun h x => x.2.2.elim h (fun q => q.elim fun _ a => a.elim fun _ b =>
        b.2.2.2.2.2)))) n)
variable (B : Pred σ) (E : σ → Pred σ) (K : Pred σ → Pred σ)
variable (S : Pred (Pred ι) → Pred (Pred ι))
theorem proliferation (m : guard I L z g) (p : ∀ i, I i → label I L z g i)
    (c : full I L z g) (k : wi (guard I L z g) I)
    (s : stableCopies I (guard I L z g)) (a : Selector K) (d : TreeChoice.large I B E)
    (e : FutureRec.Equivalence E) (t : Selector S) :
    TreeChoice.large I (CrossCodes.values (fixed I L z g) (PredChoice.useTree I L z g B E K)) E :=
  bigImage I L z g B E K _ S (fun _ h => h.1) a d e t (start I L z g m p c)
    (collective I L z g m p c k s)
theorem direct (m : guard I L z g) (p : ∀ i, I i → label I L z g i)
    (c : full I L z g) (k : wi (guard I L z g) I)
    (s : stableCopies I (guard I L z g)) (a : Selector K) (d : TreeChoice.large I B E)
    (e : FutureRec.Equivalence E) (t : Selector S) :
    ¬ CrossCodes.bounded I (fixed I L z g) B :=
  unbounded I L z g B E K _ S (fun _ h => h.1) a d e t (start I L z g m p c)
    (collective I L z g m p c k s)
#classicism_check sameSign identical liftList atPair transfer fixedRoot collective start proliferation direct
#classicism_types sameSign identical liftList atPair transfer fixedRoot collective start proliferation direct
end Classicism.FixedTrees
