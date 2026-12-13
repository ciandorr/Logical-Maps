import RankEvents
namespace Classicism.RankCodes
open Heights Uniform FinHist EntryGuards PowerProxy CriticalCut RankEvents PersistentChain
set_option linter.unusedSectionVars false
variable {α β : Type} [Ty α] [Ty β] (g : Prop) (S : Pred α) (E : α → Prop)
def reads (z : Prop) (i : α) := later g (E i → z)
def same (z y : Prop) := ∀ i, S i → later g (E i → (z ↔ y))
def bits (z : Prop) := ∀ i, S i → reads g E z i ∨ reads g E (¬z) i
def combine (P : Pred α) := g ∧ ∃ i, S i ∧ E i ∧ P i

theorem equivalence : equivR (same g S E) := by
  refine ⟨fun x i _ => carry (nec% (show E i → (x ↔ x) from fun _ => Iff.rfl)),?_,?_⟩
  · exact fun x y e i h => mpG (carry (nec% (show (E i → (x ↔ y)) → E i → (y ↔ x)
      from fun l t => (l t).symm))) (e i h)
  · exact fun x y z e f i h => mpG (mpG (carry (nec% (show (E i → (x ↔ y)) →
      (E i → (y ↔ z)) → E i → (x ↔ z) from fun l k t => (l t).trans (k t))))
      (e i h)) (f i h)
theorem unchanged (z y : Prop) (l : same g S E z y) (i : α) (a : S i) :
    reads g E z i → reads g E y i :=
  mpG (mpG (carry (nec% (show (E i → (z ↔ y)) → (E i → z) → E i → y from
    fun e h u => (e u).mp (h u)))) (l i a))
theorem sameBits (z y : Prop) (l : same g S E z y) (t : bits g S E z) : bits g S E y := by
  intro i a
  rcases t i a with h|h
  · exact Or.inl (unchanged g S E z y l i a h)
  · exact Or.inr (mpG (mpG (carry (nec% (show (E i → (z ↔ y)) →
      (E i → ¬z) → E i → ¬y from fun e f u v => f u ((e u).mpr v)))) (l i a)) h)
theorem compare (z y : Prop) (a : bits g S E z) (b : bits g S E y)
    (d : ∀ i, S i → (reads g E z i ↔ reads g E y i)) : same g S E z y := by
  intro i s
  em_cases u : reads g E z i
  · exact mpG (mpG (carry (nec% (show (E i → z) → (E i → y) → E i → (z ↔ y)
      from fun e f h => ⟨fun _ => f h,fun _ => e h⟩))) u) ((d i s).mp u)
  · have k := (a i s).elim (fun h => False.elim (u h)) id
    have l := (b i s).elim (fun h => False.elim (u ((d i s).mpr h))) id
    exact mpG (mpG (carry (nec% (show (E i → ¬z) → (E i → ¬y) → E i → (z ↔ y)
      from fun e f h => ⟨fun t => False.elim (e h t),fun t => False.elim (f h t)⟩))) k) l

def distinct := later g (∀ i j, S i → S j → E i → E j → i = j)
theorem picture (d : distinct g S E) (s : steady g S) (P : Pred α)
    (i : α) (a : S i) : later g (E i → (combine g S E P ↔ P i)) := by
  have k : (∀ i j, S i → S j → E i → E j → i = j) → S i → g →
      E i → (combine g S E P ↔ P i) := by
    intro u e t r
    constructor
    · rintro ⟨_,j,b,m,v⟩
      exact (u _ _ e b r m).symm ▸ v
    · exact fun f => ⟨t,i,e,r,f⟩
  exact mpG (mpG (mpG (carry (nec% k)) d) (s i a)) (trueThere g)
theorem codes (d : distinct g S E) (s : steady g S) (p : ∀ i, S i → poss g (E i))
    (t : represented g S) (X : Pred α) : ∃ z, bits g S E z ∧
    ∀ i, S i → (X i ↔ reads g E z i) := by
  obtain ⟨P,c,f⟩ := t X
  let z := combine g S E P
  have l : ∀ i, S i → (X i → reads g E z i) ∧ (¬X i → reads g E (¬z) i) := by
    intro i a
    have e := picture g S E d s P i a
    exact ⟨fun h => mpG (mpG (carry (nec% (show (E i → (z ↔ P i)) → P i → E i → z
      from fun r m u => (r u).mpr m))) e) ((c i a).1 ((f i a).mp h)),
      fun h => mpG (mpG (carry (nec% (show (E i → (z ↔ P i)) → ¬P i → E i → ¬z
      from fun r m u v => m ((r u).mp v)))) e) ((c i a).2 (fun v => h ((f i a).mpr v)))⟩
  refine ⟨z,?_,?_⟩
  · intro i a
    em_cases k : X i
    · exact Or.inl ((l i a).1 k)
    · exact Or.inr ((l i a).2 k)
  · intro i a
    refine ⟨(l i a).1,?_⟩
    intro q
    em_cases h : X i
    · exact h
    · exact False.elim (p i a (mpG (mpG (carry (nec% (show (E i → z) → (E i → ¬z) →
        ¬E i from fun b r m => r m (b m)))) q) ((l i a).2 h)))
theorem choose (d : distinct g S E) (s : steady g S) (p : ∀ i, S i → poss g (E i))
    (t : represented g S) (h : TCFor (same g S E)) : reps S := by
  obtain ⟨B,m⟩ := h
  let A := fun X : Pred α => ∃ z, B z ∧ bits g S E z ∧ X = reads g E z
  refine ⟨A,?_,?_⟩
  · intro X
    obtain ⟨z,b,c⟩ := codes g S E d s p t X
    obtain ⟨y,e,a,_⟩ := m z
    refine ⟨reads g E y,⟨y,a,sameBits g S E z y e b,rfl⟩,?_⟩
    exact fun i v => (c i v).trans ⟨unchanged g S E z y e i v,
      unchanged g S E y z ((equivalence g S E).2.1 _ _ e) i v⟩
  · rintro _ _ ⟨z,a,b,rfl⟩ ⟨y,c,k,rfl⟩ f
    obtain ⟨_,_,_,l⟩ := m z
    have e := (l z ⟨(equivalence g S E).1 z,a⟩).symm.trans
      (l y ⟨compare g S E z y b k f,c⟩)
    rw [e]

variable (R : α → Pred α) (U : α → Pred β)
theorem transfer (g0 : g) (b : BF β g) (h : hits g S U) (w : initial g S R)
    (s : steady g S) (d : downward g S R U) (a : exclusive g S U)
    (t : represented g S) (n : ¬reps S) :
    ∃ x, allPossible g S U x ∧ ¬TCFor (same g S (fun i => U i x)) := by
  have j : ¬wi g S := fun k => n (existReps g g S g0 (trueThere g) s t k)
  obtain ⟨x,k⟩ := single g S R U b h w s d j
  have f : (∀ i j, S i → S j → ∀ x, U i x → U j x → i = j) →
      ∀ i j, S i → S j → U i x → U j x → i = j :=
    fun e i l v q => e i l v q x
  exact ⟨x,k,fun z => n (choose g S (fun i => U i x) (mpG (carry (nec% f)) a) s k t z)⟩
#classicism_check equivalence unchanged sameBits compare picture codes choose transfer
#classicism_types equivalence unchanged sameBits compare picture codes choose transfer
end Classicism.RankCodes
