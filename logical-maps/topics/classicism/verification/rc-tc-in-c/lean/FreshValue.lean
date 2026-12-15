import GuardSize
namespace Classicism.FreshValue
open FutureRec Blocks Switches LexOrder MaskTest Heights Reaching
open GateWords PersistentChain CoverLift FailedCell OrderedCovers
set_option linter.unusedSectionVars false
variable {σ ι : Type} [Ty σ] [Ty ι]
variable (J : D ι) (A : D Prop) (U : ι → D Prop)
def refines (B : D Prop) :=
  ordered B ∧ ∀ p, A p → p → ∃ q : Prop, B q ∧ q ∧ later q p
def thin := ∃ B, refines A B
variable (K : D (D Prop) → D (D Prop))
def rows (i : ι) (q : Prop) := ∃ B, K (refines (U i)) B ∧ B q
def joint (q : Prop) := ∃ i, J i ∧ rows U K i q
theorem orderedRows (s : Selector K) (i : ι) (h : thin (U i)) :
    ordered (rows U K i) := by
  obtain ⟨B,r,y,b⟩ := s _ h
  apply suborder _ r.1
  rintro q ⟨C,k,l⟩
  rw [b C k] at l
  exact l
theorem combine (rc : RC (OrderedCovers.Rel Prop)) (z : RC (D Prop)) (o : ordered J)
    (l : covers J A U) (h : ∀ i, J i → thin (U i)) : thin A := by
  obtain ⟨S,k⟩ := hasSelector z
  refine ⟨joint J U S,OrderedCovers.union J _ (rows U S) rc o
    (fun i d => orderedRows U S k i (h i d)) (fun _ m => m),?_⟩
  intro p a t
  obtain ⟨i,e,u⟩ := l p a
  obtain ⟨B,r,y,_⟩ := k _ (h i e)
  obtain ⟨q,v,b,w⟩ := r.2 p u t
  exact ⟨q,⟨i,e,B,y,v⟩,b,w⟩
theorem cell (rc : RC (OrderedCovers.Rel Prop)) (z : RC (D Prop)) (o : ordered J)
    (l : covers J A U) (a : ¬thin A) : ∃ i, J i ∧ ¬thin (U i) := by
  em_cases k : ∃ i, J i ∧ ¬thin (U i)
  · exact k
  · apply False.elim
    apply a
    apply combine J A U rc z o l
    intro i d
    em_cases b : thin (U i)
    · exact b
    · exact False.elim (k ⟨i,d,b⟩)
def marked (p : Prop) := p = True ∨ p = False
theorem labels : ordered marked := by
  let r := fun (p q : Prop) => p ∧ ¬q
  apply ofMinima _ r
  · exact ⟨fun _ _ a => a.2 a.1,fun _ _ _ _ _ _ k l => ⟨k.1,l.2⟩⟩
  · rintro P ⟨p,t,m⟩
    em_cases h : P True
    · refine ⟨True,Or.inl rfl,h,?_⟩
      rintro q (v|v) _
      · exact Or.inl v.symm
      · subst q
        exact Or.inr ⟨trivial,id⟩
    · rcases t with t|t
      · rw [t] at m
        exact False.elim (h m)
      · subst p
        refine ⟨False,Or.inr rfl,m,?_⟩
        rintro q (v|v) j
        · rw [v] at j
          exact False.elim (h j)
        · exact Or.inl v.symm
theorem decide (rc : RC (OrderedCovers.Rel Prop)) (z : RC (D Prop)) (a : ¬thin A) (B : D Prop) :
    (¬thin (fun p => A p ∧ B p)) ∨ ¬thin (fun p => A p ∧ ¬B p) := by
  let U := fun (i p : Prop) => A p ∧ (i ↔ B p)
  have l : covers marked A U := by
    intro p t
    em_cases h : B p
    · exact ⟨True,Or.inl rfl,t,fun _ => h,fun _ => trivial⟩
    · exact ⟨False,Or.inr rfl,t,False.elim,h⟩
  obtain ⟨i,e,j⟩ := cell _ _ _ rc z labels l a
  rcases e with e|e
  · subst i
    exact Or.inl (fun h => h.elim fun S m => j ⟨S,m.1,
      fun p k => m.2 p ⟨k.1,k.2.mp trivial⟩⟩)
  · subst i
    exact Or.inr (fun h => h.elim fun S m => j ⟨S,m.1,
      fun p k => m.2 p ⟨k.1,k.2.mpr⟩⟩)
theorem cone (q : Prop) (v : q) : thin (fun p => A p ∧ later q p) := by
  have h : ordered (fun p => p = q) := by
    apply ofMinima _ (fun _ _ => False)
    · exact ⟨fun _ _ => id,fun _ _ _ _ _ _ => False.elim⟩
    · rintro P ⟨x,d,k⟩
      exact ⟨x,d,k,fun _ l _ => Or.inl (d.trans l.symm)⟩
  exact ⟨_,h,fun _ t _ => ⟨q,rfl,v,t.2⟩⟩
theorem escapes (rc : RC (OrderedCovers.Rel Prop)) (z : RC (D Prop)) (a : ¬thin A)
    (q : Prop) (v : q) : ¬thin (fun p => A p ∧ ¬later q p) :=
  (decide A rc z a (later q)).elim (fun h => False.elim (h (cone A q v))) id

#classicism_check orderedRows combine cell labels decide cone escapes
#classicism_types orderedRows combine cell labels decide cone escapes
end Classicism.FreshValue
