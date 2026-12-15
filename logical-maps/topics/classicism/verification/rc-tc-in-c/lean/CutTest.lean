import SharedGap
namespace Classicism.CutTest
open FutureRec Forest Heights FinHist Uniform UniformForest CurrentHeight RegularNames Overlap
open PersistentChain BranchJoin Escape MaskTest
set_option linter.unusedSectionVars false
variable {α ι : Type} [Ty α] [Ty ι] (g : Prop) (S B P : D (Tree α))
def order := □ (stable g S)
def piece := □ (branch g B) ∧ le B S
def exact := B = S ∨ ∃ x, S x ∧ B = segment g x
def decided (x : Tree α) := later g (B x) ∨ later g (¬B x)
theorem persOrder (t : order g S) : later g (order g S) := carry (modal_four _ t)
theorem persPiece (t : piece g S B) : later g (piece g S B) :=
  both (carry (modal_four _ t.1)) (carry (modal_four _ t.2))
theorem choice (x : Tree α) (k : □ (branch g B)) : firm g (decided g B x) := by
  have a : g → □ (branch g B) → poss g (later g (decided g B x)) := by
    intro u h
    em_cases b : poss g (B x)
    · have j : branch g B → B x → later g (decided g B x) :=
        fun d y => mpG (carry (nec% (show later g (B x) → decided g B x from Or.inl)))
          (again (d.1 _ y).2.2)
      exact liftPoss (mpG (carry (nec% j)) (carry h)) b
    · have j : later g (¬B x) := byPoss b
      exact here u (mpG (carry (nec% (show later g (¬B x) →
        decided g B x from Or.inr))) (again j))
  exact mpG (mpG (carry (nec% a)) (trueThere g)) (carry (modal_four _ k))

theorem pointwiseDecision (k : □ (branch g B)) : pointwise g S (decided g B) :=
  mpG (carry (nec% (show □ (branch g B) → ∀ x, S x → firm g (decided g B x)
    from fun a x _ => choice g B x a))) (carry (modal_four _ k))
theorem under (x : Tree α) (t : piece g S B) (k : order g S)
    (i : S x) (h : later g (¬B x)) : le B (segment g x) := by
  have a : stable g S → sub B S → branch g B → (g → S x) → (g → ¬B x) →
      sub B (segment g x) := by
    intro d j b p n z e
    have u := (b.1 _ e).1
    have m : z ≠ x := fun w => n u (w ▸ e)
    exact (d.1.2.2 _ _ (j _ e) (p u) m).elim id
      (fun y => False.elim (n u (b.2.1 z x e y)))
  exact modal_K _ _ (modal_K _ _ (modal_K _ _ (modal_K _ _ (modal_K _ _
    (nec% a) k) t.2) t.1) ((box_elim k).1.1 _ i).2.2) h
theorem ifMissed (t : piece g S B) (k : order g S)
    (h : each S (decided g B)) (n : ¬sub S B) : exact g S B := by
  have d := (box_elim k).1
  have u : ∃ z, S z ∧ ¬B z := by
    em_cases j : ∃ z, S z ∧ ¬B z
    · exact j
    · apply False.elim
      apply n
      intro i a
      em_cases e : B i
      · exact e
      · exact False.elim (j ⟨i,a,e⟩)
  have m : BranchCore.stem g S := ⟨fun _ a => (d.1 _ a).2.1,d.2⟩
  obtain ⟨x,e,f,l⟩ := BranchCore.minimum _ _ m (fun z => ¬B z) u
  have y := (h x e).elim (fun z => False.elim (f (now (d.1 x e).1 z))) id
  refine Or.inr ⟨x,e,anti (under g S B x t k e y) ?_⟩
  apply (CurrentHeight.whole _ _ ⟨(d.1 _ e).2.1,(box_elim k).2 _ e⟩).2
  intro i a
  em_cases r : B i
  · exact ((box_elim t.1).1 _ r).2.2
  · rcases l i (d.2.1 x i e a) r with j|j
    · subst i
      exact False.elim (strict g _ a)
    · exact False.elim (strict g _ ((forestLaws g).1 _ _ _ a j))

theorem reached (t : piece g S B) (k : order g S) (u : g)
    (d : later g (each S (decided g B))) : poss g (exact g S B) := by
  intro n
  have h : piece g S B → order g S → each S (decided g B) → ¬ exact g S B → sub S B := by
    intro a l i y
    em_cases e : sub S B
    · exact e
    · exact False.elim (y (ifMissed g S B a l i e))
  have j := mpG (mpG (mpG (mpG (carry (nec% h)) (persPiece g S B t))
    (persOrder g S k)) d) n
  have m : stable g S → (g → sub S B) → sub S B :=
    fun a q i e => q (a.1.1 _ e).1 _ e
  exact now u n (Or.inl (anti t.2 (modal_K _ _ (modal_K _ _ (nec% m) k) j)))
theorem lift (p q : Prop) (t : later g (p → poss g q)) (h : core g p) : core g q :=
  mpG (mpG (carry (nec% (show later g (p → poss g q) → poss g p → poss g q
    from fun b a => flatten (liftPoss b a)))) (again t)) h
theorem recover (t : piece g S B) (k : order g S) (u : g)
    (h : pack g S) : core g (exact g S B) :=
  lift g _ _ (mpG (mpG (mpG (carry (nec% (reached g S B))) (persPiece g S B t))
    (persOrder g S k)) (trueThere g))
    (get g _ u h _ (pointwiseDecision g S B t.1))
theorem persists (k : order g S) (b : exact g S B) : later g (exact g S B) := by
  rcases b with e|⟨x,h,e⟩
  · exact mpG (carry (nec% (show B = S → exact g S B from Or.inl)))
      (carry (necessity_of_identity _ _ e))
  · have f : S x → B = segment g x → exact g S B := fun u d => Or.inr ⟨x,u,d⟩
    have s := (box_elim k).1.1 x
    exact mpG (mpG (carry (nec% f)) (s h).2.2) (carry (necessity_of_identity _ _ e))

#classicism_check persOrder persPiece choice pointwiseDecision under ifMissed reached lift recover persists
#classicism_types persOrder persPiece choice pointwiseDecision under ifMissed reached lift recover persists
end Classicism.CutTest
