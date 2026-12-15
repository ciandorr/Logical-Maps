import Tester

/-! Frege counting at the evaluation point, for any argument tuple type A.
    R, K and W are domains of relations, cardinalities and properties of
    cardinalities. Only the current extension of each entity is used here. -/
namespace Priority

variable {A R K W : Type}

def FiniteCardinality (holds : W → K → Prop) (zero : K) (succ : K → K) (k : K) : Prop :=
  ∀ w, (holds w zero ∧ ∀ z, holds w z → holds w (succ z)) → holds w k

def FregeFinite (test : K → R → Prop) (holds : W → K → Prop)
    (zero : K) (succ : K → K) (F : R) : Prop :=
  ∃ k, FiniteCardinality holds zero succ k ∧ test k F

theorem frege_iff (ext : R → A → Prop) (test : K → R → Prop) (holds : W → K → Prop)
    (zero : K) (succ : K → K) (remove : R → A → R)
    (rem : ∀ F a x, ext (remove F a) x ↔ ext F x ∧ x ≠ a)
    (empty : ∀ F, test zero F ↔ ∀ x, ¬ext F x)
    (step : ∀ z F, test (succ z) F ↔ ∃ a, ext F a ∧ test z (remove F a))
    (full : ∀ P : K → Prop, ∃ w : W, ∀ k, holds w k ↔ P k)
    (F : R) : FregeFinite test holds zero succ F ↔ ¬InfiniteExt (ext F) := by
  classical
  constructor
  · -- The induction property says every relation counted by k is externally finite.
    rintro ⟨k, finite, counted⟩
    obtain ⟨w, hw⟩ := full (fun z => ∀ G, test z G → ¬InfiniteExt (ext G))
    have base : holds w zero := by
      apply (hw zero).mpr
      intro G count inf
      obtain ⟨x, hx, _⟩ := inf []
      exact (empty G).mp count x hx
    have closed (z : K) (hz : holds w z) : holds w (succ z) := by
      apply (hw (succ z)).mpr
      intro G count inf
      obtain ⟨a, _, smaller⟩ := (step z G).mp count
      apply (hw z).mp hz (remove G a) smaller
      intro l
      obtain ⟨x, hx, outside⟩ := inf (a :: l)
      refine ⟨x, (rem G a x).mpr ⟨hx, ?_⟩, ?_⟩
      · exact fun e => outside (List.mem_cons.mpr (.inl e))
      · exact fun h => outside (List.mem_cons.mpr (.inr h))
    exact (hw k).mp (finite w ⟨base, closed⟩) F counted
  · -- A covering list may contain duplicates and elements outside the relation.
    intro bounded
    have cover : ∃ l : List A, ∀ x, ext F x → x ∈ l := by
      apply Classical.byContradiction
      intro no
      apply bounded
      intro l
      apply Classical.byContradiction
      intro allIn
      exact no ⟨l, fun x hx => Classical.byContradiction fun out => allIn ⟨x, hx, out⟩⟩
    clear bounded
    obtain ⟨l, hl⟩ := cover
    induction l generalizing F with
    | nil =>
      exact ⟨zero, fun _ h => h.1, (empty F).mpr fun x hx => List.not_mem_nil (hl x hx)⟩
    | cons a l ih =>
      by_cases ha : ext F a
      · have rest : ∀ x, ext (remove F a) x → x ∈ l := by
          intro x hx
          obtain ⟨inF, ne⟩ := (rem F a x).mp hx
          exact (List.mem_cons.mp (hl x inF)).resolve_left ne
        obtain ⟨k, finite, counted⟩ := ih (remove F a) rest
        exact ⟨succ k, fun w h => h.2 k (finite w h), (step k F).mpr ⟨a, ha, counted⟩⟩
      · apply ih F
        intro x hx
        exact (List.mem_cons.mp (hl x hx)).resolve_left (fun e => ha (e ▸ hx))

theorem infiniteExt_of_injective (f : Nat → A) (inj : Function.Injective f) :
    InfiniteExt (fun _ : A => True) := by
  intro l
  have tail : ∃ N, ∀ n ≥ N, f n ∉ l := by
    induction l with
    | nil => exact ⟨0, fun _ _ => List.not_mem_nil⟩
    | cons a l ih =>
      obtain ⟨N, hn⟩ := ih
      by_cases hit : ∃ k, f k = a
      · obtain ⟨k, hk⟩ := hit
        refine ⟨max N (k+1), ?_⟩
        intro n h mem
        have eq := (List.mem_cons.mp mem).resolve_right (hn n (by omega))
        have : n = k := inj (eq.trans hk.symm)
        omega
      · refine ⟨N, ?_⟩
        intro n h mem
        exact hit ⟨n, (List.mem_cons.mp mem).resolve_right (hn n h)⟩
  obtain ⟨N, hn⟩ := tail
  exact ⟨f N, trivial, hn N (Nat.le_refl N)⟩

#print axioms Priority.frege_iff
#print axioms Priority.infiniteExt_of_injective
end Priority
