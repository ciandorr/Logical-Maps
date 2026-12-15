import Classicism.Models.SmallFull.Finite
import Classicism.Models.SmallFull.Infinite
import Classicism.Models.FrameConditions
import Classicism.Models.L6Conditions

/-!
# The small full action models: frame conditions and the conditions of L6

The conditions on the frame (`Models/FrameConditions.lean`) and the conditions of
`Models/L6Conditions.lean` that the records of the small full action models
(`SmallFull/Finite.lean`, `SmallFull/Infinite.lean`) say they meet.

- On the finite categories given by tables, each frame condition is one `decide` on the table
  and its transfer lemma (`SmallFull/Table.lean`).
- On the chain with a new individual, the `ω`-chain and the fan (partial orders) they come from
  the order: a top (`directedAt_of_top`, `deadEndAt_of_top`), linearity
  (`comparableAt_of_linear`), or a well-founded `>` (`maximalPartialOrderAt_of_wf`).
- On the other infinite categories (the chain with a free loop, the free loop with an exit,
  countably many sections, `⟨a, b, c ∣ ac = bc⟩`) they are proved directly: a world seen from
  every world (`directedAt_of_sink`) or a case analysis of the arrows. In `⟨a, b, c ∣ ac = bc⟩`
  the last letter of a word is invariant under the relation (`ACBC.lastHom`), so the worlds `a`
  and `b` have no common later world.
- Infinitely many propositions at every reachable object: infinitely many arrows out of it.

The individuals do not matter to the frame, so each theorem about arrows is stated for every
action `D`, and serves both the record's model and its `individuals-fixed-infinite` variant.

Added 12 December 2026 by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr (integration of the
L2, L3 and L6 branches).
-/

namespace Classicism.Meta.Intensional

open CategoryTheory FullActionModels

namespace SmallFull

/-! ### General facts -/

/-- A comparable frame is directed. -/
theorem directedAt_of_comparable {C : Type} [SmallCategory C] {W : C} (h : ComparableAt W) :
    DirectedAt W := fun s t =>
  (h s t).elim (fun hst => ⟨t, hst, FrameWorld.Sees.refl t⟩)
    (fun hts => ⟨s, FrameWorld.Sees.refl s, hts⟩)

/-- A partial order in which every element has only finitely many strictly greater ones in a
chain (`>` well-founded) is a maximal partial order at every object. -/
theorem maximalPartialOrderAt_of_wf {α : Type} [PartialOrder α]
    (hwf : WellFounded (fun x y : α => y < x)) (W : α) : MaximalPartialOrderAt W := by
  refine ⟨fun s t h h' => FrameWorld.ext_of_fst (le_antisymm ((FrameWorld.sees_iff_le _ _).1 h)
    ((FrameWorld.sees_iff_le _ _).1 h')), fun S hS => ?_⟩
  obtain ⟨x, ⟨s, hs, rfl⟩, hmin⟩ := hwf.has_min (Sigma.fst '' S) (hS.image _)
  refine ⟨s, hs, fun t ht hst => FrameWorld.ext_of_fst ?_⟩
  have hle := (FrameWorld.sees_iff_le _ _).1 hst
  by_contra hne
  exact hmin t.1 ⟨t, ht, rfl⟩ (lt_of_le_of_ne hle fun e => hne e.symm)

variable {C : Type} [SmallCategory C]

/-- Infinitely many propositions at every reachable object of a full model: infinitely many
arrows out of each. -/
theorem infinitely_many_everywhere_of (De : C ⥤ Type) (W₀ : C) (ne : ∀ W : C, Nonempty (De.obj W))
    (h : ∀ {V : C} (_ : W₀ ⟶ V), Infinite (Σ U : C, V ⟶ U)) :
    (fullModel De W₀ ne).InfinitelyManyPropositionsEverywhere := fun {V} k =>
  infinitely_many De V ne (h k)

/-- With the individuals `ℕ` fixed by every arrow, infinitely many individuals everywhere. -/
theorem natModel_infinitely_many_individuals_everywhere (W₀ : C) :
    (natModel W₀).InfinitelyManyIndividualsEverywhere := fun _ =>
  inferInstanceAs (Infinite ℕ)

/-! ### The three-object fork -/

section
variable {D : fork.Ob ⥤ Type} {nD : ∀ W : fork.Ob, Nonempty (D.obj W)}

theorem fork_directed : (fullModel D ((0 : Fin 3) : fork.Ob) nD).DirectedArrows :=
  fork.directedAt (b := (0 : Fin 3)) (by decide)
theorem fork_comparable : (fullModel D ((0 : Fin 3) : fork.Ob) nD).ComparableArrows :=
  fork.comparableAt (b := (0 : Fin 3)) (by decide)
theorem fork_dead_end : (fullModel D ((0 : Fin 3) : fork.Ob) nD).DeadEndArrow :=
  fork.deadEndAt (b := (0 : Fin 3)) (by decide)
theorem fork_dead_end_everywhere : (fullModel D ((0 : Fin 3) : fork.Ob) nD).DeadEndArrowsEverywhere :=
  fork.everywhere (Q := fork.DeadEnd)
    (fun _ h => fork.deadEndAt h) (b := (0 : Fin 3)) (by decide)
/-- At `V`, `g₁` and `g₂` have no common later world. -/
theorem fork_undirected_somewhere :
    (fullModel D ((0 : Fin 3) : fork.Ob) nD).UndirectedArrowsSomewhere :=
  fork.somewhere (Q := fork.Undirected)
    (fun _ h => fork.undirectedAt h) (b := (0 : Fin 3)) (by decide)
theorem fork_incomparable_somewhere :
    (fullModel D ((0 : Fin 3) : fork.Ob) nD).IncomparableArrowsSomewhere :=
  fork.somewhere (Q := fork.Incomparable)
    (fun _ h => fork.incomparableAt h) (b := (0 : Fin 3)) (by decide)

end

/-! ### The diamond -/

section
variable {D : diamond.Ob ⥤ Type} {nD : ∀ W : diamond.Ob, Nonempty (D.obj W)}

theorem diamond_directed : (fullModel D ((0 : Fin 4) : diamond.Ob) nD).DirectedArrows :=
  diamond.directedAt (b := (0 : Fin 4)) (by decide)
theorem diamond_directed_everywhere :
    (fullModel D ((0 : Fin 4) : diamond.Ob) nD).DirectedArrowsEverywhere :=
  diamond.everywhere (Q := diamond.Directed)
    (fun _ h => diamond.directedAt h) (b := (0 : Fin 4)) (by decide)
theorem diamond_dead_end : (fullModel D ((0 : Fin 4) : diamond.Ob) nD).DeadEndArrow :=
  diamond.deadEndAt (b := (0 : Fin 4)) (by decide)
theorem diamond_dead_end_everywhere :
    (fullModel D ((0 : Fin 4) : diamond.Ob) nD).DeadEndArrowsEverywhere :=
  diamond.everywhere (Q := diamond.DeadEnd)
    (fun _ h => diamond.deadEndAt h) (b := (0 : Fin 4)) (by decide)
/-- `h₁` and `h₂` are incomparable. -/
theorem diamond_incomparable : (fullModel D ((0 : Fin 4) : diamond.Ob) nD).IncomparableArrows :=
  diamond.incomparableAt (b := (0 : Fin 4)) (by decide)
theorem diamond_incomparable_somewhere :
    (fullModel D ((0 : Fin 4) : diamond.Ob) nD).IncomparableArrowsSomewhere :=
  Premodel.IncomparableArrows.somewhere diamond_incomparable

end

/-! ### The folded involution -/

section
variable {D : folded.Ob ⥤ Type} {nD : ∀ W : folded.Ob, Nonempty (D.obj W)}

theorem folded_directed : (fullModel D ((0 : Fin 2) : folded.Ob) nD).DirectedArrows :=
  folded.directedAt (b := (0 : Fin 2)) (by decide)
theorem folded_directed_everywhere :
    (fullModel D ((0 : Fin 2) : folded.Ob) nD).DirectedArrowsEverywhere :=
  folded.everywhere (Q := folded.Directed)
    (fun _ h => folded.directedAt h) (b := (0 : Fin 2)) (by decide)
theorem folded_comparable : (fullModel D ((0 : Fin 2) : folded.Ob) nD).ComparableArrows :=
  folded.comparableAt (b := (0 : Fin 2)) (by decide)
theorem folded_comparable_everywhere :
    (fullModel D ((0 : Fin 2) : folded.Ob) nD).ComparableArrowsEverywhere :=
  folded.everywhere (Q := folded.Comparable)
    (fun _ h => folded.comparableAt h) (b := (0 : Fin 2)) (by decide)
/-- `f`, since `k ∘ f = f`. -/
theorem folded_dead_end : (fullModel D ((0 : Fin 2) : folded.Ob) nD).DeadEndArrow :=
  folded.deadEndAt (b := (0 : Fin 2)) (by decide)

end

/-! ### The involution with an exit -/

section
variable {D : invExit.Ob ⥤ Type} {nD : ∀ W : invExit.Ob, Nonempty (D.obj W)}

theorem invExit_directed : (fullModel D ((0 : Fin 2) : invExit.Ob) nD).DirectedArrows :=
  invExit.directedAt (b := (0 : Fin 2)) (by decide)
theorem invExit_directed_everywhere :
    (fullModel D ((0 : Fin 2) : invExit.Ob) nD).DirectedArrowsEverywhere :=
  invExit.everywhere (Q := invExit.Directed)
    (fun _ h => invExit.directedAt h) (b := (0 : Fin 2)) (by decide)
theorem invExit_comparable : (fullModel D ((0 : Fin 2) : invExit.Ob) nD).ComparableArrows :=
  invExit.comparableAt (b := (0 : Fin 2)) (by decide)
theorem invExit_comparable_everywhere :
    (fullModel D ((0 : Fin 2) : invExit.Ob) nD).ComparableArrowsEverywhere :=
  invExit.everywhere (Q := invExit.Comparable)
    (fun _ h => invExit.comparableAt h) (b := (0 : Fin 2)) (by decide)
theorem invExit_dead_end : (fullModel D ((0 : Fin 2) : invExit.Ob) nD).DeadEndArrow :=
  invExit.deadEndAt (b := (0 : Fin 2)) (by decide)
theorem invExit_dead_end_everywhere :
    (fullModel D ((0 : Fin 2) : invExit.Ob) nD).DeadEndArrowsEverywhere :=
  invExit.everywhere (Q := invExit.DeadEnd)
    (fun _ h => invExit.deadEndAt h) (b := (0 : Fin 2)) (by decide)

end

/-! ### The retract, at its second object -/

section
variable {D : retractT.Ob ⥤ Type} {nD : ∀ W : retractT.Ob, Nonempty (D.obj W)}

theorem retractW1_directed : (fullModel D ((1 : Fin 2) : retractT.Ob) nD).DirectedArrows :=
  retractT.directedAt (b := (1 : Fin 2)) (by decide)
theorem retractW1_directed_everywhere :
    (fullModel D ((1 : Fin 2) : retractT.Ob) nD).DirectedArrowsEverywhere :=
  retractT.everywhere (Q := retractT.Directed)
    (fun _ h => retractT.directedAt h) (b := (1 : Fin 2)) (by decide)
theorem retractW1_comparable : (fullModel D ((1 : Fin 2) : retractT.Ob) nD).ComparableArrows :=
  retractT.comparableAt (b := (1 : Fin 2)) (by decide)
theorem retractW1_comparable_everywhere :
    (fullModel D ((1 : Fin 2) : retractT.Ob) nD).ComparableArrowsEverywhere :=
  retractT.everywhere (Q := retractT.Comparable)
    (fun _ h => retractT.comparableAt h) (b := (1 : Fin 2)) (by decide)

end

/-! ### The chain with a new individual (the order `Fin 2`, with top `1`) -/

theorem chainNew_directed : chainNewModel.DirectedArrows :=
  directedAt_of_top (W := (0 : Fin 2)) 1 Fin.le_last
theorem chainNew_directed_everywhere : chainNewModel.DirectedArrowsEverywhere :=
  fun {V} _ => directedAt_of_top (W := V) 1 Fin.le_last
theorem chainNew_comparable : chainNewModel.ComparableArrows := comparableAt_of_linear (0 : Fin 2)
theorem chainNew_comparable_everywhere : chainNewModel.ComparableArrowsEverywhere :=
  fun {V} _ => comparableAt_of_linear V
theorem chainNew_dead_end : chainNewModel.DeadEndArrow :=
  deadEndAt_of_top (W := (0 : Fin 2)) 1 Fin.le_last
theorem chainNew_dead_end_everywhere : chainNewModel.DeadEndArrowsEverywhere :=
  fun {V} _ => deadEndAt_of_top (W := V) 1 Fin.le_last

/-! ### The chain with a free loop -/

/-- At `W₀` the worlds are `W₀` itself and `h`, after which there is only `h` (`h ; sⁿ = h`). -/
theorem chainLoop_comparableAt : ∀ W : ChainLoop, ComparableAt W
  | .w0 => by
    rintro ⟨V, x⟩ ⟨U, y⟩
    cases V <;> cases U
    · exact Or.inl ⟨y, rfl⟩
    · exact Or.inl ⟨y, rfl⟩
    · exact Or.inr ⟨x, rfl⟩
    · exact Or.inl ⟨chainLoopS 0, rfl⟩
  | .w1 => by
    rintro ⟨V, x⟩ ⟨U, y⟩
    cases V
    · exact Empty.elim x
    cases U
    · exact Empty.elim y
    change ℕ at x y
    rcases le_total x y with h | h
    · exact Or.inl ⟨(y - x : ℕ), show x + (y - x) = y by omega⟩
    · exact Or.inr ⟨(x - y : ℕ), show y + (x - y) = x by omega⟩

/-- After `h` there is only `h`. -/
theorem chainLoop_h_only (t : FrameWorld ChainLoop.w0)
    (ht : FrameWorld.Sees (⟨ChainLoop.w1, chainLoopH⟩ : FrameWorld ChainLoop.w0) t) :
    t = ⟨ChainLoop.w1, chainLoopH⟩ :=
  ht.induction (P := fun t => t = ⟨ChainLoop.w1, chainLoopH⟩) fun {U} m => by
    cases U
    · exact Empty.elim m
    · rfl

theorem chainLoop_deadEndAt : DeadEndAt ChainLoop.w0 := ⟨⟨ChainLoop.w1, chainLoopH⟩, chainLoop_h_only⟩

/-- Two worlds, `W₀` before `h`. -/
theorem chainLoop_maximalPartialOrderAt : MaximalPartialOrderAt ChainLoop.w0 := by
  have hw : ∀ s : FrameWorld ChainLoop.w0,
      s = FrameWorld.here _ ∨ s = ⟨ChainLoop.w1, chainLoopH⟩ := by
    rintro ⟨V, x⟩
    cases V
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hnot : ¬ FrameWorld.Sees (⟨ChainLoop.w1, chainLoopH⟩ : FrameWorld ChainLoop.w0)
      (FrameWorld.here _) :=
    fun ⟨m, _⟩ => Empty.elim m
  refine ⟨fun s t hst hts => ?_, fun S hS => ?_⟩
  · rcases hw s with rfl | rfl
    · rcases hw t with rfl | rfl
      · rfl
      · exact absurd hts hnot
    · exact (chainLoop_h_only t hst).symm
  · by_cases hm : (⟨ChainLoop.w1, chainLoopH⟩ : FrameWorld ChainLoop.w0) ∈ S
    · exact ⟨_, hm, fun t _ ht => chainLoop_h_only t ht⟩
    · obtain ⟨s, hs⟩ := hS
      refine ⟨s, hs, fun t htS _ => ?_⟩
      rcases hw s with rfl | rfl
      · rcases hw t with rfl | rfl
        · rfl
        · exact absurd htS hm
      · exact absurd hs hm

section
variable {D : ChainLoop ⥤ Type} {nD : ∀ W : ChainLoop, Nonempty (D.obj W)}

theorem chainLoop_comparable : (fullModel D (ChainLoop.w0 : ChainLoop) nD).ComparableArrows :=
  chainLoop_comparableAt _
theorem chainLoop_comparable_everywhere :
    (fullModel D (ChainLoop.w0 : ChainLoop) nD).ComparableArrowsEverywhere :=
  fun {V} _ => chainLoop_comparableAt V
theorem chainLoop_directed : (fullModel D (ChainLoop.w0 : ChainLoop) nD).DirectedArrows :=
  directedAt_of_comparable (chainLoop_comparableAt _)
theorem chainLoop_directed_everywhere :
    (fullModel D (ChainLoop.w0 : ChainLoop) nD).DirectedArrowsEverywhere :=
  fun {V} _ => directedAt_of_comparable (chainLoop_comparableAt V)
theorem chainLoop_dead_end : (fullModel D (ChainLoop.w0 : ChainLoop) nD).DeadEndArrow :=
  chainLoop_deadEndAt
theorem chainLoop_maximal_partial_order :
    (fullModel D (ChainLoop.w0 : ChainLoop) nD).MaximalPartialOrder :=
  chainLoop_maximalPartialOrderAt

end

/-! ### The free loop with an exit -/

/-- At `R`, `sⁿ` sees `sᵐ` for `n ≤ m`, and everything sees the exit; at `T` there is one world. -/
theorem loopExit_comparableAt : ∀ W : LoopExit, ComparableAt W
  | .r => by
    rintro ⟨V, x⟩ ⟨U, y⟩
    cases V <;> cases U
    · change ℕ at x y
      rcases le_total x y with h | h
      · exact Or.inl ⟨(y - x : ℕ), show x + (y - x) = y by omega⟩
      · exact Or.inr ⟨(x - y : ℕ), show y + (x - y) = x by omega⟩
    · exact Or.inl ⟨loopExitF, rfl⟩
    · exact Or.inr ⟨loopExitF, rfl⟩
    · exact Or.inl ⟨𝟙 _, rfl⟩
  | .t => by
    rintro ⟨V, x⟩ ⟨U, y⟩
    cases V
    · exact Empty.elim x
    cases U
    · exact Empty.elim y
    exact Or.inl ⟨𝟙 _, rfl⟩

/-- The exit is a dead end, at `R` and at `T`. -/
theorem loopExit_deadEndAt : ∀ W : LoopExit, DeadEndAt W
  | .r => ⟨⟨LoopExit.t, loopExitF⟩, fun _ ht =>
    ht.induction (P := fun t => t = ⟨LoopExit.t, loopExitF⟩) fun {U} m => by
    cases U
    · exact Empty.elim m
    · rfl⟩
  | .t => ⟨FrameWorld.here _, fun _ ht =>
    ht.induction (P := fun t => t = FrameWorld.here _) fun {U} m => by
    cases U
    · exact Empty.elim m
    · rfl⟩

section
variable {D : LoopExit ⥤ Type} {nD : ∀ W : LoopExit, Nonempty (D.obj W)}

theorem loopExit_comparable : (fullModel D (LoopExit.r : LoopExit) nD).ComparableArrows :=
  loopExit_comparableAt _
theorem loopExit_comparable_everywhere :
    (fullModel D (LoopExit.r : LoopExit) nD).ComparableArrowsEverywhere :=
  fun {V} _ => loopExit_comparableAt V
theorem loopExit_directed : (fullModel D (LoopExit.r : LoopExit) nD).DirectedArrows :=
  directedAt_of_comparable (loopExit_comparableAt _)
theorem loopExit_directed_everywhere :
    (fullModel D (LoopExit.r : LoopExit) nD).DirectedArrowsEverywhere :=
  fun {V} _ => directedAt_of_comparable (loopExit_comparableAt V)
theorem loopExit_dead_end : (fullModel D (LoopExit.r : LoopExit) nD).DeadEndArrow :=
  loopExit_deadEndAt _
theorem loopExit_dead_end_everywhere :
    (fullModel D (LoopExit.r : LoopExit) nD).DeadEndArrowsEverywhere :=
  fun {V} _ => loopExit_deadEndAt V

end

/-! ### The infinite S5 model -/

section
variable {D : S5 ⥤ Type} {nD : ∀ W : S5, Nonempty (D.obj W)}

/-- One arrow from each object to each of the infinitely many. -/
theorem s5_infinitely_many_everywhere :
    (fullModel D (S5.pt 0 : S5) nD).InfinitelyManyPropositionsEverywhere :=
  infinitely_many_everywhere_of D _ nD fun {V} _ =>
    Infinite.of_injective (fun n : ℕ => (⟨S5.pt n, ()⟩ : Σ U : S5, V ⟶ U))
      fun _ _ e => congrArg Sigma.fst e

end

/-! ### The monoid `⟨a, b, c ∣ ac = bc⟩` -/

namespace ACBC

/-- The constant map `i` on `Fin 3`. -/
def constEnd (i : Fin 3) : Function.End (Fin 3) := fun _ => i

/-- The last letter of a word, which the relation `ac = bc` preserves: the generator `i` goes to
the constant map `i` on `Fin 3`, composed in the opposite order, so a product goes to its last
factor's constant. -/
def lastHom : ACBC →* (Function.End (Fin 3))ᵐᵒᵖ :=
  PresentedMonoid.lift (rels := acbcRel) (fun i => MulOpposite.op (constEnd i)) (by
    rintro x y ⟨rfl, rfl⟩
    simp only [map_mul, FreeMonoid.lift_eval_of]
    rfl)

theorem lastHom_mul_gen (m : ACBC) (i : Fin 3) :
    (lastHom (m * PresentedMonoid.of acbcRel i)).unop 0 = i := by
  rw [map_mul, MulOpposite.unop_mul, lastHom, PresentedMonoid.lift_of]
  rfl

/-- `m a ≠ m' b`: the worlds `a` and `b` have no common later world. -/
theorem undirectedAt : UndirectedAt (SingleObj.star ACBC) := by
  refine ⟨monoidWorld a, monoidWorld b, fun u hu hu' => ?_⟩
  obtain ⟨x, rfl⟩ := eq_monoidWorld u
  obtain ⟨m, hm⟩ := (monoidWorld_sees_iff _ _).1 hu
  obtain ⟨m', hm'⟩ := (monoidWorld_sees_iff _ _).1 hu'
  have h1 := lastHom_mul_gen m 0
  have h2 := lastHom_mul_gen m' 1
  have e : m * PresentedMonoid.of acbcRel 0 = m' * PresentedMonoid.of acbcRel 1 := hm.trans hm'.symm
  rw [e, h2] at h1
  exact absurd h1 (by decide)

end ACBC

section
variable {D : SingleObj ACBC ⥤ Type} {nD : ∀ W : SingleObj ACBC, Nonempty (D.obj W)}

theorem acbc_undirected : (fullModel D (SingleObj.star ACBC) nD).UndirectedArrows :=
  ACBC.undirectedAt

theorem acbc_infinitely_many_everywhere :
    (fullModel D (SingleObj.star ACBC) nD).InfinitelyManyPropositionsEverywhere :=
  Premodel.InfinitelyManyPropositions.everywhere (Premodel.oneObject_of_subsingleton _)
    acbc_infinitely_many

end

/-! ### The `ω`-chain with new individuals -/

theorem omega_comparable : omegaModel.ComparableArrows := comparableAt_of_linear (0 : ℕ)
theorem omega_comparable_everywhere : omegaModel.ComparableArrowsEverywhere :=
  fun {V} _ => comparableAt_of_linear V
theorem omega_directed : omegaModel.DirectedArrows :=
  directedAt_of_comparable (comparableAt_of_linear (0 : ℕ))
theorem omega_directed_everywhere : omegaModel.DirectedArrowsEverywhere :=
  fun {V} _ => directedAt_of_comparable (comparableAt_of_linear V)
/-- From `k`, the arrows to `k + n`. -/
theorem omega_infinitely_many_everywhere : omegaModel.InfinitelyManyPropositionsEverywhere :=
  infinitely_many_everywhere_of _ _ _ fun {V} _ =>
    Infinite.of_injective (fun n : ℕ => (⟨V + n, homOfLE (Nat.le_add_right V n)⟩ : Σ U : ℕ, V ⟶ U))
      fun _ _ e => by
        have := congrArg Sigma.fst e
        simpa using this

/-! ### The countable terminal fan -/

/-- Each terminal is maximal. -/
theorem fan_leaf_maximal (n : ℕ) (U : Fan) (h : Fan.leaf n ≤ U) : U = Fan.leaf n :=
  h.elim (fun e => absurd e (Option.some_ne_none n)) Eq.symm

/-- Every object is below a terminal. -/
theorem fan_exists_leaf (V : Fan) : ∃ n, V ≤ Fan.leaf n := by
  by_cases h : V = Fan.root
  · exact ⟨0, Or.inl h⟩
  · obtain ⟨n, rfl⟩ := Option.ne_none_iff_exists'.1 h
    exact ⟨n, le_rfl⟩

/-- There is no infinite strictly increasing chain: above a terminal there is nothing. -/
theorem fan_wf : WellFounded (fun x y : Fan => y < x) := by
  have leaf_acc : ∀ n, Acc (fun x y : Fan => y < x) (Fan.leaf n) := fun n =>
    Acc.intro _ fun y h => absurd (fan_leaf_maximal n y h.le) (ne_of_lt h).symm
  refine ⟨fun x => Acc.intro _ fun y h => ?_⟩
  by_cases hy : y = Fan.root
  · subst hy
    exact absurd h fun h' => ne_of_lt h' (h'.le.elim id id)
  · obtain ⟨n, rfl⟩ := Option.ne_none_iff_exists'.1 hy
    exact leaf_acc n

theorem fan_deadEndAt (V : Fan) : DeadEndAt V := by
  obtain ⟨n, hn⟩ := fan_exists_leaf V
  exact deadEndAt_of ⟨Fan.leaf n, homOfLE hn⟩ fun t ht =>
    FrameWorld.ext_of_fst (fan_leaf_maximal n t.1 ((FrameWorld.sees_iff_le _ _).1 ht))

/-- The terminals `0` and `1` have no common later world. -/
theorem fan_undirectedAt : UndirectedAt Fan.root := by
  refine ⟨⟨Fan.leaf 0, homOfLE (Or.inl rfl)⟩, ⟨Fan.leaf 1, homOfLE (Or.inl rfl)⟩, fun u h h' => ?_⟩
  have e₀ := fan_leaf_maximal 0 u.1 ((FrameWorld.sees_iff_le _ _).1 h)
  have e₁ := fan_leaf_maximal 1 u.1 ((FrameWorld.sees_iff_le _ _).1 h')
  exact absurd (Option.some_injective _ (e₀.symm.trans e₁)) (by decide)

theorem fan_dead_end : fanModel.DeadEndArrow := fan_deadEndAt _
theorem fan_dead_end_everywhere : fanModel.DeadEndArrowsEverywhere := fun {V} _ => fan_deadEndAt V
theorem fan_maximal_partial_order : fanModel.MaximalPartialOrder :=
  maximalPartialOrderAt_of_wf fan_wf _
theorem fan_maximal_partial_order_everywhere : fanModel.MaximalPartialOrderEverywhere :=
  fun {V} _ => maximalPartialOrderAt_of_wf fan_wf V
theorem fan_undirected : fanModel.UndirectedArrows := fan_undirectedAt

/-! ### Countably many sections -/

/-- Every world sees `j` (at `s`) or the identity (at `r`), which sees every world but the
identity of `s`; so any two worlds are comparable. -/
theorem sections_comparableAt : ∀ W : Sections, ComparableAt W
  | .r => by
    -- every world sees the identity of `r`, which sees every world
    have hr : ∀ s : FrameWorld Sections.r, s.Sees (FrameWorld.here _) := by
      rintro ⟨V, x⟩
      cases V
      · exact ⟨𝟙 _, rfl⟩
      · exact ⟨secJ, rfl⟩
    exact fun s t => Or.inl ((hr s).trans (FrameWorld.here_sees t))
  | .s => by
    let jw : FrameWorld Sections.s := ⟨Sections.r, secJ⟩
    have hj : ∀ s : FrameWorld Sections.s, s.Sees jw := by
      rintro ⟨V, x⟩
      cases V
      · exact ⟨𝟙 _, rfl⟩
      · exact ⟨secJ, by cases (x : Option ℕ) <;> rfl⟩
    have hj' : ∀ t : FrameWorld Sections.s, t ≠ FrameWorld.here _ → jw.Sees t := by
      rintro ⟨V, x⟩ hx
      cases V
      · exact ⟨𝟙 _, rfl⟩
      · change Option ℕ at x
        cases x with
        | none => exact absurd rfl hx
        | some i => exact ⟨secF i, rfl⟩
    intro s t
    by_cases ht : t = FrameWorld.here _
    · exact Or.inr (ht ▸ FrameWorld.here_sees s)
    · exact Or.inl ((hj s).trans (hj' t ht))

theorem sections_comparable : sectionsModel.ComparableArrows := sections_comparableAt _
theorem sections_comparable_everywhere : sectionsModel.ComparableArrowsEverywhere :=
  fun {V} _ => sections_comparableAt V
theorem sections_directed : sectionsModel.DirectedArrows :=
  directedAt_of_comparable (sections_comparableAt _)
theorem sections_directed_everywhere : sectionsModel.DirectedArrowsEverywhere :=
  fun {V} _ => directedAt_of_comparable (sections_comparableAt V)

end SmallFull

end Classicism.Meta.Intensional
