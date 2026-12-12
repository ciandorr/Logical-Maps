import Classicism.Coalesced.StoneMaximalist
import Classicism.Coalesced.StoneCurrent
import Classicism.Coalesced.StoneCatalogue
import Classicism.Models.FrameConditions
import Classicism.Models.Conditions
import Mathlib.Order.Heyting.Regular
import Mathlib.Topology.Sets.Opens

/-!
# Stone roots with singleton terminals and nothing else

The members `stone-terminal-root` and `stonean-finite-terminals` of the group
`stone-terminal-roots`, as Lean models (12 December 2026, Claude Opus 5.5 (Anthropic), prompted by
Cian Dorr, agent R4). A root, with only its identity loop, in front of one classical one-world
terminal with a single individual for each point of the Stone space `X` of a Boolean algebra `B`;
a root entity is its extension at the root together with a locally constant section of terminal
values over `X`. This is the library's Stone fan (`Coalesced/StoneFan.lean`) with one component,
the full terminal (`StoneFan.Canonical.terminal`), labelled by `X = PrimeSpectrum (AsBoolRing B)`
(whose clopens are `B`, `Canonical.booleanClopens`), of the pure language.

Everything here holds for any nontrivial `B`; `stone-terminal-root` takes for `B` the regular open
algebra of Cantor space, `stonean-finite-terminals` its product with `𝒫(ℕ)`. Their completeness and
atomlessness are not used.
-/

namespace Classicism.Meta.Coalesced.StoneFan.R4Root

open CategoryTheory Classicism.Meta.Intensional Canonical

noncomputable section

variable (B : Type) [BooleanAlgebra B]

/-- The component categories: one, the one-object terminal. -/
abbrev Comp : Unit → Type := fun _ => Fin 1

/-- The terminal, the full model with one individual. -/
noncomputable abbrev comps : ∀ k : Unit, Premodel Signature.pure (Comp k) := fun _ => terminal Signature.pure

/-- The labels: the Stone space of `B`. -/
abbrev Lab : Unit → Type := fun _ => PrimeSpectrum (AsBoolRing B)

instance : TopologicalSpace (Lab B ()) := inferInstanceAs (TopologicalSpace (PrimeSpectrum (AsBoolRing B)))

/-- **The Stone root model.** -/
noncomputable abbrev model : Premodel Signature.pure (CoalescedSum (arrows comps (Lab B))) :=
  StoneFan.model comps (Lab B) ()

theorem isModel : (model B).IsModel := StoneFan.isModel _ _ _ (fun _ => Premodel.full_isModel _)

/-- The root. -/
abbrev root : CoalescedSum (arrows comps (Lab B)) := CoalescedSum.base _

/-- The terminal object. -/
abbrev term : CoalescedSum (arrows comps (Lab B)) := CoalescedSum.of ⟨(), 0⟩

example : (root B ⟶ root B) = PUnit := rfl
example : (root B ⟶ term B) = (Lab B () × ((0 : Fin 1) ⟶ 0)) := rfl

/-- The root world. -/
abbrev rootW : FrameWorld (root B) := ⟨root B, 𝟙 _⟩

/-- The terminal world at a point of the Stone space. -/
abbrev termW (x : Lab B ()) : FrameWorld (root B) := ⟨term B, ((x, 𝟙 (0 : Fin 1)) : Lab B () × ((0 : Fin 1) ⟶ 0))⟩

theorem world_cases (s : FrameWorld (root B)) : s = rootW B ∨ ∃ x, s = termW B x := by
  obtain ⟨V, h⟩ := s
  cases V with
  | root => left; rfl
  | of y =>
    obtain ⟨u, v⟩ := y
    obtain rfl : u = () := rfl
    obtain rfl : v = 0 := Subsingleton.elim _ _
    obtain ⟨x, j⟩ := h
    right
    refine ⟨x, ?_⟩
    obtain rfl : j = 𝟙 (0 : Fin 1) := Subsingleton.elim _ _
    rfl

/-- A terminal world sees only itself. -/
theorem termW_sees {x : Lab B ()} {t : FrameWorld (root B)} (h : (termW B x).Sees t) : t = termW B x := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨V, h⟩ := t
  cases V with
  | root => exact (show PEmpty from m).elim
  | of y =>
    obtain ⟨u, v⟩ := y
    obtain rfl : u = () := rfl
    obtain rfl : v = 0 := Subsingleton.elim _ _
    obtain ⟨x', j⟩ := h
    cases m with
    | mk j' =>
    have e : x' = x := by
      have := congrArg Prod.fst hm
      exact this.symm
    subst e
    obtain rfl : j = 𝟙 (0 : Fin 1) := Subsingleton.elim _ _
    rfl

/-- The root world sees every world. -/
theorem rootW_sees (t : FrameWorld (root B)) : (rootW B).Sees t := ⟨t.2, Category.id_comp _⟩

theorem termW_ne_rootW (x : Lab B ()) : termW B x ≠ rootW B := fun e => by
  cases congrArg Sigma.fst e

/-- No world other than the root sees the root. -/
theorem sees_rootW {s : FrameWorld (root B)} (h : s.Sees (rootW B)) : s = rootW B := by
  rcases world_cases B s with rfl | ⟨x, rfl⟩
  · rfl
  · exact absurd (termW_sees B h) (termW_ne_rootW B x).symm

/-- At the terminal object there is one world. -/
theorem term_world_eq (s t : FrameWorld (term B)) : s = t := by
  obtain ⟨V, h⟩ := s
  obtain ⟨V', h'⟩ := t
  cases V with
  | root => exact (show PEmpty from h).elim
  | of y =>
    cases V' with
    | root => exact (show PEmpty from h').elim
    | of y' =>
      obtain ⟨u, v⟩ := y
      obtain ⟨u', v'⟩ := y'
      obtain rfl : u = () := rfl
      obtain rfl : u' = () := rfl
      obtain rfl : v = 0 := Subsingleton.elim _ _
      obtain rfl : v' = 0 := Subsingleton.elim _ _
      cases h with
      | mk j =>
      cases h' with
      | mk j' =>
      obtain rfl : j = j' := Subsingleton.elim _ _
      rfl

theorem maximalPartialOrderAt_root : MaximalPartialOrderAt (root B) := by
  refine ⟨fun s t hst hts => ?_, fun S ⟨s₀, hs₀⟩ => ?_⟩
  · rcases world_cases B s with rfl | ⟨x, rfl⟩
    · exact (sees_rootW B hts).symm
    · exact (termW_sees B hst).symm
  · by_cases ht : ∃ x, termW B x ∈ S
    · obtain ⟨x, hx⟩ := ht
      exact ⟨termW B x, hx, fun t _ h => termW_sees B h⟩
    · refine ⟨s₀, hs₀, fun t htS _ => ?_⟩
      have h1 : ∀ u ∈ S, u = rootW B := fun u hu => by
        rcases world_cases B u with rfl | ⟨x, rfl⟩
        · rfl
        · exact absurd ⟨x, hu⟩ ht
      rw [h1 t htS, h1 s₀ hs₀]

theorem maximalPartialOrderAt_term : MaximalPartialOrderAt (term B) :=
  ⟨fun s t _ _ => term_world_eq B s t, fun S ⟨s₀, hs₀⟩ => ⟨s₀, hs₀, fun t _ _ => term_world_eq B t s₀⟩⟩

theorem deadEndAt_term : DeadEndAt (term B) :=
  ⟨⟨term B, 𝟙 _⟩, fun t _ => term_world_eq B _ _⟩

/-- Every object reachable from the root is the root or the terminal object. -/
theorem reachable_cases {V : CoalescedSum (arrows comps (Lab B))} (h : root B ⟶ V) :
    ∀ P : CoalescedSum (arrows comps (Lab B)) → Prop, P (root B) → P (term B) → P V := by
  intro P hr ht
  cases V with
  | root => exact hr
  | of y =>
    obtain ⟨u, v⟩ := y
    obtain rfl : u = () := rfl
    obtain rfl : v = 0 := Subsingleton.elim _ _
    exact ht

theorem maximalPartialOrder : (model B).MaximalPartialOrder := maximalPartialOrderAt_root B

theorem maximalPartialOrderEverywhere : (model B).MaximalPartialOrderEverywhere := fun h =>
  reachable_cases B h _ (maximalPartialOrderAt_root B) (maximalPartialOrderAt_term B)

/-! ### Propositions from clopen sets of terminals -/

/-- The proposition true at the root iff `r`, and at the terminal at `x` iff `x ∈ U`. -/
def propOf (r : Prop) (U : TopologicalSpace.Clopens (Lab B ())) : (model B).Dom (root B) (.rel .t) :=
  StoneFan.glue comps (Lab B) () {_a | r} (fun _ x => terminalPropEquiv.symm (x ∈ U))
    ((terminalClopens (Lab B ())).symm U).isLocallyConstant

theorem mem_propOf_root (r : Prop) (U : TopologicalSpace.Clopens (Lab B ())) :
    (model B).Mem (propOf B r U) (rootW B) ↔ r := Iff.rfl

theorem mem_propOf_term (r : Prop) (U : TopologicalSpace.Clopens (Lab B ())) (x : Lab B ()) :
    (model B).Mem (propOf B r U) (termW B x) ↔ x ∈ U := Iff.rfl

variable [Nontrivial B]

instance : Nontrivial (AsBoolRing B) := inferInstanceAs (Nontrivial B)

instance : Nonempty (Lab B ()) := inferInstanceAs (Nonempty (PrimeSpectrum (AsBoolRing B)))

theorem deadEndAt_root : DeadEndAt (root B) :=
  ⟨termW B (Classical.arbitrary _), fun t h => termW_sees B h⟩

theorem deadEndArrow : (model B).DeadEndArrow := deadEndAt_root B

theorem deadEndArrowsEverywhere : (model B).DeadEndArrowsEverywhere := fun h =>
  reachable_cases B h _ (deadEndAt_root B) (deadEndAt_term B)

/-! ### Persistent propositions -/

theorem persistent_propOf (U : TopologicalSpace.Clopens (Lab B ())) :
    (model B).PersistentProp (propOf B False U) := by
  intro s t hst hs
  rcases world_cases B s with rfl | ⟨x, rfl⟩
  · exact hs.elim
  · rw [termW_sees B hst]; exact hs

/-- A clopen set of terminals other than `∅` and `X`, from an element of `B` other than `⊥` and
`⊤`. -/
theorem exists_split_clopen (h : ∃ b : B, b ≠ ⊥ ∧ b ≠ ⊤) :
    ∃ U : TopologicalSpace.Clopens (Lab B ()), (∃ x, x ∈ U) ∧ ∃ y, y ∉ U := by
  obtain ⟨b, h0, h1⟩ := h
  refine ⟨Canonical.booleanClopens B b, ?_, ?_⟩
  · by_contra hn
    push Not at hn
    apply h0
    apply (Canonical.booleanClopens B).injective
    rw [map_bot]
    exact SetLike.ext fun x => ⟨fun hx => absurd hx (hn x), fun hx => (show False from hx).elim⟩
  · by_contra hn
    push Not at hn
    apply h1
    apply (Canonical.booleanClopens B).injective
    rw [map_top]
    exact SetLike.ext fun x => ⟨fun _ => trivial, fun _ => hn x⟩

theorem disjointPersistentAt_root (h : ∃ b : B, b ≠ ⊥ ∧ b ≠ ⊤) : (model B).DisjointPersistentAt (root B) := by
  obtain ⟨U, ⟨x, hx⟩, ⟨y, hy⟩⟩ := exists_split_clopen B h
  refine ⟨propOf B False U, propOf B False Uᶜ, persistent_propOf B U, persistent_propOf B Uᶜ,
    ⟨termW B x, hx⟩, ⟨termW B y, hy⟩, fun s h1 h2 => ?_⟩
  rcases world_cases B s with rfl | ⟨z, rfl⟩
  · exact h1
  · exact h2 h1

theorem crossingPersistentAt_root (h : ∃ b : B, b ≠ ⊥ ∧ b ≠ ⊤) : (model B).CrossingPersistentAt (root B) := by
  obtain ⟨U, ⟨x, hx⟩, ⟨y, hy⟩⟩ := exists_split_clopen B h
  exact ⟨propOf B False U, propOf B False Uᶜ, persistent_propOf B U, persistent_propOf B Uᶜ,
    ⟨termW B x, hx, fun h' => h' hx⟩, ⟨termW B y, hy, hy⟩⟩

theorem disjointPersistentPropositions (h : ∃ b : B, b ≠ ⊥ ∧ b ≠ ⊤) :
    (model B).DisjointPersistentPropositions := disjointPersistentAt_root B h

theorem disjointPersistentPropositionsSomewhere (h : ∃ b : B, b ≠ ⊥ ∧ b ≠ ⊤) :
    (model B).DisjointPersistentPropositionsSomewhere := ⟨root B, 𝟙 _, disjointPersistentAt_root B h⟩

theorem crossingPersistentPropositions (h : ∃ b : B, b ≠ ⊥ ∧ b ≠ ⊤) :
    (model B).CrossingPersistentPropositions := crossingPersistentAt_root B h

theorem crossingPersistentPropositionsSomewhere (h : ∃ b : B, b ≠ ⊥ ∧ b ≠ ⊤) :
    (model B).CrossingPersistentPropositionsSomewhere := ⟨root B, 𝟙 _, crossingPersistentAt_root B h⟩

/-! ### Individuals and propositions -/

theorem oneIndividual : (model B).OneIndividual := by
  intro W
  cases W with
  | root => exact inferInstanceAs (Subsingleton (∀ _ : Unit, Unit))
  | of y => exact inferInstanceAs (Subsingleton Unit)

theorem infinitelyManyPropositions [Infinite B] : (model B).InfinitelyManyPropositions := by
  refine Infinite.of_injective (fun b : B => propOf B False (Canonical.booleanClopens B b)) fun b b' e => ?_
  apply (Canonical.booleanClopens B).injective
  refine SetLike.ext fun x => ?_
  rw [← mem_propOf_term B False _ x, ← mem_propOf_term B False _ x]
  simp only at e
  rw [e]

theorem extFull : (model B).ExtFull := by
  intro ρ W E
  cases W with
  | root => exact current_ext_full comps (Lab B) () (fun _ => Premodel.full_isModel _) ρ E
  | of y =>
    obtain ⟨u, v⟩ := y
    obtain rfl : u = () := rfl
    obtain rfl : v = 0 := Subsingleton.elim _ _
    have hF : (terminal Signature.pure).Full := fun ρ W => fullIncl_surjective terminalIndividuals ρ W
    obtain ⟨z, hz⟩ := Premodel.Full.extFull _ hF ρ 0 {a' | (StoneFan.action comps (Lab B) ()).argsIn (k := ()) ρ a' ∈ E}
    refine ⟨z, ?_⟩
    ext a
    have key := Set.ext_iff.1 hz ((StoneFan.action comps (Lab B) ()).argsOut (k := ()) ρ a)
    refine key.trans ?_
    show (StoneFan.action comps (Lab B) ()).argsIn (k := ()) ρ
      ((StoneFan.action comps (Lab B) ()).argsOut (k := ()) ρ a) ∈ E ↔ a ∈ E
    rw [RootAction.argsIn_argsOut]

end

/-! ### The two algebras -/

/-- Cantor space. -/
abbrev Cantor : Type := ℕ → Bool

/-- The regular open algebra of Cantor space (`Heyting.Regular` of its frame of opens), the
algebra of `stone-terminal-root`. -/
abbrev RO : Type := Heyting.Regular (TopologicalSpace.Opens Cantor)

/-- The algebra `𝒫(ℕ) × RO(2^ω)` of `stonean-finite-terminals`. -/
abbrev PRO : Type := Set ℕ × RO

/-- The cylinder of the sequences with `n`-th bit `true`. -/
def cyl (n : ℕ) : TopologicalSpace.Opens Cantor :=
  ⟨{f | f n = true}, (continuous_apply (A := fun _ : ℕ => Bool) n).isOpen_preimage ({true} : Set Bool) (isOpen_discrete _)⟩

/-- Its complement, open too. -/
def cylc (n : ℕ) : TopologicalSpace.Opens Cantor :=
  ⟨{f | f n = false}, (continuous_apply (A := fun _ : ℕ => Bool) n).isOpen_preimage ({false} : Set Bool) (isOpen_discrete _)⟩

theorem cyl_compl_compl (n : ℕ) : (cyl n)ᶜᶜ = cyl n := by
  refine le_antisymm ?_ le_compl_compl
  have hc : cylc n ≤ (cyl n)ᶜ := le_compl_iff_disjoint_right.2 (disjoint_iff.2 (by
    ext f
    simp only [TopologicalSpace.Opens.coe_inf, TopologicalSpace.Opens.coe_bot, Set.mem_inter_iff,
      Set.mem_empty_iff_false, iff_false, not_and]
    intro h1 h2
    change f n = false at h1
    change f n = true at h2
    rw [h1] at h2
    exact Bool.false_ne_true h2))
  refine (compl_le_compl hc).trans fun f hf => ?_
  by_contra h
  have h' : f ∈ cylc n := by
    change f n = false
    change ¬ f n = true at h
    simpa using h
  have : f ∈ (cylc n)ᶜ ⊓ cylc n := ⟨hf, h'⟩
  rw [compl_inf_self] at this
  exact this

/-- The cylinders, as regular opens. -/
def reg (n : ℕ) : RO := Heyting.Regular.toRegular (cyl n)

theorem coe_reg (n : ℕ) : (reg n : TopologicalSpace.Opens Cantor) = cyl n := by
  rw [reg, Heyting.Regular.coe_toRegular, cyl_compl_compl]

theorem reg_injective : Function.Injective reg := by
  intro n m e
  have e' : cyl n = cyl m := by rw [← coe_reg, ← coe_reg, e]
  have h : (fun k => decide (k = n) : Cantor) ∈ cyl n := show decide (n = n) = true by simp
  rw [e'] at h
  have h' : decide (m = n) = true := h
  exact (of_decide_eq_true h').symm

theorem reg_ne_bot : reg 0 ≠ ⊥ := fun e => by
  have h : (fun _ => true : Cantor) ∈ (reg 0 : TopologicalSpace.Opens Cantor) := by rw [coe_reg]; rfl
  rw [e, Heyting.Regular.coe_bot] at h
  exact h

theorem reg_ne_top : reg 0 ≠ ⊤ := fun e => by
  have h : (fun _ => false : Cantor) ∈ (⊤ : TopologicalSpace.Opens Cantor) := trivial
  rw [← Heyting.Regular.coe_top, ← e, coe_reg] at h
  exact Bool.false_ne_true h

instance : Nontrivial RO := ⟨⟨reg 0, ⊥, reg_ne_bot⟩⟩

instance : Infinite RO := Infinite.of_injective reg reg_injective

theorem ro_split : ∃ b : RO, b ≠ ⊥ ∧ b ≠ ⊤ := ⟨reg 0, reg_ne_bot, reg_ne_top⟩

instance : Infinite (Set ℕ) := Infinite.of_injective (fun n : ℕ => ({n} : Set ℕ)) Set.singleton_injective

instance : Infinite PRO := inferInstanceAs (Infinite (Set ℕ × RO))

theorem pro_split : ∃ b : PRO, b ≠ ⊥ ∧ b ≠ ⊤ :=
  ⟨(Set.univ, ⊥), fun e => Set.univ_nonempty.ne_empty (congrArg Prod.fst e),
    fun e => (bot_ne_top : (⊥ : RO) ≠ ⊤) (congrArg Prod.snd e)⟩

end Classicism.Meta.Coalesced.StoneFan.R4Root
