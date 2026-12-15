import Classicism.Models.R4ExtSupportFacts
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Data.ZMod.Defs

/-!
# Free words with countably supported flips of individual pairs

The frame `free-words` of the group `externally-supported-action-models` (OpenAI Codex (GPT-6),
prompted by Daniel Kodsi, 26 November 2026; write-up `free-words-supported-pair-flips`), as a
Lean family over the word alphabet `α` (12 December 2026, Claude Opus 5.5 (Anthropic), prompted by
Cian Dorr, agent R4):

- one object, its arrows the free monoid on `α` (in `SingleObj`, `h ≫ v = v * h`: the composite
  that first follows `h` is the word `vh`), acting trivially on the individuals;
- the individuals `A = ω₁ × {0, 1}` (`Pair × ZMod 2`, with `Pair` a type of cardinality `ℵ₁`),
  the pairs `{(i, 0), (i, 1)}`;
- the group of all independent pair flips, `(ZMod 2)^ω₁`, fixing every word;
- the domains: the supported models' (`Models/R4ExtSupport.lean`) for the filter of subgroups
  containing the pointwise stabilizer of countably many pairs (countable atom support).

The relational constants of the record's signature are not interpreted here: this is the model of
the pure language. The frame's conditions on the alphabet are `CountableAlphabet` and
`UncountableAlphabet`; the topic's frame conditions (`split-proposition`,
`disjoint-persistent-propositions`, `crossing-persistent-propositions` and their `-somewhere`
forms) hold for any alphabet with two letters.
-/

namespace Classicism.Meta.Intensional.R4Ext.FreeWords

open CategoryTheory Cardinal

/-- The pairs: a type of cardinality `ℵ₁`. -/
abbrev Pair : Type := (ℵ₁ : Cardinal.{0}).out

/-- The individuals: two in each pair. -/
abbrev Indiv : Type := Pair × ZMod 2

/-- The group of independent pair flips. -/
abbrev Flips : Type := Multiplicative (Pair → ZMod 2)

theorem pair_uncountable : ¬ Countable Pair := by
  rw [← Cardinal.mk_le_aleph0_iff, Cardinal.mk_out]
  exact not_le.2 Cardinal.aleph0_lt_aleph_one

instance : Nonempty Pair := by
  by_contra h
  rw [not_nonempty_iff] at h
  exact pair_uncountable inferInstance

variable (α : Type)

/-- The one object, its arrows the words. -/
abbrev Obj : Type := SingleObj (FreeMonoid α)

/-- The object. -/
abbrev star : Obj α := SingleObj.star _

instance : Subsingleton (Obj α) := inferInstanceAs (Subsingleton Unit)

/-- The flips fixing a set of pairs pointwise. -/
def fixS (S : Set Pair) : Subgroup Flips where
  carrier := {γ | ∀ i ∈ S, Multiplicative.toAdd γ i = 0}
  mul_mem' {a b} ha hb i hi := by
    simp only [toAdd_mul, Pi.add_apply, ha i hi, hb i hi, add_zero]
  one_mem' i _ := by simp
  inv_mem' {a} ha i hi := by simp [ha i hi]

/-- Countable support: the subgroups containing the flips that fix countably many pairs. -/
def countableSupport : SubgroupFilter Flips where
  mem := {H | ∃ S : Set Pair, S.Countable ∧ fixS S ≤ H}
  top_mem := ⟨∅, Set.countable_empty, le_top⟩
  inf_mem := by
    rintro H K ⟨S, hS, hSH⟩ ⟨T, hT, hTK⟩
    refine ⟨S ∪ T, hS.union hT, le_inf (le_trans ?_ hSH) (le_trans ?_ hTK)⟩
    · exact fun γ hγ i hi => hγ i (Or.inl hi)
    · exact fun γ hγ i hi => hγ i (Or.inr hi)
  mono := by
    rintro H K ⟨S, hS, hSH⟩ hHK
    exact ⟨S, hS, hSH.trans hHK⟩
  conj := by
    rintro H g ⟨S, hS, hSH⟩
    refine ⟨S, hS, fun γ hγ => Subgroup.mem_map.2 ⟨γ, hSH hγ, ?_⟩⟩
    show g * γ * g⁻¹ = γ
    rw [mul_comm g γ, mul_inv_cancel_right]

/-- The individuals, acted on trivially by the words and by the flips. -/
abbrev indivs : GFun (Obj α) Flips where
  F := { obj := fun _ => Indiv, map := fun _ => TypeCat.ofHom id }
  act _ γ x := (x.1, x.2 + Multiplicative.toAdd γ x.1)
  one _ x := by simp
  mul _ g k x := by
    simp only [toAdd_mul, Pi.add_apply, Prod.mk.injEq, true_and]
    rw [add_assoc, add_comm (Multiplicative.toAdd g _)]
  map _ _ _ := rfl

theorem indivs_supported (W : Obj α) (x : (indivs α).F.obj W) :
    ∃ H ∈ countableSupport.mem, ∀ g ∈ H, (indivs α).act W g x = x :=
  ⟨fixS {x.1}, ⟨{x.1}, Set.countable_singleton _, le_rfl⟩, fun g hg => by
    show (x.1, x.2 + Multiplicative.toAdd g x.1) = x
    rw [hg x.1 rfl, add_zero]⟩

/-- **The free-words model**, of the pure language. -/
noncomputable abbrev model : Premodel Signature.pure (Obj α) :=
  extModel countableSupport (indivs α) (star α) (fun _ => ⟨(Classical.arbitrary Pair, 0)⟩)

theorem model_isModel : (model α).IsModel :=
  extModel_isModel countableSupport (indivs α) (star α) _ (indivs_supported α)

/-! ### Conditions of the frame -/

/-- `countable-alphabet`: the word alphabet is countably infinite. -/
def CountableAlphabet : Prop := Countable α ∧ Infinite α

/-- `uncountable-alphabet`: the word alphabet is uncountable. -/
def UncountableAlphabet : Prop := ¬ Countable α

/-! ### Every arrow is an epimorphism, the identity on individuals -/

theorem arrows_epi {W V : Obj α} (k : W ⟶ V) : Epi k ∧ Function.Surjective ((indivs α).F.map k) := by
  refine ⟨⟨fun {Z} j j' e => ?_⟩, fun x => ⟨x, rfl⟩⟩
  rw [SingleObj.comp_as_mul, SingleObj.comp_as_mul] at e
  exact mul_right_cancel (G := FreeMonoid α) e

/-! ### Propositions of words -/

variable {α}

/-- The words whose first letter applied (the last of the list) is `x`. -/
def EndsWith (x : α) (w : FreeMonoid α) : Prop := ∃ u : FreeMonoid α, w = u * FreeMonoid.of x

/-- The words whose last letter applied (the first of the list) is `x`. -/
def StartsWith (x : α) (w : FreeMonoid α) : Prop := ∃ u : FreeMonoid α, w = FreeMonoid.of x * u

theorem endsWith_mul {x : α} {w : FreeMonoid α} (h : EndsWith x w) (m : FreeMonoid α) : EndsWith x (m * w) := by
  obtain ⟨u, rfl⟩ := h
  exact ⟨m * u, (mul_assoc _ _ _).symm⟩

theorem endsWith_inj {x y : α} {w : FreeMonoid α} (hx : EndsWith x w) (hy : EndsWith y w) : x = y := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, e⟩ := hy
  have := congrArg (fun w : FreeMonoid α => (FreeMonoid.toList w).getLast?) e
  simpa using this

theorem startsWith_inj {x y : α} {w : FreeMonoid α} (hx : StartsWith x w) (hy : StartsWith y w) : x = y := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, e⟩ := hy
  have := congrArg (fun w : FreeMonoid α => (FreeMonoid.toList w).head?) e
  simpa using this

/-- A set of words, as a proposition at the object. -/
theorem exists_wordProp (P : FreeMonoid α → Prop) :
    ∃ x : (model α).Dom (star α) (.rel .t), ∀ s : FrameWorld (star α), (model α).Mem x s ↔ P s.2 := by
  obtain ⟨x, hx⟩ := exists_prop countableSupport (indivs α) (star α) (fun _ => ⟨(Classical.arbitrary Pair, 0)⟩)
    (W := star α) (fun _ => {w | P w})
  exact ⟨x, fun s => hx s.1 s.2⟩

theorem sees_iff (s t : FrameWorld (star α)) : s.Sees t ↔ ∃ m : FreeMonoid α, t.2 = m * s.2 := by
  obtain ⟨S, a⟩ := s
  obtain ⟨T, b⟩ := t
  obtain rfl : S = star α := Subsingleton.elim _ _
  obtain rfl : T = star α := Subsingleton.elim _ _
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨m, by rw [← hm, SingleObj.comp_as_mul]⟩
  · rintro ⟨m, hm⟩
    exact ⟨m, by rw [hm, SingleObj.comp_as_mul]⟩

/-- A word of `S`. -/
abbrev wd (w : FreeMonoid α) : FrameWorld (star α) := ⟨star α, (w : star α ⟶ star α)⟩

theorem persistent_endsWith (x : α) {p : (model α).Dom (star α) (.rel .t)}
    (hp : ∀ s : FrameWorld (star α), (model α).Mem p s ↔ EndsWith x s.2) : (model α).PersistentProp p := by
  intro s t hst hs
  obtain ⟨m, hm⟩ := (sees_iff s t).1 hst
  rw [hp] at hs ⊢
  rw [hm]
  exact endsWith_mul hs m

variable [Nontrivial α]

theorem disjointPersistentAt : (model α).DisjointPersistentAt (star α) := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne α
  obtain ⟨p, hp⟩ := exists_wordProp (α := α) (EndsWith x)
  obtain ⟨q, hq⟩ := exists_wordProp (α := α) (EndsWith y)
  refine ⟨p, q, persistent_endsWith x hp, persistent_endsWith y hq, ⟨wd (FreeMonoid.of x), ?_⟩,
    ⟨wd (FreeMonoid.of y), ?_⟩, fun s h1 h2 => hxy (endsWith_inj ((hp s).1 h1) ((hq s).1 h2))⟩
  · rw [hp]; exact ⟨1, (one_mul _).symm⟩
  · rw [hq]; exact ⟨1, (one_mul _).symm⟩

theorem crossingPersistentAt : (model α).CrossingPersistentAt (star α) := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne α
  obtain ⟨p, hp⟩ := exists_wordProp (α := α) (EndsWith x)
  obtain ⟨q, hq⟩ := exists_wordProp (α := α) (EndsWith y)
  refine ⟨p, q, persistent_endsWith x hp, persistent_endsWith y hq, ⟨wd (FreeMonoid.of x), ?_, ?_⟩,
    ⟨wd (FreeMonoid.of y), ?_, ?_⟩⟩
  · rw [hp]; exact ⟨1, (one_mul _).symm⟩
  · rw [hq]; exact fun h => hxy (endsWith_inj ⟨1, (one_mul _).symm⟩ h)
  · rw [hq]; exact ⟨1, (one_mul _).symm⟩
  · rw [hp]; exact fun h => hxy (endsWith_inj h ⟨1, (one_mul _).symm⟩)

theorem splitPropositionAt : (model α).SplitPropositionAt (star α) := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne α
  obtain ⟨p, hp⟩ := exists_wordProp (α := α) (StartsWith x)
  refine ⟨p, fun s => ⟨⟨wd (FreeMonoid.of x * s.2), ?_, ?_⟩, ⟨wd (FreeMonoid.of y * s.2), ?_, ?_⟩⟩⟩
  · exact (sees_iff _ _).2 ⟨_, rfl⟩
  · rw [hp]; exact ⟨_, rfl⟩
  · exact (sees_iff _ _).2 ⟨_, rfl⟩
  · rw [hp]; exact fun h => hxy (startsWith_inj h ⟨_, rfl⟩)

theorem disjointPersistentPropositions : (model α).DisjointPersistentPropositions := disjointPersistentAt
theorem crossingPersistentPropositions : (model α).CrossingPersistentPropositions := crossingPersistentAt
theorem splitProposition : (model α).SplitProposition := splitPropositionAt
theorem disjointPersistentPropositionsSomewhere : (model α).DisjointPersistentPropositionsSomewhere :=
  ⟨star α, 𝟙 _, disjointPersistentAt⟩
theorem crossingPersistentPropositionsSomewhere : (model α).CrossingPersistentPropositionsSomewhere :=
  ⟨star α, 𝟙 _, crossingPersistentAt⟩
theorem splitPropositionSomewhere : (model α).SplitPropositionSomewhere :=
  ⟨star α, 𝟙 _, splitPropositionAt⟩

/-! ### The members' alphabets -/

theorem nat_countableAlphabet : CountableAlphabet ℕ := ⟨inferInstance, inferInstance⟩

theorem pair_uncountableAlphabet : UncountableAlphabet Pair := pair_uncountable

instance : Nontrivial Pair := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  exact pair_uncountable (Finite.to_countable)

end Classicism.Meta.Intensional.R4Ext.FreeWords
