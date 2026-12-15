import Classicism.Models.CoalescedFinite
import Classicism.Models.FrameConditions

/-!
# Frame conditions of `coalesced-all-finite-individual-domains`

The map's member `coalesced-all-finite-individual-domains` (`AllFinite.model`): the root followed by
one-world components `M_{n+1}`, at most one arrow between two objects, no arrow back to the root.
Its frame, out of any object, is therefore the root's identity (at the root) followed by the
component worlds, each of which sees only itself. So:

* `maximal-partial-order` (and `-everywhere`): two worlds each seeing the other have the same
  target, so are equal (at most one arrow); in a nonempty set of worlds, a component world, if
  there is one, is maximal, and otherwise the set holds only the root's identity;
* `dead-end-arrow` (and `-everywhere`): an arrow into a component world sees only itself.

cloud/r5-coalesced-symmetric (12 December 2026); Claude Opus 5.5 (Anthropic), prompted by Cian Dorr.
-/

namespace Classicism.Meta.Coalesced.AllFinite.R5Frames

open CategoryTheory Classicism.Meta.Intensional

/-- Two worlds with the same target are equal: there is at most one arrow. -/
theorem frameWorld_eq {W : Obj} {s t : FrameWorld W} (h : s.1 = t.1) : s = t := by
  obtain ⟨U, k⟩ := s
  obtain ⟨U', k'⟩ := t
  cases h
  rw [Subsingleton.elim k k']

theorem sees_of_hom {W : Obj} {s t : FrameWorld W} (m : s.1 ⟶ t.1) : s.Sees t :=
  ⟨m, Subsingleton.elim _ _⟩

/-- Arrows each way between two objects only when they are equal. -/
theorem obj_eq : ∀ {U U' : Obj}, (U ⟶ U') → (U' ⟶ U) → U = U'
  | .root, .root, _, _ => rfl
  | .root, .of _, _, e => nomatch e
  | .of _, .root, e, _ => nomatch e
  | .of ⟨n, V⟩, .of ⟨n', V'⟩, f, _ => by
    cases f with
    | mk f => cases V; cases V'; rfl

/-- A component object sees only itself. -/
theorem eq_of_of : ∀ {U U' : Obj}, (U ⟶ U') → U ≠ CoalescedSum.root → U = U'
  | .root, _, _, h => absurd rfl h
  | .of _, .root, e, _ => nomatch e
  | .of ⟨n, V⟩, .of ⟨n', V'⟩, f, _ => by
    cases f with
    | mk f => cases V; cases V'; rfl

theorem maximalPartialOrderAt (W : Obj) : MaximalPartialOrderAt W := by
  classical
  refine ⟨fun s t ⟨m, _⟩ ⟨m', _⟩ => frameWorld_eq (obj_eq m m'), fun S hS => ?_⟩
  by_cases h : ∃ s ∈ S, s.1 ≠ CoalescedSum.root
  · obtain ⟨s, hs, hr⟩ := h
    exact ⟨s, hs, fun t _ ⟨m, _⟩ => (frameWorld_eq (eq_of_of m hr)).symm⟩
  · simp only [not_exists, not_and, not_not] at h
    obtain ⟨s, hs⟩ := hS
    exact ⟨s, hs, fun t ht _ => frameWorld_eq ((h t ht).trans (h s hs).symm)⟩

/-- An arrow from each object into a component object. -/
noncomputable def toComp : ∀ W : Obj, Σ U : Obj, PLift (U ≠ CoalescedSum.root) × (W ⟶ U)
  | .root => ⟨.of ⟨0, SingleObj.star Unit⟩, ⟨fun e => nomatch e⟩, CoalescedSum.arr S (dist comp 0)⟩
  | .of x => ⟨.of x, ⟨fun e => nomatch e⟩, 𝟙 _⟩

theorem deadEndAt (W : Obj) : DeadEndAt W := by
  obtain ⟨U, ⟨hU⟩, k⟩ := toComp W
  exact ⟨⟨U, k⟩, fun t ⟨m, _⟩ => (frameWorld_eq (eq_of_of m hU)).symm⟩

theorem maximalPartialOrder : model.MaximalPartialOrder := maximalPartialOrderAt _

theorem maximalPartialOrderEverywhere : model.MaximalPartialOrderEverywhere :=
  fun _ => maximalPartialOrderAt _

theorem deadEndArrow : model.DeadEndArrow := deadEndAt _

theorem deadEndArrowsEverywhere : model.DeadEndArrowsEverywhere := fun _ => deadEndAt _

end Classicism.Meta.Coalesced.AllFinite.R5Frames
