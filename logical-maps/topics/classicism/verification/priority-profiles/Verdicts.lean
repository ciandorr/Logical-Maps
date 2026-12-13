import Arithmetic
import Modal

/-! The two verdicts in the same direct model. The argument carrier A is arbitrary,
    including the unit (empty tuple) and products of any finite list of types. -/
namespace Priority
open Letter Word State
noncomputable section

def FiniteWeakInextensibility (A : Space) : Prop :=
  ∀ F : (rel A).Dom, WeaklyInextensible A F → FiniteRel A F

def Finitude (A : Space) : Prop :=
  FiniteRel A (uniform (A := A) (fun _ => True))

theorem finite_weak_inextensibility (A : Space) : FiniteWeakInextensibility A := by
  intro F wi
  apply (finiteRel_iff A F).2
  intro hinf
  obtain ⟨p, rfl⟩ := Profile.cls (A.Dom → Prop) |>.onto F
  obtain ⟨c, hc⟩ := (Profile.laws _).bound p
  have fresh : ∃ j, ∀ n, p.read (snoc root (H j n)) = p.read root := by
    refine ⟨c+1, fun n => ?_⟩
    exact congrArg (fun r => r.read root) (hc (H (c+1) n) (Nat.lt_succ_self c))
  obtain ⟨m, out, law, yes, no⟩ := defeat A.law A.cl p.read hinf fresh
  let X := Profile.gen law out base
  apply no
  apply (incl_iff A p X).mp
  apply wi
  intro a _
  obtain ⟨x, rfl⟩ := A.cl.onto a
  exact (accepts_iff A X x).mpr (yes x)

-- A true proposition with an all-false row of entrances at precisely the chosen cutoff.
def mark (j : Nat) : Profile (Unit → Prop) :=
  Profile.gen (stackLaws j) (output j (fun _ => ())) base

theorem mark_true (j : Nat) : (mark j).read root () := by trivial

theorem mark_false (j n : Nat) : ¬ (mark j).read (snoc root (H j n)) () := by
  simp [mark, Profile.gen, run, move, Letter.idx, cap, output]

theorem mark_separates {i j : Nat} (h : i < j) :
    Profile.proj (mark i) ≠ Profile.proj (mark j) := by
  intro e
  obtain ⟨T,t,same⟩ := Profile.proj_eq.mp e
  obtain ⟨N,big⟩ := t.enters _ t.start j
  apply mark_false j N
  rw [← same _ (big _ (Nat.le_refl N))]
  simp [mark, Profile.gen, run, move, Letter.idx, cap, output, Nat.not_le.mpr h]

theorem many_props : InfiniteExt (fun _ : PropSpace.Dom => True) := by
  refine infiniteExt_of_injective (fun j => Profile.proj (mark j)) ?_
  intro i j e
  rcases Nat.lt_trichotomy i j with h|h|h
  · exact False.elim (mark_separates h e)
  · exact h
  · exact False.elim (mark_separates h e.symm)

theorem not_finitude_t : ¬ Finitude PropSpace :=
  fun h => (finiteRel_iff _ _).mp h many_props

def Actuality : Prop :=
  ∃ p : PropSpace.Dom, extn (A := Space.one) p () ∧
    ∀ q : PropSpace.Dom, extn (A := Space.one) q () → incl Space.one p q

theorem not_actuality : ¬ Actuality := by
  rintro ⟨p,hp,h⟩
  obtain ⟨x,rfl⟩ := (Profile.cls (Unit → Prop)).onto p
  obtain ⟨c,hc⟩ := (Profile.laws _).bound x
  let j := c + 1
  obtain ⟨T,t,s⟩ := (incl_iff Space.one x (mark j)).mp
    (h (Profile.proj (mark j)) (mark_true j))
  obtain ⟨N,big⟩ := t.enters _ t.start j
  apply mark_false j N
  apply s _ (big _ (Nat.le_refl N)) ()
  have eq : x.read (snoc root (H j N)) = x.read root :=
    congrArg (fun p => p.read root) (hc (H j N) (Nat.lt_succ_self c))
  rw [eq]
  exact hp

theorem separation :
    (∀ A : Space, FiniteWeakInextensibility A) ∧ ¬ Finitude PropSpace ∧ ¬ Actuality :=
  ⟨finite_weak_inextensibility, not_finitude_t, not_actuality⟩
#print axioms Priority.separation
end
end Priority
