import RegularNames
namespace Classicism.AmbientGap
open PersistentChain
set_option linter.unusedSectionVars false
variable {σ : Type} [Ty σ]
variable (R : σ → σ → Prop) (g : Prop)
def tested (S A : σ → Prop) : σ → Prop :=
  fun y => S y ∧ ∀ x, A x → Q R x y → x = y
def ambient (Z : (σ → Prop) → Prop) (S : σ → Prop) :=
  (∀ a, Z a → le a S) ∧ (∀ U, (∀ a, Z a → le a U) → le S U)
def acceptable (Z : (σ → Prop) → Prop) :=
  (∀ a, Z a → cand R g a) ∧ ∀ a b, Z a → Z b → le a b ∨ le b a
theorem compatible (a b S : σ → Prop)
    (c : PT R a) (d : PT R b) (t : sub b S) (i : sub a b ∨ sub b a) :
    sub b (tested R S a) := by
  intro y p
  refine ⟨t y p,?_⟩
  intro x l q
  exact i.elim (fun h => d x y (h x l) p q) (fun h => c x y l (h y p) q)
theorem candPart (a : σ → Prop) (c : cand R g a) : □ (PT R a) :=
  modal_K _ _ (nec% (show PT R a ∧ (∀ x, a x → g) → PT R a from And.left)) c
theorem fits (a b S : σ → Prop) (c : cand R g a) (d : cand R g b)
    (t : le b S) (i : le a b ∨ le b a) : le b (tested R S a) := by
  have u : □ (sub a b ∨ sub b a) := i.elim
    (fun l => modal_K _ _ (nec% (show sub a b → sub a b ∨ sub b a from Or.inl)) l)
    (fun l => modal_K _ _ (nec% (show sub b a → sub a b ∨ sub b a from Or.inr)) l)
  exact modal_K _ _ (modal_K _ _ (modal_K _ _ (modal_K _ _
    (nec% (compatible R a b S)) (candPart R g a c)) (candPart R g b d)) t) u

theorem turn (S a : σ → Prop) (h : sub S (tested R S a)) (t : sub a S) :
    sub a (tested R S S) :=
  fun x b => ⟨t x b,fun y p q => ((h y p).2 x b (fun z => (q z).symm)).symm⟩
theorem asPartial (S : σ → Prop) (h : sub S (tested R S S)) : PT R S :=
  fun x y t u => (h y u).2 x t

variable (Z : (σ → Prop) → Prop) (S : σ → Prop)
theorem whole (c : acceptable R g Z) (s : ambient Z S) : □ (PT R S) := by
  apply modal_K _ _ (nec% (asPartial R S))
  apply s.2
  intro a h
  have t : le S (tested R S a) :=
    s.2 _ (fun b k => fits R g a b S (c.1 a h) (c.1 b k) (s.1 b k) (c.2 a b h k))
  exact modal_K _ _ (modal_K _ _ (nec% (turn R S a)) t) (s.1 a h)
theorem validAmbient (c : acceptable R g Z) (s : ambient Z S) : cand R g S := by
  have p := whole R g Z S c s
  have l : le S (fun _ => g) := s.2 _ (fun a h => modal_K _ _
    (nec% (show PT R a ∧ (∀ x, a x → g) → sub a (fun _ => g) from And.right)) (c.1 a h))
  exact modal_K _ _ (modal_K _ _ (nec% (show PT R S → sub S (fun _ => g) →
    PT R S ∧ ∀ x, S x → g from And.intro)) p) l

theorem fromCandidate (l : Lub (cand R g) Z S) : ambient Z S := by
  refine ⟨l.2.1,?_⟩
  intro V v
  let B := fun x => S x ∧ V x
  have d : cand R g B := modal_K _ _
    (nec% (show PT R S ∧ (∀ x, S x → g) → PT R B ∧ ∀ x, B x → g from
      fun c => ⟨fun x y i j => c.1 x y i.1 j.1, fun x b => c.2 x b.1⟩)) l.1
  have t : le S B := l.2.2 B d (fun a h => modal_K _ _
    (modal_K _ _ (nec% (show sub a S → sub a V → sub a B from
      fun i j x p => ⟨i x p,j x p⟩)) (l.2.1 a h)) (v a h))
  exact trans t (nec% (show sub B V from fun _ k => k.2))
theorem equivalence (c : acceptable R g Z) : ambient Z S ↔ Lub (cand R g) Z S :=
  ⟨fun s => ⟨validAmbient R g Z S c s,s.1,fun U _ => s.2 U⟩,fromCandidate R g Z S⟩

variable (K : (σ → Prop) → σ → Prop)
def allStages := T (cand R g) (nextStep R g K)
theorem family : acceptable R g (allStages R g K) :=
  ⟨fun _ h => inside _ _ (moves R g K) h,
   fun _ _ h k => linearT _ _ (moves R g K) h k⟩
theorem noJoin (s : Heights.strictStep g R K) :
    ¬ambient (allStages R g K) S := by
  intro l
  have t := (equivalence R g _ S (family R g K)).mp l
  have u := limitT (cand R g) (nextStep R g K) _ _ (fun _ h => h) t
  exact s S t.1 (l.1 _ (stepT _ _ _ u))

#classicism_check compatible candPart fits turn asPartial whole validAmbient fromCandidate equivalence family noJoin
#classicism_types compatible candPart fits turn asPartial whole validAmbient fromCandidate equivalence family noJoin
end Classicism.AmbientGap
