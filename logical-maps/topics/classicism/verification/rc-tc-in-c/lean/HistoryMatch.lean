import Marker

namespace Classicism.HistoryMatch
open PersistentChain Simultaneous Heights OrdinaryStage Marker AtomicJoin
set_option linter.unusedSectionVars false
variable {σ : Type} [Ty σ] (g : Prop) (R : σ → σ → Prop) (K : Action σ)

theorem cmp {a b : Stage σ} (p : stage g a) (q : stage g b) :
    a = b ∨ lt a b ∨ lt b a := by
  rcases linearT _ _ (steps g) p q with h|h
  · em_cases v : le b a
    · exact Or.inl (anti h v)
    · exact Or.inr (Or.inl ⟨h,v⟩)
  · em_cases v : le a b
    · exact Or.inl (anti v h)
    · exact Or.inr (Or.inr ⟨h,v⟩)

theorem progress (d a : Stage σ) (w : works R K) (u : g) (p : good g d)
    (b : sub (advance g d) a) : ¬le (part R K a) (part R K d) := by
  obtain ⟨x,h,j,n⟩ := outside R K w _ (p.1 R K)
  intro r
  have k : part R K (advance g d) x :=
    (restrictStep R K g d x).mpr (Or.inr ⟨u,h,j,n⟩)
  exact n ⟨x,box_elim r _ (b _ k),fun _ => Iff.rfl⟩

theorem moves (w : later g (works R K)) {d a : Stage σ}
    (p : stage g d) (t : stage g a) (i : lt d a) :
    later g (lt (part R K d) (part R K a)) := by
  have l : le (part R K d) (part R K a) :=
    modal_K _ _ (nec% (show sub d a → sub (part R K d) (part R K a) from
      fun h _ v => h _ v)) i.1
  have r := mpG (mpG (mpG (mpG (carry (nec% (progress g R K d a))) w)
    (trueThere g)) (carry (insideStage g p))) (carry (belowStep g p t i))
  exact both (carry (modal_four _ l)) r

def comparison (B C : σ → Prop) := B = C ∨ later g (lt B C) ∨ later g (lt C B)
theorem compare (w : later g (works R K)) {d a : Stage σ}
    (p : stage g d) (t : stage g a) :
    later g (comparison g (part R K d) (part R K a)) := by
  rcases cmp g p t with e|e|e
  · subst a
    exact carry (nec% (show comparison g (part R K d) (part R K d) from Or.inl rfl))
  · exact mpG (carry (nec% (show later g (lt (part R K d) (part R K a)) →
      comparison g (part R K d) (part R K a) from
      fun h => Or.inr (Or.inl h)))) (again (moves g R K w p t e))
  · exact mpG (carry (nec% (show later g (lt (part R K a) (part R K d)) →
      comparison g (part R K d) (part R K a) from
      fun h => Or.inr (Or.inr h)))) (again (moves g R K w t p e))

theorem different (B C : σ → Prop) (p : comparison g B C) (n : B ≠ C) :
    later g (B ≠ C) := by
  rcases p with h|h|h
  · exact False.elim (n h)
  · exact mpG (carry (nec% (show lt B C → B ≠ C from fun k e =>
      k.2 (e ▸ refl B)))) h
  · exact mpG (carry (nec% (show lt C B → B ≠ C from fun k e =>
      k.2 (e ▸ refl B)))) h

theorem exactAt (w : later g (works R K)) {a : Stage σ} (p : stage g a)
    (B : σ → Prop) (v : holds g R K a B) : earlier g R K a B := by
  em_cases e : earlier g R K a B
  · exact e
  · have j := history g R K a p w
    have k : upperAt g (earlier g R K a) (fun C => C ≠ B) := by
      rintro _ ⟨c,t,i,rfl⟩
      have b := j.2 (comparison g (part R K c)) (by
        rintro _ ⟨d,q,_,rfl⟩
        exact compare g R K w t q)
      apply different g _ _ (box_elim b _ v)
      intro m
      exact e ⟨c,t,i,m.symm⟩
    exact False.elim (box_elim (j.2 _ k) _ v rfl)

theorem allEarlier (w : later g (works R K)) (u : g) {a : Stage σ} (p : stage g a)
    (B : σ → Prop) : holds g R K a B ↔ earlier g R K a B :=
  ⟨exactAt g R K w p B,fun h => now u ((history g R K a p w).1 B h)⟩

theorem pointsBelow (w : later g (works R K)) {a : Stage σ} (p : stage g a) :
    le (holds g R K a) (fun B => lt B (part R K a)) := by
  apply (history g R K a p w).2
  rintro _ ⟨c,t,i,rfl⟩
  exact moves g R K w t p i

theorem initial (w : later g (works R K)) {d a : Stage σ}
    (t : stage g d) (p : stage g a) (i : lt d a) :
    le (holds g R K d) (holds g R K a) := by
  apply (history g R K d t w).2
  rintro _ ⟨c,q,j,rfl⟩
  exact (history g R K a p w).1 _
    ⟨c,q,⟨trans j.1 i.1,fun n => i.2 (trans n j.1)⟩,rfl⟩

theorem earlierPart (w : later g (works R K)) {d a : Stage σ}
    (t : stage g d) (p : stage g a) :
    le (holds g R K a) (fun B => lt B (part R K d) → holds g R K d B) := by
  apply (history g R K a p w).2
  rintro _ ⟨c,q,_,rfl⟩
  rcases cmp g q t with l|l|l
  · subst c
    exact carry (nec% (show lt (part R K d) (part R K d) → holds g R K d (part R K d)
       from fun u => False.elim (u.2 u.1)))
  · exact mpG (carry (nec% (show holds g R K d (part R K c) →
      lt (part R K c) (part R K d) → holds g R K d (part R K c) from fun v _ => v)))
       ((history g R K d t w).1 _ ⟨c,q,l,rfl⟩)
  · exact mpG (carry (nec% (show lt (part R K d) (part R K c) →
      lt (part R K c) (part R K d) → holds g R K d (part R K c) from
      fun v z => False.elim (z.2 v.1)))) (moves g R K w t q l)

theorem agreeCut (w : later g (works R K)) {d a : Stage σ}
    (t : stage g d) (p : stage g a) (i : lt d a) :
    holds g R K d = fun B => holds g R K a B ∧ lt B (part R K d) := by
  have f := initial g R K w t p i
  have l := pointsBelow g R K w t
  have h := earlierPart g R K w t p
  exact intensionality _ _ (modal_K _ _ (modal_K _ _ (modal_K _ _
    (nec% (show sub (holds g R K d) (holds g R K a) →
      sub (holds g R K d) (fun B => lt B (part R K d)) →
      sub (holds g R K a) (fun B => lt B (part R K d) → holds g R K d B) →
      ∀ B, holds g R K d B ↔ holds g R K a B ∧ lt B (part R K d) from
      fun r s j B => ⟨fun y => ⟨r B y,s B y⟩,fun z => j B z.1 z.2⟩)) f) l) h)

#classicism_check cmp progress moves compare different exactAt allEarlier pointsBelow initial earlierPart agreeCut
#classicism_types cmp progress moves compare different exactAt allEarlier pointsBelow initial earlierPart agreeCut
end Classicism.HistoryMatch
