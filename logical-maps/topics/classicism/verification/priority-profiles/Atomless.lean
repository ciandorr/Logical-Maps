import Modal

/-! Atomlessness also covers nonzero classes with empty current extension.
    Two compulsory returns above a cutoff of F retain entire copies of F.
    The mask keeps the first copy and discards the second. -/
namespace Priority
open Word Letter State

-- Remember whether the letter sending the stack to the sink had index j.
private def marked (j : Nat) : Step (State × Prop) := fun z l =>
  (move j z.1 l, if z.1 ≠ dead ∧ move j z.1 l = dead then l.idx = j else z.2)

private theorem marked_fixed (j : Nat) (z : State × Prop) (l : Letter)
    (h : move j z.1 l = z.1) : marked j z l = z := by
  simp [marked, h]

private theorem marked_laws (j : Nat) : Laws (marked j) := by
  constructor
  · intro z
    obtain ⟨c, hc⟩ := (stackLaws j).bound z.1
    exact ⟨c, fun l hi => marked_fixed j z l (hc l hi)⟩
  · rintro ⟨s, b⟩ i n
    by_cases h : s = dead
    · subst s
      simp [marked, move]
    · have live : move j s (H i n) ≠ dead := by
        simp only [move, h, if_false]
        split <;> simp [h]
      simp [marked, (stackLaws j).undo, live, h]
  · intro z i n l hi
    exact marked_fixed j _ l ((stackLaws j).lower z.1 i n l hi)

private def mask (A : Space) (j : Nat) : Profile (A.Dom → Prop) :=
  Profile.gen (marked_laws j) (fun z _ => z.2) (base, False)

private theorem mask_return (A : Space) (j i : Nat) (hi : i ≤ j) (w : Word) :
    (mask A j).read (cat (snoc root (R i)) w) = (fun _ => i = j) := by
  have first : run (marked j) (base, False) (snoc root (R i)) = (dead, i = j) := by
    simp [run, marked, move, Letter.idx, cap, pop, hi]
  have sink : run (marked j) (dead, i = j) w = (dead, i = j) := by
    induction w with
    | root => rfl
    | snoc w l ih => rw [run, ih]; simp [marked, move]
  unfold mask Profile.gen
  simp only [run_cat, first, sink]

private def masked (A : Space) (F : Profile (A.Dom → Prop)) (j : Nat) :
    Profile (A.Dom → Prop) :=
  Profile.gen ((rel A).prod (rel A)).law
    (fun z a => z.1.read root a ∧ z.2.read root a) (F, mask A j)

private theorem masked_read (A : Space) (F : Profile (A.Dom → Prop)) (j : Nat) (w : Word) :
    (masked A F j).read w = fun a => F.read w a ∧ (mask A j).read w a := by
  refine (congrArg (fun z : ((rel A).prod (rel A)).Raw => fun a =>
    z.1.read root a ∧ z.2.read root a) (run_prod (rel A) (rel A) F (mask A j) w)).trans ?_
  change (fun a => (run Profile.step F w).read root a ∧
    (run Profile.step (mask A j) w).read root a) = _
  rw [Profile.run_shift, Profile.run_shift]
  rfl

private theorem raw_split (A : Space) (F : Profile (A.Dom → Prop))
    (hF : Profile.proj F ≠ uniform (A := A) (fun _ => False)) :
    ∃ G : Profile (A.Dom → Prop), Profile.proj G ≠ uniform (A := A) (fun _ => False) ∧
      OnTree (fun w => ∀ a, G.read w a → F.read w a) ∧ Profile.proj G ≠ Profile.proj F := by
  obtain ⟨c, hc⟩ := (Profile.laws _).bound F
  have fixed (i : Nat) (hi : c < i) (w : Word) :
      F.read (cat (snoc root (R i)) w) = F.read w :=
    congrArg (fun p => Profile.read p w) (hc (R i) hi)
  refine ⟨masked A F (c+2), ?_, ?_, ?_⟩
  · intro eq
    obtain ⟨T, t, agree⟩ := Profile.proj_eq.mp eq
    apply hF
    apply Profile.proj_eq.mpr
    refine ⟨_, t.suffix (t.returns _ t.start (c+2)), ?_⟩
    intro w hw
    have e := agree _ hw
    dsimp only at e
    rw [masked_read, mask_return A (c+2) (c+2) (by omega), fixed (c+2) (by omega)] at e
    simpa [Profile.const, Profile.gen] using e
  · apply OnTree.all
    intro w a
    rw [masked_read]
    exact fun h => h.1
  · intro eq
    obtain ⟨T, t, agree⟩ := Profile.proj_eq.mp eq
    apply hF
    apply Profile.proj_eq.mpr
    refine ⟨_, t.suffix (t.returns _ t.start (c+1)), ?_⟩
    intro w hw
    have e := agree _ hw
    dsimp only at e
    rw [masked_read, mask_return A (c+2) (c+1) (by omega), fixed (c+1) (by omega)] at e
    simpa [Profile.const, Profile.gen] using e.symm

theorem atomless (A : Space) (F : (rel A).Dom)
    (hF : F ≠ uniform (A := A) (fun _ => False)) :
    ∃ G : (rel A).Dom, G ≠ uniform (A := A) (fun _ => False) ∧ incl A G F ∧ G ≠ F := by
  obtain ⟨f, rfl⟩ := (rel A).cl.onto F
  obtain ⟨g, nz, sub, ne⟩ := raw_split A f hF
  exact ⟨Profile.proj g, nz, (incl_iff A g f).mpr sub, ne⟩

#print axioms Priority.atomless
end Priority
