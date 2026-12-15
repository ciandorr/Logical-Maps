import Std

/-! Campaign 489. The combinatorial tester for arbitrary argument tuples.
    No formalization of the object logic is assumed or claimed. -/
namespace Priority

inductive Letter where
  | H (i n : Nat)
  | R (i : Nat)
  deriving DecidableEq
open Letter

def Letter.idx : Letter → Nat
  | H i _ => i
  | R i => i

inductive Word where
  | root
  | snoc (w : Word) (l : Letter)
open Word

structure Broad (T : Word → Prop) : Prop where
  start : T root
  prefix_closed : ∀ w l, T (snoc w l) → T w
  returns : ∀ w, T w → ∀ i, T (snoc w (R i))
  enters : ∀ w, T w → ∀ i, ∃ N, ∀ n ≥ N, T (snoc w (H i n))

def OnTree (P : Word → Prop) : Prop :=
  ∃ T, Broad T ∧ ∀ w, T w → P w

variable {A B : Type}
abbrev Step (A : Type) := A → Letter → A

def run (d : Step A) (x : A) : Word → A
  | root => x
  | snoc w l => d (run d x w) l

def Quiet (d : Step A) (a : A) (i : Nat) :=
  ∀ l : Letter, i < l.idx → d a l = a

structure Laws (d : Step A) : Prop where
  bound : ∀ a, ∃ i, Quiet d a i
  undo : ∀ a i n, d (d a (H i n)) (R i) = a
  lower : ∀ a i n, Quiet d (d a (H i n)) i

-- B is the set of tuple classes. No entrance action on B is stipulated.
structure Classes (d : Step A) (q : A → B) : Prop where
  onto : ∀ y, ∃ x, q x = y
  same : ∀ x y, q x = q y → OnTree (fun w => q (run d x w) = q (run d y w))

def InfiniteExt (E : B → Prop) := ∀ l : List B, ∃ x, E x ∧ x ∉ l

private theorem greedy (E : B → Prop) (inf : InfiniteExt E) (avoid : Nat → B → B) :
    ∃ b : Nat → B, (∀ n, E (b n)) ∧ ∀ k n, k < n → b n ≠ avoid n (b k) := by
  classical
  let pick (n : Nat) (l : List B) := (inf (l.map (avoid n))).choose
  have spec (n : Nat) (l : List B) :
      E (pick n l) ∧ pick n l ∉ l.map (avoid n) := (inf _).choose_spec
  let hist : Nat → List B := Nat.rec [] (fun n l => pick n l :: l)
  let b (n : Nat) := pick n (hist n)
  have old (k n : Nat) (lt : k < n) : b k ∈ hist n := by
    induction n with
    | zero => omega
    | succ n ih =>
      change b k ∈ b n :: hist n
      by_cases e : k = n
      · subst k; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih (by omega))
  refine ⟨b, fun n => (spec n (hist n)).1, ?_⟩
  intro k n lt eq
  exact (spec n (hist n)).2 (List.mem_map.mpr ⟨b k, old k n lt, eq.symm⟩)

-- Avoid the n-th entrances of representatives of the returns of all earlier choices.
theorem diagonal {d : Step A} {q : A → B} (law : Laws d) (cl : Classes d q)
    (E : B → Prop) (inf : InfiniteExt E) (j : Nat) :
    ∃ b : Nat → B, (∀ n, E (b n)) ∧
      ∀ x, ∃ N, ∀ n ≥ N, q (d x (H j n)) ≠ b n := by
  classical
  let u (y : B) := (cl.onto y).choose
  have liftq (y : B) : q (u y) = y := (cl.onto y).choose_spec
  let back (y : B) := d (u y) (R j)
  obtain ⟨b, mem, avoid⟩ := greedy E inf (fun n y => q (d (back y) (H j n)))
  refine ⟨b, mem, ?_⟩
  intro x
  by_cases hit : ∃ k, q (d x (H j k)) = b k
  · obtain ⟨k, hk⟩ := hit
    obtain ⟨T, t, eq⟩ := cl.same _ _ (hk.trans (liftq (b k)).symm)
    have hq : q x = q (back (b k)) := by
      have e := eq _ (t.returns _ t.start j)
      simp only [run, law.undo] at e
      exact e
    obtain ⟨S, s, agree⟩ := cl.same _ _ hq
    obtain ⟨N, big⟩ := s.enters _ s.start j
    refine ⟨max N (k+1), ?_⟩
    intro n hn h
    exact avoid k n (by omega) (h.symm.trans (agree _ (big n (by omega))))
  · exact ⟨0, fun n _ h => hit ⟨n, h⟩⟩

inductive State where
  | base
  | dead
  | push (i n : Nat) (prev : State)
  deriving DecidableEq
open State

def cap (j : Nat) : State → Nat
  | base => j
  | dead => 0
  | push i _ _ => i

def pop (i : Nat) : State → State
  | push k _ s => if i = k then s else dead
  | _ => dead

def move (j : Nat) (s : State) (l : Letter) : State :=
  if s = dead then dead else
  if l.idx ≤ cap j s then
    match l with
    | H i n => push i n s
    | R i => pop i s
  else s

theorem still (j : Nat) (s : State) : Quiet (move j) s (cap j s) := by
  intro l hl
  by_cases h : s = dead
  · subst s; simp [move]
  · simp [move,h,Nat.not_le.mpr hl]

theorem stackLaws (j : Nat) : Laws (move j) := by
  refine ⟨fun s => ⟨_, still j s⟩, ?_, ?_⟩
  · intro s i n
    by_cases h : s = dead
    · subst s; simp [move]
    · by_cases e : i ≤ cap j s
      · have a : move j s (H i n) = push i n s := by simp [move,h,Letter.idx,e]
        rw [a]; simp [move,Letter.idx,cap,pop]
      · simp [move,h,Letter.idx,e]
  · intro s i n l hl
    by_cases h : s = dead
    · subst s; simp [move]
    · by_cases e : i ≤ cap j s
      · have a : move j s (H i n) = push i n s := by simp [move,h,Letter.idx,e]
        rw [a]
        exact still j _ l hl
      · have a : move j s (H i n) = s := by simp [move,h,Letter.idx,e]
        rw [a]
        exact still j _ l (by omega)

def output (j : Nat) (b : Nat → B) : State → B → Prop
  | push i n base, y => i = j → y ≠ b n
  | _, _ => True

def Live (d : Step A) (q : A → B) (j : Nat) (b : Nat → B) : State → A → Prop
  | push i n s, a => Quiet d a i ∧ output j b (push i n s) (q a) ∧
                       Live d q j b s (d a (R i))
  | _, _ => True

section Invariant
variable {d : Step A} {q : A → B} {j : Nat} {b : Nat → B} {s : State} {a : A}

theorem live_high (h : Live d q j b s a) (l : Letter) (hi : cap j s < l.idx) :
    Live d q j b (move j s l) (d a l) := by
  rw [still j s l hi]
  cases s with
  | base | dead => trivial
  | push k n prev =>
    have quiet : Quiet d a k := (show Quiet d a k ∧ _ from h).1
    rw [quiet l hi]
    exact h

theorem live_ret (h : Live d q j b s a) (i : Nat) :
    Live d q j b (move j s (R i)) (d a (R i)) := by
  by_cases hi : i ≤ cap j s
  · cases s with
    | base => simp [move,Letter.idx,hi,pop,Live]
    | dead => simp [move,Live]
    | push k n prev =>
      by_cases eq : i = k
      · subst i
        rw [show move j (push k n prev) (R k) = prev by simp [move,Letter.idx,cap,pop]]
        simp only [Live] at h
        exact h.2.2
      · have hstep : move j (push k n prev) (R i) = dead := by simp [move,Letter.idx,hi,pop,eq]
        rw [hstep]; trivial
  · exact live_high h _ (Nat.lt_of_not_ge hi)

theorem live_enter (law : Laws d)
    (avoid : ∀ x, ∃ N, ∀ n ≥ N, q (d x (H j n)) ≠ b n)
    (h : Live d q j b s a) (i : Nat) :
    ∃ N, ∀ n ≥ N, Live d q j b (move j s (H i n)) (d a (H i n)) := by
  obtain ⟨N, hn⟩ := avoid a
  refine ⟨N, ?_⟩
  intro n large
  by_cases hi : i ≤ cap j s
  · by_cases hs : s = dead
    · subst s; simp [move,Live]
    · rw [show move j s (H i n) = push i n s by simp [move,Letter.idx,hi,hs]]
      simp only [Live, law.undo]
      refine ⟨law.lower a i n, ?_, h⟩
      cases s with
      | base =>
        intro e
        subst i
        exact hn n large
      | push | dead => trivial
  · exact live_high h _ (Nat.lt_of_not_ge hi)

def Safe (d : Step A) (q : A → B) (j : Nat) (b : Nat → B) (x : A) : Word → Prop
  | root => True
  | snoc w l => Safe d q j b x w ∧
      Live d q j b (move j (run (move j) base w) l) (d (run d x w) l)

theorem safe_live {x : A} {w : Word} (h : Safe d q j b x w) :
    Live d q j b (run (move j) base w) (run d x w) := by
  cases w with
  | root => trivial
  | snoc w l => exact (show Safe d q j b x w ∧ _ from h).2

theorem passes (law : Laws d)
    (avoid : ∀ x, ∃ N, ∀ n ≥ N, q (d x (H j n)) ≠ b n) (x : A) :
    OnTree fun w => output j b (run (move j) base w) (q (run d x w)) := by
  refine ⟨Safe d q j b x, ⟨by trivial, ?_, ?_, ?_⟩, ?_⟩
  · intro w l h
    exact (show Safe d q j b x w ∧ _ from h).1
  · intro w h i
    exact ⟨h, live_ret (safe_live h) i⟩
  · intro w h i
    obtain ⟨N, big⟩ := live_enter law avoid (safe_live h) i
    exact ⟨N, fun n hn => ⟨h, big n hn⟩⟩
  · intro w h
    have hl := safe_live h
    generalize run (move j) base w = z at hl ⊢
    cases z with
    | base | dead => trivial
    | push i n prev =>
      simp only [Live] at hl
      exact hl.2.1
end Invariant

-- A is raw tuples, q is their projection to B, F w is the extension at w.
-- The witness is itself generated by a state transition system satisfying all raw laws.
theorem defeat {d : Step A} {q : A → B} (law : Laws d) (cl : Classes d q)
    (F : Word → B → Prop) (inf : InfiniteExt (F root))
    (fresh : ∃ j : Nat, ∀ n, F (snoc root (H j n)) = F root) :
    ∃ (m : Step State) (out : State → B → Prop), Laws m ∧
      (∀ x : A, OnTree fun w => out (run m base w) (q (run d x w))) ∧
      ¬ OnTree (fun w => ∀ y, F w y → out (run m base w) y) := by
  obtain ⟨j, fixed⟩ := fresh
  obtain ⟨b, mem, avoid⟩ := diagonal law cl _ inf j
  refine ⟨move j, output j b, stackLaws j, passes law avoid, ?_⟩
  rintro ⟨T, t, all⟩
  obtain ⟨n, ok⟩ := t.enters _ t.start j
  have bad := all _ (ok n (Nat.le_refl n)) (b n) (by rw [fixed n]; exact mem n)
  simp [run, move, Letter.idx, cap, output] at bad

#print axioms Priority.defeat
end Priority
