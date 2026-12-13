import Tester

namespace Priority

theorem OnTree.mono {P Q : Word → Prop} (p : OnTree P) (h : ∀ w, P w → Q w) : OnTree Q := by
  obtain ⟨T, t, ok⟩ := p
  exact ⟨T, t, fun w hw => h w (ok w hw)⟩

theorem OnTree.and {P Q : Word → Prop} (p : OnTree P) (q : OnTree Q) :
    OnTree (fun w => P w ∧ Q w) := by
  obtain ⟨S, s, hp⟩ := p
  obtain ⟨T, t, hq⟩ := q
  refine ⟨fun w => S w ∧ T w, ⟨⟨s.start, t.start⟩, ?_, ?_, ?_⟩,
    fun w hw => ⟨hp w hw.1, hq w hw.2⟩⟩
  · intro w l h
    exact ⟨s.prefix_closed w l h.1, t.prefix_closed w l h.2⟩
  · intro w h i
    exact ⟨s.returns w h.1 i, t.returns w h.2 i⟩
  · intro w h i
    obtain ⟨M, hm⟩ := s.enters w h.1 i
    obtain ⟨N, hn⟩ := t.enters w h.2 i
    exact ⟨max M N, fun n ge => ⟨hm n (by omega), hn n (by omega)⟩⟩

structure Space where
  Raw : Type
  Dom : Type
  d : Step Raw
  q : Raw → Dom
  law : Laws d
  cl : Classes d q
  sep : ∀ x y, OnTree (fun w => q (run d x w) = q (run d y w)) → q x = q y
  inh : Nonempty Raw

private def pairStep (A B : Space) : Step (A.Raw × B.Raw) :=
  fun p l => (A.d p.1 l, B.d p.2 l)

private theorem run_pairStep (A B : Space) (x : A.Raw) (y : B.Raw) (w : Word) :
    run (pairStep A B) (x,y) w = (run A.d x w, run B.d y w) := by
  induction w with
  | root => rfl
  | snoc w l ih => simp only [run, ih, pairStep]

def Space.prod (A B : Space) : Space where
  Raw := A.Raw × B.Raw
  Dom := A.Dom × B.Dom
  d := pairStep A B
  q := fun p => (A.q p.1, B.q p.2)
  law := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨x, y⟩
      obtain ⟨j, e⟩ := A.law.bound x
      obtain ⟨k, f⟩ := B.law.bound y
      refine ⟨max j k, ?_⟩
      intro l hi
      exact Prod.ext (e l (by omega)) (f l (by omega))
    · rintro ⟨x, y⟩ i n
      exact Prod.ext (A.law.undo x i n) (B.law.undo y i n)
    · rintro ⟨x, y⟩ i n l hi
      exact Prod.ext (A.law.lower x i n l hi) (B.law.lower y i n l hi)
  cl := by
    refine ⟨?_, ?_⟩
    · rintro ⟨a, b⟩
      obtain ⟨x, hx⟩ := A.cl.onto a
      obtain ⟨y, hy⟩ := B.cl.onto b
      exact ⟨(x,y), Prod.ext hx hy⟩
    · rintro ⟨x, y⟩ ⟨u, v⟩ h
      have p := A.cl.same x u (congrArg Prod.fst h)
      have q := B.cl.same y v (congrArg Prod.snd h)
      refine (p.and q).mono ?_
      intro w hw
      rw [run_pairStep, run_pairStep]
      exact Prod.ext hw.1 hw.2
  sep := by
    rintro x y ⟨T, t, h⟩
    exact h _ t.start
  inh := by
    obtain ⟨x⟩ := A.inh
    obtain ⟨y⟩ := B.inh
    exact ⟨(x,y)⟩

theorem run_prod (A B : Space) (x : A.Raw) (y : B.Raw) (w : Word) :
    run (A.prod B).d (x,y) w = (run A.d x w, run B.d y w) :=
  run_pairStep A B x y w

def Space.one : Space where
  Raw := Unit
  Dom := Unit
  d := fun x _ => x
  q := fun x => x
  law := ⟨fun _ => ⟨0, fun _ _ => rfl⟩, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  cl := by
    refine ⟨fun y => ⟨y, rfl⟩, ?_⟩
    intro x y _
    exact ⟨fun _ => True, ⟨trivial, fun _ _ _ => trivial, fun _ _ _ => trivial,
      fun _ _ _ => ⟨0, fun _ _ => trivial⟩⟩, fun _ _ => Subsingleton.elim _ _⟩
  sep := fun _ _ _ => Subsingleton.elim _ _
  inh := ⟨()⟩

end Priority
