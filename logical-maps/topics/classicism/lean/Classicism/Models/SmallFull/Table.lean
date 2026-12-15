import Classicism.Models.SmallFull.Base
import Classicism.Semantics.Frames

/-!
# Finite categories given by a composition table

A finite category written out as a table: `nObj` objects and `nArr` arrows, numbered, with each
arrow's source and target, each object's identity, and the composite `comp f g` (first `f`, then
`g`) of every composable pair (the other entries are ignored). `Table.Valid` is the category laws,
a decidable statement about finitely many numbers, so `decide` checks a given table; a valid
table is a `SmallCategory` (`VTable.Ob`).

The conditions on arrows that the map's general arguments use are decidable on a table as well
(`Table.Unretracted`, …); each comes with a lemma giving the condition on the full model built
on the table's category (`VTable.unretracted`, …). So a small full action model is its table,
one `decide` for the laws, and one for each condition it meets.

Added 11 December 2026 by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr.
-/

namespace Classicism.Meta.Intensional

open CategoryTheory

namespace SmallFull

/-- A finite category as a composition table. -/
structure Table where
  nObj : ℕ
  nArr : ℕ
  src : Fin nArr → Fin nObj
  tgt : Fin nArr → Fin nObj
  ident : Fin nObj → Fin nArr
  /-- `comp f g`: first `f`, then `g` (`g ∘ f`); only composable pairs matter. -/
  comp : Fin nArr → Fin nArr → Fin nArr

namespace Table

variable (T : Table)

/-- The category laws. -/
abbrev Valid : Prop :=
  (∀ i, T.src (T.ident i) = i ∧ T.tgt (T.ident i) = i) ∧
  (∀ f g, T.tgt f = T.src g → T.src (T.comp f g) = T.src f ∧ T.tgt (T.comp f g) = T.tgt g) ∧
  (∀ f, T.comp (T.ident (T.src f)) f = f ∧ T.comp f (T.ident (T.tgt f)) = f) ∧
  (∀ f g h, T.tgt f = T.src g → T.tgt g = T.src h → T.comp (T.comp f g) h = T.comp f (T.comp g h))

/-- `nonidentity-arrow`: an arrow out of `b` other than its identity. -/
abbrev Nonidentity (b : Fin T.nObj) : Prop := ∃ f, T.src f = b ∧ f ≠ T.ident b

/-- `unretracted-arrow`: an arrow out of `b` with no retraction. -/
abbrev Unretracted (b : Fin T.nObj) : Prop :=
  ∃ f, T.src f = b ∧ ∀ m, T.src m = T.tgt f → T.tgt m = b → T.comp f m ≠ T.ident b

/-- `nonepic-arrow`: an arrow `f` out of `b` and two different arrows `j, j'` with
`j ∘ f = j' ∘ f`. -/
abbrev Nonepic (b : Fin T.nObj) : Prop :=
  ∃ f j j', T.src f = b ∧ T.src j = T.tgt f ∧ T.src j' = T.tgt f ∧ T.tgt j' = T.tgt j ∧ j ≠ j' ∧
    T.comp f j = T.comp f j'

/-- `returning-arrow`: an arrow out of `b`, not its identity, with a retraction. -/
abbrev Returning (b : Fin T.nObj) : Prop :=
  ∃ f r, T.src f = b ∧ T.src r = T.tgt f ∧ T.tgt r = b ∧ T.comp f r = T.ident b ∧ f ≠ T.ident b

/-- `retractions`: every arrow out of `b` has a retraction. -/
abbrev Retractions (b : Fin T.nObj) : Prop :=
  ∀ f, T.src f = b → ∃ r, T.src r = T.tgt f ∧ T.tgt r = b ∧ T.comp f r = T.ident b

/-- An arrow out of `b` returns to `b`'s identity only if it is the identity (the actual world is
isolated). -/
abbrev NoReturn (b : Fin T.nObj) : Prop :=
  ∀ i j, T.src i = b → T.src j = T.tgt i → T.tgt j = b → T.comp i j = T.ident b → i = T.ident b

/-- Every arrow has at most one retraction (at every object, reachable or not). -/
abbrev UniqueRetractions : Prop :=
  ∀ k r r', T.src r = T.tgt k → T.tgt r = T.src k → T.src r' = T.tgt k → T.tgt r' = T.src k →
    T.comp k r = T.ident (T.src k) → T.comp k r' = T.ident (T.src k) → r = r'

end Table

/-- A table satisfying the category laws. -/
structure VTable extends Table where
  valid : toTable.Valid

namespace VTable

variable (T : VTable)

/-- The objects of a table's category. -/
def Ob : Type := Fin T.nObj

instance : SmallCategory T.Ob where
  Hom i j := {f : Fin T.nArr // T.src f = i ∧ T.tgt f = j}
  id i := ⟨T.ident i, T.valid.1 i⟩
  comp f g := ⟨T.comp f.1 g.1, by
    have := T.valid.2.1 f.1 g.1 (f.2.2.trans g.2.1.symm)
    exact ⟨this.1.trans f.2.1, this.2.trans g.2.2⟩⟩
  id_comp := by
    rintro _ _ ⟨f, rfl, rfl⟩
    exact Subtype.ext (T.valid.2.2.1 f).1
  comp_id := by
    rintro _ _ ⟨f, rfl, rfl⟩
    exact Subtype.ext (T.valid.2.2.1 f).2
  assoc := by
    rintro _ _ _ _ f g h
    exact Subtype.ext (T.valid.2.2.2 _ _ _ (f.2.2.trans g.2.1.symm) (g.2.2.trans h.2.1.symm))

instance : Finite T.Ob := inferInstanceAs (Finite (Fin T.nObj))

instance homFinite (V U : T.Ob) : Finite (V ⟶ U) :=
  inferInstanceAs (Finite {f : Fin T.nArr // T.src f = V ∧ T.tgt f = U})

@[simp] theorem val_id (i : T.Ob) : (𝟙 i : i ⟶ i).1 = T.ident i := rfl

@[simp] theorem val_comp {i j k : T.Ob} (f : i ⟶ j) (g : j ⟶ k) : (f ≫ g).1 = T.comp f.1 g.1 := rfl

/-- An arrow out of `b` is determined by its number. -/
theorem sigma_ext {b : T.Ob} : ∀ x y : Σ V : T.Ob, b ⟶ V, x.2.1 = y.2.1 → x = y := by
  rintro ⟨_, f, hf, rfl⟩ ⟨_, f', hf', rfl⟩ (e : f = f')
  subst e
  rfl

-- The model the table's conditions are about: the full model at `b`, with any individuals.
variable (De : T.Ob ⥤ Type) (b : T.Ob) (ne : ∀ W : T.Ob, Nonempty (De.obj W))

theorem isolated (h : T.NoReturn b) : (fullModel De b ne).ActualWorldIsolated :=
  SmallFull.isolated De b ne fun {_} i j e =>
    T.sigma_ext _ _ (h i.1 j.1 i.2.1 (j.2.1.trans i.2.2.symm) j.2.2 (congrArg Subtype.val e))

theorem nonidentity (h : T.Nonidentity b) : (fullModel De b ne).NonidentityArrow := by
  obtain ⟨f, hf, hne⟩ := h
  exact SmallFull.nonidentity De b ne (V := T.tgt f) ⟨f, hf, rfl⟩ fun e =>
    hne (congrArg (fun x : Σ V : T.Ob, b ⟶ V => x.2.1) e)

theorem unretracted (h : T.Unretracted b) : (fullModel De b ne).UnretractedArrow := by
  obtain ⟨f, hf, hm⟩ := h
  exact ⟨T.tgt f, ⟨f, hf, rfl⟩, fun m e => hm m.1 m.2.1 m.2.2 (congrArg Subtype.val e)⟩

theorem nonepic (h : T.Nonepic b) : (fullModel De b ne).NonepicArrow := by
  obtain ⟨f, j, j', hf, hj, hj', ht, hne, e⟩ := h
  exact ⟨T.tgt f, T.tgt j, ⟨f, hf, rfl⟩, ⟨j, hj, rfl⟩, ⟨j', hj', ht⟩,
    fun e' => hne (congrArg Subtype.val e'), Subtype.ext e⟩

theorem returning (h : T.Returning b) : (fullModel De b ne).ReturningArrow := by
  obtain ⟨f, r, hf, hr, hr', e, hne⟩ := h
  exact ⟨T.tgt f, ⟨f, hf, rfl⟩, ⟨r, hr, hr'⟩, Subtype.ext e, fun e' =>
    hne (congrArg (fun x : Σ V : T.Ob, PUnit.{1} × (b ⟶ V) => x.2.2.1) e')⟩

theorem retractions (h : T.Retractions b) : (fullModel De b ne).Retractions := by
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨r, hr, hr', e⟩ := h f hf
  exact ⟨⟨r, hr, hr'⟩, Subtype.ext e⟩

theorem unique_retractions (h : T.UniqueRetractions) :
    (fullModel De b ne).UniqueRetractionsEverywhere := by
  rintro _ _ _ ⟨k, rfl, rfl⟩ ⟨r, hr, hr'⟩ ⟨r', hs, hs'⟩ e e'
  exact Subtype.ext (h k r r' hr hr' hs hs' (congrArg Subtype.val e) (congrArg Subtype.val e'))

end VTable

/-! ### The frame of a table

The frame conditions of `Models/FrameConditions.lean` (`directed-arrows`, `comparable-arrows`,
`dead-end-arrow`, `undirected-arrows`, `incomparable-arrows` and their `-everywhere` and
`-somewhere` forms) are decidable on a table too. A world after `b` is an arrow out of `b`, and
`f` sees `g` when `g = f ; m` for some `m` (`Table.SeesA`). Each comes with a transfer lemma to
the frame of the table's category (`VTable.directedAt`, …), which is the frame of every model on
it.

Added 12 December 2026 by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr (integration of the
L2 and L3 branches).
-/

namespace Table

variable (T : Table)

/-- The world `g` is after the world `f`: `g = f ; m` for some arrow `m`. -/
abbrev SeesA (f g : Fin T.nArr) : Prop :=
  ∃ m, T.src m = T.tgt f ∧ T.tgt m = T.tgt g ∧ T.comp f m = g

/-- `directed-arrows` at `b`: any two arrows out of `b` have a common later arrow. -/
abbrev Directed (b : Fin T.nObj) : Prop :=
  ∀ f g, T.src f = b → T.src g = b → ∃ m m', T.src m = T.tgt f ∧ T.src m' = T.tgt g ∧
    T.tgt m' = T.tgt m ∧ T.comp g m' = T.comp f m

/-- `undirected-arrows` at `b`: two arrows out of `b` have no common later arrow. -/
abbrev Undirected (b : Fin T.nObj) : Prop :=
  ∃ f g, T.src f = b ∧ T.src g = b ∧ ∀ m m', T.src m = T.tgt f → T.src m' = T.tgt g →
    T.tgt m' = T.tgt m → T.comp g m' ≠ T.comp f m

/-- `comparable-arrows` at `b`: any two arrows out of `b` are comparable. -/
abbrev Comparable (b : Fin T.nObj) : Prop :=
  ∀ f g, T.src f = b → T.src g = b → T.SeesA f g ∨ T.SeesA g f

/-- `incomparable-arrows` at `b`: two arrows out of `b` are incomparable. -/
abbrev Incomparable (b : Fin T.nObj) : Prop :=
  ∃ f g, T.src f = b ∧ T.src g = b ∧ ¬ T.SeesA f g ∧ ¬ T.SeesA g f

/-- `dead-end-arrow` at `b`: an arrow out of `b` after which there is only itself. -/
abbrev DeadEnd (b : Fin T.nObj) : Prop :=
  ∃ f, T.src f = b ∧ ∀ m, T.src m = T.tgt f → T.comp f m = f

/-- A condition at every object reachable from `b`. -/
abbrev Everywhere (P : Fin T.nObj → Prop) (b : Fin T.nObj) : Prop :=
  ∀ g, T.src g = b → P (T.tgt g)

/-- A condition at some object reachable from `b`. -/
abbrev Somewhere (P : Fin T.nObj → Prop) (b : Fin T.nObj) : Prop :=
  ∃ g, T.src g = b ∧ P (T.tgt g)

end Table

namespace VTable

variable (T : VTable)

/-- Seeing, in the frame of a table's category, is `Table.SeesA` on the arrows' numbers. -/
theorem sees_iff {b : T.Ob} (s t : FrameWorld b) : s.Sees t ↔ T.SeesA s.2.1 t.2.1 := by
  obtain ⟨_, f, hf, rfl⟩ := s
  obtain ⟨_, g, hg, rfl⟩ := t
  constructor
  · rintro ⟨⟨m, hm, hm'⟩, e⟩
    exact ⟨m, hm, hm', congrArg Subtype.val e⟩
  · rintro ⟨m, hm, hm', e⟩
    exact ⟨⟨m, hm, hm'⟩, Subtype.ext e⟩

/-- The world after `b` along the arrow numbered `f`. -/
abbrev fw {b : T.Ob} (f : Fin T.nArr) (hf : T.src f = b) : FrameWorld b := ⟨T.tgt f, ⟨f, hf, rfl⟩⟩

theorem directedAt {b : T.Ob} (h : T.Directed b) : DirectedAt b := by
  rintro ⟨_, f, hf, rfl⟩ ⟨_, g, hg, rfl⟩
  obtain ⟨m, m', hm, hm', ht, e⟩ := h f g hf hg
  exact ⟨FrameWorld.after (U := T.tgt m) (T.fw f hf) ⟨m, hm, rfl⟩,
    FrameWorld.sees_after _ _, ⟨⟨m', hm', ht⟩, Subtype.ext e⟩⟩

theorem undirectedAt {b : T.Ob} (h : T.Undirected b) : UndirectedAt b := by
  obtain ⟨f, g, hf, hg, hn⟩ := h
  refine ⟨T.fw f hf, T.fw g hg, ?_⟩
  rintro ⟨U, u⟩ ⟨⟨m, hm, hmU⟩, e⟩ ⟨⟨m', hm', hm'U⟩, e'⟩
  exact hn m m' hm hm' (hm'U.trans hmU.symm) (congrArg Subtype.val (e'.trans e.symm))

theorem comparableAt {b : T.Ob} (h : T.Comparable b) : ComparableAt b := fun s t =>
  (h s.2.1 t.2.1 s.2.2.1 t.2.2.1).imp (T.sees_iff s t).2 (T.sees_iff t s).2

theorem incomparableAt {b : T.Ob} (h : T.Incomparable b) : IncomparableAt b := by
  obtain ⟨f, g, hf, hg, h₁, h₂⟩ := h
  exact ⟨T.fw f hf, T.fw g hg, fun e => h₁ ((T.sees_iff _ _).1 e),
    fun e => h₂ ((T.sees_iff _ _).1 e)⟩

theorem deadEndAt {b : T.Ob} (h : T.DeadEnd b) : DeadEndAt b := by
  obtain ⟨f, hf, hd⟩ := h
  exact ⟨T.fw f hf, fun _ ht =>
    ht.induction (P := fun t => t = T.fw f hf) fun m => T.sigma_ext _ _ (hd m.1 m.2.1)⟩

theorem everywhere {P : T.Ob → Prop} {Q : Fin T.nObj → Prop} (hQ : ∀ c, Q c → P c) {b : T.Ob}
    (h : T.Everywhere Q b) : ∀ {V : T.Ob} (_ : b ⟶ V), P V := by
  rintro _ ⟨g, hg, rfl⟩
  exact hQ _ (h g hg)

theorem somewhere {P : T.Ob → Prop} {Q : Fin T.nObj → Prop} (hQ : ∀ c, Q c → P c) {b : T.Ob}
    (h : T.Somewhere Q b) : ∃ (V : T.Ob) (_ : b ⟶ V), P V := by
  obtain ⟨g, hg, hq⟩ := h
  exact ⟨_, ⟨g, hg, rfl⟩, hQ _ hq⟩

end VTable

end SmallFull

end Classicism.Meta.Intensional
