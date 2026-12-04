import Classicism.StrongPossibility.ParameterFreeReading
import Classicism.StrongPossibility.LayerValidity

/-! Propositions in a two-layer model (`Layers.lean`) whose individuals upstairs are
the old individuals. At an upper object a proposition is a pair: a set of upper rows,
arbitrary, and an old proposition at the projection (its *lower part*). -/

namespace Classicism.Meta.StrongPossibility.ParamFree

open CategoryTheory Intensional Term Layers

noncomputable section

variable {Sig : Signature} {U C : Type} [SmallCategory U] [SmallCategory C] (π : U ⥤ C)
  (O : Premodel Sig C) (u : U) (base : O.W₀ ⟶ π.obj u)

/-! ### Old propositions

Inner propositions obtained as values of formulas, at an object reached from the base. -/

section Old
variable (A : Premodel Sig C) (M : A.IsModel) {z : C} (k : A.W₀ ⟶ z)

/-- The inner proposition denoted by a formula in one propositional variable. -/
def elemOf (φ : Formula Sig [P]) (m : A.Dom z P) : A.Dom z P :=
  (M k φ (.cons m .nil)).choose

theorem pr_elemOf (φ : Formula Sig [P]) (m : A.Dom z P) :
    pr A (elemOf A M k φ m) = A.sem k φ (.cons m .nil) :=
  (M k φ (.cons m .nil)).choose_spec

def negAt (m : A.Dom z P) : A.Dom z P := elemOf A M k (neg v0) m
def diaAt (m : A.Dom z P) : A.Dom z P := elemOf A M k (dia v0) m
def botAt : A.Dom z P := (M k (bot : Sentence Sig) .nil).choose
def topAt : A.Dom z P := (M k (top : Sentence Sig) .nil).choose

theorem pr_negAt (m : A.Dom z P) : pr A (negAt A M k m) = (pr A m)ᶜ := by
  refine (pr_elemOf A M k _ m).trans ?_
  rw [A.sem_neg M]; rfl

theorem at_diaAt (m : A.Dom z P) {V : C} (l : z ⟶ V) :
    At A (pr A (diaAt A M k m)) l ↔ ∃ (U : C) (l' : V ⟶ U), At A (pr A m) (l ≫ l') := by
  rw [show diaAt A M k m = elemOf A M k (dia v0) m from rfl, pr_elemOf, at_dia A M]; rfl

theorem pr_botAt : pr A (botAt A M k) = ∅ :=
  (M k (bot : Sentence Sig) .nil).choose_spec.trans (A.sem_bot M k .nil)

theorem pr_topAt : pr A (topAt A M k) = Set.univ :=
  (M k (top : Sentence Sig) .nil).choose_spec.trans (A.sem_top M k .nil)

variable {A}

include M k in
/-- (N2): an actual-world proposition decides every proposition throughout. -/
theorem aw_decides {N : A.Dom z P} (hN : SAW A (pr A N)) (m : A.Dom z P) {V : C} (l : z ⟶ V)
    (hl : At A (pr A N) l) : At A (pr A m) l ↔ At A (pr A m) (𝟙 z) := by
  by_cases hm : At A (pr A m) (𝟙 z)
  · exact ⟨fun _ => hm, fun _ => hN.2 m hm V l hl⟩
  · have hn : At A (pr A (negAt A M k m)) (𝟙 z) := by
      rw [pr_negAt]; exact hm
    have := hN.2 _ hn V l hl
    rw [pr_negAt] at this
    exact ⟨fun h => absurd h this, fun h => absurd h hm⟩

/-- The source condition at `z`, read with the old propositions. -/
def OSrc (m : A.Dom z P) : Prop :=
  (∃ (V : C) (j : z ⟶ V), At A (pr A m) j) ∧
    ∀ m' : A.Dom z P, (∃ (V : C) (j : z ⟶ V), At A (pr A m') j) →
      ∀ (V : C) (j : z ⟶ V), At A (pr A m) j → ∃ (U : C) (l : V ⟶ U), At A (pr A m') (j ≫ l)

/-- The no-return witness. -/
def NRWit (N : A.Dom z P) : Prop :=
  SAW A (pr A N) ∧
    ∀ (V : C) (j : z ⟶ V), (∃ (U : C) (l : V ⟶ U), At A (pr A N) (j ≫ l)) → At A (pr A N) j

include M k in
/-- The Source Lemma, at the level of lower parts: a proposition satisfies the source
condition iff it is the actual-world proposition of the no-return world. -/
theorem oSrc_iff {N : A.Dom z P} (hN : NRWit N) (m : A.Dom z P) :
    OSrc m ↔ pr A m = pr A N := by
  constructor
  · rintro ⟨⟨V0, j0, h0⟩, all⟩
    -- Every `m`-world reaches an `N`-world, so is one.
    have sub : ∀ (V : C) (j : z ⟶ V), At A (pr A m) j → At A (pr A N) j := fun V j hj =>
      hN.2 V j (all N ⟨z, 𝟙 z, hN.1.1⟩ V j hj)
    have hm : At A (pr A m) (𝟙 z) := (aw_decides M k hN.1 m j0 (sub V0 j0 h0)).1 h0
    ext ⟨V, ⟨⟩, j⟩
    exact ⟨sub V j, fun hj => (aw_decides M k hN.1 m j hj).2 hm⟩
  · intro e
    refine ⟨⟨z, 𝟙 z, e ▸ hN.1.1⟩, fun m' ⟨V0, j0, h0⟩ V j hj => ?_⟩
    have hd : At A (pr A (diaAt A M k m')) (𝟙 z) := by
      rw [at_diaAt]; exact ⟨V0, j0, by simpa using h0⟩
    have := hN.1.2 _ hd V j (e ▸ hj)
    rwa [at_diaAt] at this

end Old

/-- The two-layer model with the old individuals upstairs, pointed at `u`. -/
abbrev layer : Premodel Sig (Site π) :=
  Layers.model π O (atom π O .e) u base (fun v => O.nonempty_e (π.obj v)) id

local notation "L" => layer π O u base

/-- The propositions at an upper object. -/
abbrev UpProp (v : U) : Type := Set (Σ x : U, PUnit × (v ⟶ x)) × O.Dom (π.obj v) P

def mkUp {v : U} (S : Set (Σ x : U, PUnit × (v ⟶ x))) (m : O.Dom (π.obj v) P) :
    (L).Dom (.upper v) P := ((S, m) : UpProp π O v)

def rows {v : U} (y : (L).Dom (.upper v) P) : Set (Σ x : U, PUnit × (v ⟶ x)) :=
  (y : UpProp π O v).1

def lowerPart {v : U} (y : (L).Dom (.upper v) P) : O.Dom (π.obj v) P := (y : UpProp π O v).2

theorem at_up {v x : U} (y : (L).Dom (.upper v) P) (j : v ⟶ x) :
    At (L) (pr (L) y) (Site.up π j) ↔ (⟨x, PUnit.unit, j⟩ : Σ x : U, PUnit × (v ⟶ x)) ∈ rows π O u base y :=
  Iff.rfl

theorem at_cross {v : U} {z : C} (y : (L).Dom (.upper v) P) (j : π.obj v ⟶ z) :
    At (L) (pr (L) y) (Site.cross π j) ↔ At O (pr O (lowerPart π O u base y)) j :=
  Iff.rfl

theorem at_down {z z' : C} (y : (L).Dom (.lower z) P) (j : z ⟶ z') :
    At (L) (pr (L) y) (Site.down π j) ↔ At O (pr O (y : O.Dom z P)) j :=
  Iff.rfl

theorem rows_mkUp {v : U} (S : Set (Σ x : U, PUnit × (v ⟶ x))) (m : O.Dom (π.obj v) P) :
    rows π O u base (mkUp π O u base S m) = S := rfl

theorem lowerPart_mkUp {v : U} (S : Set (Σ x : U, PUnit × (v ⟶ x))) (m : O.Dom (π.obj v) P) :
    lowerPart π O u base (mkUp π O u base S m) = m := rfl

/-- Transport from an upper object down a cross arrow takes the lower part. -/
theorem map_cross {v : U} {z : C} (y : (L).Dom (.upper v) P) (j : π.obj v ⟶ z) :
    ((L).inner P).map (Site.cross π j) y = (O.inner P).map j (lowerPart π O u base y) := rfl

theorem map_up_lowerPart {v x : U} (y : (L).Dom (.upper v) P) (j : v ⟶ x) :
    lowerPart π O u base (((L).inner P).map (Site.up π j) y) =
      (O.inner P).map (π.map j) (lowerPart π O u base y) := rfl

/-! ### Old terms at lower objects -/

variable (M : O.IsModel)

include M in
theorem isModel_layer : (L).IsModel :=
  Layers.isModel π O (atom π O .e) u base (fun v => O.nonempty_e (π.obj v)) id (fun _ => rfl) M

omit M in
/-- A closed relational term keeps its old rows at a lower object. -/
theorem mem_lower {ρ : RTy} {z : C} (k : π.obj u ⟶ z) (t : Term Sig [] (.rel ρ))
    (a : Args O.inner ρ z) :
    (⟨.lower z, (oldArgs π O (atom π O .e) ρ (z := z)).symm a, 𝟙 _⟩ : Tuple (L).inner ρ (.lower z)) ∈
        (L).sem (Site.cross π k) t .nil ↔
      (⟨z, a, 𝟙 z⟩ : Tuple O.inner ρ z) ∈ O.sem (base ≫ k) t .nil := by
  have e := Layers.old_sem π O (atom π O .e) u base (fun v => O.nonempty_e (π.obj v)) id
    (fun _ => rfl) k t .nil
  exact Iff.of_eq (congrArg (fun X => (⟨z, a, 𝟙 z⟩ : Tuple O.inner ρ z) ∈ X) e)

omit M in
theorem holds_lower {z : C} (k : π.obj u ⟶ z) (φ : Sentence Sig) :
    (L).Holds (Site.cross π k) φ .nil ↔ O.Holds (base ≫ k) φ .nil :=
  mem_lower π O u base k φ PUnit.unit

include M in
/-- Lower transfer of the no-return condition. -/
theorem snr_lower {z : C} (k : π.obj u ⟶ z) : SNR (L) (.lower z) ↔ SNR O z := by
  rw [← holds_noReturn (L) (isModel_layer π O u base M) (Site.cross π k) (.nil : IEnv _ []),
    ← holds_noReturn O M (base ≫ k) (.nil : IEnv _ [])]
  exact holds_lower π O u base k _

/-! ### Upper objects whose view of the old layer is a single source -/

/-- `a` is false at every upper arrow and true at every lower arrow out of `v`. -/
def OldAt {v : U} (a : Prp (L) (.upper v)) : Prop :=
  (∀ (x : U) (j : v ⟶ x), ¬ At (L) a (Site.up π j)) ∧
    ∀ (z : C) (j : π.obj v ⟶ z), At (L) a (Site.cross π j)

variable {π O u base}

theorem ex_old {v : U} {a : Prp (L) (.upper v)} (ha : OldAt π O u base a)
    (Q : ∀ {V : Site π}, (Site.upper v ⟶ V) → Prop) :
    (∃ (V : Site π) (k : Site.upper v ⟶ V), At (L) a k ∧ Q k) ↔
      ∃ (z : C) (j : π.obj v ⟶ z), Q (Site.cross π j) := by
  constructor
  · rintro ⟨V, k, hk, hq⟩
    cases V with
    | upper x => exact absurd hk (ha.1 x k)
    | lower z => exact ⟨z, k, hq⟩
  · rintro ⟨z, j, hq⟩
    exact ⟨_, _, ha.2 z j, hq⟩

theorem all_old {v : U} {a : Prp (L) (.upper v)} (ha : OldAt π O u base a)
    (Q R : ∀ {V : Site π}, (Site.upper v ⟶ V) → Prop) :
    (∀ (V : Site π) (k : Site.upper v ⟶ V), At (L) a k ∧ Q k → R k) ↔
      ∀ (z : C) (j : π.obj v ⟶ z), Q (Site.cross π j) → R (Site.cross π j) := by
  constructor
  · intro H z j hq
    exact H _ _ ⟨ha.2 z j, hq⟩
  · rintro H (x|z) k ⟨hk, hq⟩
    · exact absurd hk (ha.1 x k)
    · exact H z k hq

/-- Possibility below a lower arrow is old possibility. -/
theorem dia_cross {v : U} {z : C} (j : π.obj v ⟶ z) (y : (L).Dom (.upper v) P) :
    (∃ (V : Site π) (l : Site.lower z ⟶ V), At (L) (pr (L) y) (Site.cross π j ≫ l)) ↔
      ∃ (V : C) (l : z ⟶ V), At O (pr O (lowerPart π O u base y)) (j ≫ l) := by
  constructor
  · rintro ⟨V, l, hl⟩
    cases V with
    | upper x => exact PEmpty.elim l
    | lower V => exact ⟨V, l, hl⟩
  · rintro ⟨V, l, hl⟩
    exact ⟨.lower V, Site.down π l, hl⟩

theorem source_iff_oSrc {v : U} {a : Prp (L) (.upper v)} (ha : OldAt π O u base a)
    (y : (L).Dom (.upper v) P) :
    SSource (L) (pr (L) y) a ↔ OSrc (A := O) (lowerPart π O u base y) := by
  unfold SSource OSrc
  apply and_congr
  · rw [ex_old ha (fun k => At (L) (pr (L) y) k)]; exact Iff.rfl
  constructor
  · intro H m' hm' V j hj
    have := H (mkUp π O u base ∅ m') ((ex_old ha (fun k => At (L) _ k)).2 hm')
      (.lower V) (Site.cross π j) ⟨ha.2 V j, hj⟩
    exact (dia_cross j _).1 this
  · intro H y' hy'
    rw [all_old ha (fun k => At (L) (pr (L) y) k)]
    intro z j hj
    exact (dia_cross j y').2 (H _ ((ex_old ha (fun k => At (L) _ k)).1 hy') z j hj)

include M in
/-- The Source Lemma at an upper object projecting to a no-return world. -/
theorem source_iff {v : U} (k0 : O.W₀ ⟶ π.obj v) {N : O.Dom (π.obj v) P} (hN : NRWit N)
    {a : Prp (L) (.upper v)} (ha : OldAt π O u base a) (y : (L).Dom (.upper v) P) :
    SSource (L) (pr (L) y) a ↔ pr O (lowerPart π O u base y) = pr O N :=
  (source_iff_oSrc ha y).trans (oSrc_iff M k0 hN _)

include M in
theorem source_exists {v : U} (k0 : O.W₀ ⟶ π.obj v) {N : O.Dom (π.obj v) P} (hN : NRWit N)
    {a : Prp (L) (.upper v)} (ha : OldAt π O u base a) :
    ∃ p : (L).Dom (.upper v) P, SSource (L) (pr (L) p) a :=
  ⟨mkUp π O u base ∅ N, (source_iff M k0 hN ha _).2 rfl⟩

include M in
/-- `AtSource(y;a)` at an upper object asks whether `y` is true at its source. -/
theorem atSource_iff {v : U} (k0 : O.W₀ ⟶ π.obj v) {N : O.Dom (π.obj v) P} (hN : NRWit N)
    {a : Prp (L) (.upper v)} (ha : OldAt π O u base a) (Y : (L).Dom (.upper v) P) :
    SAtSource (L) (pr (L) Y) a ↔ At O (pr O (lowerPart π O u base Y)) (𝟙 _) := by
  constructor
  · rintro ⟨p, hp, hY⟩
    have e := (source_iff M k0 hN ha p).1 hp
    obtain ⟨z, j, hj, hYj⟩ := (ex_old ha (fun k => At (L) (pr (L) p) k ∧ At (L) (pr (L) Y) k)).1
      (let ⟨V, k, ⟨h1, h2⟩, h3⟩ := hY; ⟨V, k, h1, h2, h3⟩)
    have hNj : At O (pr O N) j := by
      have : At O (pr O (lowerPart π O u base p)) j := hj
      rwa [e] at this
    exact (aw_decides M k0 hN.1 _ j hNj).1 hYj
  · intro hY
    refine ⟨mkUp π O u base ∅ N, (source_iff M k0 hN ha _).2 rfl, .lower (π.obj v),
      Site.cross π (𝟙 _), ⟨ha.2 _ _, hN.1.1⟩, hY⟩

include M in
/-- An upper object that no other object sees is a no-return world, with the
proposition true at it alone as witness. -/
theorem snr_upper {v : U} (k0 : O.W₀ ⟶ π.obj v) (thin : ∀ f g : v ⟶ v, f = g)
    (alone : ∀ x : U, (v ⟶ x) → (x ⟶ v) → x = v) : SNR (L) (.upper v) := by
  let S : Set (Σ x : U, PUnit × (v ⟶ x)) := {r | Nonempty (r.1 ⟶ v)}
  have bot := pr_botAt O M k0
  refine ⟨mkUp π O u base S (botAt O M k0), ⟨⟨𝟙 v⟩, ?_⟩, ?_⟩
  · intro q hq V k hk
    cases V with
    | lower z =>
      have : At O (pr O (botAt O M k0)) k := hk
      rw [bot] at this; exact this.elim
    | upper x =>
      obtain ⟨back⟩ := hk
      obtain rfl := alone x k back
      rw [thin k (𝟙 _)]; exact hq
  · intro V k ⟨W, l, hl⟩
    cases V with
    | lower z =>
      cases W with
      | upper _ => exact PEmpty.elim l
      | lower w =>
        have : At O (pr O (botAt O M k0)) (k ≫ l) := hl
        rw [bot] at this; exact this.elim
    | upper x =>
      cases W with
      | lower w =>
        have : At O (pr O (botAt O M k0)) (π.map k ≫ l) := hl
        rw [bot] at this; exact this.elim
      | upper y =>
        obtain ⟨back⟩ := hl
        exact ⟨l ≫ back⟩

end
end Classicism.Meta.StrongPossibility.ParamFree
