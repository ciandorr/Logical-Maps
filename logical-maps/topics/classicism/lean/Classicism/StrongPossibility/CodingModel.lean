import Classicism.StrongPossibility.CodingReading
import Classicism.StrongPossibility.ParameterFreeLayer
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.EqToHom

/-! The model `O⟨A⟩` of `writeups/parameter-free-separation.md` and its lemmas.

The old model `O` is an arbitrary intensional action model, so its "worlds above the base"
are the arrows out of the base `w`. `q` is an inner proposition at `w`, in the application
the value of the closed sentence `A`; its arrows are `[[A]]`. The new worlds form the
preorder `Up`: the root, two anchors, and one recorder above each arrow `s : w ⟶ z` at which
`q` is true. `proj` sends each new world to its source (the base `w` for the root and the
anchors, `z` for the recorder above `s`). The model is the two-layer model
`layer proj O root (𝟙 w)` of `Layers.lean`, whose lower layer is `O` and whose new worlds
take their entities from their sources: a lower extension in the sense of the write-up.

Proved here: the Kinds Lemma (`kinds_recorder`, `kinds_anchor`, `root_not_recorder`,
`root_not_anchor`), the WhenNext Lemma (`whenNext_iff`, `whenNext_rec`), the Old Worlds
Lemma (`old_genuine`, `old_eq_genuine`) and the Code Lemma (`fits_iff`). -/

namespace Classicism.Meta.StrongPossibility.Coding

open CategoryTheory Intensional Term Layers
open Classicism.Meta.StrongPossibility.ParamFree (P Tst Prp At pr mp at_mp pr_map SAW SNR NRWit
  aw_decides botAt topAt pr_botAt pr_topAt layer isModel_layer mkUp rows lowerPart
  map_up_lowerPart OldAt dia_cross snr_upper snr_lower holds_lower at_sem)

noncomputable section

variable {Sig : Signature} {C : Type} [SmallCategory C] (O : Premodel Sig C) (q : O.Dom O.W₀ P)

/-- An old world above the base, as an arrow out of it. -/
abbrev Src : Type := Σ z : C, (O.W₀ ⟶ z)

/-- A recorder: an arrow out of the base at which `q` is true. -/
structure RecW where
  s : Src O
  hq : At O (pr O q) s.2

theorem RecW.ext' {r r' : RecW O q} (hs : r.s = r'.s) : r = r' := by
  cases r; cases r'; cases hs; rfl

/-- The new worlds. -/
inductive Up
  | root
  | anc (b : Bool)
  | recd (r : RecW O q)

namespace Up
variable {O q}

/-- `x ≤ y`: `y` is possible from `x` (drawn upward). -/
def le : Up O q → Up O q → Prop
  | root, _ => True
  | anc _, anc _ => True
  | anc _, _ => False
  | recd r, recd r' => r.s = r'.s
  | recd _, _ => False

instance : Preorder (Up O q) where
  le := le
  le_refl x := by cases x <;> trivial
  le_trans x y z := by
    cases x <;> cases y <;> cases z <;> simp only [le, imp_self, implies_true,
      IsEmpty.forall_iff, forall_const]
    exact fun h h' => h.trans h'

theorem le_root {x : Up O q} (h : x ≤ root) : x = root := by
  cases x
  · rfl
  · exact (show False from h).elim
  · exact (show False from h).elim

end Up

open Up

def srcObj : Up O q → C
  | root => O.W₀
  | anc _ => O.W₀
  | recd r => r.s.1

def srcMap : {x y : Up O q} → x ≤ y → (srcObj O q x ⟶ srcObj O q y)
  | root, root, _ => 𝟙 _
  | root, anc _, _ => 𝟙 _
  | root, recd r, _ => r.s.2
  | anc _, anc _, _ => 𝟙 _
  | recd r, recd _, h => eqToHom (congrArg Sigma.fst (show r.s = _ from h))
  | anc _, root, h => (show False from h).elim
  | anc _, recd _, h => (show False from h).elim
  | recd _, root, h => (show False from h).elim
  | recd _, anc _, h => (show False from h).elim

private theorem src_comp {s s' : Src O} (h : s = s') :
    s'.2 = s.2 ≫ eqToHom (congrArg Sigma.fst h) := by
  subst h; simp

/-- The projection of each new world onto its source. -/
def proj : Up O q ⥤ C where
  obj := srcObj O q
  map f := srcMap O q (leOfHom f)
  map_id x := by cases x <;> rfl
  map_comp {x y z} f g := by
    have hf := leOfHom f
    have hg := leOfHom g
    cases x <;> cases y <;> cases z <;>
      first
      | exact (Category.id_comp _).symm
      | exact (show False from hf).elim
      | exact (show False from hg).elim
      | exact src_comp O (show _ = _ from hg)
      | exact (eqToHom_trans (congrArg Sigma.fst (show _ = _ from hf))
          (congrArg Sigma.fst (show _ = _ from hg))).symm

/-- `O⟨A⟩`, for `q` the value of `A` at the base. -/
abbrev coded : Premodel Sig (Site (proj O q)) := layer (proj O q) O root (𝟙 O.W₀)

local notation "R" => coded O q
local notation "PJ" => proj O q

theorem thin {x y : Up O q} (f g : x ⟶ y) : f = g := Subsingleton.elim f g


def toRec (r : RecW O q) : (root : Up O q) ⟶ recd r := homOfLE trivial
def toAnc (b : Bool) : (root : Up O q) ⟶ anc b := homOfLE trivial
def ancAnc (b b' : Bool) : (anc b : Up O q) ⟶ anc b' := homOfLE trivial
def fromRoot (x : Up O q) : (root : Up O q) ⟶ x := homOfLE trivial

variable {O q}

/-- Arrows between new worlds are unique. -/
theorem thinS {x y : Up O q} (f g : Site.upper (π := PJ) x ⟶ Site.upper y) : f = g :=
  Subsingleton.elim (α := x ⟶ y) f g

/-- The only new world possible from a recorder is itself. -/
theorem recd_succ {r : RecW O q} {x : Up O q} (f : recd r ⟶ x) : x = recd r := by
  have hf := leOfHom f
  cases x with
  | root => exact (show False from hf).elim
  | anc _ => exact (show False from hf).elim
  | recd r' => exact congrArg recd (RecW.ext' O q (show r.s = r'.s from hf)).symm

/-- The new worlds possible from an anchor are the anchors. -/
theorem anchor_succ {b : Bool} {x : Up O q} (f : anc b ⟶ x) : ∃ b', x = anc b' := by
  have hf := leOfHom f
  cases x with
  | root => exact (show False from hf).elim
  | anc b' => exact ⟨b', rfl⟩
  | recd _ => exact (show False from hf).elim

/-! ### Two general facts about anchors and actual-world propositions at new worlds -/

variable (M : O.IsModel)

/-- The proposition true at the new world `x` only. -/
def onlyAt {v : Up O q} (x : Up O q) : (R).Dom (.upper v) P :=
  mkUp PJ O root (𝟙 O.W₀) {t | t.1 = x} (botAt O M ((PJ).map (fromRoot O q v)))

include M in
/-- If `Anchor(a)` holds at a new world `v`, every old world it sees is an `a`-world, and
every new world it sees that is not an `a`-world sees `v` back. -/
theorem anchor_back {v : Up O q} {a : Prp (R) (.upper v)} (H : SAnchor (R) a) :
    (∀ (z : C) (j : (PJ).obj v ⟶ z), At (R) a (Site.cross PJ j)) ∧
    ∀ (x : Up O q) (j : v ⟶ x), ¬ At (R) a (Site.up PJ j) → Nonempty (x ⟶ v) := by
  have bot := pr_botAt O M ((PJ).map (fromRoot O q v))
  refine ⟨fun z j => ?_, fun x j hj => ?_⟩
  · by_contra hj
    obtain ⟨U, l, hl⟩ := H.2.2 (onlyAt M v) rfl _ (Site.cross PJ j) hj
    cases U with
    | upper _ => exact PEmpty.elim l
    | lower w =>
      have : At O (pr O (botAt O M ((PJ).map (fromRoot O q v)))) (j ≫ l) := hl
      rw [bot] at this; exact this
  · obtain ⟨U, l, hl⟩ := H.2.2 (onlyAt M v) rfl _ (Site.up PJ j) hj
    cases U with
    | lower w =>
      have : At O (pr O (botAt O M ((PJ).map (fromRoot O q v)))) ((PJ).map j ≫ l) := hl
      rw [bot] at this; exact this.elim
    | upper u =>
      have e : u = v := hl
      cases e
      exact ⟨l⟩

/-- A non-`a` new world that sees no other non-`a` world, and only `a`-worlds among the
old ones, satisfies `AW(¬a)`. -/
theorem aw_of_back {v : Up O q} {a : Prp (R) (.upper v)} (h0 : ¬ At (R) a (𝟙 _))
    (hlow : ∀ (z : C) (j : (PJ).obj v ⟶ z), At (R) a (Site.cross PJ j))
    (hup : ∀ (x : Up O q) (j : v ⟶ x), ¬ At (R) a (Site.up PJ j) → x = v) :
    SAW (R) aᶜ := by
  refine ⟨h0, fun r hr V k hk => ?_⟩
  cases V with
  | lower z => exact absurd (hlow z k) hk
  | upper x =>
    have e := hup x k hk
    subst e
    rw [thinS k (𝟙 _)]
    exact hr

include M in
/-- The Kinds Lemma, at the root: nothing is an anchor at the root. -/
theorem root_not_anchor (a : Prp (R) (.upper root)) : ¬ SAnchor (R) a := by
  intro H
  obtain ⟨hlow, hup⟩ := anchor_back M H
  exact H.2.1 (aw_of_back H.1 hlow fun x j hj => le_root (leOfHom (hup x j hj).some))

include M in
/-- An anchor relative to a proposition sees no new world at which it is true. -/
theorem anchor_sees_no_new {x : Up O q} (k : (root : Up O q) ⟶ x) (a : Prp (R) (.upper root))
    (H : SAnchor (R) (mp (R) (Site.up PJ k) a)) {u : Up O q} (l : x ⟶ u) :
    ¬ At (R) a (Site.up PJ (k ≫ l)) := by
  -- the world itself is not an `a`-world
  have self : ∀ l' : x ⟶ x, ¬ At (R) a (Site.up PJ (k ≫ l')) := by
    intro l' h
    rw [thin O q l' (𝟙 _), Category.comp_id] at h
    exact H.1 h
  cases x with
  | root => exact (root_not_anchor M _ H).elim
  | recd r =>
    obtain rfl := recd_succ l
    exact self l
  | anc b =>
    intro hal
    obtain ⟨bu, rfl⟩ := anchor_succ l
    by_cases hbu : bu = b
    · subst hbu; exact self l hal
    obtain ⟨hlow, -⟩ := anchor_back M H
    refine H.2.1 (aw_of_back H.1 hlow fun x' j hj => ?_)
    obtain ⟨b'', rfl⟩ := anchor_succ j
    by_cases hb : b'' = b
    · rw [hb]
    · have e : b'' = bu := by
        revert hb hbu; cases b <;> cases b'' <;> cases bu <;> decide
      subst e
      exact absurd (by rwa [thin O q (k ≫ l) (k ≫ j)] at hal) hj

/-! ### The genuine flag `o` and the Kinds Lemma -/

/-- The set `o` of old worlds, at the root. -/
def genuine : (R).Dom (.upper root) P := mkUp PJ O root (𝟙 O.W₀) ∅ (topAt O M (𝟙 O.W₀))

theorem genuine_cross {z : C} (l : O.W₀ ⟶ z) : At (R) (pr (R) (genuine M)) (Site.cross PJ l) := by
  change At O (pr O (topAt O M (𝟙 O.W₀))) l
  rw [pr_topAt]; trivial

theorem genuine_not_up {x : Up O q} (j : (root : Up O q) ⟶ x) :
    ¬ At (R) (pr (R) (genuine M)) (Site.up PJ j) := fun h => h

/-- Above the root, the transport of `o` is false at the new worlds and true at the old. -/
theorem oldAt_genuine {x : Up O q} (j : (root : Up O q) ⟶ x) :
    OldAt PJ O root (𝟙 O.W₀) (mp (R) (Site.up PJ j) (pr (R) (genuine M))) := by
  refine ⟨fun y l h => h, fun z l => ?_⟩
  change At O (pr O (topAt O M (𝟙 O.W₀))) _
  rw [pr_topAt]; trivial

/-- The Kinds Lemma: `Recorder(o)` holds at the recorders. -/
theorem kinds_recorder {r : RecW O q} {a : Prp (R) (.upper (recd r))}
    (ha : OldAt PJ O root (𝟙 O.W₀) a) : SRecorder (R) a :=
  aw_of_back (ha.1 _ (𝟙 _)) ha.2 fun _ j _ => recd_succ j

include M in
/-- The Kinds Lemma: `Anchor(o)` holds at the anchors. -/
theorem kinds_anchor {b : Bool} {a : Prp (R) (.upper (anc b))}
    (ha : OldAt PJ O root (𝟙 O.W₀) a) : SAnchor (R) a := by
  refine ⟨ha.1 _ (𝟙 _), fun H => ?_, fun r hr V k hk => ?_⟩
  · have := H.2 (onlyAt M (anc b)) rfl (.upper (anc (!b)))
      (Site.up PJ (ancAnc O q b (!b))) (ha.1 _ _)
    change (anc (!b) : Up O q) = anc b at this
    cases b <;> cases this
  · cases V with
    | lower z => exact absurd (ha.2 z k) hk
    | upper x =>
      obtain ⟨b', rfl⟩ := anchor_succ (show (anc b : Up O q) ⟶ x from k)
      refine ⟨.upper (anc b), Site.up PJ (ancAnc O q b' b), ?_⟩
      rw [thinS (k ≫ Site.up PJ (ancAnc O q b' b)) (𝟙 _)]
      exact hr

include M in
/-- The Kinds Lemma: `Recorder(o)` fails at the root. -/
theorem root_not_recorder {a : Prp (R) (.upper root)} (ha : OldAt PJ O root (𝟙 O.W₀) a) :
    ¬ SRecorder (R) a := by
  intro H
  have := H.2 (onlyAt M root) rfl (.upper (anc true)) (Site.up PJ (toAnc O q true)) (ha.1 _ _)
  change (anc true : Up O q) = root at this
  cases this

/-- `Recorder(o)` and `Anchor(o)` fail at the old worlds, where `o` is true. -/
theorem old_not_recorder {z : C} (k : Site.upper (π := PJ) root ⟶ .lower z) :
    ¬ SRecorder (R) (mp (R) k (pr (R) (genuine M))) := fun H => H.1 (by
  change At (R) (pr (R) (genuine M)) (k ≫ 𝟙 _)
  rw [Category.comp_id]; exact genuine_cross M k)

/-- From the root, `Recorder(o)` holds exactly at the recorders. -/
theorem recorder_cases {V : Site PJ} (k : Site.upper (π := PJ) root ⟶ V)
    (H : SRecorder (R) (mp (R) k (pr (R) (genuine M)))) :
    ∃ r : RecW O q, ∃ e : V = .upper (recd r), k = e ▸ Site.up PJ (toRec O q r) := by
  cases V with
  | lower z => exact (old_not_recorder M k H).elim
  | upper x =>
    cases x with
    | root =>
      refine (root_not_recorder M (a := mp (R) k (pr (R) (genuine M))) ?_ H).elim
      rw [thinS k (𝟙 _), mp, Intension.map_id]
      exact ⟨fun y l h => h, fun z l => genuine_cross M l⟩
    | anc b =>
      exact (H.2 (onlyAt M (anc b)) rfl _ (Site.up PJ (ancAnc O q b (!b)))
        (by
          change ¬ At (R) (pr (R) (genuine M)) (Site.up PJ (k ≫ ancAnc O q b (!b)))
          exact fun h => h) |> fun this => by
          change (anc (!b) : Up O q) = anc b at this
          cases b <;> cases this)
    | recd r => exact ⟨r, rfl, thinS _ _⟩

/-! ### The WhenNext Lemma -/

include M in
/-- The WhenNext Lemma, at a new world above a no-return world `z` whose view of the
old worlds is `o`: `WhenNext(o,p)` holds iff `p` is true at `z`. -/
theorem whenNext_iff {r : RecW O q} {a : Prp (R) (.upper (recd r))}
    (ha : OldAt PJ O root (𝟙 O.W₀) a) {N : O.Dom r.s.1 P} (hN : NRWit (A := O) N)
    (Y : (R).Dom (.upper (recd r)) P) :
    SWhenNext (R) a (pr (R) Y) ↔ At O (pr O (lowerPart PJ O root (𝟙 O.W₀) Y)) (𝟙 _) := by
  constructor
  · intro H
    by_contra hY
    obtain ⟨V, k, ⟨hak, hYk⟩, hdia⟩ := H (mkUp PJ O root (𝟙 O.W₀) ∅ N)
      ⟨_, Site.cross PJ (𝟙 _), ha.2 _ _, hN.1.1⟩
    cases V with
    | upper x => exact ha.1 x k hak
    | lower z =>
      have hNk : At O (pr O N) k := hN.2 z k ((dia_cross k _).1 hdia)
      exact hY ((aw_decides M r.s.2 hN.1 _ k hNk).1 hYk)
  · rintro hY y ⟨V, k, hak, hyk⟩
    cases V with
    | upper x => exact (ha.1 x k hak).elim
    | lower z =>
      refine ⟨_, Site.cross PJ (𝟙 _), ⟨ha.2 _ _, hY⟩, (dia_cross (𝟙 _) y).2 ⟨z, k, ?_⟩⟩
      rw [Category.id_comp]; exact hyk

section Recorded

variable (hA : ∀ (z : C) (l : O.W₀ ⟶ z), At O (pr O q) l → SNR O z)

include M hA in
/-- The WhenNext Lemma at a recorder, for a proposition at the root: it reads the
proposition at the recorder's source. -/
theorem whenNext_rec (r : RecW O q) (p : (R).Dom (.upper root) P) :
    SWhenNext (R) (mp (R) (Site.up PJ (toRec O q r)) (pr (R) (genuine M)))
      (mp (R) (Site.up PJ (toRec O q r)) (pr (R) p)) ↔
      At (R) (pr (R) p) (Site.cross PJ r.s.2) := by
  obtain ⟨N, hN⟩ : ∃ N : O.Dom r.s.1 P, NRWit (A := O) N := hA r.s.1 r.s.2 r.hq
  rw [← pr_map (R) (Site.up PJ (toRec O q r)) p, whenNext_iff M (oldAt_genuine M _) hN]
  erw [map_up_lowerPart, pr_map]
  rw [at_mp, Category.comp_id]
  rfl

include M hA in
/-- `□(Recorder(o) → WhenNext(o,p))` at the root says that `p` is true at the source of
every recorder. -/
theorem boxRec_iff (p : (R).Dom (.upper root) P) :
    (∀ (V : Site PJ) (k : Site.upper root ⟶ V), SRecorder (R) (mp (R) k (pr (R) (genuine M))) →
      SWhenNext (R) (mp (R) k (pr (R) (genuine M))) (mp (R) k (pr (R) p))) ↔
    ∀ r : RecW O q, At (R) (pr (R) p) (Site.cross PJ r.s.2) := by
  constructor
  · intro H r
    exact (whenNext_rec M hA r p).1 (H _ _ (kinds_recorder (oldAt_genuine M _)))
  · intro H V k hk
    obtain ⟨r, rfl, rfl⟩ := recorder_cases M k hk
    exact (whenNext_rec M hA r p).2 (H r)

variable (q) in
/-- The recorded proposition, at the root: `q` on the old worlds, false at the new. -/
def qhat : (R).Dom (.upper root) P := mkUp PJ O root (𝟙 O.W₀) ∅ q

include M hA in
/-- The Code Lemma: at the root, `Fits(p,o)` holds iff `p` agrees with `q` (the value of `A`)
on the old worlds. -/
theorem fits_iff (p : (R).Dom (.upper root) P) :
    SFits (R) (pr (R) p) (pr (R) (genuine M)) ↔
      ∀ (z : C) (l : O.W₀ ⟶ z), At (R) (pr (R) p) (Site.cross PJ l) ↔ At O (pr O q) l := by
  constructor
  · rintro ⟨h1, h2⟩ z l
    have h1' := (boxRec_iff M hA p).1 h1
    constructor
    · intro hp
      exact h2 (qhat q) ((boxRec_iff M hA (qhat q)).2 fun r => r.hq) _ (Site.cross PJ l)
        ⟨genuine_cross M l, hp⟩
    · intro hq
      exact h1' ⟨⟨z, l⟩, hq⟩
  · intro H
    refine ⟨(boxRec_iff M hA p).2 fun r => (H _ _).2 r.hq, fun p' hp' V k ⟨ho, hp⟩ => ?_⟩
    cases V with
    | upper x => exact (genuine_not_up M k ho).elim
    | lower z => exact (boxRec_iff M hA p').1 hp' ⟨⟨z, k⟩, (H z k).1 hp⟩

end Recorded

/-! ### The Old Worlds Lemma -/

include M in
/-- `Seen(o)` holds at the root: an anchor relative to `o` sees every old world. -/
theorem seen_genuine : SSeen (R) (pr (R) (genuine M)) := by
  intro y H V k hk
  cases V with
  | upper x => exact (genuine_not_up M k hk).elim
  | lower z =>
    let k' : (PJ).obj root ⟶ z := k
    have this : At (R) (pr (R) y) (Site.up PJ (toAnc O q true) ≫ Site.cross PJ k') :=
      H _ (Site.up PJ (toAnc O q true)) (kinds_anchor M (oldAt_genuine M _)) (.lower z)
        (Site.cross PJ k') (genuine_cross M _)
    have this2 : At (R) (pr (R) y) (Site.cross PJ ((PJ).map (toAnc O q true) ≫ k')) := this
    have e : ((PJ).map (toAnc O q true) ≫ k' : (PJ).obj root ⟶ z) = k' := Category.id_comp k'
    rw [e] at this2
    exact this2

include M in
/-- A proposition satisfying `Seen` at the root is false at every new world. -/
theorem seen_no_new {a : (R).Dom (.upper root) P} (hs : SSeen (R) (pr (R) a))
    {x : Up O q} (j : (root : Up O q) ⟶ x) : ¬ At (R) (pr (R) a) (Site.up PJ j) := by
  intro hj
  let y : (R).Dom (.upper root) P :=
    mkUp PJ O root (𝟙 O.W₀) {t | t.1 ≠ x} (topAt O M (𝟙 O.W₀))
  refine (show ¬ At (R) (pr (R) y) (Site.up PJ j) from fun h => h rfl) (hs y ?_ _ _ hj)
  intro V k hanc U l hal
  cases U with
  | lower w =>
    change At O (pr O (topAt O M (𝟙 O.W₀))) _
    rw [pr_topAt]; trivial
  | upper u =>
    cases V with
    | lower z => exact PEmpty.elim l
    | upper x' => exact (anchor_sees_no_new M k _ hanc l hal).elim

include M in
/-- The Old Worlds Lemma: `Old(o)` holds at the root. -/
theorem old_genuine : SOld (R) (pr (R) (genuine M)) := by
  refine ⟨seen_genuine M, fun a' hs V k hk => ?_⟩
  cases V with
  | upper x => exact (seen_no_new M hs k hk).elim
  | lower z => exact genuine_cross M k

include M in
/-- The Old Worlds Lemma: `Old(a)` holds at the root only for `a = o`. -/
theorem old_eq_genuine {a : (R).Dom (.upper root) P} (ho : SOld (R) (pr (R) a)) :
    pr (R) a = pr (R) (genuine M) := by
  ext ⟨V, ⟨⟩, k⟩
  cases V with
  | upper x => exact iff_of_false (seen_no_new M ho.1 k) (genuine_not_up M k)
  | lower z =>
    exact iff_of_true (ho.2 (genuine M) (seen_genuine M) _ k (genuine_cross M k)) (genuine_cross M k)

include M in
/-- The root is a no-return world. -/
theorem snr_root : SNR (R) (.upper root) :=
  snr_upper (π := PJ) (u := root) (base := 𝟙 O.W₀) M (v := root) (𝟙 O.W₀) (thin O q)
    (fun _ _ h => le_root (leOfHom h))

include M in
/-- At the root, `C(p,a)` holds iff `a` is `o` and `p` agrees with `q` on the old worlds. -/
theorem code_iff (hA : ∀ (z : C) (l : O.W₀ ⟶ z), At O (pr O q) l → SNR O z)
    (p a : (R).Dom (.upper root) P) :
    SCode (R) (pr (R) p) (pr (R) a) ↔ pr (R) a = pr (R) (genuine M) ∧
      ∀ (z : C) (l : O.W₀ ⟶ z), At (R) (pr (R) p) (Site.cross PJ l) ↔ At O (pr O q) l := by
  constructor
  · rintro ⟨-, ho, hf⟩
    have e := old_eq_genuine M ho
    rw [e] at hf
    exact ⟨e, (fits_iff M hA p).1 hf⟩
  · rintro ⟨e, H⟩
    rw [e]
    exact ⟨snr_root M, old_genuine M, (fits_iff M hA p).2 H⟩

/-! ### `(Φ)` and `(Ψ)` at the root -/

section Theorem

variable {φA : Sentence Sig} (hq : ∀ {z : C} (l : O.W₀ ⟶ z), At O (pr O q) l ↔ O.Holds l φA .nil)

include hq in
/-- At an old world, `A` holds in `O⟨A⟩` iff it holds in `O` (Lower Extension Lemma (a)). -/
theorem lowerA {z : C} (l : O.W₀ ⟶ z) :
    (R).Holds (Site.cross PJ l) φA .nil ↔ At O (pr O q) l := by
  rw [holds_lower PJ O root (𝟙 O.W₀) l φA, hq]
  change O.Holds (𝟙 O.W₀ ≫ l) φA .nil ↔ O.Holds l φA .nil
  rw [Category.id_comp]

include hq in
/-- What `A` denotes at the root agrees with `q` on the old worlds (Lower Extension Lemma). -/
theorem semA_cross {z : C} (l : O.W₀ ⟶ z) :
    At (R) ((R).sem (𝟙 (R).W₀) φA .nil) (Site.cross PJ l) ↔ At O (pr O q) l := by
  have h1 := at_sem (R) (𝟙 (R).W₀) .nil φA (Site.cross PJ l)
  have e : (𝟙 (R).W₀ ≫ Site.cross PJ l : (R).W₀ ⟶ Site.lower z) = Site.cross PJ l :=
    Category.id_comp _
  rw [e] at h1
  exact h1.trans (lowerA hq l)

include M hq in
/-- `(Ψ)` holds at the root: every code is `A` at every world of its flag. -/
theorem psi_root (hA : ∀ (z : C) (l : O.W₀ ⟶ z), At O (pr O q) l → SNR O z) :
    (R).HoldsSentence (psi φA) := by
  have MR : (R).IsModel := isModel_layer PJ O root (𝟙 O.W₀) M
  unfold Premodel.HoldsSentence
  rw [holds_psi (R) MR]
  intro p a hc V k hk
  obtain ⟨e, H⟩ := (code_iff M hA p a).1 hc
  have hk' : At (R) (pr (R) (genuine M)) k := e ▸ hk
  cases V with
  | upper x => exact (genuine_not_up M k hk').elim
  | lower z =>
    rw [pr_map, show (R).sem (𝟙 (R).W₀ ≫ k) φA .nil =
      Outer.map (R).inner P k ((R).sem (𝟙 _) φA .nil) from (R).sem_push (𝟙 _) φA .nil k]
    ext ⟨V', ⟨⟩, m⟩
    cases V' with
    | upper _ => exact PEmpty.elim m
    | lower w =>
      let k' : O.W₀ ⟶ z := k
      let m' : z ⟶ w := m
      have hc : ∀ X : Prp (R) (R).W₀, (⟨Site.lower w, PUnit.unit, m⟩ : Tuple (R).inner RTy.t _) ∈
          Intension.map (R).inner k X ↔ At (R) X (Site.cross PJ (k' ≫ m')) :=
        fun X => Iff.rfl
      rw [Outer.map_rel, hc, hc]
      exact (H w (k' ≫ m')).trans (semA_cross hq (k' ≫ m')).symm

include M hq in
/-- `(Φ)` holds at the root, with the flag `o`, for every `B` true at the base of `O`. -/
theorem phi_root (hA : ∀ (z : C) (l : O.W₀ ⟶ z), At O (pr O q) l → SNR O z)
    {φB : Sentence Sig} (hB : O.HoldsSentence φB) : (R).HoldsSentence (phi φA φB) := by
  have MR : (R).IsModel := isModel_layer PJ O root (𝟙 O.W₀) M
  obtain ⟨pA, hpA'⟩ := MR (𝟙 (R).W₀) φA .nil
  have hpA : pr (R) pA = (R).sem (𝟙 (R).W₀) φA .nil := hpA'
  have agree : ∀ (z : C) (l : O.W₀ ⟶ z),
      At (R) (pr (R) pA) (Site.cross PJ l) ↔ At O (pr O q) l := fun z l =>
    (congrArg (fun X : Prp (R) (R).W₀ => At (R) X (Site.cross PJ l)) hpA).to_iff.trans
      (semA_cross hq l)
  unfold Premodel.HoldsSentence
  rw [holds_phi (R) MR]
  refine ⟨genuine M, ?_, .lower O.W₀, Site.cross PJ (𝟙 O.W₀), genuine_cross M _, ?_⟩
  · rw [← hpA]
    exact (code_iff M hA pA (genuine M)).2 ⟨rfl, agree⟩
  · have e : (𝟙 (R).W₀ ≫ Site.cross PJ (𝟙 O.W₀) : (R).W₀ ⟶ Site.lower O.W₀) =
        Site.cross PJ (𝟙 O.W₀) := Category.id_comp _
    rw [e, holds_lower PJ O root (𝟙 O.W₀) (𝟙 O.W₀) φB]
    change O.Holds (𝟙 O.W₀ ≫ 𝟙 O.W₀) φB .nil
    rw [Category.id_comp]
    exact hB

end Theorem

end
end Classicism.Meta.StrongPossibility.Coding
