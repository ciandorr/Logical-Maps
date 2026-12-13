import Classicism.StrongPossibility.ParameterFreeLayer
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.EqToHom

/-! The model `O⟨q⟩` of `writeups/parameter-free-separation.md`. The old model `O` is an
arbitrary intensional action model, so its "worlds possible from the base" are the arrows
out of the base `w`; a recorder sits above each such arrow `s : w ⟶ z` whose target is a
no-return world. There is one recorder above `s` when `q` is true at `s`, and two, each
seeing the other, when it is false. A new root sees every recorder. The upper category is
the preorder `Up`, projected onto `C` by `proj`; the model is `layer proj O root (𝟙 w)`.

The lemmas of the write-up are proved here at the semantic level:
the Source Lemma (`source_iff`, `atSource_iff` in `ParameterFreeLayer.lean`), the Kinds
Lemma (`kinds_single`, `kinds_paired`, `flag_genuine`), the Code Lemma (`code_genuine`),
the No Fake Flags Lemma (`fake_flag_old`, `fake_flag_code`) and the Reading Lemma
(`reading`). -/

namespace Classicism.Meta.StrongPossibility.ParamFree

open CategoryTheory Intensional Term Layers

noncomputable section

variable {Sig : Signature} {C : Type} [SmallCategory C] (O : Premodel Sig C) (q : O.Dom O.W₀ P)

/-- An old world possible from the base, as an arrow out of it. -/
abbrev Src : Type := Σ z : C, (O.W₀ ⟶ z)

/-- A recorder: its source, a bit telling it apart from its partner, the fact that its
source is a no-return world, and the fact that it has a partner only where `q` is false. -/
structure RecW where
  s : Src O
  partner : Bool
  nr : SNR O s.1
  paired : partner = true → ¬ At O (pr O q) s.2

theorem RecW.ext' {r r' : RecW O q} (hs : r.s = r'.s) (hp : r.partner = r'.partner) : r = r' := by
  cases r; cases r'; cases hs; cases hp; rfl

inductive Up
  | root
  | recd (r : RecW O q)

namespace Up
variable {O q}

def le : Up O q → Up O q → Prop
  | root, _ => True
  | recd _, root => False
  | recd r, recd r' => r.s = r'.s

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
  · exact h.elim

end Up

open Up

def srcObj : Up O q → C
  | root => O.W₀
  | recd r => r.s.1

def srcMap : {x y : Up O q} → x ≤ y → (srcObj O q x ⟶ srcObj O q y)
  | root, root, _ => 𝟙 _
  | root, recd r, _ => r.s.2
  | recd r, recd _, h => eqToHom (congrArg Sigma.fst (show r.s = _ from h))
  | recd _, root, h => (show False from h).elim

private theorem src_comp {s s' : Src O} (h : s = s') :
    s'.2 = s.2 ≫ eqToHom (congrArg Sigma.fst h) := by
  subst h; simp

/-- The projection of each upper world onto its source. -/
def proj : Up O q ⥤ C where
  obj := srcObj O q
  map f := srcMap O q (leOfHom f)
  map_id x := by cases x <;> rfl
  map_comp {x y z} f g := by
    cases x <;> cases y <;> cases z
    · exact (Category.id_comp _).symm
    · exact (Category.id_comp _).symm
    · exact (leOfHom g).elim
    · exact src_comp O (leOfHom g)
    · exact (leOfHom f).elim
    · exact (leOfHom f).elim
    · exact (leOfHom g).elim
    · exact (eqToHom_trans (congrArg Sigma.fst (show _ = _ from leOfHom f))
        (congrArg Sigma.fst (show _ = _ from leOfHom g))).symm

/-- `O⟨q⟩`. -/
abbrev recorded : Premodel Sig (Site (proj O q)) := layer (proj O q) O root (𝟙 O.W₀)

local notation "R" => recorded O q
local notation "PJ" => proj O q

theorem thin {x y : Up O q} (f g : x ⟶ y) : f = g := Subsingleton.elim f g

/-- The arrow from the root to a recorder. -/
def toRec (r : RecW O q) : (root : Up O q) ⟶ recd r := homOfLE trivial

theorem proj_toRec (r : RecW O q) : (PJ).map (toRec O q r) = r.s.2 := rfl

/-! ### Transported flags at a recorder -/

variable {O q} (M : O.IsModel)

/-- A proposition at the root which is false at every new world and persistent. -/
def OldFlag (a : Prp (R) (.upper root)) : Prop :=
  (∀ (x : Up O q) (j : (root : Up O q) ⟶ x), ¬ At (R) a (Site.up PJ j)) ∧
  ∀ (V : Site PJ) (k : Site.upper root ⟶ V), At (R) a k →
    ∀ (U : Site PJ) (l : V ⟶ U), At (R) a (k ≫ l)

/-- Above an old no-return world where it holds, a flag that is old and persistent
looks to the recorder exactly like the genuine flag. -/
theorem oldAt_of_flag {a : Prp (R) (.upper root)} (ha : OldFlag a) (r : RecW O q)
    (hs : At (R) a (Site.cross PJ r.s.2)) :
    OldAt PJ O root (𝟙 O.W₀) (mp (R) (Site.up PJ (toRec O q r)) a) := by
  constructor
  · intro x j
    exact ha.1 x (toRec O q r ≫ j)
  · intro z j
    exact ha.2 _ _ hs (.lower z) (Site.down PJ j)

/-! ### The Kinds Lemma -/

/-- The no-return witness at the source of a recorder. -/
theorem nrWit (r : RecW O q) : ∃ N : O.Dom r.s.1 P, NRWit (A := O) N := r.nr

/-- A recorder above a world where `q` is true has no partner. -/
theorem rec_unique {r r' : RecW O q} (hq : At O (pr O q) r.s.2) (hs : r.s = r'.s) : r = r' := by
  apply RecW.ext' O q hs
  cases h : r.partner
  · cases h' : r'.partner
    · rfl
    · exact absurd (hs ▸ hq) (r'.paired h')
  · exact absurd hq (r.paired h)

/-- The partner of a recorder above a world where `q` is false. -/
def partnerOf (r : RecW O q) (hq : ¬ At O (pr O q) r.s.2) : RecW O q :=
  ⟨r.s, !r.partner, r.nr, fun _ => hq⟩

include M in
theorem kinds_single {r : RecW O q} {a : Prp (R) (.upper (recd r))}
    (ha : OldAt PJ O root (𝟙 O.W₀) a) (hq : At O (pr O q) r.s.2) :
    SSingle (R) a := by
  obtain ⟨N, hN⟩ := nrWit r
  refine ⟨⟨ha.1 _ (𝟙 _), fun q' hq' V k hk => ?_⟩, source_exists M r.s.2 hN ha⟩
  cases V with
  | lower z => exact absurd (ha.2 z k) hk
  | upper x =>
    cases x with
    | root => exact (leOfHom (show (recd r : Up O q) ⟶ root from k)).elim
    | recd r' =>
      obtain rfl := rec_unique hq (leOfHom (show (recd r : Up O q) ⟶ recd r' from k))
      rw [show k = 𝟙 (Site.upper (π := PJ) (recd r)) from thin O q _ _]
      exact hq'

/-- The proposition true at one upper world `x` only. -/
def onlyAt {v : Up O q} (x : Up O q) (bot : O.Dom ((PJ).obj v) P) : (R).Dom (.upper v) P :=
  mkUp PJ O root (𝟙 O.W₀) {t | t.1 = x} bot

include M in
theorem kinds_paired {r : RecW O q} {a : Prp (R) (.upper (recd r))}
    (ha : OldAt PJ O root (𝟙 O.W₀) a) (hq : ¬ At O (pr O q) r.s.2) :
    SPaired (R) a ∧ ¬ SSingle (R) a := by
  obtain ⟨N, hN⟩ := nrWit r
  let r' := partnerOf r hq
  let toPartner : (recd r : Up O q) ⟶ recd r' := homOfLE (show r.s = r.s from rfl)
  have notAW : ¬ SAW (R) aᶜ := by
    intro H
    have := H.2 (onlyAt (recd r) (botAt O M r.s.2)) rfl (.upper (recd r'))
      (Site.up PJ toPartner) (ha.1 _ _)
    change (recd r' : Up O q) = recd r at this
    have e := congrArg (fun x => match x with | recd t => t.partner | root => false) this
    simp [r', partnerOf] at e
  refine ⟨⟨ha.1 _ (𝟙 _), notAW, fun q' hq' V k hk => ?_, source_exists M r.s.2 hN ha⟩,
    fun H => notAW H.1⟩
  cases V with
  | lower z => exact absurd (ha.2 z k) hk
  | upper x =>
    cases x with
    | root => exact (leOfHom (show (recd r : Up O q) ⟶ root from k)).elim
    | recd t =>
      have back : (recd t : Up O q) ⟶ recd r :=
        homOfLE (show t.s = r.s from (leOfHom (show (recd r : Up O q) ⟶ recd t from k)).symm)
      refine ⟨.upper (recd r), Site.up PJ back, ?_⟩
      rw [show (k ≫ Site.up PJ back : Site.upper (π := PJ) (recd r) ⟶ Site.upper (recd r)) =
        𝟙 (Site.upper (π := PJ) (recd r)) from thin O q _ _]
      exact hq'

/-! ### The root -/

variable (hw : SNR O O.W₀) (hq : ∀ (z : C) (l : O.W₀ ⟶ z), At O (pr O q) l → SNR O z)

/-- The recorder above the base itself. -/
def baseRec : RecW O q := ⟨⟨O.W₀, 𝟙 O.W₀⟩, false, hw, fun h => absurd h Bool.false_ne_true⟩

/-- A proposition with no upper rows. -/
abbrev lowOnly (m : O.Dom O.W₀ P) : (R).Dom (.upper root) P := mkUp PJ O root (𝟙 O.W₀) ∅ m

/-- The genuine flag `o`: the set of old worlds. -/
def genuine : (R).Dom (.upper root) P := lowOnly (topAt O M (𝟙 O.W₀))

/-- The recorded proposition, at the root. -/
def qhat : (R).Dom (.upper root) P := lowOnly q

theorem rec_not_at {V : Site PJ} (X : Prp (R) V) (h : SRec (R) X) : ¬ At (R) X (𝟙 V) := by
  rcases h with h | h
  · exact h.1.1
  · exact h.1

include M in
/-- Nothing at the root is a recorder for a proposition false at the base recorder. -/
theorem root_not_rec {a : Prp (R) (.upper root)}
    (ha : ¬ At (R) a (Site.up PJ (toRec O q (baseRec hw)))) : ¬ SRec (R) a := by
  let q' := onlyAt (v := (root : Up O q)) root (botAt O M (𝟙 O.W₀))
  have bot := pr_botAt O M (𝟙 O.W₀)
  have off : ¬ At (R) (pr (R) q') (Site.up PJ (toRec O q (baseRec hw))) := by
    intro h
    have e : (recd (baseRec hw) : Up O q) = root := h
    cases e
  rintro (h | h)
  · exact off (h.1.2 q' rfl _ _ ha)
  · obtain ⟨U, l, hl⟩ := h.2.2.1 q' rfl _ _ ha
    cases U with
    | lower z =>
      have : At O (pr O (botAt O M (𝟙 O.W₀))) ((PJ).map (toRec O q (baseRec hw)) ≫ l) := hl
      rw [bot] at this; exact this
    | upper x =>
      have e : x = root := hl
      subst e
      exact (leOfHom (show (recd (baseRec hw) : Up O q) ⟶ root from l)).elim

theorem genuine_oldFlag : OldFlag (pr (R) (genuine M)) := by
  refine ⟨fun x j h => h, fun V k hk U l => ?_⟩
  cases V with
  | upper x => exact hk.elim
  | lower z =>
    cases U with
    | upper _ => exact PEmpty.elim l
    | lower w =>
      change At O (pr O (topAt O M (𝟙 O.W₀))) (k ≫ l)
      rw [pr_topAt]; trivial

theorem genuine_cross {z : C} (l : O.W₀ ⟶ z) : At (R) (pr (R) (genuine M)) (Site.cross PJ l) := by
  change At O (pr O (topAt O M (𝟙 O.W₀))) l
  rw [pr_topAt]; trivial

include hw in
/-- The Kinds Lemma at the root: the genuine flag is a flag. -/
theorem flag_genuine : SFlag (R) (pr (R) (genuine M)) := by
  refine ⟨fun h => h, (genuine_oldFlag M).2, root_not_rec M hw (fun h => h), ?_⟩
  intro y H V k hk
  cases V with
  | upper x => exact hk.elim
  | lower z =>
    let r := baseRec (q := q) hw
    let j := Site.up PJ (toRec O q r)
    have old := oldAt_of_flag (genuine_oldFlag M) r (genuine_cross M _)
    have isRec : SRec (R) (mp (R) j (pr (R) (genuine M))) := by
      by_cases hq0 : At O (pr O q) r.s.2
      · exact Or.inl (kinds_single M old hq0)
      · exact Or.inr (kinds_paired M old hq0).1
    have := H _ j isRec (.lower z) (Site.cross PJ k) (genuine_cross M _)
    have e : (𝟙 O.W₀ ≫ (k : O.W₀ ⟶ z)) = k := Category.id_comp _
    exact e ▸ this

include M in
/-- `AtSource` at a recorder reads the transported proposition at the recorder's source. -/
theorem atSource_rec {r : RecW O q} {a : Prp (R) (.upper (recd r))}
    (ha : OldAt PJ O root (𝟙 O.W₀) a) (p : (R).Dom (.upper root) P) :
    SAtSource (R) (mp (R) (Site.up PJ (toRec O q r)) (pr (R) p)) a ↔
      At (R) (pr (R) p) (Site.cross PJ r.s.2) := by
  obtain ⟨N, hN⟩ := nrWit r
  rw [← pr_map, atSource_iff M r.s.2 hN ha]
  erw [map_up_lowerPart, pr_map]
  rw [at_mp, Category.comp_id]
  rfl

theorem genuine_lower {z : C} (k : Site.upper (π := PJ) root ⟶ .lower z) :
    At (R) (mp (R) k (pr (R) (genuine M))) (𝟙 _) := by
  rw [at_mp, Category.comp_id]; exact genuine_cross M k

include hw hq in
/-- The Code Lemma: the recorded proposition is coded relative to the genuine flag. -/
theorem code_genuine : SCode (R) (pr (R) (qhat (q := q))) (pr (R) (genuine M)) := by
  refine ⟨fun V k ⟨ho, hp⟩ => ?_, fun V k hs => ?_, fun V k hs => ?_⟩
  · cases V with
    | upper x => exact ho.elim
    | lower z => exact (snr_lower PJ O root (𝟙 O.W₀) M k).2 (hq z k hp)
  · cases V with
    | lower z => exact absurd (genuine_lower M k) hs.1.1
    | upper x =>
      cases x with
      | root =>
        obtain rfl : k = 𝟙 (Site.upper (π := PJ) root) := thin O q _ _
        rw [mp, Intension.map_id] at hs
        exact absurd (Or.inl hs) (root_not_rec M hw (fun h => h))
      | recd r =>
        obtain rfl : k = Site.up PJ (toRec O q r) := thin O q _ _
        have old := oldAt_of_flag (genuine_oldFlag M) r (genuine_cross M _)
        rw [atSource_rec M old]
        by_cases hr : At O (pr O q) r.s.2
        · exact hr
        · exact absurd hs (kinds_paired M old hr).2
  · cases V with
    | lower z => exact absurd (genuine_lower M k) hs.1
    | upper x =>
      cases x with
      | root =>
        obtain rfl : k = 𝟙 (Site.upper (π := PJ) root) := thin O q _ _
        rw [mp, Intension.map_id] at hs
        exact absurd (Or.inr hs) (root_not_rec M hw (fun h => h))
      | recd r =>
        obtain rfl : k = Site.up PJ (toRec O q r) := thin O q _ _
        have old := oldAt_of_flag (genuine_oldFlag M) r (genuine_cross M _)
        rw [atSource_rec M old]
        by_cases hr : At O (pr O q) r.s.2
        · exact absurd (kinds_single M old hr).1 hs.2.1
        · exact hr

/-! ### The No Fake Flags Lemma -/


include M in
/-- A flag holds only at old worlds. -/
theorem fake_flag_old {a : (R).Dom (.upper root) P} (hf : SFlag (R) (pr (R) a)) :
    ∀ (x : Up O q) (j : (root : Up O q) ⟶ x), ¬ At (R) (pr (R) a) (Site.up PJ j) := by
  intro x j hj
  cases x with
  | root =>
    obtain rfl : j = 𝟙 (root : Up O q) := thin O q _ _
    exact hf.1 hj
  | recd t =>
    let y : (R).Dom (.upper root) P :=
      mkUp PJ O root (𝟙 O.W₀) {r | r.1 ≠ recd t} (topAt O M (𝟙 O.W₀))
    have miss : ¬ At (R) (pr (R) y) (Site.up PJ j) := fun h => h rfl
    apply miss
    refine hf.2.2.2 y ?_ _ _ hj
    intro V k hrec U l hl
    cases U with
    | lower w =>
      cases V with
      | upper x' =>
        change At O (pr O (topAt O M (𝟙 O.W₀))) _
        rw [pr_topAt]; trivial
      | lower z =>
        change At O (pr O (topAt O M (𝟙 O.W₀))) _
        rw [pr_topAt]; trivial
    | upper u' =>
      cases V with
      | lower z => exact PEmpty.elim l
      | upper x' =>
        intro (e : u' = recd t)
        subst e
        cases x' with
        | root =>
          obtain rfl : k = 𝟙 (Site.upper (π := PJ) root) := thin O q _ _
          rw [mp, Intension.map_id] at hrec
          exact hf.2.2.1 hrec
        | recd t' =>
          have back : (recd t : Up O q) ⟶ recd t' :=
            homOfLE (show t.s = t'.s from (leOfHom (show (recd t' : Up O q) ⟶ recd t from l)).symm)
          have hk : At (R) (pr (R) a) k := by
            have := hf.2.1 _ _ hj _ (Site.up PJ back)
            rwa [show (Site.up PJ j ≫ Site.up PJ back : Site.upper (π := PJ) root ⟶ _) = k
              from thin O q _ _] at this
          exact rec_not_at _ hrec (by simpa [mp] using hk)

include M hq in
/-- A coded proposition agrees with `q` wherever a flag holds. -/
theorem fake_flag_code {a p : (R).Dom (.upper root) P} (hf : SFlag (R) (pr (R) a))
    (hc : SCode (R) (pr (R) p) (pr (R) a)) {z : C} (l : O.W₀ ⟶ z)
    (hl : At (R) (pr (R) a) (Site.cross PJ l)) :
    At (R) (pr (R) p) (Site.cross PJ l) ↔ At O (pr O q) l := by
  by_cases hz : SNR O z
  · let r : RecW O q := ⟨⟨z, l⟩, false, hz, fun h => absurd h Bool.false_ne_true⟩
    have old := oldAt_of_flag (a := pr (R) a) ⟨fake_flag_old M hf, hf.2.1⟩ r hl
    have hrp := atSource_rec M old p
    by_cases hql : At O (pr O q) l
    · exact iff_of_true (hrp.1 (hc.2.1 _ _ (kinds_single M old hql))) hql
    · exact iff_of_false (fun h => hc.2.2 _ _ (kinds_paired M old hql).1 (hrp.2 h)) hql
  · have : ¬ At (R) (pr (R) p) (Site.cross PJ l) := fun hp =>
      hz ((snr_lower PJ O root (𝟙 O.W₀) M l).1 (hc.1 _ _ ⟨hl, hp⟩))
    exact iff_of_false this (fun h => hz (hq z l h))

include M hq in
/-- Below a flagged old world, a coded proposition is the recorded one. -/
theorem fake_flag_transport {a p : (R).Dom (.upper root) P} (hf : SFlag (R) (pr (R) a))
    (hc : SCode (R) (pr (R) p) (pr (R) a)) {z : C} (l : O.W₀ ⟶ z)
    (hl : At (R) (pr (R) a) (Site.cross PJ l)) :
    ((R).inner P).map (Site.cross PJ l) p = (O.inner P).map l q := by
  change (O.inner P).map l (lowerPart PJ O root (𝟙 O.W₀) p) = _
  apply O.incl_injective RTy.t z
  change pr O _ = pr O _
  erw [pr_map, pr_map]
  ext ⟨V, ⟨⟩, l'⟩
  change At O (pr O (lowerPart PJ O root (𝟙 O.W₀) p)) (l ≫ l') ↔ At O (pr O q) (l ≫ l')
  exact fake_flag_code M hq hf hc (l ≫ l') (hf.2.1 _ _ hl (.lower V) (Site.down PJ l'))

/-! ### The Reading Lemma -/


/-- The rows of a closed tester at a lower world are its old rows. -/
theorem tester_lower (G : Term Sig [] (.rel Tst)) {z : C} (l : O.W₀ ⟶ z) (x : O.Dom z P) :
    (⟨.lower z, (x, PUnit.unit), Site.cross PJ l⟩ : Tuple (R).inner Tst (.upper root)) ∈
        (R).sem (𝟙 _) G .nil ↔
      (⟨z, (x, PUnit.unit), 𝟙 z⟩ : Tuple O.inner Tst z) ∈ O.sem l G .nil := by
  let c : Site.upper (π := PJ) root ⟶ .lower z := Site.cross PJ l
  have push : (R).sem c G .nil = Intension.map (R).inner c ((R).sem (𝟙 _) G .nil) := by
    have := (R).sem_push (𝟙 _) G .nil c
    erw [Category.id_comp] at this
    exact this
  have step : (⟨.lower z, (x, PUnit.unit), c⟩ : Tuple (R).inner Tst (.upper root)) ∈
      (R).sem (𝟙 _) G .nil ↔
      (⟨.lower z, (x, PUnit.unit), 𝟙 _⟩ : Tuple (R).inner Tst (.lower z)) ∈ (R).sem c G .nil := by
    rw [push]
    show _ ↔ (⟨.lower z, (x, PUnit.unit), c ≫ 𝟙 _⟩ : Tuple (R).inner Tst (.upper root)) ∈
      (R).sem (𝟙 _) G .nil
    simp only [Category.comp_id]
  refine step.trans ?_
  have := mem_lower PJ O root (𝟙 O.W₀) (ρ := Tst) l G (x, PUnit.unit)
  erw [Category.id_comp] at this
  exact this

theorem holds_tester (G : Term Sig [] (.rel Tst)) (d : Term Sig [] P)
    (hd : O.sem (𝟙 _) d .nil = pr O q) {z : C} (l : O.W₀ ⟶ z) :
    O.Holds l (.app G d) .nil ↔
      (⟨z, ((O.inner P).map l q, PUnit.unit), 𝟙 z⟩ : Tuple O.inner Tst z) ∈ O.sem l G .nil := by
  refine O.holds_app l .nil G d ?_
  change pr O _ = _
  rw [pr_map, ← hd]
  have := O.sem_push (𝟙 _) d .nil l
  rw [Category.id_comp] at this
  exact this.symm

include M hw hq in
/-- The Reading Lemma: at the root of `O⟨q⟩`, `QG` says that `G` fails of `q` at some
old world. -/
theorem reading (G : Term Sig [] (.rel Tst)) (d : Term Sig [] P)
    (hd : O.sem (𝟙 _) d .nil = pr O q) :
    (R).HoldsSentence (.app op G) ↔ ∃ (z : C) (l : O.W₀ ⟶ z), ¬ O.Holds l (.app G d) .nil := by
  have MR : (R).IsModel := isModel_layer PJ O root (𝟙 O.W₀) M
  unfold Premodel.HoldsSentence
  rw [holds_app_op (R) MR]
  constructor
  · rintro ⟨-, a, hf, p, hc, V, k, hak, hrej⟩
    cases V with
    | upper x => exact absurd hak (fake_flag_old M hf x k)
    | lower z =>
      refine ⟨z, k, fun h => hrej ?_⟩
      let k' : O.W₀ ⟶ z := k
      have e := fake_flag_transport M hq hf hc k' hak
      change (⟨.lower z, (((R).inner P).map (Site.cross PJ k) p, PUnit.unit), Site.cross PJ k⟩ :
        Tuple (R).inner Tst (.upper root)) ∈ (R).sem (𝟙 _) G .nil
      rw [e]
      exact (tester_lower (O := O) (q := q) G k' _).2 ((holds_tester G d hd k').1 h)
  · rintro ⟨z, l, fail⟩
    refine ⟨snr_upper M (𝟙 O.W₀) (thin O q) (fun x _ h => le_root (leOfHom h)),
      genuine M, flag_genuine M hw, qhat (q := q), code_genuine M hw hq, .lower z, Site.cross PJ l,
      genuine_cross M l, fun h => fail ?_⟩
    exact (holds_tester G d hd l).2 ((tester_lower G l _).1 h)

end
end Classicism.Meta.StrongPossibility.ParamFree
