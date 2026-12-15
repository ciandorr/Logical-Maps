import Classicism.Results.Other.Witnesses
import Classicism.Coalesced.StonePossibilismTerms
import Classicism.Coalesced.StoneCatalogueModel
import Classicism.Tools.Coerce

/-!
# Forcing Possibilism against Atomlessness (L5, 12 December 2026)

The record `atomlessness-incompatible-with-forcing-possibilism`. Forcing (Mathematical)
Possibilism is the map's schema `revisedMP` (`Coalesced/StoneCatalogueModel.lean`): its
instance at a type `σ` is `StoneMP.MPAt σ`, that every small complete Boolean algebra on a
property of type `σ → t` is represented by the propositions entailing some proposition.

The record's proof, at `σ = t`. The two-element algebra `B₂ := λp. p = ⊥ ∨ p = ⊤`, ordered by
`≤` (`E₂`), is a complete Boolean algebra (`cba_two`): every subproperty has a supremum and an
infimum, and the joins, meets and complements are `∨`, `∧` and `¬`. It is small (`small_two`): a
subproperty `Y` of a property with at most two instances is never power-closed above a property it
is strictly larger than, since `Y` is nonempty (an empty `Y` embeds into everything), the power of
`∅` has one member and the power of a singleton two, and a part of `Y` with as many members as `Y`
is not smaller than `Y`. So Forcing Possibilism gives `p` and a bijection between `B₂` and the
propositions entailing `p`, which are then at most two. `p` is not `⊥` (there are two of them),
so `p` is possible, and Atomlessness gives a possible `q` strictly below `p`: `⊥`, `q` and `p` are
three distinct propositions entailing `p`.

Claude Opus 5.5 (Anthropic), prompted by Cian Dorr (branch `cloud/l5-arithmetic-analysis`).
-/

namespace Classicism

namespace L5Forcing

open Paper StoneMP

/-! ### The two-element algebra -/

/-- `B₂ := λp. p = ⊥ ∨ p = ⊤`. -/
def B2 (p : Prop) : Prop := p = False ∨ p = True

/-- Its order, `≤` on `B₂`. -/
def E2 (p q : Prop) : Prop := B2 p ∧ B2 q ∧ p ≤ q

theorem b2_false : B2 False := Or.inl rfl
theorem b2_true : B2 True := Or.inr rfl

theorem b2_or (a b : Prop) (ha : B2 a) (hb : B2 b) : B2 (a ∨ b) :=
  ha.elim
    (fun e => Eq.mpr (congrArg (fun x => B2 (x ∨ b)) e) (Eq.mpr (congrArg B2 (false_or_eq b)) hb))
    (fun e => Eq.mpr (congrArg (fun x => B2 (x ∨ b)) e)
      (Eq.mpr (congrArg B2 (true_or_eq b)) b2_true))

theorem b2_and (a b : Prop) (ha : B2 a) (hb : B2 b) : B2 (a ∧ b) :=
  ha.elim
    (fun e => Eq.mpr (congrArg (fun x => B2 (x ∧ b)) e)
      (Eq.mpr (congrArg B2 (false_and_eq b)) b2_false))
    (fun e => Eq.mpr (congrArg (fun x => B2 (x ∧ b)) e) (Eq.mpr (congrArg B2 (true_and_eq b)) hb))

theorem b2_not (a : Prop) (ha : B2 a) : B2 (¬ a) :=
  ha.elim
    (fun e => Eq.mpr (congrArg (fun x => B2 (¬ x)) e) (Eq.mpr (congrArg B2 not_false_eq) b2_true))
    (fun e => Eq.mpr (congrArg (fun x => B2 (¬ x)) e) (Eq.mpr (congrArg B2 not_true_eq) b2_false))

/-- `a ≤ y` and `b ≤ y` give `a ∨ b ≤ y`. -/
theorem or_le_prop (a b y : Prop) (ha : a ≤ y) (hb : b ≤ y) : (a ∨ b) ≤ y :=
  (le_iff_prop _ _).2 (modal_K _ _ (modal_K _ _
    (nec% (fun (f : a → y) (g : b → y) (h : a ∨ b) => h.elim f g))
    ((le_iff_prop _ _).1 ha)) ((le_iff_prop _ _).1 hb))

theorem partialOrder_two : PartialOrderOn B2 E2 :=
  ⟨fun _ _ h => ⟨h.1, h.2.1⟩, fun x hx => ⟨hx, hx, le_refl_prop x⟩,
    fun x y h₁ h₂ => le_antisymm_prop x y h₁.2.2 h₂.2.2,
    fun x y z h₁ h₂ => ⟨h₁.1, h₂.2.1, le_trans_prop x y z h₁.2.2 h₂.2.2⟩⟩

/-- `a ∨ b` is the join of `a` and `b` in `B₂`. -/
theorem joins_or (a b : Prop) (ha : B2 a) (hb : B2 b) : Joins B2 E2 a b (a ∨ b) :=
  ⟨b2_or a b ha hb,
    fun x hx => hx.elim
      (fun e => Eq.mpr (congrArg (fun u => E2 u (a ∨ b)) e)
        ⟨ha, b2_or a b ha hb, le_or_left_prop a b⟩)
      (fun e => Eq.mpr (congrArg (fun u => E2 u (a ∨ b)) e)
        ⟨hb, b2_or a b ha hb, le_or_right_prop a b⟩),
    fun y hy h => ⟨b2_or a b ha hb, hy,
      or_le_prop a b y (h a (Or.inl rfl)).2.2 (h b (Or.inr rfl)).2.2⟩⟩

/-- `a ∧ b` is the meet of `a` and `b` in `B₂`. -/
theorem meets_and (a b : Prop) (ha : B2 a) (hb : B2 b) : Meets B2 E2 a b (a ∧ b) :=
  ⟨b2_and a b ha hb,
    fun x hx => hx.elim
      (fun e => Eq.mpr (congrArg (fun u => E2 (a ∧ b) u) e)
        ⟨b2_and a b ha hb, ha, and_le_left_prop a b⟩)
      (fun e => Eq.mpr (congrArg (fun u => E2 (a ∧ b) u) e)
        ⟨b2_and a b ha hb, hb, and_le_right_prop a b⟩),
    fun y hy h => ⟨hy, b2_and a b ha hb,
      le_and_prop y a b (h a (Or.inl rfl)).2.2 (h b (Or.inr rfl)).2.2⟩⟩

/-- Suprema in `B₂` are unique. -/
theorem sup_unique (X : Prop → Prop) (s t : Prop) (hs : Supremum B2 E2 X s)
    (ht : Supremum B2 E2 X t) : s = t :=
  le_antisymm_prop s t (hs.2.2 t ht.1 ht.2.1).2.2 (ht.2.2 s hs.1 hs.2.1).2.2

/-- Infima in `B₂` are unique. -/
theorem inf_unique (X : Prop → Prop) (s t : Prop) (hs : Infimum B2 E2 X s)
    (ht : Infimum B2 E2 X t) : s = t :=
  le_antisymm_prop s t (ht.2.2 s hs.1 hs.2.1).2.2 (hs.2.2 t ht.1 ht.2.1).2.2

/-- Every subproperty of `B₂` has a supremum: `⊤` if it has `⊤`, else `⊥`. -/
theorem sup_exists (X : Prop → Prop) (hX : ∀ x, X x → B2 x) : ∃ s, Supremum B2 E2 X s :=
  (em (X True)).elim
    (fun hT => ⟨True, b2_true, fun x hx => ⟨hX x hx, b2_true, le_top_prop x⟩,
      fun y _ h => h True hT⟩)
    (fun hT => ⟨False, b2_false,
      fun x hx => (hX x hx).elim
        (fun e => ⟨hX x hx, b2_false, Eq.mpr (congrArg (fun u => u ≤ False) e) (le_refl_prop False)⟩)
        (fun e => absurd (Eq.mp (congrArg X e) hx) hT),
      fun y hy _ => ⟨b2_false, hy, bot_le_prop y⟩⟩)

/-- Every subproperty of `B₂` has an infimum: `⊥` if it has `⊥`, else `⊤`. -/
theorem inf_exists (X : Prop → Prop) (hX : ∀ x, X x → B2 x) : ∃ s, Infimum B2 E2 X s :=
  (em (X False)).elim
    (fun hF => ⟨False, b2_false, fun x hx => ⟨b2_false, hX x hx, bot_le_prop x⟩,
      fun y _ h => h False hF⟩)
    (fun hF => ⟨True, b2_true,
      fun x hx => (hX x hx).elim
        (fun e => absurd (Eq.mp (congrArg X e) hx) hF)
        (fun e => ⟨b2_true, hX x hx, Eq.mpr (congrArg (fun u => True ≤ u) e) (le_refl_prop True)⟩),
      fun y hy _ => ⟨hy, b2_true, le_top_prop y⟩⟩)

theorem distributive_two : DistributiveOn B2 E2 := fun x y z j l r s hx hy hz hj hl hr hs => by
  have ej : j = (y ∨ z) := sup_unique _ _ _ hj (joins_or y z hy hz)
  have hjB : B2 j := hj.1
  have el : l = (x ∧ j) := inf_unique _ _ _ hl (meets_and x j hx hjB)
  have er : r = (x ∧ y) := inf_unique _ _ _ hr (meets_and x y hx hy)
  have es : s = (x ∧ z) := inf_unique _ _ _ hs (meets_and x z hx hz)
  have h := joins_or (x ∧ y) (x ∧ z) (b2_and x y hx hy) (b2_and x z hx hz)
  rw [← and_or_distrib_eq, ← ej, ← el, ← er, ← es] at h
  exact h

/-- **The two-element algebra is a complete Boolean algebra.** -/
theorem cba_two : CBA B2 E2 :=
  ⟨partialOrder_two, sup_exists, inf_exists, distributive_two, False, True,
    ⟨b2_false, b2_true, fun x hx => ⟨⟨b2_false, hx, bot_le_prop x⟩, ⟨hx, b2_true, le_top_prop x⟩⟩⟩,
    fun x hx => ⟨¬ x, b2_not x hx,
      Eq.mpr (congrArg (fun u => Meets B2 E2 x (¬ x) u) (and_not_self_eq x).symm)
        (meets_and x (¬ x) hx (b2_not x hx)),
      Eq.mpr (congrArg (fun u => Joins B2 E2 x (¬ x) u) (em_eq x).symm)
        (joins_or x (¬ x) hx (b2_not x hx))⟩⟩

/-! ### The two-element algebra is small -/

section small
variable {σ η : Type} [Ty σ] [Ty η]

/-- An empty property embeds into anything. -/
theorem embeds_of_empty (Y : σ → Prop) (H : η → Prop) (hY : ∀ y, ¬ Y y) : Embeds Y H :=
  ⟨fun _ _ => False, ⟨⟨fun _ _ h => h.elim, fun x hx => (hY x hx).elim, fun _ _ _ h => h.elim⟩,
    fun _ _ _ h => h.elim⟩⟩

/-- A property embeds into any property including it. -/
theorem embeds_of_sub (Y C : σ → Prop) (h : ∀ y, Y y → C y) : Embeds Y C :=
  ⟨fun u v => Y u ∧ u = v,
    ⟨⟨fun x y hxy => ⟨hxy.1, Eq.mp (congrArg C hxy.2) (h x hxy.1)⟩,
      fun x hx => ⟨x, h x hx, hx, rfl⟩,
      fun _ _ _ h₁ h₂ => h₁.2.symm.trans h₂.2⟩,
    fun _ _ _ h₁ h₂ => h₁.2.trans h₂.2.symm⟩⟩

/-- A part of `Y` including `Y` is not smaller than it. -/
theorem not_smaller_of_sub (Y C : σ → Prop) (h : ∀ y, Y y → C y) : ¬ Smaller C Y :=
  fun hs => hs.2 (embeds_of_sub Y C h)

end small

theorem false_ne_true : False ≠ True := fun h => Eq.mpr h trivial

/-- A possible proposition is not `⊥`. -/
theorem ne_false_of_dia' (p : Prop) : ◇ p → p ≠ False := fun hd e =>
  not_dia_of_box_not p (Eq.mpr (congrArg (fun q : Prop => □ (¬ q)) e)
    (nec% (fun (h : False) => h))) hd

/-- Two members of `B₂` that differ are `⊥` and `⊤`, in some order. -/
theorem b2_both (Y : Prop → Prop) (a b : Prop) (hYa : Y a) (hYb : Y b) (ha : B2 a) (hb : B2 b)
    (hab : a ≠ b) : Y False ∧ Y True :=
  ha.elim
    (fun ea => hb.elim (fun eb => absurd (ea.trans eb.symm) hab)
      (fun eb => ⟨Eq.mp (congrArg Y ea) hYa, Eq.mp (congrArg Y eb) hYb⟩))
    (fun ea => hb.elim
      (fun eb => ⟨Eq.mp (congrArg Y eb) hYb, Eq.mp (congrArg Y ea) hYa⟩)
      (fun eb => absurd (ea.trans eb.symm) hab))

/-- A part `Y` of `B₂` with both members is not power-closed: the power of `{⊥}` would be a
part of `Y` with two members, so all of `Y`, and not smaller than it. -/
theorem not_powerClosed_both (Y : Prop → Prop) (hYB : ∀ y, Y y → B2 y) (hPC : PowerClosed Y)
    (hboth : Y False ∧ Y True) : False :=
  have hA : ∀ a, (fun u : Prop => u = False) a → Y a :=
    fun a ha => Eq.mpr (congrArg Y ha) hboth.1
  have hsm : Smaller (fun u : Prop => u = False) Y :=
    ⟨embeds_of_sub _ _ hA, fun ⟨F, hF⟩ =>
      match hF.1.2.1 False hboth.1, hF.1.2.1 True hboth.2 with
      | ⟨u₁, hu₁, hF₁⟩, ⟨_, hu₂, hF₂⟩ =>
        false_ne_true (hF.2 False True u₁ hF₁
          (Eq.mp (congrArg (F True) (hu₂.trans hu₁.symm)) hF₂))⟩
  match hPC _ hA hsm with
  | ⟨C, hCY, hCs, R, hR⟩ =>
    match hR.2.2 (fun u => ¬ (u = u)) (fun _ h => (h rfl).elim),
      hR.2.2 (fun u => u = False) (fun _ h => h) with
    | ⟨c₁, hc₁, hR₁⟩, ⟨c₂, hc₂, hR₂⟩ =>
      have h₂ : R c₂ False := (hR₂ False).2 rfl
      have hne : c₁ ≠ c₂ := fun e =>
        (hR₁ False).1 (Eq.mpr (congrArg (fun c => R c False) e) h₂) rfl
      have hCb := b2_both C c₁ c₂ hc₁ hc₂ (hYB c₁ (hCY c₁ hc₁)) (hYB c₂ (hCY c₂ hc₂)) hne
      not_smaller_of_sub Y C (fun y hy => (hYB y hy).elim
        (fun e => Eq.mpr (congrArg C e) hCb.1) (fun e => Eq.mpr (congrArg C e) hCb.2)) hCs

/-- A part `Y` of `B₂` with one member `y₀` is not power-closed: the power of `∅` would be a
nonempty part of `Y`, so all of `Y`. -/
theorem not_powerClosed_one (Y : Prop → Prop) (y₀ : Prop) (hy₀ : Y y₀) (hPC : PowerClosed Y)
    (hone : ∀ y, Y y → y = y₀) : False :=
  have hsm : Smaller (fun u : Prop => ¬ (u = u)) Y :=
    ⟨embeds_of_empty _ _ (fun _ h => h rfl), fun ⟨_, hF⟩ =>
      match hF.1.2.1 y₀ hy₀ with
      | ⟨_, h, _⟩ => h rfl⟩
  match hPC _ (fun _ h => (h rfl).elim) hsm with
  | ⟨C, hCY, hCs, _, hR⟩ =>
    match hR.2.2 (fun u : Prop => ¬ (u = u)) (fun _ h => h) with
    | ⟨c, hc, _⟩ =>
      not_smaller_of_sub Y C (fun y hy =>
        Eq.mpr (congrArg C ((hone y hy).trans (hone c (hCY c hc)).symm)) hc) hCs

/-- **The two-element algebra is small.** -/
theorem small_two : Small B2 := fun ⟨Y, hYB, hHY, hPC⟩ =>
  (em (∃ y, Y y)).elim
    (fun ⟨y₀, hy₀⟩ => (em (Y False ∧ Y True)).elim
      (fun hboth => not_powerClosed_both Y hYB hPC hboth)
      (fun hnot => not_powerClosed_one Y y₀ hy₀ hPC fun y hy =>
        (em (y = y₀)).elim id fun hne =>
          absurd (b2_both Y y y₀ hy hy₀ (hYB y hy) (hYB y₀ hy₀) hne) hnot))
    (fun hne => hHY.2 (embeds_of_empty _ _ (fun y hy => hne ⟨y, hy⟩)))

/-! ### At most two propositions entail `p`, against Atomlessness -/

/-- Of three propositions each `a` or `b`, two are the same. -/
theorem three_of_two (a b x y z : Prop) (hx : x = a ∨ x = b) (hy : y = a ∨ y = b)
    (hz : z = a ∨ z = b) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : False :=
  hx.elim
    (fun ex => hy.elim (fun ey => hxy (ex.trans ey.symm))
      (fun ey => hz.elim (fun ez => hxz (ex.trans ez.symm)) (fun ez => hyz (ey.trans ez.symm))))
    (fun ex => hy.elim
      (fun ey => hz.elim (fun ez => hyz (ey.trans ez.symm)) (fun ez => hxz (ex.trans ez.symm)))
      (fun ey => hxy (ex.trans ey.symm)))

/-- What entails a necessarily false proposition is `⊥`. -/
theorem false_of_below_box_not (p q : Prop) (h : Below p q) (hn : □ (¬ p)) : q = False :=
  cast (box_not_eq q) (modal_K _ _ (modal_K _ _
    (nec% (fun (f : q → p) (g : ¬ p) (hq : q) => g (f hq))) h) hn)

/-- **Forcing Possibilism at `t` and Atomlessness are incompatible.** -/
theorem mp_atomlessness_contra : MPAt Prop → P.Atomlessness → False := fun mp al =>
  match mp B2 E2 cba_two small_two with
  | ⟨p, I, ⟨⟨⟨hmap, htot, hfun⟩, hinj⟩, ⟨_, hsurj⟩⟩, _⟩ =>
    match htot False b2_false, htot True b2_true with
    | ⟨a, _, hIa⟩, ⟨b, _, hIb⟩ =>
      -- what entails `p` is `a` or `b`
      have two : ∀ q, Below p q → q = a ∨ q = b := fun q hq =>
        match hsurj q hq with
        | ⟨x, hx, hIx⟩ => hx.elim
          (fun e => Or.inl (hfun False q a (Eq.mp (congrArg (fun u => I u q) e) hIx) hIa))
          (fun e => Or.inr (hfun True q b (Eq.mp (congrArg (fun u => I u q) e) hIx) hIb))
      have hab : a ≠ b := fun e =>
        false_ne_true (hinj False True a hIa (Eq.mpr (congrArg (I True) e) hIb))
      have hbf : Below p False := nec% (fun (h : False) => h.elim)
      have hbp : Below p p := nec% (fun (h : p) => h)
      have hdp : ◇ p := (em (◇ p)).elim id fun hn =>
        have hnp : □ (¬ p) := box_not_of_not_dia p hn
        have ha : a = False := false_of_below_box_not p a (hmap False a hIa).2 hnp
        have hb : b = False := false_of_below_box_not p b (hmap True b hIb).2 hnp
        absurd (ha.trans hb.symm) hab
      match al p hdp with
      | ⟨q, hdq, hle, hne⟩ =>
        three_of_two a b False q p (two False hbf)
          (two q ((le_iff_prop q p).1 hle)) (two p hbp)
          (fun e => ne_false_of_dia' q hdq e.symm) (fun e => ne_false_of_dia' p hdp e.symm) hne

end L5Forcing

#classicism_derive Classicism.L5Forcing.cba_two
#classicism_derive Classicism.L5Forcing.not_powerClosed_both
#classicism_derive Classicism.L5Forcing.not_powerClosed_one
#classicism_derive Classicism.L5Forcing.small_two
#classicism_derive Classicism.L5Forcing.mp_atomlessness_contra

end Classicism

namespace Classicism.Meta

open AxiomSet

/-- The pure reading of a pure term is the term itself. -/
theorem Term.ofPure_pure : ∀ {Γ : Ctx} {σ : Ty} (t : Term Signature.pure Γ σ),
    Term.ofPure (Sig := Signature.pure) t = t
  | _, _, .var _ => rfl
  | _, _, .const c => nomatch c
  | _, _, .app f a => by rw [Term.ofPure_app, Term.ofPure_pure f, Term.ofPure_pure a]
  | _, _, .lam b => by rw [Term.ofPure_lam, Term.ofPure_pure b]
  | _, _, .and | _, _, .or | _, _, .not | _, _, .all _ | _, _, .ex _ | _, _, .eq _
  | _, _, .constR _ | _, _, .negR _ | _, _, .andR _ | _, _, .orR _ | _, _, .coextR _
  | _, _, .boxR _ | _, _, .inclR _ => rfl

/-- Forcing Possibilism at a signature includes its pure schema read there. -/
theorem ofPure_revisedMP_subset {Sig : Signature} :
    AxiomSet.ofPure (Coalesced.StoneFan.CatalogueModel.revisedMP Signature.pure) ⊆
      Coalesced.StoneFan.CatalogueModel.revisedMP Sig := by
  rintro a ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩
  exact ⟨σ, hσ, by rw [Term.ofPure_pure]⟩

-- The derivation of `L5Forcing.mp_atomlessness_contra`, moved to the quoted schema's sentence.
#classicism_coerce Classicism.Meta.mp_atomlessness_contra_quoted :=
  Classicism.L5Forcing.mp_atomlessness_contra.derivable to
  Term.imp (StoneMP.MPAt.term (.rel .t)) (Term.neg P.Atomlessness.quoted)

/-- **`atomlessness-incompatible-with-forcing-possibilism`**, in the pure language: Forcing
Possibilism at `t` and Atomlessness are inconsistent (`L5Forcing.mp_atomlessness_contra`). -/
theorem atomlessness_revisedMP_inconsistent :
    ¬ Consistent (P.Atomlessness.schema ∪
      Coalesced.StoneFan.CatalogueModel.revisedMP Signature.pure) := fun hc =>
  have hE : P.Atomlessness.schema ∪ Coalesced.StoneFan.CatalogueModel.revisedMP Signature.pure ⟹
      single (StoneMP.MPAt.term (.rel .t)) ∪ single P.Atomlessness.quoted :=
    Entails.union
      (fun a ha => Theorem.ax (Or.inr ⟨.rel .t, by decide, by
        rw [show a = StoneMP.MPAt.term (.rel .t) from ha, Term.ofPure_pure]⟩))
      (fun a ha => Theorem.ax (Or.inl ha))
  not_consistent_of_imp_neg mp_atomlessness_contra_quoted (Consistent.of_entails hE hc)

end Classicism.Meta
