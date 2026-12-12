import Classicism.Results.Records.Atoms
import Classicism.Results.Records.Choice
import Classicism.Results.Records.Comprehension
import Classicism.Principles.Rigidity
import Classicism.Principles.Infinity
import Classicism.Background.FinitePower
import Classicism.Certified.Analysis

/-!
# Proofs of map records: rigidity, choice and finiteness (L4, 11–12 December 2026)

Shallow proofs of records that had Lean statements but no proofs, added on branch
`cloud/l4-older-results` (Claude Opus 5.5 (Anthropic), prompted by Cian Dorr):

- `barcan-and-axiom-of-infinity-t-incompatible-with-finite-weak-rigidity` and
  `necessary-barcan-and-axiom-of-infinity-t-incompatible-with-finite-rigidity`: BF (`□`BF) at
  `t` makes `λp. ⊤` weakly rigid (rigid), Finite (Weak) Rigidity at `t` makes it finite, and the
  Axiom of Infinity at `t` says it is not;
- `self-atomicity-zorn-and-weak-rigid-comprehension-imply-intensional-choice`: the maximal
  antichain of self-atoms of the write-up, by Zorn's Lemma at `(σt)t`;
- `necessary-self-atomicity-necessary-transversal-choice-and-necessary-weak-rigid-comprehension-imply-necessary-intensional-choice`:
  the last, with Transversal Choice for Zorn (`transversal_choice_r_implies_zorn_r`), necessitated.

The conventions are in `Results/Records.lean`; the certificates in `MapL4.lean`.
-/

namespace Classicism.Proofs
open Classicism.P Classicism.Paper

/-! ## BF, the Axiom of Infinity at `t` and Finite Rigidity -/

/-- `barcan-and-axiom-of-infinity-t-incompatible-with-finite-weak-rigidity`: BF at `t` makes
`λp. ⊤` weakly rigid (`P.Barcan.to_universalWeaklyRigid`), Finite Weak Rigidity at `t` makes it
finite, and the Axiom of Infinity at `t` denies that. -/
theorem barcan_and_axiom_of_infinity_t_incompatible_with_finite_weak_rigidity :
    BarcanT → AxiomOfInfinityT → FiniteWeakRigidity Prop → False := fun bf ai fwr =>
  ai (fwr _ (P.Barcan.to_universalWeaklyRigid bf))

/-- `necessary-barcan-and-axiom-of-infinity-t-incompatible-with-finite-rigidity`: `□`BF at `t`
makes `λp. ⊤` rigid (`P.NecBarcan.to_universalRigid`), Finite Rigidity at `t` makes it finite,
and the Axiom of Infinity at `t` denies that. -/
theorem necessary_barcan_and_axiom_of_infinity_t_incompatible_with_finite_rigidity :
    NecBarcanT → AxiomOfInfinityT → FiniteRigidity Prop → False := fun nbf ai fr =>
  ai (fr _ (P.NecBarcan.to_universalRigid nbf))

/-! ## Self-Atomicity, Zorn's Lemma and Weak Rigid Comprehension

The write-up of `self-atomicity-zorn-and-weak-rigid-comprehension-imply-intensional-choice`:
the antichains of self-atoms below `F` (any two members identical or incompatible), ordered by
inclusion with every non-antichain put at the bottom, have a maximal member by Zorn's Lemma; a
weakly rigid coextension of it selects, at every world, at most one self-atom below `F` that is
instantiated, and maximality and Self-Atomicity make one necessarily instantiated. -/

section selfAtomZorn
variable {σ : Type} [Ty σ]

/-- `Y` and `Y'` are incompatible: not possibly both instantiated. -/
def SAIncomp (Y Y' : σ → Prop) : Prop := □ (¬ ((∃ y, Y y) ∧ ∃ z, Y' z))

/-- `A` is an antichain of self-atoms below `F`. -/
def SAAnti (F : σ → Prop) (A : (σ → Prop) → Prop) : Prop :=
  (∀ Y, A Y → SelfAtom Y ∧ Y ≤ F) ∧ ∀ Y Y', A Y → A Y' → Y = Y' ∨ SAIncomp Y Y'

/-- The preorder of the proof: `¬Anti(A) ∨ (Anti(B) ∧ A ⊆ B)`. -/
def SAR (F : σ → Prop) (A B : (σ → Prop) → Prop) : Prop :=
  ¬ SAAnti F A ∨ (SAAnti F B ∧ ∀ Y, A Y → B Y)

theorem sar_refl (F : σ → Prop) (A : (σ → Prop) → Prop) : SAR F A A :=
  (em (SAAnti F A)).elim (fun g => Or.inr ⟨g, fun _ h => h⟩) Or.inl

theorem sar_trans (F : σ → Prop) (A B C : (σ → Prop) → Prop) (h₁ : SAR F A B)
    (h₂ : SAR F B C) : SAR F A C :=
  h₁.elim Or.inl fun ⟨gB, iAB⟩ => h₂.elim (fun n => (n gB).elim)
    fun ⟨gC, iBC⟩ => Or.inr ⟨gC, fun Y h => iBC Y (iAB Y h)⟩

/-- The empty family. -/
def SAEmpty : (σ → Prop) → Prop := fun _ => False

/-- `A` with `s` adjoined. -/
def SAAdd (A : (σ → Prop) → Prop) (s : σ → Prop) : (σ → Prop) → Prop := fun Y => A Y ∨ Y = s

/-- The empty family is an antichain. -/
theorem saanti_empty (F : σ → Prop) : SAAnti F SAEmpty :=
  ⟨fun _ h => h.elim, fun _ _ h => h.elim⟩

/-- The union of the antichains of a family. -/
def SAUnion (F : σ → Prop) (𝒳 : ((σ → Prop) → Prop) → Prop) : (σ → Prop) → Prop :=
  fun Y => ∃ A, 𝒳 A ∧ SAAnti F A ∧ A Y

/-- In an `SAR`-chain the union of the antichains is an antichain. -/
theorem saunion_anti (F : σ → Prop) (𝒳 : ((σ → Prop) → Prop) → Prop)
    (hc : TotalOrderOn (SAR F) 𝒳) : SAAnti F (SAUnion F 𝒳) :=
  ⟨fun Y ⟨_, _, g, h⟩ => g.1 Y h,
   fun Y Y' ⟨A, hA, g, h⟩ ⟨A', hA', g', h'⟩ =>
    (hc.2.2 A A' hA hA').elim
      (fun r => r.elim (fun n => (n g).elim) fun r => g'.2 Y Y' (r.2 Y h) h')
      (fun r => r.elim (fun n => (n g').elim) fun r => g.2 Y Y' h (r.2 Y' h'))⟩

/-- Every `SAR`-chain has an upper bound, the union of its antichains. -/
theorem sar_chain_bound (F : σ → Prop) (𝒳 : ((σ → Prop) → Prop) → Prop)
    (hc : TotalOrderOn (SAR F) 𝒳) : ∃ u, ∀ A, 𝒳 A → SAR F A u :=
  ⟨SAUnion F 𝒳, fun A hA => (em (SAAnti F A)).elim
    (fun g => Or.inr ⟨saunion_anti F 𝒳 hc, fun _ h => ⟨A, hA, g, h⟩⟩) Or.inl⟩

/-- An `SAR`-maximal family is an antichain: else it is below the empty antichain, which is
then below it. -/
theorem sar_max_anti (F : σ → Prop) (m : (σ → Prop) → Prop)
    (hm : ∀ B, SAR F m B → SAR F B m) : SAAnti F m :=
  (em (SAAnti F m)).elim id fun n =>
    ((hm SAEmpty (Or.inl n)).elim (fun n' => (n' (saanti_empty F)).elim)
      fun h => (n h.1).elim)

/-- A self-atom `s` below `F`, incompatible with every member of an `SAR`-maximal antichain,
contradicts maximality: adjoined to the antichain it gives an antichain, which maximality puts
inside the old one; so `s` is incompatible with itself, and so is not possibly instantiated. -/
theorem sar_max_absurd (F : σ → Prop) (m : (σ → Prop) → Prop)
    (hm : ∀ B, SAR F m B → SAR F B m) (s : σ → Prop) (hs : SelfAtom s) (hsF : s ≤ F)
    (hinc : ∀ Y, m Y → SAIncomp Y s ∧ SAIncomp s Y) : False :=
  have g := sar_max_anti F m hm
  have g' : SAAnti F (SAAdd m s) :=
    ⟨fun Y h => h.elim (g.1 Y) fun e => e ▸ ⟨hs, hsF⟩,
     fun Y Y' h h' => h.elim
       (fun hY => h'.elim (fun hY' => g.2 Y Y' hY hY')
          (fun e' => Or.inr (e' ▸ (hinc Y hY).1)))
       (fun e => h'.elim (fun hY' => Or.inr (e ▸ (hinc Y' hY').2))
          (fun e' => Or.inl (e.trans e'.symm)))⟩
  have hms : m s := ((hm _ (Or.inr ⟨g', fun _ h => Or.inl h⟩)).elim (fun n => (n g').elim)
    fun h => h.2 s (Or.inr rfl))
  have hself : □ (¬ ∃ z, s z) := modal_K _ _
    (nec% (fun (h : ¬ ((∃ y, s y) ∧ ∃ z, s z)) (hz : ∃ z, s z) => h ⟨hz, hz⟩)) (hinc s hms).1
  not_dia_of_box_not _ hself (dia_exists_of_ne_bot s hs.1)

/-- Incompatibility from the selection: if `R Y` persists and every instance of `s` is outside
the instantiated members of `R`, then `Y` and `s` are not both instantiated. -/
theorem incomp_of_outside (R : (σ → Prop) → Prop) (Y s : σ → Prop) :
    R Y → (∀ x, s x → ¬ ∃ Y', R Y' ∧ ∃ y, Y' y) → ¬ ((∃ y, Y y) ∧ ∃ z, s z) :=
  fun hR hs ⟨⟨y, hy⟩, ⟨z, hz⟩⟩ => hs z hz ⟨Y, hR, y, hy⟩

theorem incomp_of_outside' (R : (σ → Prop) → Prop) (Y s : σ → Prop) :
    R Y → (∀ x, s x → ¬ ∃ Y', R Y' ∧ ∃ y, Y' y) → ¬ ((∃ y, s y) ∧ ∃ z, Y z) :=
  fun hR hs ⟨⟨z, hz⟩, ⟨y, hy⟩⟩ => hs z hz ⟨Y, hR, y, hy⟩

/-- Where `F` is instantiated and no member of `R` is, `λx. Fx ∧ ¬∃Y. RY ∧ ∃Y` is
instantiated. -/
theorem outside_of_not (F : σ → Prop) (R : (σ → Prop) → Prop) :
    (∃ x, F x) → (∀ x, F x ∧ ¬ (∃ Y, R Y ∧ ∃ y, Y y) → False) → ∃ y, ∃ Y, R Y ∧ Y y :=
  fun ⟨x, hx⟩ h => (em (∃ Y, R Y ∧ ∃ y, Y y)).elim
    (fun ⟨Y, hY, y, hy⟩ => ⟨y, Y, hY, hy⟩) (fun n => (h x ⟨hx, n⟩).elim)

/-- `self-atomicity-zorn-and-weak-rigid-comprehension-imply-intensional-choice` (Cian Dorr's
idea, the maximal antichain of the write-up). -/
theorem self_atomicity_zorn_and_weak_rigid_comprehension_imply_intensional_choice :
    SelfAtomicity (σ → Prop) → Zorn ((σ → Prop) → Prop) →
      WeakRigidComprehension ((σ → Prop) → Prop) → IntensionalChoice σ := by
  intro sa zorn wrc F hF
  obtain ⟨m, hm⟩ := zorn (SAR F)
    ⟨⟨sar_refl F, sar_trans F⟩, fun 𝒳 hc => sar_chain_bound F 𝒳 hc⟩
  have g : SAAnti F m := sar_max_anti F m hm
  obtain ⟨R, ⟨hRp, hRi⟩, hco⟩ := wrc m
  have hco' : ∀ Y, R Y ↔ m Y := fun Y => (hco Y).symm
  -- (a) Necessarily, each member of `R` is below `F` and has at most one instance.
  have ha : □ (∀ Y, R Y → (∀ y, Y y → F y) ∧ (∀ y z, Y y → Y z → z = y)) :=
    hRi (λ Y ↦ (∀ y, Y y → F y) ∧ (∀ y z, Y y → Y z → z = y)) fun Y hY =>
      have hS := g.1 Y ((hco' Y).1 hY)
      modal_K _ _ (modal_K _ _
        (nec% (fun (h₁ : ∀ y, Y y → F y) (h₂ : Instantiated Y → Atom Y) =>
          (⟨h₁, unique_of_selfAtom Y h₂⟩ :
            (∀ y, Y y → F y) ∧ (∀ y z, Y y → Y z → z = y)))) ((le_iff _ _).1 hS.2)) hS.1.2
  -- (b) Necessarily, two members of `R` are identical or not both instantiated.
  have hb : □ (∀ a b, R a → R b → a = b ∨ ¬ ((∃ y, a y) ∧ ∃ z, b z)) :=
    box_pairs_of_weaklyInextensible R hRi _ fun a b ha hb =>
      (g.2 a b ((hco' a).1 ha) ((hco' b).1 hb)).elim
        (fun e => modal_K _ _
          (nec% (fun (h : a = b) => (Or.inl h : a = b ∨ ¬ ((∃ y, a y) ∧ ∃ z, b z))))
          (necessity_of_identity a b e))
        (fun hi => modal_K _ _
          (nec% (fun (h : ¬ ((∃ y, a y) ∧ ∃ z, b z)) =>
            (Or.inr h : a = b ∨ ¬ ((∃ y, a y) ∧ ∃ z, b z)))) hi)
  refine ⟨λ y ↦ ∃ Y, R Y ∧ Y y, ?_, ?_⟩
  · -- `G ≤ F`, from (a).
    exact le_of_box_incl (modal_K _ _
      (nec% (fun (H : ∀ Y, R Y → (∀ y, Y y → F y) ∧ (∀ y z, Y y → Y z → z = y)) (y : σ)
          (hy : ∃ Y, R Y ∧ Y y) => hy.elim fun Y ⟨hY, hYy⟩ => (H Y hY).1 y hYy)) ha)
  · -- `G` is necessarily instantiated, by maximality.
    have hex : □ (∃ y, ∃ Y, R Y ∧ Y y) := (em (□ (∃ y, ∃ Y, R Y ∧ Y y))).elim id fun hn => by
      exfalso
      -- the part of `F` outside the instantiated members of `R` is not bottom
      have hne : (λ x ↦ F x ∧ ¬ (∃ Y, R Y ∧ ∃ y, Y y)) ≠ Rel.bot (σ → Prop) := fun e => by
        have h₁ : □ (∀ x, F x ∧ ¬ (∃ Y, R Y ∧ ∃ y, Y y) → False) := by
          rw [show (∀ x, F x ∧ ¬ (∃ Y, R Y ∧ ∃ y, Y y) → False)
                = (∀ x : σ, Rel.bot (σ → Prop) x → False) from
              congrArg (λ (P : σ → Prop) ↦ ∀ x, P x → False) e]
          exact nec% (fun (x : σ) (h : False) => h)
        exact hn (modal_K _ _ (modal_K _ _ (nec% (outside_of_not F R)) hF) h₁)
      obtain ⟨s, hs, hsle⟩ := sa _ hne
      have hsF : s ≤ F := le_of_box_incl (modal_K _ _
        (nec% (fun (h : ∀ x, s x → F x ∧ ¬ (∃ Y, R Y ∧ ∃ y, Y y)) (x : σ) (hx : s x) =>
          (h x hx).1)) ((le_iff _ _).1 hsle))
      have hout : □ (∀ x, s x → ¬ ∃ Y', R Y' ∧ ∃ y, Y' y) := modal_K _ _
        (nec% (fun (h : ∀ x, s x → F x ∧ ¬ (∃ Y, R Y ∧ ∃ y, Y y)) (x : σ) (hx : s x) =>
          (h x hx).2)) ((le_iff _ _).1 hsle)
      exact sar_max_absurd F m hm s hs hsF fun Y hY =>
        have hRY : □ (R Y) := hRp Y ((hco' Y).2 hY)
        ⟨modal_K _ _ (modal_K _ _ (nec% (incomp_of_outside R Y s)) hRY) hout,
         modal_K _ _ (modal_K _ _ (nec% (incomp_of_outside' R Y s)) hRY) hout⟩
    -- Necessarily at most one instance: (b), then (a).
    have huniq : □ (∀ y z, (∃ Y, R Y ∧ Y y) → (∃ Y, R Y ∧ Y z) → z = y) :=
      modal_K _ _ (modal_K _ _
        (nec% (fun (H₁ : ∀ a b, R a → R b → a = b ∨ ¬ ((∃ y, a y) ∧ ∃ z, b z))
            (H₂ : ∀ Y, R Y → (∀ y, Y y → F y) ∧ (∀ y z, Y y → Y z → z = y)) (y z : σ)
            (hy : ∃ Y, R Y ∧ Y y) (hz : ∃ Y, R Y ∧ Y z) =>
          hy.elim fun a ⟨ha, hay⟩ => hz.elim fun b ⟨hb, hbz⟩ =>
            (H₁ a b ha hb).elim (fun e => (H₂ a ha).2 y z hay ((congrFun e z).mpr hbz))
              (fun hn => (hn ⟨⟨y, hay⟩, ⟨z, hbz⟩⟩).elim))) hb) ha
    exact modal_K _ _ (modal_K _ _
      (nec% (fun (h₁ : ∃ y, ∃ Y, R Y ∧ Y y)
          (h₂ : ∀ y z, (∃ Y, R Y ∧ Y y) → (∃ Y, R Y ∧ Y z) → z = y) =>
        (h₁.elim fun x hx => ⟨x, hx, fun y hy => h₂ x y hx hy⟩ :
          ∃ x, (∃ Y, R Y ∧ Y x) ∧ ∀ y, (∃ Y, R Y ∧ Y y) → y = x))) hex) huniq

/-- Self-Atomicity, Transversal Choice and Weak Rigid Comprehension give Intensional Choice:
the last record, with Zorn's Lemma at `(σt)t` from Transversal Choice at the two types
`transversal_choice_r_implies_zorn_r` uses. -/
theorem self_atomicity_transversal_choice_and_weak_rigid_comprehension_imply_intensional_choice :
    SelfAtomicity (σ → Prop) →
      TransversalChoice (((σ → Prop) → Prop) → Prop) →
      TransversalChoice ((((σ → Prop) → Prop) → Prop) → ((σ → Prop) → Prop) → Prop) →
      WeakRigidComprehension ((σ → Prop) → Prop) → IntensionalChoice σ :=
  fun sa tc₁ tc₂ wrc =>
    self_atomicity_zorn_and_weak_rigid_comprehension_imply_intensional_choice sa
      (transversal_choice_r_implies_zorn_r tc₁ tc₂) wrc

/-- `necessary-self-atomicity-necessary-transversal-choice-and-necessary-weak-rigid-comprehension-imply-necessary-intensional-choice`:
the last theorem, necessitated, and `K`. -/
theorem necessary_self_atomicity_necessary_transversal_choice_and_necessary_weak_rigid_comprehension_imply_necessary_intensional_choice :
    NecSelfAtomicity (σ → Prop) →
      NecTransversalChoice (((σ → Prop) → Prop) → Prop) →
      NecTransversalChoice ((((σ → Prop) → Prop) → Prop) → ((σ → Prop) → Prop) → Prop) →
      NecWeakRigidComprehension ((σ → Prop) → Prop) → NecIntensionalChoice σ :=
  fun h₁ h₂ h₃ h₄ => modal_K _ _ (modal_K _ _ (modal_K _ _ (modal_K _ _
    (nec% (self_atomicity_transversal_choice_and_weak_rigid_comprehension_imply_intensional_choice
      (σ := σ))) h₁) h₂) h₃) h₄

end selfAtomZorn

/-! ## Strong Atomicity at `t`, Rigid Comprehension and BF at relational types

The record's proof, in its three parts: (1) a rigid `A` coextensive with the strong atoms of
type `t` necessarily covers the truth and necessarily consists of propositions deciding every
proposition; (2) at a relational argument type `ρ`, below each such `w` every `X^{ρt}` is
necessarily coextensive with a rigid `P`, so, by BF at `ρ` and at `ρt`, Rigid Comprehension at
`ρt` is necessary; (3) Rigid Comprehension at `(σt)t` gives it at `σt`, through the haecceity
codes `λy. y = x`, a theorem of `C`, so necessary. -/

section strongAtomRC

/-- The step of (2): necessarily, if `w`, then `X` is coextensive with the rigid `P`. -/
theorem rc_below_satom {ρ : Type} [Rel ρ] (w : Prop) (X P Q : ρ → Prop) :
    (∀ z, P z → (w → X z)) → (∀ z, Q z → (w → ¬ X z)) → (∀ z, P z ∨ Q z) → Rigid P →
      w → ∃ Y : ρ → Prop, Rigid Y ∧ coext X Y :=
  fun h₁ h₂ h₃ hr hw => ⟨P, hr, fun z =>
    ⟨fun hx => (h₃ z).elim id (fun hq => (h₂ z hq hw hx).elim), fun hp => h₁ z hp hw⟩⟩

/-- Parts (1) and (2): Strong Atomicity at `t`, Rigid Comprehension at `t → t` and `ρt`, and BF
at `ρ` and `ρt` make Rigid Comprehension at `ρt` necessary. -/
theorem strong_atomicity_t_rigid_comprehension_barcan_relational_box {ρ : Type} [Rel ρ] :
    StrongAtomicityT → RigidComprehension (Prop → Prop) → RigidComprehension (ρ → Prop) →
      BarcanRelational ρ → BarcanRelational (ρ → Prop) → NecRigidComprehension (ρ → Prop) := by
  intro sa rcT rc bf₁ bf₂
  obtain ⟨A, hA, hco⟩ := rcT (λ w ↦ SAtom w)
  have hAwp : WeaklyPersistent A := box_elim hA.1
  have hAwi : WeaklyInextensible A := box_elim hA.2
  -- (1) necessarily some true proposition is an instance of `A`
  have hJ : □ (∃ w, A w ∧ w) := (em (□ (∃ w, A w ∧ w))).elim id fun hn => by
    exfalso
    obtain ⟨W, hW, hle⟩ := sa (¬ ∃ w, A w ∧ w) (dia_not_of_not_box _ hn)
    have hAW : A W := (hco W).1 hW
    have h₁ : □ (W → ∃ w, A w ∧ w) := modal_K _ _
      (nec% (fun (h : A W) (hw : W) => (⟨W, h, hw⟩ : ∃ w, A w ∧ w))) (hAwp W hAW)
    have h₂ : □ (W → ¬ W) := modal_K _ _ (modal_K _ _
      (nec% (fun (h₁ : W → ∃ w, A w ∧ w) (h₂ : W → ¬ ∃ w, A w ∧ w) (hw : W) =>
        (h₂ hw (h₁ hw)).elim : (W → ∃ w, A w ∧ w) → (W → ¬ ∃ w, A w ∧ w) → W → ¬ W))
      h₁) ((le_iff_prop _ _).1 hle)
    exact hW.1 (eq_false_of_le_neg W ((le_iff_prop _ _).2 h₂))
  -- (2) for each `X`, necessarily some rigid relation is coextensive with it
  have key : ∀ X : ρ → Prop, □ (∃ Y : ρ → Prop, Rigid Y ∧ coext X Y) := by
    intro X
    have hw : ∀ w, A w → □ (w → ∃ Y : ρ → Prop, Rigid Y ∧ coext X Y) := by
      intro w hAw
      have Dw := box_elim ((hco w).2 hAw).2
      obtain ⟨P, hP, hPco⟩ := rc (λ z ↦ w ≤ X z)
      obtain ⟨Q, hQ, hQco⟩ := rc (λ z ↦ w ≤ ¬ X z)
      have hP₁ : □ (∀ z, P z → (w → X z)) :=
        (box_elim hP.2) (λ z ↦ w → X z) (fun z hz => (le_iff_prop _ _).1 ((hPco z).2 hz))
      have hQ₁ : □ (∀ z, Q z → (w → ¬ X z)) :=
        (box_elim hQ.2) (λ z ↦ w → ¬ X z) (fun z hz => (le_iff_prop _ _).1 ((hQco z).2 hz))
      have hPQ : □ (∀ z, P z ∨ Q z) := bf₁ (λ z ↦ P z ∨ Q z) fun z => (Dw (X z)).elim
        (fun h => modal_K _ _ (nec% (fun (h : P z) => (Or.inl h : P z ∨ Q z)))
          (box_elim hP.1 z ((hPco z).1 h)))
        (fun h => modal_K _ _ (nec% (fun (h : Q z) => (Or.inr h : P z ∨ Q z)))
          (box_elim hQ.1 z ((hQco z).1 h)))
      exact modal_K _ _ (modal_K _ _ (modal_K _ _ (modal_K _ _
        (nec% (rc_below_satom w X P Q)) hP₁) hQ₁) hPQ) (rigid_necessary P hP)
    have hAll : □ (∀ w, A w → w → ∃ Y : ρ → Prop, Rigid Y ∧ coext X Y) :=
      hAwi (λ w ↦ w → ∃ Y : ρ → Prop, Rigid Y ∧ coext X Y) hw
    exact modal_K _ _ (modal_K _ _
      (nec% (fun (h₁ : ∀ w, A w → w → ∃ Y : ρ → Prop, Rigid Y ∧ coext X Y)
          (h₂ : ∃ w, A w ∧ w) => h₂.elim fun w hw => h₁ w hw.1 hw.2)) hAll) hJ
  exact bf₂ (λ X ↦ ∃ Y : ρ → Prop, Rigid Y ∧ coext X Y) key

/-- Haecceities are injective: `λy. y = a` and `λy. y = x` identical make `x = a`. -/
theorem haecceity_inj {σ : Type} [Ty σ] (a x : σ) :
    (λ y ↦ y = a) = (λ y ↦ y = x) → x = a := fun e => (congrFun e x).mpr rfl

/-- What holds of `a` holds of whatever has `a`'s haecceity. -/
theorem code_transport {σ : Type} [Ty σ] (Z : σ → Prop) (a : σ) :
    Z a → ∀ x, (λ y ↦ y = a) = (λ y ↦ y = x) → Z x :=
  fun hz x e => (haecceity_inj a x e) ▸ hz

/-- The pull-back of a weakly inextensible relation of codes, all of whose instances are codes,
along `x ↦ λy. y = x`, is weakly inextensible. -/
theorem pullback_weaklyInextensible {σ : Type} [Ty σ] (P : (σ → Prop) → Prop) :
    WeaklyInextensible P → (∀ H, P H → ∃ x, H = λ y ↦ y = x) →
      WeaklyInextensible (λ x ↦ P (λ y ↦ y = x)) := fun wi hc Z hZ => by
  have h₁ : □ (∀ H, P H → ∀ x, H = (λ y ↦ y = x) → Z x) :=
    wi (λ H ↦ ∀ x, H = (λ y ↦ y = x) → Z x) fun H hH => (hc H hH).elim fun a e => by
      subst e
      exact modal_K _ _ (nec% (code_transport Z a)) (hZ a hH)
  exact modal_K _ _ (nec% (fun (h : ∀ H, P H → ∀ x, H = (λ y ↦ y = x) → Z x) (x : σ)
    (hx : P (λ y ↦ y = x)) => h _ hx x rfl)) h₁

/-- The pull-back of a weakly persistent relation of codes is weakly persistent. -/
theorem pullback_weaklyPersistent {σ : Type} [Ty σ] (P : (σ → Prop) → Prop) :
    WeaklyPersistent P → WeaklyPersistent (λ x ↦ P (λ y ↦ y = x)) := fun h x hx =>
  h (λ y ↦ y = x) hx

/-- Part (3): Rigid Comprehension at `(σt)t` gives it at `σt`, through the haecceity codes. -/
theorem rigid_comprehension_of_codes {σ : Type} [Ty σ] :
    RigidComprehension ((σ → Prop) → Prop) → RigidComprehension (σ → Prop) := by
  intro rc X
  obtain ⟨P, hP, hco⟩ := rc (λ H ↦ ∃ x, H = (λ y ↦ y = x) ∧ X x)
  have hcode : □ (∀ H, P H → ∃ x, H = λ y ↦ y = x) :=
    (box_elim hP.2) (λ H ↦ ∃ x, H = λ y ↦ y = x) fun H hH => ((hco H).2 hH).elim
      fun x hx => modal_K _ _
        (nec% (fun (e : H = λ y ↦ y = x) => (⟨x, e⟩ : ∃ x, H = λ y ↦ y = x)))
        (necessity_of_identity _ _ hx.1)
  refine ⟨λ x ↦ P (λ y ↦ y = x),
    ⟨modal_K _ _ (nec% (pullback_weaklyPersistent P)) hP.1,
     modal_K _ _ (modal_K _ _ (nec% (pullback_weaklyInextensible P)) hP.2) hcode⟩,
    fun x => ⟨fun hx => (hco _).1 ⟨x, rfl, hx⟩, fun hp => ((hco _).2 hp).elim
      fun x' hx' => (haecceity_inj x x' hx'.1) ▸ hx'.2⟩⟩

/-- `strong-atomicity-t-rigid-comprehension-and-barcan-relational-imply-necessary-rigid-comprehension`,
at `σt`, its list form being the map's record at every relational type: parts (1) and (2) at
`ρ := σt`, then part (3) necessitated. -/
theorem strong_atomicity_t_rigid_comprehension_and_barcan_relational_imply_necessary_rigid_comprehension
    {σ : Type} [Ty σ] :
    StrongAtomicityT → RigidComprehension (Prop → Prop) →
      RigidComprehension ((σ → Prop) → Prop) → BarcanRelational (σ → Prop) →
      BarcanRelational ((σ → Prop) → Prop) → NecRigidComprehension (σ → Prop) :=
  fun sa rcT rc bf₁ bf₂ => modal_K _ _ (nec% (rigid_comprehension_of_codes (σ := σ)))
    (strong_atomicity_t_rigid_comprehension_barcan_relational_box (ρ := σ → Prop) sa rcT rc bf₁ bf₂)

end strongAtomRC

/-! ## Maximalism and `□`Finite Rigidity

The object-level step of `maximalist-distinctness-incompatible-with-necessary-finite-rigidity-r`:
under the Fregean Axiom, which is necessary if true, BF holds at `e`, so `□`BF does, and `λx. ⊤`
is rigid; with the Axiom of Infinity at `e` it is not finite. The full Henkin model on `ℕ`
satisfies both, so Finite Rigidity at `e` fails there (`MapL4.lean`). -/

/-- Under the Fregean Axiom, BF: what holds necessarily of each holds of all, and is then
necessary. -/
theorem fregean_barcan {σ : Type} [Ty σ] : FregeanAxiom → Barcan σ := fun hF X hX =>
  hF _ True ⟨fun _ => trivial, fun _ x => box_elim (hX x)⟩

/-- The Fregean Axiom and the Axiom of Infinity at `e` exclude Finite Rigidity at `e`. -/
theorem fregean_and_axiom_of_infinity_e_exclude_finite_rigidity :
    FregeanAxiom → AxiomOfInfinityE → FiniteRigidity e → False := fun hF ai fr =>
  ai (fr _ (P.NecBarcan.to_universalRigid (modal_K _ _ (nec% (fregean_barcan (σ := e)))
    (hF FregeanAxiom True ⟨fun _ => trivial, fun _ => hF⟩))))

/-! ## Finite (Weak) Rigidity, Tame Rigidity and the powers

By the Background's `internally-finite-rigid-power` (`Background/FinitePower.lean`): a weakly
rigid finite relation is rigid, and its two canonical powers are rigid. -/

section finitePowers
variable {σ : Type} [Ty σ]

/-- `finite-weak-rigidity-implies-tame-rigidity`: a weakly rigid relation is finite, and a weakly
rigid finite relation is rigid, being its rigid representative. -/
theorem finite_weak_rigidity_implies_tame_rigidity :
    FiniteWeakRigidity σ → TameRigidity (σ → Prop) := fun h F hF =>
  rigid_of_weaklyRigid_finite F hF (h F hF)

/-- `finite-rigidity-implies-rigid-power`: a rigid `F` is finite, and the rigid power of a
weakly rigid finite relation is rigid. -/
theorem finite_rigidity_implies_rigid_power :
    FiniteRigidity σ → RigidPower (σ → Prop) := fun h F hF =>
  (finite_rigid_power F (weaklyRigid_of_rigid hF) (h F hF)).2

/-- `finite-weak-rigidity-implies-weakly-rigid-power`: a weakly rigid `F` is finite, and its
weakly rigid power is its rigid power, which is rigid, so weakly rigid. -/
theorem finite_weak_rigidity_implies_weakly_rigid_power :
    FiniteWeakRigidity σ → WeaklyRigidPower (σ → Prop) := fun h F hF =>
  weaklyRigid_of_rigid (finite_weakly_rigid_power F hF (h F hF))

end finitePowers

/-! ## Finitude (December 2026)

`finitude-r` (`Principles/Rigidity.lean`, from `cloud/l1-principles`): `Finite(λx̄. ⊤)`, its
list form the map's principle. The records below are stated at `σ` (or at a relational `τ`)
and certified in list form. The key lemma is `finitude_not_istar`: Finitude at the type
`(σt)t` of the numbers counted at `σ` makes them finitely many, and then, by Dedekind
finiteness (`dedekind_finite`), successor is not injective on them or zero is a successor:
`I*_σ` fails. By `potential-infinity-forms` it follows that Finitude there excludes Potential
Infinity at `σ`, and that Finitude at `σ` is necessary (`finitude_box`): were `λx. ⊤` possibly
infinite, Potential Infinity would hold at `σ`. -/

section finitude
variable {σ : Type} [Ty σ]

/-- **Finitude at the type of the numbers excludes `I*_σ`**: the numbers counted at `σ` are a
finite property, which `Suc` maps injectively into itself, missing `𝟎`. -/
theorem finitude_not_istar : Finitude ((σ → Prop) → Prop) → IStar σ → False := fun h hI =>
  (dedekind_finite (λ n : (σ → Prop) → Prop ↦ FiniteCardinality n) SucCard
    (finiteRel_subset _ _ h fun _ _ => trivial)
    (fun x hx => finiteCardinality_suc x hx)
    (fun x y hx hy e => (hI x y hx hy).2 e) (ZeroCard σ) finiteCardinality_zero).elim
    fun x hx => (hI x x hx.1 hx.1).1 hx.2.symm

/-- Finitude at the type of the numbers counted at `σ` excludes Potential Infinity at `σ`. -/
theorem finitude_not_potInf : Finitude ((σ → Prop) → Prop) → PotInf σ → False := fun h p =>
  finitude_not_istar h (iStar_of_potentialInfinity p)

/-- **Finitude is necessary**: from Finitude at the type of the numbers counted at `σ`,
`□Finitude(σ)` (Cian Dorr's argument, the necessitated form of `finitude-r`). Were `λx. ⊤`
possibly infinite, Potential Infinity at `σ` would be possible, so true. -/
theorem finitude_box : Finitude ((σ → Prop) → Prop) → □ (Finitude σ) := fun h =>
  (em (□ (Finitude σ))).elim id fun hn => (finitude_not_potInf h (potentialInfinity_of_dia
    (dia_mono _ _ (nec% (potentialInfinity_of_axiomOfInfinity (σ := σ)))
      (dia_not_of_not_box _ hn)))).elim

/-- `finitude-and-potential-infinity-e-incompatible`. -/
theorem finitude_and_potential_infinity_e_incompatible :
    Finitude ((e → Prop) → Prop) → PotentialInfinityE → False := finitude_not_potInf

/-- `finitude-and-potential-infinity-t-incompatible`. -/
theorem finitude_and_potential_infinity_t_incompatible :
    Finitude ((Prop → Prop) → Prop) → PotentialInfinityT → False := finitude_not_potInf

/-- Under Finitude every property is finite. -/
theorem finitude_finiteRel (h : Finitude σ) (X : σ → Prop) : FiniteRel X :=
  finiteRel_subset _ X h fun _ _ => trivial

/-- Under Finitude every weakly inextensible property is finite. -/
theorem finitude_finite_weak_inextensibility : Finitude σ → FiniteWeakInextensibility σ :=
  fun h F _ => finitude_finiteRel h F

/-- `finitude-implies-necessary-finite-weak-inextensibility`: necessarily every property is
finite. -/
theorem finitude_implies_necessary_finite_weak_inextensibility :
    Finitude ((σ → Prop) → Prop) → NecFiniteWeakInextensibility σ := fun h =>
  modal_K _ _ (nec% (finitude_finite_weak_inextensibility (σ := σ))) (finitude_box h)

/-- Under Finitude every property has a rigid representative. -/
theorem finitude_rigid_comprehension : Finitude σ → RigidComprehension (σ → Prop) :=
  fun h X => finite_rigid_rep X (finitude_finiteRel h X)

/-- `finitude-implies-necessary-rigid-comprehension`. -/
theorem finitude_implies_necessary_rigid_comprehension :
    Finitude ((σ → Prop) → Prop) → NecRigidComprehension (σ → Prop) := fun h =>
  modal_K _ _ (nec% (finitude_rigid_comprehension (σ := σ))) (finitude_box h)

/-- The empty relation. -/
def NoRel : σ → σ → Prop := λ _ _ ↦ False

/-- `R` with `a` put last. -/
def LastRel (R : σ → σ → Prop) (a : σ) : σ → σ → Prop := λ u v ↦ (R u v ∧ u ≠ a ∧ v ≠ a) ∨ v = a

/-- *Finite total orders*, by induction on the cardinality: a property counted by a finite
cardinality is totally ordered by some relation, the removed entity put last. -/
theorem finite_total_order_aux (Z : (σ → Prop) → Prop) (hZ : FiniteCardinality Z) :
    ∀ X : σ → Prop, Z X → ∃ R : σ → σ → Prop, TotalOrderOn R X :=
  (hZ (λ Z ↦ FiniteCardinality Z ∧ ∀ X : σ → Prop, Z X → ∃ R : σ → σ → Prop, TotalOrderOn R X)
    ⟨⟨finiteCardinality_zero, fun X hX => ⟨NoRel,
        fun x _ _ hx => (hX x hx).elim, fun x _ hx => (hX x hx).elim,
        fun x _ hx => (hX x hx).elim⟩⟩,
     fun V hV => ⟨finiteCardinality_suc V hV.1, fun X hX => hX.elim fun a hXa =>
       (hV.2 _ hXa.2).elim fun R hR =>
         ⟨LastRel R a,
          fun x y z hx hy hz hxy hyz => hyz.elim
            (fun h₂ => hxy.elim
              (fun h₁ => Or.inl ⟨hR.1 x y z ⟨hx, h₁.2.1⟩ ⟨hy, h₁.2.2⟩ ⟨hz, h₂.2.2⟩ h₁.1 h₂.1,
                h₁.2.1, h₂.2.2⟩)
              (fun e => (h₂.2.1 e).elim))
            Or.inr,
          fun x y hx hy hxy hyx => hxy.elim
            (fun h₁ => hyx.elim
              (fun h₂ => hR.2.1 x y ⟨hx, h₁.2.1⟩ ⟨hy, h₁.2.2⟩ h₁.1 h₂.1)
              (fun e => (h₁.2.1 e).elim))
            (fun e => hyx.elim (fun h₂ => (h₂.2.1 e).elim) (fun e' => e'.trans e.symm)),
          fun x y hx hy => (em (y = a)).elim (fun e => Or.inl (Or.inr e)) fun ny =>
            (em (x = a)).elim (fun e => Or.inr (Or.inr e)) fun nx =>
              (hR.2.2 x y ⟨hx, nx⟩ ⟨hy, ny⟩).elim
                (fun h => Or.inl (Or.inl ⟨h, nx, ny⟩)) (fun h => Or.inr (Or.inl ⟨h, ny, nx⟩))⟩⟩⟩).2

/-- Under Finitude some relation well-orders the type: a total order of `λx. ⊤`, whose
nonempty subproperties, finite, have minimal instances. -/
theorem finitude_well_ordering : Finitude σ → WellOrdering σ := fun h =>
  h.elim fun Z hZ => (finite_total_order_aux Z hZ.1 _ hZ.2).elim fun R hR =>
    ⟨R, fun x y z => hR.1 x y z trivial trivial trivial,
      fun x y => hR.2.1 x y trivial trivial, fun x y => hR.2.2 x y trivial trivial,
      fun Y hY => finite_minimal_instance Y R (finitude_finiteRel h Y)
        (fun x y z _ _ _ => hR.1 x y z trivial trivial trivial)
        (fun x y _ _ => hR.2.1 x y trivial trivial) hY⟩

/-- `finitude-implies-necessary-well-ordering`. -/
theorem finitude_implies_necessary_well_ordering :
    Finitude ((σ → Prop) → Prop) → NecWellOrdering σ := fun h =>
  modal_K _ _ (nec% (finitude_well_ordering (σ := σ))) (finitude_box h)

/-- `inextensible-comprehension-and-finite-inextensibility-imply-finitude`. -/
theorem inextensible_comprehension_and_finite_inextensibility_imply_finitude :
    InextensibleComprehension (σ → Prop) → FiniteInextensibility σ → Finitude σ :=
  fun ic fi => (ic (λ _ ↦ True)).elim fun Y hY =>
    finiteRel_coext Y _ (fi Y hY.1) fun u => (hY.2 u).symm

/-- `weak-rigid-comprehension-and-finite-weak-rigidity-imply-finitude`. -/
theorem weak_rigid_comprehension_and_finite_weak_rigidity_imply_finitude :
    WeakRigidComprehension (σ → Prop) → FiniteWeakRigidity σ → Finitude σ :=
  fun wrc fwr => (wrc (λ _ ↦ True)).elim fun Y hY =>
    finiteRel_coext Y _ (fwr Y hY.1) fun u => (hY.2 u).symm

/-- `weakly-inextensible-comprehension-and-finite-weak-inextensibility-imply-finitude`. -/
theorem weakly_inextensible_comprehension_and_finite_weak_inextensibility_imply_finitude :
    WeaklyInextensibleComprehension (σ → Prop) → FiniteWeakInextensibility σ → Finitude σ :=
  fun wic fwi => (wic (λ _ ↦ True)).elim fun Y hY =>
    finiteRel_coext Y _ (fwi Y hY.1) fun u => (hY.2 u).symm

/-- `necessary-barcan-and-finite-rigidity-imply-finitude`: `□`BF makes `λx. ⊤` rigid. -/
theorem necessary_barcan_and_finite_rigidity_imply_finitude :
    NecBarcan σ → FiniteRigidity σ → Finitude σ := fun nbf fr =>
  fr _ (P.NecBarcan.to_universalRigid nbf)

end finitude

section finitudeAtoms
variable {τ : Type} [Rel τ] [Order τ] [Pointwise τ]

/-- Under Finitude at `τ`, Atomicity at `τ`: the non-bottom entities below a non-bottom `x` are
finitely many, and a `≤`-minimal one is an atom. -/
theorem finitude_atomicity : Finitude τ → Atomicity τ := fun h x =>
  (em (x ≤ ¬ x)).elim Or.inl fun hx => Or.inr
    ((finite_minimal_instance (λ z ↦ z ≤ x ∧ ¬ z ≤ ¬ z) (λ a b ↦ a ≤ b)
        (finitude_finiteRel h _) (fun a b c _ _ _ h₁ h₂ => le_trans_rel a b c h₁ h₂)
        (fun a b _ _ h₁ h₂ => le_antisymm_rel a b h₁ h₂) ⟨x, le_refl_rel x, hx⟩).elim
      fun y hy => ⟨y, fun z =>
        ⟨fun hz => (em (z ≤ ¬ z)).elim id fun hzz =>
            (hz.2 (hy.2 z ⟨le_trans_rel z y x hz.1 hy.1.1, hzz⟩ hz.1)).elim,
         fun hz => ⟨(eq_bot_of_le_neg_rel z hz).symm ▸ bot_le_rel y,
           fun e => hy.1.2 (e ▸ hz)⟩⟩, hy.1.1⟩)

/-- `finitude-implies-necessary-atomicity`. -/
theorem finitude_implies_necessary_atomicity :
    Finitude ((τ → Prop) → Prop) → NecAtomicity τ := fun h =>
  modal_K _ _ (nec% (finitude_atomicity (τ := τ))) (finitude_box h)

end finitudeAtoms

/-! ## Vanishing Actuality, Finite Rigidity and Finitude

The write-up of `vanishing-actuality-and-finite-rigidity-imply-finitude` (Claude Fable 5.2,
prompted by Cian Dorr): with `n` the witness of Vanishing Actuality, the property
`Y := λZ. □(¬n → ∀x. ¬Zx)` of relations empty wherever `n` fails is rigid, and
`x ↦ λy. y = x ∧ n` maps the type injectively into it. -/

section vanishing
variable {σ : Type} [Ty σ]

/-- `Y := λZ. □(¬n → ∀x. ¬Zx)`. -/
def VanishY (n : Prop) : (σ → Prop) → Prop := λ Z ↦ □ (¬ n → ∀ x, ¬ Z x)

/-- (a) Where `n` is impossible, `Y` holds only of `⊥`. -/
theorem vanishY_bot_only (n : Prop) : □ (¬ n) → ∀ Z : σ → Prop, VanishY n Z → Z = Rel.bot (σ → Prop) :=
  fun hb Z hZ => intensionality _ _ (modal_K _ _ (modal_K _ _
    (nec% (fun (h₁ : ¬ n → ∀ x, ¬ Z x) (h₂ : ¬ n) (x : σ) =>
      (⟨fun h => h₁ h₂ x h, fun h => h.elim⟩ : Z x ↔ False))) hZ) hb)

/-- (b) `Y` holds of `⊥`. -/
theorem vanishY_bot (n : Prop) : VanishY n (Rel.bot (σ → Prop)) :=
  nec% (fun (_ : ¬ n) (x : σ) (h : False) => h)

/-- What holds of `⊥` holds of whatever `Y` holds of, where `Y` holds only of `⊥`. -/
theorem of_bot_only (n : Prop) (X : (σ → Prop) → Prop) :
    (∀ Z : σ → Prop, VanishY n Z → Z = Rel.bot (σ → Prop)) → X (Rel.bot (σ → Prop)) →
      ∀ Z, VanishY n Z → X Z :=
  fun h hx Z hZ => (h Z hZ).symm ▸ hx

/-- (2) Where `n` is impossible, `Y` is weakly inextensible. -/
theorem vanishY_wi_of_box_not (n : Prop) : □ (¬ n) → WeaklyInextensible (VanishY (σ := σ) n) :=
  fun hb X hX => modal_K _ _ (modal_K _ _ (nec% (of_bot_only n X))
    (modal_K _ _ (nec% (vanishY_bot_only (σ := σ) n)) (modal_four _ hb)))
    (hX _ (vanishY_bot n))

/-- From `¬n → □¬n` and (2), `¬n` gives the weak inextensibility of `Y`. -/
theorem vanishY_wi_of_not (n : Prop) : (¬ n → □ (¬ n)) →
    (□ (¬ n) → WeaklyInextensible (VanishY (σ := σ) n)) → ¬ n →
      WeaklyInextensible (VanishY (σ := σ) n) :=
  fun h₁ h₂ hn => h₂ (h₁ hn)

/-- From `¬n → □¬n`, (a) and `X ⊥`, `¬n` gives `∀Z. YZ → XZ`. -/
theorem vanishY_incl_of_not (n : Prop) (X : (σ → Prop) → Prop) : (¬ n → □ (¬ n)) →
    (□ (¬ n) → ∀ Z : σ → Prop, VanishY n Z → Z = Rel.bot (σ → Prop)) →
      X (Rel.bot (σ → Prop)) → ¬ n → ∀ Z, VanishY n Z → X Z :=
  fun h₁ h₂ hx hn => of_bot_only n X (h₂ (h₁ hn)) hx

/-- Case division on `n`. -/
theorem by_cases_imp (n q : Prop) : (n → q) → (¬ n → q) → q := fun h₁ h₂ => (em n).elim h₁ h₂

/-- **`Y` is rigid**, given the witness `n` of Vanishing Actuality. -/
theorem vanishY_rigid (n : Prop) (hle : ∀ q : Prop, q → n ≤ q) (hv : □ (◇ n → n)) :
    Rigid (VanishY (σ := σ) n) :=
  have h₁ : □ (¬ n → □ (¬ n)) := modal_K _ _
    (nec% (fun (h : ◇ n → n) (hn : ¬ n) => box_not_of_not_dia n (fun hd => hn (h hd)))) hv
  have wi : WeaklyInextensible (VanishY (σ := σ) n) := fun X hX =>
    have hT : ∀ Z, VanishY n Z → X Z := fun Z hZ => box_elim (hX Z hZ)
    modal_K _ _ (modal_K _ _ (nec% (by_cases_imp n (∀ Z, VanishY n Z → X Z)))
      ((le_iff_prop _ _).1 (hle _ hT)))
      (modal_K _ _ (modal_K _ _ (modal_K _ _ (nec% (vanishY_incl_of_not n X)) h₁)
        (nec% (vanishY_bot_only (σ := σ) n))) (hX _ (vanishY_bot n)))
  ⟨nec% (fun (Z : σ → Prop) (h : VanishY n Z) => modal_four _ h),
   modal_K _ _ (modal_K _ _ (nec% (by_cases_imp n (WeaklyInextensible (VanishY (σ := σ) n))))
      ((le_iff_prop _ _).1 (hle _ wi)))
     (modal_K _ _ (modal_K _ _ (nec% (vanishY_wi_of_not (σ := σ) n)) h₁)
       (nec% (vanishY_wi_of_box_not (σ := σ) n)))⟩

/-- `x ↦ λy. y = x ∧ n`. -/
def PinN (n : Prop) : σ → (σ → Prop) := λ x ↦ (λ y ↦ y = x ∧ n)

/-- `vanishing-actuality-and-finite-rigidity-imply-finitude`: `Y` is rigid, so finite by Finite
Rigidity at `σt`; the image of the type along `x ↦ λy. y = x ∧ n`, injective since `n` is true,
is a subproperty of `Y`; so the type is finite. -/
theorem vanishing_actuality_and_finite_rigidity_imply_finitude :
    VanishingActuality → FiniteRigidity (σ → Prop) → Finitude σ := fun va fr =>
  va.elim fun n hn =>
    finiteRel_of_image (PinN n) _
      (finiteRel_subset _ _ (fr _ (vanishY_rigid n hn.2.1 hn.2.2)) fun Z hZ =>
        hZ.elim fun x hx => hx.2 ▸
          nec% (fun (h : ¬ n) (y : σ) (k : y = x ∧ n) => h k.2))
      (fun x y _ _ e => ((congrFun e x).mp ⟨rfl, hn.1⟩).1)

end vanishing

/-! ## Finitude and Second-Order Analytic Necessitism

A real number structure at `σ` has numbers on which successor is functional and injective and
misses zero, so by Dedekind finiteness (`dedekind_finite_rel`) its numbers are not finite; under
Finitude every property is finite, so there is no such structure, and, Finitude being necessary,
there could be none: the antecedent of every instance of Second-Order Analytic Necessitism at
`σ` is refuted. -/

section finitudeAnalysis
variable {σ : Type} [Ty σ]

/-- The numbers of a real number structure are not finite. -/
theorem real_not_finite (N : σ → Prop) (z : σ) (S : σ → σ → Prop) (X : σ → Prop)
    (E : σ → σ → Prop) : Anal.Real σ N z S X E → ¬ FiniteRel N := fun h hfin =>
  (dedekind_finite_rel N S hfin (fun m n _ hs => (h.2.1 m n hs).2) h.2.2.1
    (fun m m' n _ _ h₁ h₂ => h.2.2.2.2.1 m m' n h₁ h₂) z h.1).elim
    fun m hm => h.2.2.2.1 m hm.2

/-- Under Finitude at `σ` there is no real number structure at `σ`. -/
theorem finitude_no_real : Finitude σ →
    ¬ ∃ (N : σ → Prop) (z : σ) (S : σ → σ → Prop) (X : σ → Prop) (E : σ → σ → Prop),
      Anal.Real σ N z S X E := fun hf h =>
  h.elim fun N h => h.elim fun z h => h.elim fun S h => h.elim fun X h => h.elim fun E h =>
    real_not_finite N z S X E h (finitude_finiteRel hf N)

/-- Under Finitude at the type of the numbers counted at `σ`, there could be no real number
structure at `σ`. -/
theorem finitude_no_possible_real : Finitude ((σ → Prop) → Prop) →
    ¬ ◇ (∃ (N : σ → Prop) (z : σ) (S : σ → σ → Prop) (X : σ → Prop) (E : σ → σ → Prop),
      Anal.Real σ N z S X E) := fun h =>
  not_dia_of_box_not _ (modal_K _ _ (nec% (finitude_no_real (σ := σ))) (finitude_box h))

end finitudeAnalysis

end Classicism.Proofs
