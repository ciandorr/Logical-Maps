import Classicism.Results.Records.Atoms
import Classicism.Results.Records.Choice
import Classicism.Results.Records.Comprehension
import Classicism.Principles.Rigidity
import Classicism.Principles.Infinity
import Classicism.Background.FinitePower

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

end Classicism.Proofs
