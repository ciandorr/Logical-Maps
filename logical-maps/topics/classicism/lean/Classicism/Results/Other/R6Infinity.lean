import Classicism.Results.SentenceSchemas.PossibilityDistinctness
import Classicism.Background.FiniteRelations
import Classicism.Models.R6FiniteSets

/-!
# Maximalism (pure) gives the Axiom of Infinity at `t` (R6, 12 December 2026)

The record `pure-possibility-implies-axiom-of-infinity-t`, by its write-up. Write `g(Z)` for
`(Suc_e Z)(λx. ⊤)`, and let `Π` be the closed pure sentence

  `∀Z. FiniteCardinality_e(Z) → ◇g(Z)`

(`P.R6PositiveSizesPossible`): there could be any positive number of individuals.

- In `C` (`r6_dia_pi_axInfT`): `◇Π` gives `Π`, finite cardinalities being necessarily finite
  (`finiteCardinality_box`) and `◇◇ ⇒ ◇`. Under `Π`, `g` is injective on finite cardinalities
  (`r6_inj`): if `g(Y) = g(Y')` then, `g(Y)` being possible, `Y` and `Y'` possibly share an
  instance (`common_pred`), so are identical (`finiteCardinality_eq_of_dia_common`, which is the
  write-up's Lemmas 2–4). So the relation taking `g(Z)` to `g(Suc Z)`, and each other
  proposition to itself, is functional and injective on all propositions and misses
  `g(𝟎)`; by Dedekind finiteness (`dedekind_finite_rel`, Lemma 5) no finite cardinality holds
  of `λp. ⊤`.
- `Π` is consistent with `C` (`Models/R6FiniteSets.lean`: it holds in the full model on all
  maps between nonempty finite sets), so Maximalism
  makes it possible.

Claude Opus 5.5 (Anthropic), prompted by Cian Dorr (branch `cloud/r6-result-models`).
-/

namespace Classicism.P

/-- `Π`: for every finite cardinality `Z` of type `(et)t`, possibly `Z` plus one individuals. -/
def R6PositiveSizesPossible : Prop :=
  ∀ Z : (e → Prop) → Prop, FiniteCardinality Z → ◇ (SucCard Z (λ _ : e ↦ True))

end Classicism.P

#classicism_schema Classicism.P.R6PositiveSizesPossible

namespace Classicism

open Paper

/-- `◇Π` gives `Π`. -/
theorem r6_pi_of_dia : ◇ P.R6PositiveSizesPossible → P.R6PositiveSizesPossible :=
  fun hd Z hZ => dia_dia _ (dia_mono _ _
    (modal_K _ _ (nec% (fun (h : FiniteCardinality Z)
        (k : FiniteCardinality Z → ◇ (SucCard Z (λ _ : e ↦ True))) => k h))
      (finiteCardinality_box Z hZ))
    (dia_mono _ _ (nec% (fun (p : P.R6PositiveSizesPossible) => p Z)) hd))

/-- Two successors holding of `λx. ⊤` share an instance with their predecessors. -/
theorem r6_common (Y Y' : (e → Prop) → Prop) (hY' : FiniteCardinality Y') :
    (SucCard Y (λ _ : e ↦ True) ∧ SucCard Y' (λ _ : e ↦ True)) → ∃ X : e → Prop, Y X ∧ Y' X :=
  fun h => common_pred Y Y' hY' ⟨λ _ : e ↦ True, h.1, h.2⟩

/-- **`g` is injective on finite cardinalities where it is possible** (Lemma 6). -/
theorem r6_inj (Y Y' : (e → Prop) → Prop) (hY : FiniteCardinality Y) (hY' : FiniteCardinality Y')
    (hd : ◇ (SucCard Y (λ _ : e ↦ True)))
    (he : SucCard Y (λ _ : e ↦ True) = SucCard Y' (λ _ : e ↦ True)) : Y = Y' :=
  finiteCardinality_eq_of_dia_common Y hY Y' hY'
    (dia_mono _ _ (modal_K _ _ (nec% (r6_common Y Y')) (finiteCardinality_box Y' hY'))
      (Eq.mp (congrArg (fun q : Prop => ◇ (SucCard Y (λ _ : e ↦ True) ∧ q)) he)
        (dia_mono _ _ (nec% (fun (h : SucCard Y (λ _ : e ↦ True)) =>
          (⟨h, h⟩ : SucCard Y (λ _ : e ↦ True) ∧ SucCard Y (λ _ : e ↦ True)))) hd)))

/-- **`Π` gives the Axiom of Infinity at `t`.** -/
theorem r6_pi_axInfT : P.R6PositiveSizesPossible → P.AxiomOfInfinityT := fun hP hfin =>
  (dedekind_finite_rel (λ _ : Prop ↦ True)
    (λ p q : Prop ↦
      (∃ Z : (e → Prop) → Prop, FiniteCardinality Z ∧ p = SucCard Z (λ _ : e ↦ True) ∧
        q = SucCard (SucCard Z) (λ _ : e ↦ True)) ∨
      (¬ (∃ Z : (e → Prop) → Prop, FiniteCardinality Z ∧ p = SucCard Z (λ _ : e ↦ True)) ∧ q = p))
    hfin
    (fun _ _ _ _ => trivial)
    (fun m _ => (em (∃ Z : (e → Prop) → Prop, FiniteCardinality Z ∧ m = SucCard Z (λ _ : e ↦ True))).elim
      (fun hs => hs.elim fun Z hZ =>
        ⟨SucCard (SucCard Z) (λ _ : e ↦ True), Or.inl ⟨Z, hZ.1, hZ.2, rfl⟩, fun n' hn' => hn'.elim
          (fun h1 => h1.elim fun Z' hZ' =>
            Eq.mp (congrArg (fun W : (e → Prop) → Prop =>
                n' = SucCard (SucCard W) (λ _ : e ↦ True))
              (r6_inj Z Z' hZ.1 hZ'.1 (hP Z hZ.1) (hZ.2.symm.trans hZ'.2.1)).symm) hZ'.2.2)
          (fun h2 => absurd hs h2.1)⟩)
      (fun hns => ⟨m, Or.inr ⟨hns, rfl⟩, fun n' hn' => hn'.elim
        (fun h1 => absurd (h1.elim fun Z hZ => ⟨Z, hZ.1, hZ.2.1⟩) hns)
        (fun h2 => h2.2)⟩))
    (fun m m' n _ _ h h' => h.elim
      (fun h1 => h1.elim fun Z hZ => h'.elim
        (fun h1' => h1'.elim fun Z' hZ' =>
          hZ.2.1.trans (Eq.mpr (congrArg (fun W : (e → Prop) → Prop =>
              SucCard W (λ _ : e ↦ True) = m')
            (r6_inj Z Z' hZ.1 hZ'.1 (hP Z hZ.1)
              (congrFun (r6_inj (SucCard Z) (SucCard Z') (finiteCardinality_suc Z hZ.1)
                (finiteCardinality_suc Z' hZ'.1) (hP _ (finiteCardinality_suc Z hZ.1))
                (hZ.2.2.symm.trans hZ'.2.2)) (λ _ : e ↦ True)))) hZ'.2.1.symm))
        (fun h2' => absurd (Eq.mp (congrArg (fun p : Prop =>
            ∃ W : (e → Prop) → Prop, FiniteCardinality W ∧ p = SucCard W (λ _ : e ↦ True)) h2'.2)
          ⟨SucCard Z, finiteCardinality_suc Z hZ.1, hZ.2.2⟩) h2'.1))
      (fun h2 => h'.elim
        (fun h1' => h1'.elim fun Z' hZ' => absurd (Eq.mp (congrArg (fun p : Prop =>
            ∃ W : (e → Prop) → Prop, FiniteCardinality W ∧ p = SucCard W (λ _ : e ↦ True)) h2.2)
          ⟨SucCard Z', finiteCardinality_suc Z' hZ'.1, hZ'.2.2⟩) h2.1)
        (fun h2' => h2.2.symm.trans h2'.2)))
    (SucCard (ZeroCard e) (λ _ : e ↦ True)) trivial).elim fun m hm => hm.2.elim
      (fun h1 => h1.elim fun Z hZ =>
        (Eq.mp (congrFun (r6_inj (ZeroCard e) (SucCard Z) finiteCardinality_zero
            (finiteCardinality_suc Z hZ.1) (hP _ finiteCardinality_zero) hZ.2.2)
            (λ _ : e ↦ False)) (fun _ hu => hu)).elim fun _ hy => hy.1)
      (fun h2 => h2.1 ⟨ZeroCard e, finiteCardinality_zero, h2.2.symm⟩)

/-- **`◇Π` gives the Axiom of Infinity at `t`, in `C`.** -/
theorem r6_dia_pi_axInfT : ◇ P.R6PositiveSizesPossible → P.AxiomOfInfinityT :=
  fun hd => r6_pi_axInfT (r6_pi_of_dia hd)

#classicism_derive Classicism.r6_dia_pi_axInfT

namespace Meta

open AxiomSet Intensional

theorem r6_pi_quoted_eq : P.R6PositiveSizesPossible.quoted = r6PiT := rfl

/-- `Π` is consistent with `C`: it holds in the full model on all maps between the nonempty
finite sets. -/
theorem r6_pi_consistent : Consistent (empty ∪ single P.R6PositiveSizesPossible.quoted) :=
  Consistent.empty_union (Consistent.of_model _ R6Sizes.sizesModel_isModel
    (Premodel.holdsAx_single _ (r6_pi_quoted_eq ▸ R6Sizes.r6_sizes_holds_piT)))

/-- **`pure-possibility-implies-axiom-of-infinity-t`**: Maximalism (pure), in its possibility
form, entails the Axiom of Infinity at `t`. -/
theorem r6_possibility_entails_axiomOfInfinityT :
    possibility (empty : AxiomSet Signature.pure) ⟹ P.AxiomOfInfinityT.schema := by
  rintro a rfl
  have h : Theorem (C.axioms ∪ possibility (empty : AxiomSet Signature.pure))
      (Term.dia P.R6PositiveSizesPossible.quoted) :=
    Theorem.ax (possibility_mem rfl r6_pi_consistent)
  exact (Theorem.ofCMinus r6_dia_pi_axInfT.derivable).mp (Derivable.conv h (Conv.of_nf 8 _ _ rfl))

end Meta

end Classicism
