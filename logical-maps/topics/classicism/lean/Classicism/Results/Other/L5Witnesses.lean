import Classicism.Results.Other.Witnesses
import Classicism.Results.Records.Atoms

/-!
# Maximalism (pure) and Self-atoms are atoms at `t` (L5, 12 December 2026)

The record `maximalism-incompatible-with-self-atoms-are-atoms-t`, and through it
`possibility-and-necessary-self-atoms-are-atoms-t-incompatible` and
`possibility-and-necessary-self-atoms-are-strong-atoms-t-incompatible`.

Let `p := Atom_t(⊤)` (`P.TopAtom`), the pure sentence that every proposition is `⊤` or `⊥`,
and `E := ∀x y. x = y` (`P.AtMostOneIndividual`). The sentences `p ∧ E` and `p ∧ ¬E` are true
in the full Henkin models on one and on two individuals (`Interp.ofDomain Unit`, `Bool`), so
consistent, and Maximalism (pure), in its possibility form, makes both possible. Then, in `C`
(`topAtom_selfAtoms_contra`): `p` is possible, and true only where it is `⊤`, so necessarily
an atom where true: a self-atom. Self-atoms are atoms makes it an atom. The possible
propositions `p ∧ E` and `p ∧ ¬E` below the atom `p` are each `p`, so `p` necessarily implies
both `E` and `¬E`, against `◇p`.

The record uses `∃x∀y. y = x` for `E`, and the models `full-henkin-singleton-base` and
`full-henkin-infinite-base`; `∀x y. x = y` and the model on two individuals do the same work.

Claude Opus 5.5 (Anthropic), prompted by Cian Dorr (branch `cloud/l5-arithmetic-analysis`).
-/

namespace Classicism.P

/-- `Atom_t(⊤)`: `⊤` is an atom, every proposition is `⊤` or `⊥`. -/
def TopAtom : Prop := Atom (True : Prop)

/-- There is at most one individual. -/
def AtMostOneIndividual : Prop := ∀ x y : e, x = y

/-- `Atom_t(⊤) ∧ ∀x y. x = y`. -/
def TopAtomOne : Prop := TopAtom ∧ AtMostOneIndividual

/-- `Atom_t(⊤) ∧ ¬∀x y. x = y`. -/
def TopAtomMany : Prop := TopAtom ∧ ¬ AtMostOneIndividual

end Classicism.P

#classicism_schema Classicism.P.TopAtomOne Classicism.P.TopAtomMany

namespace Classicism

open Paper

/-- Where `⊤` is an atom, `Atom_t(⊤)` is `⊤`: it is true and below `⊤`, so not strictly below
it, since what is strictly below the atom `⊤` is `⊥`. -/
theorem topAtom_eq_true : P.TopAtom → P.TopAtom = True := fun h =>
  (em (P.TopAtom = True)).elim id fun hne =>
    False.elim (Eq.mp (eq_false_of_le_neg _ ((h P.TopAtom).mp ⟨le_top_prop _, hne⟩)) h)

/-- `Atom_t(⊤)` is an atom where it is true. -/
theorem topAtom_imp_atom : P.TopAtom → Atom P.TopAtom := fun h =>
  Eq.mpr (congrArg (fun q : Prop => Atom q) (topAtom_eq_true h)) h

/-- A possible proposition is not `⊥`. -/
theorem ne_false_of_dia (p : Prop) : ◇ p → p ≠ False := fun hd e =>
  not_dia_of_box_not p (Eq.mpr (congrArg (fun q : Prop => □ (¬ q)) e)
    (nec% (fun (h : False) => h))) hd

/-- At `t`, an instantiated proposition is true. -/
theorem of_instantiated_prop (p : Prop) : P.Instantiated p → p := fun h =>
  (em p).elim id fun hn => (h (fun hp => absurd hp hn)).elim

/-- A possible `Atom_t(⊤)` is a self-atom. -/
theorem selfAtom_topAtom : ◇ P.TopAtom → P.SelfAtom P.TopAtom := fun hd =>
  ⟨ne_false_of_dia _ hd,
    nec% (fun (hi : P.Instantiated P.TopAtom) => topAtom_imp_atom (of_instantiated_prop _ hi))⟩

/-- A possible proposition below an atom is the atom. -/
theorem eq_of_le_atom_dia (y z : Prop) (ha : Atom y) (hle : z ≤ y) (hd : ◇ z) : z = y :=
  (em (z = y)).elim id fun hne =>
    absurd (eq_false_of_le_neg z ((ha z).mp ⟨hle, hne⟩)) (ne_false_of_dia z hd)

/-- From `(p ∧ q) = p`, `p → q`. -/
theorem imp_of_and_eq (p q : Prop) : (p ∧ q) = p → p → q := fun h hp =>
  (Eq.mpr h hp).2

/-- **`◇(p ∧ E)`, `◇(p ∧ ¬E)` and Self-atoms are atoms (type `t`) are incompatible in `C`**,
for `p = Atom_t(⊤)` and `E` there being at most one individual. -/
theorem topAtom_selfAtoms_contra :
    ◇ P.TopAtomOne → ◇ P.TopAtomMany → P.SelfAtomsAreAtomsT → False := fun h₁ h₂ saa =>
  have hd : ◇ P.TopAtom := dia_mono _ _ (nec% (fun (h : P.TopAtomOne) => h.1)) h₁
  have ha : Atom P.TopAtom := saa P.TopAtom (selfAtom_topAtom hd)
  have e₁ : (P.TopAtom ∧ P.AtMostOneIndividual) = P.TopAtom :=
    eq_of_le_atom_dia _ _ ha (and_le_left_prop _ _) h₁
  have e₂ : (P.TopAtom ∧ ¬ P.AtMostOneIndividual) = P.TopAtom :=
    eq_of_le_atom_dia _ _ ha (and_le_left_prop _ _) h₂
  have b₁ : □ (P.TopAtom → P.AtMostOneIndividual) :=
    modal_K _ _ (nec% (imp_of_and_eq P.TopAtom P.AtMostOneIndividual))
      (necessity_of_identity _ _ e₁)
  have b₂ : □ (P.TopAtom → ¬ P.AtMostOneIndividual) :=
    modal_K _ _ (nec% (imp_of_and_eq P.TopAtom (¬ P.AtMostOneIndividual)))
      (necessity_of_identity _ _ e₂)
  not_dia_of_box_not _ (modal_K _ _ (modal_K _ _ (nec%
    (fun (a : P.TopAtom → P.AtMostOneIndividual) (b : P.TopAtom → ¬ P.AtMostOneIndividual)
      (hp : P.TopAtom) => b hp (a hp))) b₁) b₂) hd

/-- The same with `□`Self-atoms are atoms (type `t`), by `T`. -/
theorem topAtom_necSelfAtoms_contra :
    ◇ P.TopAtomOne → ◇ P.TopAtomMany → P.NecSelfAtomsAreAtomsT → False := fun h₁ h₂ h =>
  topAtom_selfAtoms_contra h₁ h₂ (box_elim h)

/-- The same with `□`Self-atoms are strong atoms (type `t`): a strong atom is an atom. -/
theorem topAtom_necSelfStrongAtoms_contra :
    ◇ P.TopAtomOne → ◇ P.TopAtomMany → P.NecSelfAtomsAreStrongAtomsT → False := fun h₁ h₂ h =>
  topAtom_selfAtoms_contra h₁ h₂ fun X hX => Proofs.atom_of_satom_rel X (box_elim h X hX)

#classicism_derive Classicism.topAtom_selfAtoms_contra Classicism.topAtom_necSelfAtoms_contra
  Classicism.topAtom_necSelfStrongAtoms_contra

namespace Meta

open AxiomSet

/-! ### The two sentences are consistent -/

/-- In the full Henkin model on a set, `⊤` is an atom: its propositions are `True` and `False`. -/
theorem topAtom_iff (z : Prop) : ((z ∨ True) = True ∧ ¬ z = True) ↔ ((z ∨ ¬ z) = ¬ z) := by
  by_cases hz : z
  · simp [hz]
  · simp [hz]

instance : Nonempty (Interp.ofDomain Bool).D := inferInstanceAs (Nonempty Bool)

theorem topAtomOne_holds : Sentence.holds (Interp.ofDomain Unit) P.TopAtomOne.quoted := by
  simp only [Sentence.holds, Term.denote, Var.denote, top_eq]
  refine ⟨fun (x : Prop) => ?_, ?_⟩
  · by_cases hx : x <;> simp [hx]
  · intro x y; rfl

theorem topAtomMany_holds : Sentence.holds (Interp.ofDomain Bool) P.TopAtomMany.quoted := by
  simp only [Sentence.holds, Term.denote, Var.denote, top_eq]
  refine ⟨fun (x : Prop) => ?_, ?_⟩
  · by_cases hx : x <;> simp [hx]
  · intro h; exact Bool.noConfusion (h true false)

theorem topAtomOne_consistent : Consistent (empty ∪ single P.TopAtomOne.quoted) :=
  Consistent.empty_union (Consistent.of_interp (Interp.ofDomain Unit) fun _ h => h ▸ topAtomOne_holds)

theorem topAtomMany_consistent : Consistent (empty ∪ single P.TopAtomMany.quoted) :=
  Consistent.empty_union (Consistent.of_interp (Interp.ofDomain Bool) fun _ h => h ▸ topAtomMany_holds)

/-- Maximalism (pure) proves `◇(p ∧ E)` and `◇(p ∧ ¬E)`. -/
theorem maximalist_dia_topAtom {Ax : AxiomSet Signature.pure} (h : maximalist ⊆ Ax) :
    Theorem (C.axioms ∪ Ax) (Term.dia P.TopAtomOne.quoted) ∧
      Theorem (C.axioms ∪ Ax) (Term.dia P.TopAtomMany.quoted) :=
  ⟨Entails.mono_left h maximalist_entails_possibility _ (possibility_mem rfl topAtomOne_consistent),
   Entails.mono_left h maximalist_entails_possibility _ (possibility_mem rfl topAtomMany_consistent)⟩

/-- `maximalism-incompatible-with-self-atoms-are-atoms-t`. -/
theorem maximalist_selfAtomsAreAtomsT_inconsistent :
    ¬ Consistent (maximalist (Sig := Signature.pure) ∪ P.SelfAtomsAreAtomsT.schema) := fun hc => hc <|
  have h := maximalist_dia_topAtom (Ax := maximalist ∪ P.SelfAtomsAreAtomsT.schema)
    (subset_union_left _ _)
  Derivable.notE (Theorem.ax (Or.inr rfl))
    (Derivable.conv ((Theorem.ofCMinus topAtom_selfAtoms_contra.derivable).mp₂ h.1 h.2)
      (Conv.of_nf 8 _ (Term.neg P.SelfAtomsAreAtomsT.quoted) rfl))

/-- `possibility-and-necessary-self-atoms-are-atoms-t-incompatible`. -/
theorem maximalist_necSelfAtomsAreAtomsT_inconsistent :
    ¬ Consistent (maximalist (Sig := Signature.pure) ∪ P.NecSelfAtomsAreAtomsT.schema) := fun hc => hc <|
  have h := maximalist_dia_topAtom (Ax := maximalist ∪ P.NecSelfAtomsAreAtomsT.schema)
    (subset_union_left _ _)
  Derivable.notE (Theorem.ax (Or.inr rfl))
    (Derivable.conv ((Theorem.ofCMinus topAtom_necSelfAtoms_contra.derivable).mp₂ h.1 h.2)
      (Conv.of_nf 8 _ (Term.neg P.NecSelfAtomsAreAtomsT.quoted) rfl))

/-- `possibility-and-necessary-self-atoms-are-strong-atoms-t-incompatible`. -/
theorem maximalist_necSelfAtomsAreStrongAtomsT_inconsistent :
    ¬ Consistent (maximalist (Sig := Signature.pure) ∪ P.NecSelfAtomsAreStrongAtomsT.schema) :=
  fun hc => hc <|
  have h := maximalist_dia_topAtom (Ax := maximalist ∪ P.NecSelfAtomsAreStrongAtomsT.schema)
    (subset_union_left _ _)
  Derivable.notE (Theorem.ax (Or.inr rfl))
    (Derivable.conv ((Theorem.ofCMinus topAtom_necSelfStrongAtoms_contra.derivable).mp₂ h.1 h.2)
      (Conv.of_nf 8 _ (Term.neg P.NecSelfAtomsAreStrongAtomsT.quoted) rfl))

end Meta

end Classicism
