import Classicism.Certified.Atoms

/-!
# Necessary self-atoms are strong atoms, upstream of the map (R2, 12 December 2026)

`necessary-self-atoms-are-atoms-r-implies-necessary-self-atoms-are-strong-atoms-r`, proved in
`Results/Research/SelfAtomsUnderNecessity.lean` downstream of `Map.lean`, restated here (with the
same proofs) so that the map's arguments can use its entailment: an argument certified upstream of
`MapDerived.lean` cannot import `Map.lean`.

Claude Opus 5.5 (Anthropic), prompted by Cian Dorr (branch `cloud/r2-finite-counting`).
-/

namespace Classicism.R2Atoms
open Classicism.P Classicism.Paper

variable {τ : Type} [Rel τ] [Order τ] [Pointwise τ]

theorem self_condition_decides_r2 (X : τ) (a : SelfAtomsAreAtoms τ)
    (h : □ (Instantiated X → Atom X)) : ∀ Y : τ, X ≤ Y ∨ X ≤ ¬ Y :=
  (em (X = ⊥)).elim
    (fun e Y => Or.inl (by rw [e]; exact bot_le_rel Y))
    (fun hne => Proofs.decides_of_atom X (a X ⟨hne, h⟩))

theorem self_atoms_strong_at_point_r2 :
    NecSelfAtomsAreAtoms τ → SelfAtomsAreStrongAtoms τ := fun h X hx =>
  ⟨hx.1, modal_K _ _ (modal_K _ _ (nec% (self_condition_decides_r2 X)) h)
    (modal_four _ hx.2)⟩

theorem nec_saa_implies_nec_sasa_r2 :
    NecSelfAtomsAreAtoms τ → NecSelfAtomsAreStrongAtoms τ := fun h =>
  modal_K _ _ (nec% (self_atoms_strong_at_point_r2 (τ := τ))) (modal_four _ h)

end Classicism.R2Atoms

#classicism_derive Classicism.R2Atoms.self_condition_decides_r2
#classicism_derive Classicism.R2Atoms.self_atoms_strong_at_point_r2
#classicism_derive Classicism.R2Atoms.nec_saa_implies_nec_sasa_r2
#classicism_entails Classicism.R2Atoms.nec_saa_implies_nec_sasa_r2
