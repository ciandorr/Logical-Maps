import Classicism.Syntax.WitnessedPossibility

/-!
# The dual forms of the sentence schemas of a signature: the schemas

The map's `dual` variants of No Contingency, B, Witnessed Possibility and its kin, Logical
Necessity and Modal Freedom (their pure versions by `AxiomSet.pureVersion`). Their equivalence
with the official forms is in `Results/SentenceSchemas/R3Duals.lean`.

Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 12 December 2026 (branch
`cloud/r3-sigma-interpretations`).
-/

namespace Classicism.Meta

/-! ### The dual schemas -/

namespace AxiomSet.R3

variable (Sig : Signature)

/-- The dual of No Contingency: `◇P → P`. -/
def noContingencyDual : AxiomSet Sig :=
  fun a => a.closedTypes = true ∧ ∃ p : Sentence Sig, a = Term.imp (Term.dia p) p

/-- The dual of B for the sentences of the signature: `◇□P → P`. -/
def signatureBDual : AxiomSet Sig :=
  fun a => a.closedTypes = true ∧ ∃ p : Sentence Sig, a = Term.imp (Term.dia (Term.box p)) p

/-- The dual of Witnessed Possibility: `□P[c̄/x̄] → ∀x̄. P`. -/
def witnessedPossibilityDual : AxiomSet Sig := fun a => a.closedTypes = true ∧
  ∃ (cs : List Sig.Const) (P : Formula Signature.pure (Ctx.block (cs.map Sig.typeOf) [])),
    cs.Nodup ∧ a = Term.imp (Term.box (Term.atConsts cs P)) (Term.ofPure (Term.forallBlock _ P))

/-- The dual of Converse Witnessed Possibility: `(∀x̄. P) → □P[c̄/x̄]`. -/
def converseWitnessedPossibilityDual : AxiomSet Sig := fun a => a.closedTypes = true ∧
  ∃ (cs : List Sig.Const) (P : Formula Signature.pure (Ctx.block (cs.map Sig.typeOf) [])),
    cs.Nodup ∧ a = Term.imp (Term.ofPure (Term.forallBlock _ P)) (Term.box (Term.atConsts cs P))

/-- The dual of Possibly Witnessed Possibility: `□P[c̄/x̄] → □∀x̄. P`. -/
def possiblyWitnessedPossibilityDual : AxiomSet Sig := fun a => a.closedTypes = true ∧
  ∃ (cs : List Sig.Const) (P : Formula Signature.pure (Ctx.block (cs.map Sig.typeOf) [])),
    cs.Nodup ∧
      a = Term.imp (Term.box (Term.atConsts cs P)) (Term.box (Term.ofPure (Term.forallBlock _ P)))

/-- The dual of Logical Necessity: `◇P[c̄/x̄] ↔ ∃x̄. P`. -/
def logicalNecessityDual : AxiomSet Sig := fun a => a.closedTypes = true ∧
  ∃ (cs : List Sig.Const) (P : Formula Signature.pure (Ctx.block (cs.map Sig.typeOf) [])),
    cs.Nodup ∧ a = Term.iff (Term.dia (Term.atConsts cs P)) (Term.ofPure (Term.existsBlock _ P))

/-- The dual of Modal Freedom: `□(P[c̄/x̄] ∨ Q[d̄/ȳ]) → □P[c̄/x̄] ∨ □Q[d̄/ȳ]`. -/
def modalFreedomDual : AxiomSet Sig := fun a => a.closedTypes = true ∧
  ∃ (cs ds : List Sig.Const) (P : Formula Signature.pure (Ctx.block (cs.map Sig.typeOf) []))
    (Q : Formula Signature.pure (Ctx.block (ds.map Sig.typeOf) [])),
    (cs ++ ds).Nodup ∧
      a = Term.imp (Term.box (Term.disj (Term.atConsts cs P) (Term.atConsts ds Q)))
        (Term.disj (Term.box (Term.atConsts cs P)) (Term.box (Term.atConsts ds Q)))

end AxiomSet.R3

end Classicism.Meta
