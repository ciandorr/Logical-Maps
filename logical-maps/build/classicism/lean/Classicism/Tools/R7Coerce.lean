import Classicism.Tools.Schema

/-!
# Citing a principle's schema at the premises of a derived lemma

`#r7_coerce_premises new := old to I₁, …, Iₖ`: from `old : ∀ x̄, Theorem Ax (X₁ → … → Xₖ → R)`,
a derivation by `#classicism_derive` with type parameters `x̄`, declare
`new : ∀ x̄, Theorem Ax (I₁ x̄ → … → Iₖ x̄ → R)`, where each `Iᵢ` (a function of the type
parameters to sentences, e.g. `fun σ => P.ArithmeticNecessitism.quoted σ`) is convertible with
`Xᵢ`. The translator quotes a principle's operations at constructor types (`incl`, `boxAt`, the
order of a `Rel` instance) unreduced, where the principle's schema has them reduced
(`P.quoted`); the conversion is the one `#classicism_entails` inserts at a premise
(`convertDeriv`: the operations unfolded, then the translator's certificate between the
normalized shadows), here at the whole statement, under the type parameters.

cloud/r7-arithmetic-induction (12 December 2026), Claude Opus 5.5 (Anthropic), prompted by Cian
Dorr. Used by `Results/SentenceSchemas/R7ArithmeticHyp.lean`.
-/

namespace Classicism.Meta.R7

open Lean Elab Command Term Meta

syntax (name := r7CoercePremises) "#r7_coerce_premises " ident " := " ident " to " term,+ : command

/-- Split `imp X R` into `X` and `R`, reducing each layer. -/
def splitImp (s : Expr) : MetaM (Expr × Expr) := do
  let some X ← impPremise? s | throwError "#r7_coerce_premises: not an implication:{indentExpr s}"
  let s ← whnfR s
  let some R := impRest? s | throwError "#r7_coerce_premises: not an implication:{indentExpr s}"
  return (X, R)

@[command_elab r7CoercePremises] def elabCoercePremises : CommandElab := fun stx => do
  let newN := stx[1].getId
  let insts := stx[5].getSepArgs
  liftTermElabM do
    let old ← realizeGlobalConstNoOverloadWithInfo stx[3]
    let oldTy ← inferType (mkConst old)
    let val ← forallTelescope oldTy fun xs body => do
      let body ← whnfR body
      unless body.isAppOfArity ``Classicism.Meta.Derivable 5 do
        throwError "#r7_coerce_premises: {old} is not a theorem of the object language"
      let args := body.getAppArgs
      let got := args[4]!
      -- the sentence with the first `k` premises replaced
      let rec build (s : Expr) : List Syntax → TermElabM Expr
        | [] => pure s
        | i :: rest => do
          let (_, R) ← splitImp s
          let f ← elabTerm i none
          synthesizeSyntheticMVarsNoPostponing
          let f ← instantiateMVars f
          let I := (mkAppN f xs).headBeta
          let R' ← build R rest
          mkAppM ``Classicism.Meta.Term.imp #[I, R']
      let exp ← build got insts.toList
      let d ← convertDeriv args[1]! (mkAppN (mkConst old) xs) got exp
      mkLambdaFVars xs (← instantiateMVars d)
    let ty ← inferType val
    addDecl (.thmDecl { name := newN, levelParams := [], type := ty, value := val })

end Classicism.Meta.R7
