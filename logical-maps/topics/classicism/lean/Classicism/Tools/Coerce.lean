import Classicism.Tools.Translate

/-!
# Moving a derivation to a convertible sentence

`#classicism_coerce new := old to q`: from `old : Theorem Ax p`, declare `new : Theorem Ax q`,
where `q` is a sentence of the pure language convertible with `p`. The conversion is the
translator's own certificate (`Translate.coerce`): the two shadows are normalized at the meta
level, and the kernel is given an explicit conversion, with `Conv.of_nf` only where the trees
differ. This is the bridge when `q` is quoted by `#classicism_quote_term` and `p` by the
translator, and `Conv.of_nf` on the whole sentences is too slow to check (L5,
`atomlessness-incompatible-with-forcing-possibilism`).

Claude Opus 5.5 (Anthropic), prompted by Cian Dorr (branch `cloud/l5-arithmetic-analysis`,
12 December 2026).
-/

namespace Classicism.Meta.Translate

open Lean Elab Command Term Meta

syntax (name := classicismCoerce) "#classicism_coerce " ident " := " ident " to " term : command

@[command_elab classicismCoerce] def elabCoerce : CommandElab := fun stx => do
  let newN := stx[1].getId
  liftTermElabM do
    let old ← realizeGlobalConstNoOverloadWithInfo stx[3]
    let ty ← whnfR (← instantiateMVars (← inferType (mkConst old)))
    unless ty.isAppOfArity ``Classicism.Meta.Derivable 5 do
      throwError "#classicism_coerce: {old} is not a theorem of the object language: {ty}"
    let args := ty.getAppArgs
    let got := args[4]!
    let sentTy := mkApp (mkConst ``Classicism.Meta.Sentence) (mkConst ``Classicism.Meta.Signature.pure)
    let tgt ← instantiateMVars (← elabTermEnsuringType stx[5] (some sentTy))
    synthesizeSyntheticMVarsNoPostponing
    let tgt ← instantiateMVars tgt
    let tctx : TCtx := { ax := args[1]!, axIsC := false }
    let (d, _) ← ((withCaches (coerce (mkConst old) got tgt)).run tctx).run {}
    let d ← instantiateMVars d
    let dTy ← inferType d
    addDecl (.thmDecl { name := newN, levelParams := [], type := dTy, value := d })

end Classicism.Meta.Translate
