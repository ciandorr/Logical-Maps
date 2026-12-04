import Classicism.Map
import Lean.Util.FoldConsts

/-! Check that both public certificates go through the parameter-free term: its
separation property (`ParamFree.canonical_separation`, from the Reading Lemma for
`O⟨q⟩`), the Descriptive Sum Lemma and the two pure licences `K` and `Ψ_K`; and that
they use nothing from the earlier unary proof. Run `lake env lean scripts/StrongPossibility.lean`. -/

open Lean

private def libraryDecl (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some i => (`Classicism).isPrefixOf env.header.moduleNames[i.toNat]!
  | none => false

private def moduleOf (env : Environment) (n : Name) : Option Name :=
  (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!

/-- Follow proof bodies throughout the library, including private helpers. -/
private partial def dependencies (env : Environment) : List Name → NameSet → NameSet
  | [], seen => seen
  | n :: rest, seen =>
    if seen.contains n then dependencies env rest seen
    else
      let body := (env.find? n).bind fun c => c.value? (allowOpaque := true)
      let next := body.map (fun e => e.getUsedConstants.toList.filter (libraryDecl env))
      dependencies env (next.getD [] ++ rest) (seen.insert n)

/-- The modules of the earlier unary proof. -/
private def unaryModule (m : Name) : Bool :=
  let s := m.toString
  ["Classicism.StrongPossibility.Unary", "Classicism.StrongPossibility.Permanent",
    "Classicism.StrongPossibility.DoubleCover"].any (s.startsWith ·)

run_cmd
  let shared := [``Classicism.Meta.ParamFreeSP.inconsistent_in_closed_signature,
    ``Classicism.Meta.ParamFreeSP.inconsistent_of_permanent_licences,
    ``Classicism.Meta.ParamFreeSP.pure_licence_of_finite,
    ``Classicism.Meta.ParamFreeSP.permanent_licence,
    ``Classicism.Meta.ParamFreeSP.guarded_permanent_licence,
    ``Classicism.Meta.ParamFreeSP.guard_of_descriptors,
    ``Classicism.Meta.ParamFreeSP.separation,
    ``Classicism.Proofs.ParamFreeSP.permanent_returns.derivable,
    ``Classicism.Meta.StrongPossibility.ParamFree.canonical_separation,
    ``Classicism.Meta.StrongPossibility.ParamFree.predecessors,
    ``Classicism.Meta.StrongPossibility.ParamFree.beneath_snr,
    ``Classicism.Meta.StrongPossibility.ParamFree.reading,
    ``Classicism.Meta.StrongPossibility.ParamFree.fake_flag_old,
    ``Classicism.Meta.StrongPossibility.ParamFree.fake_flag_code,
    ``Classicism.Meta.StrongPossibility.ParamFree.code_genuine,
    ``Classicism.Meta.StrongPossibility.ParamFree.flag_genuine,
    ``Classicism.Meta.StrongPossibility.ParamFree.kinds_single,
    ``Classicism.Meta.StrongPossibility.ParamFree.kinds_paired,
    ``Classicism.Meta.StrongPossibility.ParamFree.atSource_iff,
    ``Classicism.Meta.StrongPossibility.ParamFree.oSrc_iff]
  let env ← getEnv
  for root in [``Classicism.Map.strong_possibility_r_inconsistent,
      ``Classicism.Map.strong_possibility_signature_r_inconsistent] do
    let seen := dependencies env [root] {}
    for required in shared do
      unless seen.contains required do
        throwError m!"{root} did not reach {required}"
    for n in seen.toList do
      if let some m := moduleOf env n then
        if unaryModule m then throwError m!"{root} reached {n} from the unary module {m}"
    for retired in [`Classicism.Meta.ProxyDiagonal.Q,
        `Classicism.Meta.ProxyDiagonal.canonical_proxy_separation,
        `Classicism.Meta.ProxyDiagonal.predecessors,
        `Classicism.Meta.ProxyDiagonal.pure_from_predecessors,
        `Classicism.Meta.ProxyDiagonal.inconsistent_in_admitted_signature,
        `Classicism.Meta.StrongPossibilityLicences.pure_inconsistent,
        `Classicism.Meta.UnarySP.inconsistent_in_closed_signature,
        `Classicism.Meta.StrongPossibility.UnaryCanonical.canonical_separation] do
      if seen.contains retired then throwError m!"{root} reached {retired}"
    logInfo m!"{root} uses the parameter-free separation property and both pure permanence licences, and nothing from the unary proof"

#print axioms Classicism.Map.strong_possibility_r_inconsistent
#print axioms Classicism.Map.strong_possibility_signature_r_inconsistent
